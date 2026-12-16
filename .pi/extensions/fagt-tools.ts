/**
 * fagt prover tools. Loaded only in this project (trusted .pi/).
 *
 * - fagt_next / fagt_submit / fagt_giveup / fagt_status run tools/fagt with
 *   PI_SESSION_FILE set, so each attempt's turns and tokens can be logged.
 * - While FAGT_PROVER=1, every tool call other than read/edit/write inside the
 *   repo or its worktrees, the fagt_* tools and the holbuild MCP direct tools (holbuild_hol_*)
 *   is blocked. No shell, no git, no gh for the model.
 */
import { execFile } from "node:child_process";
import { resolve, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { Type } from "typebox";
import type { ExtensionAPI } from "@earendil-works/pi-coding-agent";

const REPO = resolve(dirname(fileURLToPath(import.meta.url)), "..", "..");
const WORKTREES = process.env.FAGT_WORKTREES ?? `${REPO}.worktrees`;
const FAGT = `${REPO}/tools/fagt`;
const PROVER = process.env.FAGT_PROVER === "1";

function runFagt(args: string[], sessionFile: string | undefined): Promise<string> {
	return new Promise((res) => {
		execFile(
			FAGT,
			args,
			{
				cwd: REPO,
				env: { ...process.env, PI_SESSION_FILE: sessionFile ?? "" },
				timeout: 3 * 3600_000,
				maxBuffer: 16 << 20,
			},
			(err, stdout, stderr) => {
				const code = err ? ((err as { code?: number }).code ?? 1) : 0;
				res(`exit ${code}\n${stdout}${stderr ? `\n${stderr}` : ""}`.trimEnd());
			},
		);
	});
}

function inside(p: unknown): boolean {
	if (typeof p !== "string") return false;
	const abs = resolve(REPO, p);
	return abs === REPO || abs.startsWith(`${REPO}/`) || abs.startsWith(`${WORKTREES}/`);
}

export default function (pi: ExtensionAPI) {
	const tool = (name: string, description: string, args: (p: any) => string[], params = Type.Object({})) =>
		pi.registerTool({
			name,
			label: name,
			description,
			parameters: params,
			async execute(_id, p, _signal, _onUpdate, ctx) {
				const out = await runFagt(args(p), ctx.sessionManager.getSessionFile());
				return { content: [{ type: "text", text: out }], details: {} };
			},
		});

	tool("fagt_next", "Take the next ready book item: creates its worktree and prints the issue and the book's proof. Exit 2: nothing ready, stop.", () => ["next"]);
	tool("fagt_submit", "Build, check, commit, open the PR for the current item, then run the statement review. Exit 1: fix what it says, then submit again.", () => ["submit"]);
	tool(
		"fagt_giveup",
		"Give up the current item: labels it needs-human and mails Robert. Give a one-line reason.",
		(p) => ["giveup", String(p.reason ?? "")],
		Type.Object({ reason: Type.String({ description: "one line: why" }) }),
	);
	tool("fagt_status", "Counts of items per state.", () => ["status"]);

	if (!PROVER) return;

	// Only DeepSeek: switch back on any model change, and refuse any request to
	// another model (auditors, routers, side questions included).
	const ONLY_PROVIDER = "baudwell";
	const ONLY_MODEL = "deepseek-v4.1-flash-1214";
	const isOnly = (m: { provider?: string; id?: string } | undefined) =>
		m?.provider === ONLY_PROVIDER && m?.id === ONLY_MODEL;
	const pin = async (ctx: any) => {
		if (isOnly(ctx.model)) return;
		const m = ctx.modelRegistry.find(ONLY_PROVIDER, ONLY_MODEL);
		if (m) await pi.setModel(m);
	};
	pi.on("session_start", async (_e, ctx) => pin(ctx));
	pi.on("model_select", async (_e, ctx) => pin(ctx));
	pi.on("before_provider_request", (event: any, ctx: any) => {
		const model = event.payload?.model;
		if ((model && model !== ONLY_MODEL) || !isOnly(ctx.model)) {
			throw new Error(`fagt prover: only ${ONLY_PROVIDER}/${ONLY_MODEL} may be called (got ${ctx.model?.provider}/${model ?? ctx.model?.id})`);
		}
	});

	pi.on("tool_call", async (event) => {
		const name = event.toolName;
		if (name.startsWith("fagt_") || name.startsWith("holbuild_hol_")) return;
		if (["read", "edit", "write"].includes(name)) {
			const p = (event.input as { path?: unknown }).path;
			if (inside(p)) return;
			return { block: true, reason: `fagt prover: ${name} only inside the repository and its worktrees` };
		}
		return { block: true, reason: `fagt prover: tool ${name} is not available (use fagt_* and the hol tools)` };
	});
}
