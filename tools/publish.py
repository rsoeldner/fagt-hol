"""Create labels, milestones and one issue per book item on GitHub.

    python3 tools/publish.py [--dry-run] [--limit N] [--refresh]

Idempotent: existing issues are found by their `fagt-id:` line. Issues are
created in dependency order so `--blocked-by` can name real numbers. The
id -> number map is kept in $FAGT_PRIVATE/issue-map.json.
"""
import json
import os
import re
import subprocess
import sys
import tempfile
from time import sleep

from items import PRIVATE, dep_graph, load_items, topo_order
from issues import CHAPTERS, LABELS, body_for, chapter, labels_for, title_for

MARK = re.compile(r"^fagt-id: (\S+)$", re.M)


def run_gh(args, input=None):
    for attempt in range(6):
        p = subprocess.run(["gh", *args], input=input, capture_output=True, text=True)
        if p.returncode == 0:
            return p.stdout
        if "rate limit" in p.stderr.lower() or "HTTP 403" in p.stderr:
            sleep(60 * (attempt + 1))
            continue
        raise RuntimeError(f"gh {' '.join(args[:3])}: {p.stderr.strip()}")
    raise RuntimeError("gh: rate limited too long")


def milestone_title(ch):
    return f"Ch {ch}" if ch.isdigit() else f"App {ch}"


def existing_issues(gh):
    out = gh(["issue", "list", "--state", "all", "--limit", "3000", "--json", "number,body,labels"])
    found = {}
    for i in json.loads(out or "[]"):
        m = MARK.search(i.get("body") or "")
        if m:
            found[m.group(1)] = i["number"]
    return found


def ensure_labels(gh):
    for name, (color, desc) in LABELS.items():
        gh(["label", "create", name, "--color", color, "--description", desc, "--force"])


def ensure_milestones(gh):
    have = {m["title"] for m in json.loads(gh(["api", "repos/{owner}/{repo}/milestones?state=all&per_page=100"]) or "[]")}
    for ch in CHAPTERS:
        t = milestone_title(ch)
        if t not in have:
            gh(["api", "repos/{owner}/{repo}/milestones", "-f", f"title={t}"])


def ready_ids(items, closed):
    graph, _ = dep_graph(items)
    return [k for k in topo_order(graph) if k not in closed and all(d in closed for d in graph[k])]


def publish(items, gh=run_gh, dry_run=False, limit=None, map_path=None):
    map_path = map_path or os.path.join(PRIVATE, "issue-map.json")
    graph, _ = dep_graph(items)
    order = topo_order(graph)
    numbers = existing_issues(gh)
    todo = [k for k in order if k not in numbers]
    if limit is not None:
        todo = todo[:limit]
    plan = {"create": todo, "numbers": dict(numbers)}
    if dry_run:
        return plan
    ensure_labels(gh)
    ensure_milestones(gh)
    for k in todo:
        blocked = [str(numbers[d]) for d in graph[k] if d in numbers]
        missing = [d for d in graph[k] if d not in numbers]
        if missing:
            raise RuntimeError(f"{k}: dependencies without issue {missing} (run without --limit)")
        with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False) as f:
            f.write(body_for(items[k], numbers))
            body = f.name
        args = ["issue", "create", "--title", title_for(items[k]), "--body-file", body,
                "--milestone", milestone_title(chapter(k))]
        for l in labels_for(items[k]):
            args += ["--label", l]
        if blocked:
            args += ["--blocked-by", ",".join(blocked)]
        url = gh(args).strip().splitlines()[-1]
        os.unlink(body)
        numbers[k] = int(url.rsplit("/", 1)[1])
        with open(map_path, "w") as f:
            json.dump(numbers, f, indent=1)
        sleep(1.5)
    with open(map_path, "w") as f:
        json.dump(numbers, f, indent=1)
    plan["numbers"] = numbers
    return plan


def refresh_ready(items, gh=run_gh):
    """blocked-deps -> ready for items whose dependencies are all closed."""
    out = gh(["issue", "list", "--state", "all", "--limit", "3000", "--json", "number,body,state,labels"])
    closed, open_blocked = set(), {}
    for i in json.loads(out or "[]"):
        m = MARK.search(i.get("body") or "")
        if not m:
            continue
        if i["state"] == "CLOSED":
            closed.add(m.group(1))
        elif any(l["name"] == "blocked-deps" for l in i["labels"]):
            open_blocked[m.group(1)] = i["number"]
    changed = []
    for k in ready_ids(items, closed):
        if k in open_blocked:
            gh(["issue", "edit", str(open_blocked[k]), "--remove-label", "blocked-deps", "--add-label", "ready"])
            changed.append(k)
    return changed


def main(argv):
    items = load_items()
    if "--refresh" in argv:
        print("ready:", " ".join(refresh_ready(items)))
        return 0
    limit = int(argv[argv.index("--limit") + 1]) if "--limit" in argv else None
    plan = publish(items, dry_run="--dry-run" in argv, limit=limit)
    print(f"created/planned {len(plan['create'])}; known {len(plan['numbers'])}")
    if "--dry-run" not in argv:
        print("ready:", " ".join(refresh_ready(items)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
