"""Per-item and total summary of ~/fagt-logs/attempts.jsonl.

    python3 tools/logsummary.py [LOG]
"""
import json
import os
import sys
from collections import defaultdict


def summarise(rows):
    per = defaultdict(lambda: {"attempts": 0, "turns": 0, "in": 0, "out": 0, "cache": 0,
                               "wall": 0, "outcome": "", "models": set(), "reviews": 0})
    for r in rows:
        p = per[r.get("id", "?")]
        ev = r.get("event")
        if ev == "start":
            p["attempts"] += 1
        if ev in ("submit", "submit-failed", "giveup", "review"):
            p["turns"] += r.get("turns", 0)
            p["in"] += r.get("tokens_in", 0)
            p["out"] += r.get("tokens_out", 0)
            p["cache"] += r.get("tokens_cache", 0)
            p["wall"] += r.get("wall_s", 0)
            if r.get("model"):
                p["models"].add(r["model"])
        if ev == "review":
            p["reviews"] += 1
            if r.get("verdict") == "PASS":
                p["outcome"] = "merged"
            elif r.get("verdict") == "NONE":
                p["outcome"] = p["outcome"] or "no-verdict"  # a reviewer problem, not a failed statement
            else:
                p["outcome"] = "review-failed"
        elif ev == "giveup":
            p["outcome"] = "gave-up"
        elif ev == "submit-failed" and not p["outcome"]:
            p["outcome"] = "build-failed"
    return per


def main(argv):
    path = argv[1] if len(argv) > 1 else os.environ.get("FAGT_LOG", os.path.expanduser("~/fagt-logs/attempts.jsonl"))
    rows = [json.loads(l) for l in open(path) if l.strip()]
    per = summarise(rows)
    print("| item | attempts | outcome | turns | tokens in | tokens out | cache | wall s | models |")
    print("|---|---|---|---|---|---|---|---|---|")
    tot = defaultdict(int)
    for k, p in per.items():
        print(f"| {k} | {p['attempts']} | {p['outcome']} | {p['turns']} | {p['in']} | {p['out']} | "
              f"{p['cache']} | {p['wall']} | {', '.join(sorted(p['models']))} |")
        for f in ("attempts", "turns", "in", "out", "cache", "wall"):
            tot[f] += p[f]
        tot[p["outcome"] or "open"] += 1
    print()
    print(" ".join(f"{k}={v}" for k, v in tot.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
