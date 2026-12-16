"""Book items: which get an issue, their book order and dependency order.

Reads the private items.jsonl (FAGT_PRIVATE). Prints docs/ORDER.md with
`python3 tools/items.py order`.
"""
import json
import os
import re
import sys
from collections import defaultdict

PRIVATE = os.environ.get("FAGT_PRIVATE", os.path.expanduser("~/repo/fagt-book-private"))
FORMAL = {"Definition", "Theorem", "Lemma", "Fact", "Construction", "Assumption"}
_CH = {"A": 100, "B": 101, "C": 102}
_ID = re.compile(r"^(?:proof-)?([0-9]+|[A-C])\.([0-9]+)(?:-([uc])([0-9]+))?$")
_DEP = re.compile(
    r"^(?:Def|Definition|Thm|Theorem|Fact|Lem|Lemma|Rem|Remark|Ex|Example|Cons|Construction|"
    r"Assumption|Ass|Counterexample|Claim|Prop)\.?\s+(\S+)$")


def load_items(path=None):
    path = path or os.path.join(PRIVATE, "items.jsonl")
    with open(path) as f:
        return {r["id"]: r for r in (json.loads(l) for l in f if l.strip())}


def book_key(id):
    m = _ID.match(id)
    if not m:
        return (999, 0, 0, 0, id)
    ch, n, s, k = m.groups()
    return (int(ch) if ch.isdigit() else _CH[ch], int(n), {None: 0, "u": 1, "c": 2}[s], int(k or 0), id)


def issue_items(items):
    out = []
    for k, r in items.items():
        if r["kind"] in FORMAL:
            out.append(k)
        elif r["kind"] == "Claim" and (r.get("verify") or {}).get("formalisable") == "yes":
            out.append(k)
    return sorted(out, key=book_key)


def normalise_dep(dep, ids):
    m = _DEP.match(dep.strip())
    k = m.group(1) if m else dep.strip()
    return k if k in ids else None


def _proved_elsewhere(item):
    return str(item.get("proof_kind") or "").startswith("elsewhere:")


def dep_graph(items):
    """Edges item -> deps between issue items; cycles broken; dropped edges reported."""
    ids = set(items)
    issues = set(issue_items(items))
    graph, dropped = {}, []
    for k in sorted(issues, key=book_key):
        deps = []
        for d in (items[k].get("verify") or {}).get("deps") or []:
            t = normalise_dep(d, ids)
            if t is None or t == k or t in deps:
                continue
            if t not in issues:
                dropped.append((k, t, "no-issue"))
                continue
            deps.append(t)
        graph[k] = deps
    # (1) an item proved elsewhere keeps its edges to what proves it; any item it points
    #     to that points back (e.g. 11.14 listing 10.10 among its corollaries) loses that edge
    for k in graph:
        if not _proved_elsewhere(items[k]):
            continue
        for p in graph[k]:
            if k in graph[p]:
                graph[p].remove(k)
                dropped.append((p, k, "proved-elsewhere"))
    # (2) a definition never waits for a result it merely cites (e.g. Def 13.18 citing
    #     Lemma 13.20 for well-definedness): the result depends on the definition
    for k in graph:
        if items[k]["kind"] not in ("Definition", "Construction", "Assumption"):
            continue
        for p in list(graph[k]):
            if items[p]["kind"] in ("Theorem", "Lemma", "Fact", "Claim") and k in graph[p]:
                graph[k].remove(p)
                dropped.append((k, p, "definition-cites-result"))
    # (3) remaining cycles: drop the edge whose target is later in the book
    while True:
        cyc = _find_cycle(graph)
        if not cyc:
            break
        edges = list(zip(cyc, cyc[1:]))
        u, v = max(edges, key=lambda e: book_key(e[1]))
        graph[u].remove(v)
        dropped.append((u, v, "book-order"))
    return graph, dropped


def _find_cycle(graph):
    color, stack = defaultdict(int), []
    sys.setrecursionlimit(10000)

    def dfs(u):
        color[u] = 1
        stack.append(u)
        for v in graph[u]:
            if color[v] == 1:
                return stack[stack.index(v):] + [v]
            if color[v] == 0:
                c = dfs(v)
                if c:
                    return c
        stack.pop()
        color[u] = 2
        return None

    for u in sorted(graph, key=book_key):
        if color[u] == 0:
            c = dfs(u)
            if c:
                return c
    return None


def topo_order(graph):
    """Kahn's algorithm; among ready items the earliest in the book comes first."""
    import heapq
    indeg = {u: len(vs) for u, vs in graph.items()}
    users = defaultdict(list)
    for u, vs in graph.items():
        for v in vs:
            users[v].append(u)
    heap = [(book_key(u), u) for u, d in indeg.items() if d == 0]
    heapq.heapify(heap)
    out = []
    while heap:
        _, u = heapq.heappop(heap)
        out.append(u)
        for w in users[u]:
            indeg[w] -= 1
            if indeg[w] == 0:
                heapq.heappush(heap, (book_key(w), w))
    if len(out) != len(graph):
        raise ValueError("dependency graph still has a cycle")
    return out


def _md(s):
    return str(s or "").replace("|", "\\|").replace("\n", " ")


def render_order(items, numbers=None):
    numbers = numbers or {}
    graph, dropped = dep_graph(items)
    order = topo_order(graph)
    out = ["# Book order", "",
           "Generated by `python3 tools/items.py order`. Work order = this table: book order,",
           "moved only where a dependency comes later in the book.", "",
           "| # | item | issue | kind | title | depends on |", "|---|---|---|---|---|---|"]
    for i, k in enumerate(order, 1):
        r = items[k]
        iss = f"#{numbers[k]}" if k in numbers else ""
        title = r.get("title") or ((r.get("verify") or {}).get("statement_public") or "")[:60]
        out.append(f"| {i} | {k} | {iss} | {r['kind']} | {_md(title)} | {', '.join(graph[k])} |")
    out += ["", "## Dropped dependency edges", "",
            "`no-issue`: the dependency is a remark/example without its own issue. "
            "`proved-elsewhere`: the item is proved by the one it points to, so that one does not "
            "wait for it. `definition-cites-result`: a definition that cites a result about "
            "itself comes first. `book-order`: a remaining cycle, broken at the later item.", "",
            "| from | to | reason |", "|---|---|---|"]
    for u, v, why in sorted(dropped, key=lambda e: (book_key(e[0]), book_key(e[1]))):
        out.append(f"| {u} | {v} | {why} |")
    return "\n".join(out) + "\n"


def main(argv):
    if argv[1:2] == ["order"]:
        numbers = {}
        mp = os.path.join(PRIVATE, "issue-map.json")
        if os.path.exists(mp):
            numbers = json.load(open(mp))
        sys.stdout.write(render_order(load_items(), numbers))
        return 0
    print("usage: items.py order", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
