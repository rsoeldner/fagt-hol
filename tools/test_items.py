import os
import pytest
from items import book_key, normalise_dep, dep_graph, topo_order, issue_items, load_items

PRIVATE = os.environ.get("FAGT_PRIVATE", os.path.expanduser("~/repo/fagt-book-private"))
REAL = os.path.join(PRIVATE, "items.jsonl")


def item(id, kind="Theorem", deps=(), proof_kind="full", formalisable=None):
    v = {"deps": list(deps)}
    if formalisable is not None:
        v["formalisable"] = formalisable
    return {"id": id, "kind": kind, "proof_kind": proof_kind, "verify": v}


def test_book_key_orders_chapters():
    ids = ["A.1", "10.2", "2.10", "2.9", "2.9-c1", "2.9-u1"]
    assert sorted(ids, key=book_key) == ["2.9", "2.9-u1", "2.9-c1", "2.10", "10.2", "A.1"]


def test_normalise_dep():
    ids = {"2.1", "6.25", "6.29-u1"}
    assert normalise_dep("Def 2.1", ids) == "2.1"
    assert normalise_dep("Lemma 6.25", ids) == "6.25"
    assert normalise_dep("6.29-u1", ids) == "6.29-u1"
    assert normalise_dep("[EM85]", ids) is None


def test_elsewhere_cycle():
    items = {
        "9.14": item("9.14", deps=["Thm 11.14"], proof_kind="elsewhere:Thm 11.14"),
        "11.14": item("11.14", deps=["Thm 9.14"]),
    }
    graph, dropped = dep_graph(items)
    assert graph["9.14"] == ["11.14"]
    assert graph["11.14"] == []
    assert ("11.14", "9.14", "proved-elsewhere") in dropped


def test_book_order_cycle():
    items = {
        "4.9": item("4.9", kind="Definition", deps=["4.10-u1"]),
        "4.10-u1": item("4.10-u1", kind="Definition", deps=["Def 4.9"]),
    }
    graph, dropped = dep_graph(items)
    assert graph["4.10-u1"] == ["4.9"]
    assert ("4.9", "4.10-u1", "book-order") in dropped


def test_definition_citing_result_drops_first():
    # 13.18 (Def) cites Lemma 13.20, which cites Def 13.18: the definition must come first
    items = {
        "13.18": item("13.18", kind="Definition", deps=["Lemma 13.20"]),
        "13.20": item("13.20", kind="Lemma", deps=["Def 13.18"]),
    }
    graph, dropped = dep_graph(items)
    assert graph["13.20"] == ["13.18"]
    assert ("13.18", "13.20", "definition-cites-result") in dropped


def test_later_result_listing_earlier_result_drops():
    # 11.14 lists 10.10 among its consequences; 10.10 is proved via 11.14
    items = {
        "10.10": item("10.10", deps=["Thm 11.14"], proof_kind="elsewhere:Section 11.3"),
        "11.14": item("11.14", deps=["Thm 10.10"]),
    }
    graph, dropped = dep_graph(items)
    assert graph["10.10"] == ["11.14"]
    assert ("11.14", "10.10", "proved-elsewhere") in dropped


def test_no_issue_dep_dropped():
    items = {
        "2.3": item("2.3", kind="Example"),
        "2.4": item("2.4", kind="Definition", deps=["Ex 2.3"]),
    }
    graph, dropped = dep_graph(items)
    assert graph["2.4"] == []
    assert ("2.4", "2.3", "no-issue") in dropped


def test_issue_items_selection():
    items = {
        "2.1": item("2.1", kind="Definition"),
        "2.3": item("2.3", kind="Example"),
        "2.2-c1": item("2.2-c1", kind="Claim", formalisable="yes"),
        "3.5-c1": item("3.5-c1", kind="Claim", formalisable="no"),
        "proof-4.24": item("proof-4.24", kind="Proof"),
    }
    assert issue_items(items) == ["2.1", "2.2-c1"]


@pytest.mark.skipif(not os.path.exists(REAL), reason="private data absent")
def test_topo_real_data():
    items = load_items(REAL)
    graph, _ = dep_graph(items)
    order = topo_order(graph)
    assert sorted(order) == sorted(issue_items(items))
    pos = {k: i for i, k in enumerate(order)}
    for u, vs in graph.items():
        for v in vs:
            assert pos[v] < pos[u], (u, v)
