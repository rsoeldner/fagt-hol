import json
import publish


class FakeGh:
    def __init__(self, existing=()):
        self.calls = []
        self.existing = list(existing)
        self.next = 100

    def __call__(self, args, input=None):
        self.calls.append(args)
        if args[:2] == ["issue", "list"]:
            return json.dumps(self.existing)
        if args[:2] == ["issue", "create"]:
            self.next += 1
            return f"https://github.com/x/y/issues/{self.next}\n"
        if args[:2] == ["api", "repos/{owner}/{repo}/milestones?state=all&per_page=100"]:
            return "[]"
        return ""


ITEMS = {
    "2.1": {"id": "2.1", "kind": "Definition", "title": "graph", "verify": {"deps": []}},
    "2.4": {"id": "2.4", "kind": "Definition", "title": "graph morphism", "verify": {"deps": ["Def 2.1"]}},
    "2.5": {"id": "2.5", "kind": "Fact", "title": "composition", "proof_kind": "full",
            "verify": {"deps": ["Def 2.4"]}},
}


def test_dedupe_by_marker(monkeypatch):
    gh = FakeGh(existing=[{"number": 7, "body": "x\nfagt-id: 2.1\n", "labels": []}])
    plan = publish.publish(ITEMS, gh=gh, dry_run=True)
    assert plan["create"] == ["2.4", "2.5"]
    assert plan["numbers"]["2.1"] == 7


def test_creates_in_order_with_blocked_by(monkeypatch, tmp_path):
    gh = FakeGh()
    monkeypatch.setattr(publish, "sleep", lambda s: None)
    plan = publish.publish(ITEMS, gh=gh, dry_run=False, map_path=str(tmp_path / "m.json"))
    creates = [c for c in gh.calls if c[:2] == ["issue", "create"]]
    assert len(creates) == 3
    # 2.4 is blocked by the issue of 2.1
    c24 = creates[1]
    assert c24[c24.index("--blocked-by") + 1] == str(plan["numbers"]["2.1"])
    assert json.load(open(tmp_path / "m.json")) == plan["numbers"]


def test_rerun_creates_nothing(monkeypatch, tmp_path):
    existing = [{"number": n, "body": f"fagt-id: {k}\n", "labels": []}
                for n, k in [(1, "2.1"), (2, "2.4"), (3, "2.5")]]
    gh = FakeGh(existing=existing)
    monkeypatch.setattr(publish, "sleep", lambda s: None)
    publish.publish(ITEMS, gh=gh, dry_run=False, map_path=str(tmp_path / "m.json"))
    assert not [c for c in gh.calls if c[:2] == ["issue", "create"]]


def test_ready_relabel(monkeypatch):
    # 2.1 has no deps -> ready; 2.4 depends on open 2.1 -> stays blocked
    ready = publish.ready_ids(ITEMS, closed=set())
    assert ready == ["2.1"]
    assert publish.ready_ids(ITEMS, closed={"2.1"}) == ["2.4"]
