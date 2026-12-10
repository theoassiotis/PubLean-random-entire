"""Lightweight validation of the Random Entire source package."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit("Run Python without optimization.")
ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def load(name):
    return json.loads((ROOT / name).read_text())


def validate():
    self_test()
    expected = {}
    for line in (ROOT / "verification/files.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT), name
        assert path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
              if p.is_file() and not any(x in {".lake", ".git", "__pycache__", ".comparator-logs"}
                                        for x in p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {"verification/files.sha256"}
    assert not (ROOT / ".github").exists()
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    libraries = {x["name"]: x.get("srcDir", ".") for x in config["lean_lib"]}
    sources = load("verification/lean-sources.json")
    modules = {}
    holes = []
    for name, record in sources.items():
        text = (ROOT / name).read_text()
        assert token_hash(text) == record["executable_token_sha256"], name
        prefix = next((v for k, v in libraries.items()
                       if v != "." and name.startswith(v + "/")), None)
        rel = name[len(prefix) + 1:] if prefix else name
        modules[rel[:-5].replace("/", ".")] = name
        for kind, token in spans(text):
            if kind == "identifier" and token in {"sorry", "admit", "axiom", "unsafe", "implemented_by", "extern"}:
                assert token == "sorry" and name.endswith("/Challenge.lean"), (name, token)
                holes.append(name)
    assert len(holes) == 31
    assert len(modules) == len(sources)
    for module, name in modules.items():
        code = "".join(" " if k == "comment" else t for k, t in spans((ROOT/name).read_text()))
        for imp in re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)", code, re.M):
            assert imp in modules or imp.split(".")[0] in {"Mathlib", "Lean", "Init", "Std"}, (name, imp)
    for inventory in (ROOT / "vendor").glob("*/SOURCE.json"):
        data = json.loads(inventory.read_text())
        actual = {p.relative_to(inventory.parent).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                  for p in inventory.parent.rglob("*.lean")}
        assert actual == data["source_sha256"], inventory
    names = set()
    ledger = load("verification/statements.json")["statements"]
    for suite in ["Core", "Analysis", "Probability", "Ensembles"]:
        cfg = load(f"comparators/{suite}/comparator.json")
        assert cfg["challenge_module"] == f"ComparatorChecks.{suite}.Challenge"
        assert cfg["solution_module"] == f"ComparatorChecks.{suite}.Solution"
        assert set(cfg["permitted_axioms"]) == ALLOWED
        assert not cfg.get("definition_names")
        signatures = []
        for kind in ["Challenge", "Solution"]:
            path = ROOT / f"comparators/ComparatorChecks/{suite}/{kind}.lean"
            code = "".join(" " if k == "comment" else t for k, t in spans(path.read_text()))
            signatures.append(re.findall(r"^theorem .*? :=\n", code, re.M | re.S))
            if kind == "Solution":
                assert not re.search(r"^import .*Challenge", code, re.M)
        assert [token_hash(s) for s in signatures[0]] == [token_hash(s) for s in signatures[1]]
        declared = [f"PaperComparator.{suite}." + re.match(r"theorem (\w+)", s).group(1) for s in signatures[0]]
        assert declared == cfg["theorem_names"]
        for name, signature in zip(declared, signatures[0]):
            record = next(s for s in ledger if s["declaration"] == name)
            assert token_hash(signature.removesuffix(" :=\n")) == record["signature_token_sha256"]
            assert token_hash(record["signature"]) == record["signature_token_sha256"]
            assert record["challenge"] == f"comparators/ComparatorChecks/{suite}/Challenge.lean"
        names.update(declared)
    assert names == {s["declaration"] for s in ledger}
    source = load("verification/source.json")
    assert (ROOT/"lean-toolchain").read_text().strip() == source["lean"]
    pins = load("lake-manifest.json")["packages"]
    assert {p["name"]: p["rev"] for p in pins} == {p["name"]: p["rev"] for p in source["external_packages"]}
    for p in pins:
        assert p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"])
        assert p["url"].startswith(("https://github.com/leanprover/", "https://github.com/leanprover-community/"))
    snapshot = hashlib.sha256(json.dumps(sources, sort_keys=True).encode()).hexdigest()
    assert snapshot == source["mathematical_source_sha256"]
    binding = load("verification/evidence/source-binding.json")
    assert binding["mathematical_source_sha256"] == snapshot
    for suite, record in binding["suites"].items():
        cfg_path = ROOT / f"comparators/{suite}/comparator.json"
        assert hashlib.sha256(cfg_path.read_bytes()).hexdigest() == record["config_sha256"]
        assert record["targets"] == len(json.loads(cfg_path.read_text())["theorem_names"])
        for kind in ["challenge", "solution"]:
            key = f"comparators/ComparatorChecks/{suite}/{kind.title()}.lean"
            assert sources[key]["executable_token_sha256"] == record[f"{kind}_token_sha256"]
        assert record["exit"] == 0
    assert hashlib.sha256((ROOT/"lean-toolchain").read_bytes()).hexdigest() == binding["toolchain_sha256"]
    assert hashlib.sha256((ROOT/"lake-manifest.json").read_bytes()).hexdigest() == binding["manifest_sha256"]
    for record in load("verification/evidence/archival-hashes.json").values():
        excerpt = ROOT / "verification/evidence" / record["excerpt_path"]
        assert hashlib.sha256(excerpt.read_bytes()).hexdigest() == record["excerpt_sha256"]
    for path in ROOT.rglob("*.md"):
        if ".lake" in path.parts:
            continue
        for target in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if "://" in target or target.startswith("#"):
                continue
            assert (path.parent / target.split("#")[0]).exists(), (path, target)
    print(f"PASS: {len(sources)} preserved Lean source files, 31 target contracts, dependency closure, pins, inventory and links.")


def axioms(path):
    text = Path(path).read_text()
    assert "error:" not in text
    records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)
    expected = {s["declaration"] for s in load("verification/statements.json")["statements"]}
    assert {name for name, _ in records} == expected
    assert all({a.strip() for a in values.split(",")} <= ALLOWED for _, values in records)
    print("PASS: 31 transitive axiom outputs satisfy the declared policy.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--axiom-log")
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axioms(args.axiom_log)
