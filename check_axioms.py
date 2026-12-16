"""Scoped gate. Expected endpoints are fixed; the full upstream theorem set is not audited here."""
import json
import re
import subprocess
import sys
from pathlib import Path

EXPECTED = set(["Hanbali.UsulTheory.empty_inventory_pending","Hanbali.UsulTheory.no_consensus_means_no_silence","Hanbali.UsulTheory.empty_candidates_pending","Hanbali.UsulTheory.incomplete_silence_pending","Hanbali.UsulTheory.unclassified_silence_pending","Hanbali.UsulTheory.unresolved_pending","Hanbali.UsulTheory.conflict_not_defaulted","Hanbali.UsulTheory.candidate_requires_valid_receipts","Hanbali.UsulTheory.worship_default","Hanbali.UsulTheory.custom_default","Hanbali.UsulTheory.explicit_dalil_prevails"])
PINS = {"usul":"6df5be0b5d12bd36a0696a9052fc90b9b08e28e9","hanbaliFormalKernel":"c73899225dca4ec35b4cb03d350786a784b4dc36"}
ALLOWED = {"propext", "Quot.sound"}
RECEIPT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
    re.MULTILINE,
)


def audit(text):
    seen = set()
    for name, axioms in RECEIPT.findall(text):
        if name not in EXPECTED or name in seen:
            raise ValueError(f"Unexpected or repeated receipt: {name}")
        seen.add(name)
        unexpected = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if unexpected:
            raise ValueError(f"{name}: forbidden axioms {unexpected}")
    if seen != EXPECTED:
        raise ValueError(f"Missing proof receipts: {EXPECTED - seen}")


def check_pins():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    packages = manifest["packages"]
    if len(packages) != len(PINS) or {p["name"] for p in packages} != set(PINS):
        raise ValueError("Unexpected dependency closure")
    for p in packages:
        name, rev = p["name"], PINS[p["name"]]
        if p["type"] != "git" or p["rev"] != rev:
            raise ValueError(f"Unpinned dependency {name}")
        actual = subprocess.check_output(
            ["git", "-C", str(Path(manifest["packagesDir"]) / name), "rev-parse", "HEAD"],
            text=True,
        ).strip()
        if actual != rev:
            raise ValueError(f"Checkout mismatch for {name}: {actual}")


def self_test():
    rows = [f"'{name}' does not depend on any axioms" for name in sorted(EXPECTED)]
    audit("\n".join(rows))
    for bad in ("\n".join(rows[:-1]), "\n".join(rows + [rows[0]]),
                "\n".join([rows[0].replace("does not depend on any axioms",
                                            "depends on axioms: [sorryAx]")] + rows[1:]),
                "\n".join(rows + ["'forged' does not depend on any axioms"])):
        try:
            audit(bad)
        except ValueError:
            continue
        raise RuntimeError("Accepted invalid receipt")


if __name__ == "__main__":
    self_test()
    if sys.argv[1:] == ["--self-test"]:
        print("Receipt mutation controls passed")
    elif len(sys.argv) == 2:
        audit(Path(sys.argv[1]).read_text())
        print(f"Audited {len(EXPECTED)} scoped endpoints")
    elif len(sys.argv) == 3 and sys.argv[1] == "--check-pins":
        check_pins()
        audit(Path(sys.argv[2]).read_text())
        print(f"Verified {len(PINS)} exact dependency checkouts and {len(EXPECTED)} scoped endpoints")
    else:
        raise SystemExit("usage: check_axioms.py [--check-pins] LEAN.log or --self-test")
