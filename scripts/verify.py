"""Verify the checked-in theorem inventory, Lean build, axioms and kernel replay."""

import argparse
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = {
    "PairLab.One.least",
    "PairLab.OrderInterval.bounds",
    "PairLab.OrderInterval.obstruction",
    "PairLab.OrderInterval.worst_case",
    "PairLab.Direct.single_phase_105",
    "PairLab.Fractions.embedding",
}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b|debug\.skipKernelTC"
)
DECL = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma) ([^ (:{\[]+)")
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
    re.MULTILINE,
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def declarations(source):
    """Inventory by the project's source layout. Lean performs the actual proof checks."""
    namespace = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespace.append(line.split()[1])
        elif line.startswith("end ") and namespace and line.split()[1] == namespace[-1]:
            namespace.pop()
        match = DECL.match(line)
        if match:
            yield ".".join(namespace + [match[1]])


def inventory():
    modules = sorted(p.relative_to(ROOT) for p in (ROOT / "PairLab").rglob("*.lean"))
    require(modules, "No proof modules found")
    expected = {p.with_suffix("").as_posix().replace("/", ".") for p in modules}
    imports = re.findall(r"^public import (\S+)$", read("PairLab.lean"), re.MULTILINE)
    require(set(imports) == expected and len(imports) == len(expected),
            "PairLab.lean must import each proof module exactly once")
    names = []
    for path in modules + [Path("PairLab.lean"), Path("verification/Audit.lean"),
                           Path("verification/Results.lean")]:
        source = read(path)
        match = FORBIDDEN.search(source)
        require(not match, f"Unexpected proof marker in {path}")
        names.extend(declarations(source))
    require(len(set(names)) == len(names), "Repeated declaration in the source inventory")
    require(MAIN <= set(names), "Missing main theorem")
    audit = read("verification/Audit.lean")
    listed = re.findall(r"^#print axioms (\S+)$", audit, re.MULTILINE)
    require(len(listed) == len(names) and set(listed) == set(names),
            "Update verification/Audit.lean to match the public theorem list")
    manifest = json.loads(read("lake-manifest.json"))
    for dep in manifest["packages"]:
        require(dep["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", dep["rev"]),
                f"Unpinned dependency {dep['name']}")
    print(f"Inventory OK ({len(modules)} proof modules, {len(names)} public declarations)",
          flush=True)
    return expected | {"PairLab"}, set(names)


def run(*cmd, quiet=False, stream=False):
    print("+", *cmd, flush=True)
    try:
        result = subprocess.run(cmd, cwd=ROOT, encoding="utf-8",
                                stdout=None if stream else subprocess.PIPE,
                                stderr=subprocess.STDOUT)
    except FileNotFoundError:
        raise SystemExit(f"Missing executable {cmd[0]}. See README.md for setup.") from None
    if result.stdout and (result.returncode or not quiet):
        print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout or ""


def check_axioms(log, expected):
    results = REPORT.findall(log)
    require(len(results) == len(expected) and {name for name, _ in results} == expected,
            "Incomplete or unexpected Lean axiom report")
    require("sorryAx" not in log, "Incomplete proof in dependency tree")
    for name, raw in results:
        extra = {s.strip() for s in raw.split(",") if s.strip()} - ALLOWED
        require(not extra, f"Unexpected axioms for {name}: {sorted(extra)}")
    print(f"Verified axiom dependencies for {len(results)} declarations", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true",
                        help="Check the source inventory only, without running Lean.")
    args = parser.parse_args()
    modules, names = inventory()
    if args.source_only:
        return
    version = read("lean-toolchain").strip().split(":v")[-1]
    require(f"version {version}," in run("lean", "--version"),
            "Use the Lean version in lean-toolchain")
    run("lake", "build", "PairLab", stream=True)
    results = run("lake", "env", "lean", "verification/Results.lean")
    check_axioms(results, MAIN)
    audit = run("lake", "env", "lean", "verification/Audit.lean", quiet=True)
    check_axioms(audit, names)
    log = run("lake", "env", "leanchecker", "-v", "PairLab", quiet=True)
    replayed = re.findall(r"^replaying (\S+)$", log, re.MULTILINE)
    require(set(replayed) == modules and len(replayed) == len(modules),
            "Replay did not cover exactly the project modules")
    print(f"Kernel replay OK ({len(replayed)} modules, including PairLab)")


if __name__ == "__main__":
    main()
