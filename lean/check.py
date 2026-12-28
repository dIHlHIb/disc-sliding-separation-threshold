"""Rebuild in a fresh directory and compare every axiom report with the release."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
env = dict(os.environ, LEAN_PATH=".", LEAN_NUM_THREADS="1",
           ELAN_TOOLCHAIN=os.environ.get("ELAN_TOOLCHAIN", "leanprover/lean4:v4.19.0"))
allowed = {"propext", "Classical.choice", "Quot.sound"}
native = set([])
ban = (r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|"
       r"notation|infix[lr]?|postfix|prefix|syntax|macro|macro_rules|elab|"
       r"elab_rules|run_tac|run_cmd|ofReduceBool|ofReduceNat)\b")


def check(work):
    version = subprocess.check_output([lean, "--version"], text=True, env=env)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0")
    print(version.strip(), flush=True)
    files = {p.relative_to(root).with_suffix("").as_posix().replace("/", "."): p.read_text()
             for p in sorted(root.rglob("*.lean"))}
    done, seen, reports = set(), set(), []

    def build(mod):
        if mod in done:
            return
        src = files[mod]
        code = re.sub(r"/-.*?-/", " ", src, flags=re.S)
        code = re.sub(r"--[^\n]*", " ", code)
        # Allow only the bundled, kernel-checked ring normalization tactic.
        if mod == "RelRoots.Ring":
            code = code.replace('elab "cring" : tactic => withMainContext do', '', 1)
        hit = re.search(ban, code)
        if hit:
            raise SystemExit(f"Unexpected source in {mod}: {hit.group()}")
        for dep in re.findall(r"^import\s+([\w.]+)", src, re.M):
            if dep in files:
                build(dep)
        print("Checking", mod, flush=True)
        base = mod.replace(".", "/")
        file = base + ".lean"
        (work / file).parent.mkdir(parents=True, exist_ok=True)
        (work / file).write_text(src)
        result = subprocess.run([lean, "-j1", "-o", base + ".olean", file],
                                cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        if result.returncode or "sorry" in result.stdout:
            raise SystemExit("Check failed in " + mod)
        lines = [s for s in result.stdout.splitlines()
                 if "depends on axioms:" in s or "does not depend on any axioms" in s]
        if len(lines) != len(re.findall(r"^#print axioms ", src, re.M)):
            raise SystemExit("Missing axiom report in " + mod)
        for line in lines:
            name = line.split("'")[1]
            deps = set(re.findall(r"[\w.]+", line.partition("depends on axioms:")[2]))
            if "Lean.ofReduceBool" in deps:
                seen.add(name)
                deps.remove("Lean.ofReduceBool")
            if deps - allowed:
                raise SystemExit("Unexpected axiom in " + line)
        reports.extend(lines)
        done.add(mod)

    for mod in files:
        build(mod)
    if not reports or seen != native:
        raise SystemExit("Unexpected native proof dependencies")
    log = "\n".join(reports) + "\n"
    if log != (root / "AXIOMS.txt").read_text():
        raise SystemExit("Axiom report differs from AXIOMS.txt")
    print("Lean checks passed.")


if __name__ == "__main__":
    directory = Path(tempfile.mkdtemp())
    try:
        check(directory)
    finally:
        for folder in (directory / "RelRoots", directory):
            if folder.exists():
                for artifact in folder.iterdir():
                    if artifact.is_file():
                        artifact.unlink()
                folder.rmdir()
