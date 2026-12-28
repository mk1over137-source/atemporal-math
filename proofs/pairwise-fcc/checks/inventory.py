#!/usr/bin/env python3
"""Check the v21 sources and a single archived clean Lean run offline.

Use Python 3.11 or later. Run python3 -IB checks/inventory.py from the extraction. The JSON inventory
is written to stdout only on success. --source-only skips all run evidence.
The reader imports no other files from the extraction and does not run Lean.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys
import tomllib


TOOL = "leanprover/lean4:v4.37.1"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
FLAGS = ["-j2", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
LINT = b"\n#lint\n#lint only unusedArguments\n"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = {
    "Fcc.Goel.coverNearProof": "Fcc.Goel.shellCoverNear",
    "Fcc.Goel.halesProof": "Fcc.Goel.Hales12",
    "Fcc.coerciveProof": "Fcc.coerciveClaim",
    "Fcc.surfaceProof": "Fcc.surfaceClaim",
    "Fcc.mainProof": "Fcc.mainClaim",
}
# Exact staged inputs. Each tree digest covers sorted "name SHA256\n" rows.
SOURCES = "8797459953ac5e3d36e063d67127313fc3c38262969a55d34b97a925050197a9"
SPEC = "6e515e9f28a248f6389df7c799cd2f3e7e55cc3763322244dc4aae15f4660d87"
PINS = {
    "lean/lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "lean/lakefile.toml": "8c0f345126f90602a287dfcb4262c6b1d99efcc4daa1bb17ff6a346ec63e8efc",
    "lean/lake-manifest.json": "868894fc86beb3677cdfb024b682e23e0850f11753c90d3161f1556a4d74765a",
    "checks/drivers/AuditDeclarations.lean": "c08411ebc4537f036496b4d96dcf344262cacf4198a8765e7e543a3ee8e760de",
    "checks/drivers/lean_quality.py": "a2e006bdfadfd3d3e1628830b90c1e97d4c7753e93ce264d98fa46c2bb8dd111",
    "checks/drivers/verify_lean.py": "33e90a59b257a38f4aacdc1d993918d7882504c3b7f8171ddcca4a7080abae28",
    "checks/drivers/resume.py": "2f96b87c089ad11d1c601af56d9e009caa460024dbdfa56d935ccc14005535c6",
    "checks/signatures.py": "a9cd8590204ba5a86f79049dd2f632935661a9868c770fb84a19b482dae65643",
    "checks/verify.sh": "47cfc191680c33460ee273a4a2947c8c03b77623e25ccc707cf5b73e63be0d26",
    "logs/CheckTargets.lean": "efbf76d100235cf7914ad0ff33dd1d2ca42eb8476ce776abcc6daf15126446a9",
}
# The pinned queries and audited declarations have unchanged reference output.
# Check every byte as well as matching names, signatures and axiom sets.
SIGNATURE_OUTPUT = "8366937a00833deb02497f52aa0b8c014e7c39c85ab0b4e23221e21cdae7ef94"
AUDIT_OUTPUT = "67f2f541f4089f7ef46bd9d9c2e4d36992f4325d60e6189c322ca1e393d25cb0"
DECLARATIONS = 71468
LEAN_COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)[ \t]*$", re.M)
THEOREM = re.compile(r"^(?:@\[(?:simp|expose)\] )?(?:private |public )?"
                     r"(?:noncomputable )?(?:theorem|lemma) ([^ :\n(]+)")
CLAIM = re.compile(r"^def (\w+Claim) : Prop :=", re.M)
DIRECT = re.compile(r"^theorem (\w+) : (\w+Claim|assemblyTarget) :=", re.M)
TYPED = re.compile(r"#check \((.+) : (.+)\)")
AXIOM = re.compile(r"'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")
SUMMARY = re.compile(r"Axiom audit passed for ([1-9]\d*) declarations, "
                     r"([1-9]\d*) of them theorems in the source\.")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def same(got, expected, what):
    missing, extra = expected - got, got - expected
    require(not missing and not extra,
            f"{what} differs. Missing {len(missing)} {sorted(missing)[:5]}. "
            f"Unexpected {len(extra)} {sorted(extra)[:5]}.")


def sha(data):
    return sha256(data).hexdigest()


def manifest(files):
    return sha("".join(f"{n} {sha(files[n])}\n" for n in sorted(files)).encode())


class Archive:
    def __init__(self, root):
        self.root = root.resolve(strict=True)
        self.hashes = {}

    def path(self, rel):
        p = self.root
        for part in Path(rel).parts:
            p = p / part
            require(not p.is_symlink(), f"Symlink in {rel}")
        return p

    def read(self, rel):
        p = self.path(rel)
        require(p.is_file(), f"Missing regular file {rel}")
        data = p.read_bytes()
        self.hashes[rel] = sha(data)
        if rel in PINS:
            require(PINS[rel] == self.hashes[rel], f"Input pin mismatch in {rel}")
        return data

    def sources(self, folder):
        def fail(exc):
            raise exc
        base = self.path(folder)
        out = {}
        for current, dirs, files in os.walk(base, onerror=fail):
            here = Path(current)
            if folder == "lean" and here == base:
                dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
            for d in dirs:
                require(not (here / d).is_symlink(), f"Symlink in {here / d}")
            for name in files:
                require(not (here / name).is_symlink(), f"Symlink in {here / name}")
                if name.endswith(".lean"):
                    p = here / name
                    out[p.relative_to(base).as_posix()] = self.read(p.relative_to(self.root).as_posix())
        return out


def frozen(files, spec):
    require(len(spec) == 9 and manifest(spec) == SPEC, "Frozen v02 specification pin mismatch")
    targets = set()
    for name, original in spec.items():
        m = "FccAssembly" if name == "Assembly.lean" else Path(name).stem

        def canonical(data):
            text = re.sub(r"/-.*?-/", "", data.decode(), flags=re.S)
            return [line for line in text.splitlines() if line.strip()]

        require(canonical(files[m]) == canonical(original), f"Changed specification {m}")
        targets.update(CLAIM.findall(original.decode()))
    require(len(targets) == 37 and "mainClaim" in targets, "Expected 36 intermediates plus mainClaim")
    return targets


def source_model(files):
    # These line forms are specific to the pinned source bytes above. This is
    # an independent inventory, not a general Lean parser or an elaborator.
    deps, names, direct, claims = {}, set(), {}, set()
    fields = set()
    for m, data in files.items():
        text = data.decode()
        deps[m] = {n for n in IMPORT.findall(text) if n.split(".")[0] != "Mathlib"}
        require(deps[m] <= files.keys(), f"Unresolved local import in {m}")
        if m.startswith("Fcc"):
            claims.update(CLAIM.findall(text))
            for name, target in DIRECT.findall(text):
                require(target not in direct, f"Repeated direct target {target}")
                direct[target] = "Fcc." + name
        ns, structure = [], None
        for line in text.splitlines():
            if line and not line[0].isspace():
                structure = None
            if n := re.fullmatch(r"namespace (\S+)", line.strip()):
                ns.append(n[1])
            elif ns and line.strip() == "end " + ns[-1]:
                ns.pop()
            elif t := THEOREM.match(line):
                name = ".".join([*ns, t[1]])
                require(name not in names, f"Repeated theorem {name}")
                names.add(name)
            elif s := re.match(r"structure (\w+) ", line):
                structure = ".".join([*ns, s[1]])
            elif structure and (f := re.match(r"  (\w+) : ", line)):
                if m != "Spec" and f[1] not in {"toFun", "weakGrad"}:
                    fields.add(structure + "." + f[1])
        require(not ns, f"Namespace scan incomplete in {m}")
    require(len(names) == 46566, f"Unexpected explicit theorem count {len(names)}")
    order = tuple(TopologicalSorter(deps).static_order())
    cert = {"ContactCount", "CoverAnnulus"}
    for m in reversed(order):
        if m in cert:
            cert.update(deps[m])
    require(len(cert) == 352 and len(order) - len(cert) == 293, "Incorrect import closure")
    same({m for m in deps.keys() - cert if deps[m] & cert},
         {"FccContactEstimate", "FccFull"}, "Certificate imports")
    return dict(deps=deps, order=order, cert=cert, names=names, fields=fields,
                direct=direct, claims=claims)


def claim_checks(model, targets, commands):
    intermediate = targets - {"mainClaim"}
    same(model["claims"], targets | {"rawPatchClaim", "upgradeClaim"}, "Claim definitions")
    direct = model["direct"].copy()
    require(direct.pop("assemblyTarget") == "Fcc.assemble", "Changed assembly interface")
    applications = defaultdict(list)
    typed = set()
    for cmd in commands:
        if sig := TYPED.fullmatch(cmd):
            term, target = sig.groups()
            typed.add((term, target))
            if re.fullmatch(r"Fcc\.\w+Claim", target):
                key = target.removeprefix("Fcc.")
                if term != direct.get(key):
                    applications[key].append(term)
    require(all((expr, "Fcc." + k) in typed for k, expr in direct.items()), "Missing direct checks")
    require(("Fcc.assemble", "Fcc.assemblyTarget") in typed, "Missing typed assembly check")
    for k, v in ENDPOINTS.items():
        require((k, v) in typed and f"#print {k}" in commands and f"#check @{k}" in commands
                and f"#print axioms {k}" in commands, f"Incomplete endpoint queries for {k}")
    require(direct.pop("mainClaim") == "Fcc.mainProof" and len(applications["mainClaim"]) == 2,
            "Missing mainClaim checks")
    main = {"direct": "Fcc.mainProof", "applications": applications.pop("mainClaim")}
    require(direct.get("upgradeClaim") == "Fcc.upgradeProof" and len(applications["rawPatchClaim"]) == 1,
            "Missing additional claims")
    added = {"upgradeClaim": {"direct": direct.pop("upgradeClaim")},
             "rawPatchClaim": {"applications": applications.pop("rawPatchClaim")}}
    require(len(direct) == 23 and len(applications) == 12 and len(applications["lowerClaim"]) == 2,
            "Unexpected split of intermediate checks")
    same(direct.keys() | applications.keys(), intermediate - {"areaClaim"}, "Intermediate targets")
    return dict(frozen_intermediates=len(intermediate), direct=direct, applications=dict(applications),
                intermediate_targets_with_terms=len(direct) + len(applications),
                no_proof=["areaClaim"], mainClaim=main, additional=added,
                parameterized_definitions=["ballClaim", "finiteClaim", "periodicClaim"])


def sources(kit):
    inputs = {path: kit.read(path) for path in PINS}
    config = tomllib.loads(inputs["lean/lakefile.toml"].decode())
    pins = {p["name"]: p["rev"] for p in json.loads(inputs["lean/lake-manifest.json"])["packages"]}
    require(inputs["lean/lean-toolchain"].decode().strip() == TOOL and
            config["require"][0]["rev"] == pins["mathlib"] == MATHLIB, "Dependency pin mismatch")
    roots = config["lean_lib"][0]["roots"]
    require(len(roots) == len(set(roots)) == 645 and all(map(MODULE.fullmatch, roots)), "Bad Lake roots")
    raw = kit.sources("lean")
    paths = {m: m.replace(".", "/") + ".lean" for m in roots}
    same(raw.keys(), set(paths.values()), "Lake module paths")
    files = {m: raw[p] for m, p in paths.items()}
    require(manifest(files) == SOURCES, "Proof source manifest mismatch")
    targets = frozen(files, kit.sources("versions/02/spec"))
    model = source_model(files)
    lines = inputs["logs/CheckTargets.lean"].decode().splitlines()
    require([l[7:] for l in lines if l.startswith("import ")] == roots, "Wrong signature imports")
    commands = [l for l in lines if l.startswith("#")]
    public = [l[14:] for l in commands if l.startswith("#print axioms ")]
    require(len(set(public)) == len(public) == 587 and set(public) <= model["names"],
            "Unexpected public theorem inventory")
    info = dict(lean=TOOL, mathlib=MATHLIB, package_revisions=pins, flags=FLAGS,
                lint_suffix_sha256=sha(LINT), source_manifest_sha256=SOURCES, frozen_manifest_sha256=SPEC,
                modules=len(files), certificate_modules=len(model["cert"]), additional_modules=293,
                dependency_edges=sum(map(len, model["deps"].values())),
                explicit_theorem_and_lemma_headers=len(model["names"]),
                binder_queries=sum(l.startswith("#check @") for l in commands),
                typed_queries=sum(l.startswith("#check (") for l in commands),
                public_axiom_queries=len(public), endpoints=ENDPOINTS,
                claim_queries=claim_checks(model, targets, commands))
    return info, model | dict(files=files, commands=commands, public=public)


def axiom_rows(lines):
    rows, printed = {}, []
    for line in lines:
        hit = AXIOM.fullmatch(line)
        require(hit, f"Malformed axiom report {line[:160]!r}")
        printed.append(hit[1])
        name = hit[1].replace("«", "").replace("»", "")
        uses = hit[2].split(", ") if hit[2] else []
        require(name not in rows, f"Duplicate axiom report for {name}")
        require(len(uses) == len(set(uses)) and set(uses) <= STANDARD,
                f"Unexpected axioms for {name} {uses!r}")
        rows[name] = frozenset(uses)
    return rows, printed


def signature_lines(text, commands):
    """Read ordered queries against pretty-printed results, allowing wrapped lines."""
    require(text.endswith("\n") and not re.search(
        r"warning:|error:|\bsorryAx\b|^Unexpected axiom |\r|\x00", text, re.M),
        "Incomplete signature output or diagnostic in compiler transcript")
    output = re.sub(r"\n +", " ", text).splitlines()
    public, _ = axiom_rows(l for l in output if l.startswith("'"))
    plain = {s[1]: s[2] for cmd in commands if (s := TYPED.fullmatch(cmd))
             and s[1].startswith("Fcc.") and " " not in s[1] and "→" not in s[2]}
    i = 0
    in_body = False
    for cmd in commands:
        def matches(line):
            if cmd.startswith("#print axioms "):
                hit = AXIOM.fullmatch(line)
                return hit and hit[1].replace("«", "").replace("»", "") == cmd[14:]
            if cmd.startswith("#print "):
                name = cmd[7:]
                if name in ENDPOINTS:
                    return line.replace("Fcc.", "") == (
                        f"theorem {name} : {ENDPOINTS[name]} :=".replace("Fcc.", ""))
                return re.match(r"(?:@\[\w+\] )?(?:theorem|def) " + re.escape(name) + " :", line)
            result = line.removeprefix("@").replace("Fcc.", "").replace("«", "").replace("»", "")
            if cmd.startswith("#check @"):
                name = cmd[8:]
                if name in {"PairCertificate.step1", "PairCertificate.step2"}:
                    return result == f"{name} : PairCaps.Spherical.H{name[-1]}"
                if name in plain:
                    return result == f"{name} : {plain[name]}".replace("Fcc.", "")
                return result.startswith(name.removeprefix("Fcc.") + " :")
            term, target = TYPED.fullmatch(cmd).groups()
            if term.startswith("(") and term.endswith(")"):
                term = term[1:-1]
            if result == f"{term} : {target}".replace("Fcc.", ""):
                return True
            # If the elaborator preserves the original certificate type,
            # the definitional equality check still appears as a second use.
            if term in {"PairCertificate.step1", "PairCertificate.step2"}:
                return result == f"{term} : PairCaps.Spherical.H{term[-1]}"
            return False

        if in_body:
            start = i
            while i < len(output) and not matches(output[i]) and not output[i].startswith("'"):
                i += 1
            require(start < i, f"Missing printed definition before {cmd}")
        require(i < len(output) and matches(output[i]),
                f"Expected result of {cmd}. Found {output[i:i+1]!r}"[:550])
        i += 1
        in_body = cmd.startswith("#print ") and not cmd.startswith("#print axioms ")
    if in_body:
        require(i < len(output) and any(output[i:]), "Missing body of last printed theorem")
        if commands[-1] == "#print Fcc.mainProof":
            body = " ".join(output[i:]).replace("Fcc.", "").strip()
            require(body == "mainOfHales Goel.halesProof", "Unexpected body of Fcc.mainProof")
    else:
        require(i == len(output), "Extra signature results")
    require(sha(text.encode()) == SIGNATURE_OUTPUT, "Changed signature transcript")
    return public


def audit(text, expected):
    require(text.endswith("\n") and "\r" not in text, "Incomplete global audit output")
    lines = text.splitlines()
    match = SUMMARY.fullmatch(lines[-1])
    require(match, "Missing declaration audit summary")
    total, count = map(int, match.groups())
    require(total >= count == len(lines) - 1, "Audit counts do not match printed rows")
    require(total == DECLARATIONS, f"Expected {DECLARATIONS} declarations, found {total}")
    rows, printed = axiom_rows(lines[:-1])
    require(printed == sorted(printed), "Global audit rows are out of order")
    same(rows.keys(), expected, "Source theorem audit")
    require(sha(text.encode()) == AUDIT_OUTPUT, "Changed declaration audit transcript")
    return rows


def header(lines, count):
    version = re.escape(TOOL.split(":v")[1])
    require(lines and re.fullmatch(rf"Lean \(version {version}, [A-Za-z0-9_.-]+, "
                                   rf"commit {LEAN_COMMIT}, Release\)", lines[0]),
            "Unexpected compiler release or revision")
    expected = [f"Configuration {name} {PINS['lean/' + name]}" for name in
                ("lake-manifest.json", "lakefile.toml", "lean-toolchain")]
    expected += [f"Signature file {PINS['logs/CheckTargets.lean']}", f"Lint suffix {sha(LINT)}",
                 f"Compiler options {' '.join(FLAGS)}", f"Mathlib revision {MATHLIB}"]
    i = len(expected) + 1
    require(len(lines) > i and lines[1:i] == expected, "Incomplete or mismatched build configuration")
    clean = re.fullmatch(rf"Clean build of {count} modules with ([1-4]) workers, lint=True", lines[i])
    require(clean, "Expected one clean build with lint enabled")
    return i + 1, int(clean[1])


def compile_pair(compiled, linted, model, seen):
    row = compiled.split(" ")
    require(len(row) == 3 and row[0] == "Compiled" and row[1] in model["files"],
            f"Expected a compilation record, got {compiled[:160]!r}")
    name, digest = row[1:]
    require(name not in seen, f"Duplicate compilation record for {name}")
    require(model["deps"][name] <= seen, f"Compilation precedes a dependency of {name}")
    require(digest == sha(model["files"][name]), f"Source digest mismatch for {name}")
    require(linted == f"Linted {name} {digest}", f"Missing or mismatched lint record for {name}")
    seen.add(name)


def transcript(data, model):
    require(data.endswith(b"\n") and b"\r" not in data and b"\x00" not in data,
            "Expected a complete, LF-terminated transcript")
    lines = data.decode()[:-1].split("\n")
    count = len(model["files"])
    i, workers = header(lines, count)
    seen = set()
    require(len(lines) > i + 2 * count, "Truncated compilation transcript")
    for _ in range(count):
        compile_pair(lines[i], lines[i + 1], model, seen)
        i += 2
    same(seen, model["files"].keys(), "Compiled and linted modules")
    require(lines[i] == f"Default and unused-argument linters passed for {count} modules.",
            "Missing two-linter summary")
    i += 1

    # The final sections have fixed sizes from the pinned sources. Work back
    # from the sole terminal replay marker. No arbitrary prefix or tail is ignored.
    instances = {"Rigidity.instContinuousSMulE"}
    names = model["names"] | model["fields"] | instances
    replay_start = len(lines) - count - 1
    audit_start = replay_start - len(names) - 1
    require(audit_start > i, "Missing signature, audit or replay section")
    require(lines[-1] == f"Kernel replay passed for {count} modules.", "Missing final kernel replay marker")
    replayed = lines[replay_start:-1]
    require(len(set(replayed)) == count, "Duplicate kernel replay record")
    same(set(replayed), {f"replayed {m}" for m in seen}, "Kernel replay records")

    public = signature_lines("\n".join(lines[i:audit_start]) + "\n", model["commands"])
    require(list(public) == model["public"], "Public axiom rows differ from the pinned query sequence")
    rows = audit("\n".join(lines[audit_start:replay_start]) + "\n", names)
    for name, uses in public.items():
        require(rows[name] == uses, f"Conflicting axiom reports for {name}")
    for name in ENDPOINTS:
        require(public[name] == STANDARD, f"Unexpected endpoint axioms for {name}")
    return dict(compiler=lines[0], workers=workers, clean_build=True,
                compilation_records=len(seen), lint_records=len(seen), replay_records=len(replayed),
                linters=["default", "unusedArguments"], audited_declarations=DECLARATIONS,
                source_theorem_rows=len(rows), public_axiom_rows=len(public),
                signature_output_sha256=SIGNATURE_OUTPUT, audit_output_sha256=AUDIT_OUTPUT,
                proof_field_projections=sorted(model["fields"]), proof_instances=sorted(instances),
                endpoint_axioms={n: sorted(public[n]) for n in ENDPOINTS},
                used_axioms=sorted(set().union(*rows.values())))


def evidence(kit, model):
    require(kit.read("logs/check.status") == b"0\n", "Missing zero exit status")
    require(kit.read("logs/check-errors.log") == b"", "Expected an empty diagnostics file")
    return transcript(kit.read("logs/check.log"), model)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent,
                        help="extracted v21 root, by default the parent of checks/")
    parser.add_argument("--source-only", action="store_true", help="check only pinned inputs and signature requests")
    args = parser.parse_args()
    kit = Archive(args.root)
    info, model = sources(kit)
    if args.source_only:
        info["status"] = "SOURCE ONLY. No Lean run evidence checked."
    else:
        info["evidence"] = evidence(kit, model)
        info["status"] = "Archived clean-run transcript reconciled offline. No fresh Lean run."
    info["reports_checked"] = not args.source_only
    info["file_sha256"] = kit.hashes
    print(json.dumps(info, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"Offline inventory failed: {exc}")
