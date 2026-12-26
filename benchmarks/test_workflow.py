"""Check the active CI matrix, Lean handoff and final gate without runner access."""

import re
import unittest
from pathlib import Path
from textwrap import dedent

WORKFLOW = Path(__file__).resolve().parents[1] / ".github/workflows/check.yml"
SHARDS = {"math64": 3, "replay": 30, "sweeps": 6}
SUITES = {"validate": "kernels evidence", "verify": "proofs real machine native"}
RUN = "nix develop --command bash tools/ci.sh"
LINT = "nix develop --command env UV_PYTHON_PREFERENCE=only-system make lint"
ARTIFACT = "python3 -BO tools/lean_artifacts.py"
UPLOAD = "actions/upload-artifact"
DOWNLOAD = "actions/download-artifact"
CHECKOUT = "actions/checkout"
INSTALL = "cachix/install-nix-action"
PINS = {
    CHECKOUT: "3d3c42e5aac5ba805825da76410c181273ba90b1",
    INSTALL: "f0447bf06aa65bf41cbcb8dc59be1676534b620c",
    UPLOAD: "cf430e030ddbb5b0abf93d22962f4752f3646cd9",
    DOWNLOAD: "9000827ccba6bdab643e8b6fd33ac0654aef8333",
}
TIMEOUTS = {
    "unit": 10,
    "validate": 60,
    "math64": 120,
    "replay": 180,
    "assemble": 120,
    "verify": 180,
    "sweeps": 45,
    "cross": 15,
    "check": 2,
}


def fields(block):
    """Read one level of the workflow's block mappings, keeping nested blocks.

    The unit job has only the standard library. Deliberately expect plain
    keys, separate steps and inline matrix lists. This is a layout check.
    """
    entries = {}
    for entry in re.split(r"\n(?=\S)", dedent(block).strip()):
        key, sep, value = entry.partition(":")
        if not sep or not re.fullmatch(r"[\w-]+", key) or key in entries:
            raise ValueError(f"unexpected workflow key {key!r}")
        entries[key] = dedent(value).strip()
    return entries


def items(value):
    if not value.startswith("[") or not value.endswith("]"):
        raise ValueError(f"expected an inline list, got {value!r}")
    return [s.strip() for s in value[1:-1].split(",")]


def expected_actions():
    """In order, with independent diagnostics omitted."""
    suite = RUN + ' "${{ matrix.suite }}"'
    n = SHARDS["replay"]
    check = f'{ARTIFACT} check {n} --seal-digest "$ASIF_INVENTORY"'
    audit = "\n".join(
        (
            "|",
            f"{ARTIFACT} seal {n}",
            "digest=$(sha256sum .lake/build/assembled.json)",
            'echo "inventory=${digest%% *}" >> "$GITHUB_OUTPUT"',
        )
    )
    commands = {
        "unit": ["python3 -BOu tools/ci.py unit", "python3 -B tools/links.py"],
        "cross": [
            "nix develop .#cross --command bash tests/cross/run-rvv.sh",
            "nix develop .#cross --command python3 -B tests/cross/leaves.py",
        ],
        "validate": [suite, LINT],
        "assemble": [
            DOWNLOAD,
            f"{ARTIFACT} install {n}",
            f"{RUN} assemble",
            audit,
            UPLOAD,
        ],
        "verify": [DOWNLOAD, check, suite, f"{check} --after-use"],
    }
    for job, count in SHARDS.items():
        commands[job] = [f'{RUN} {job} --shard "${{{{ matrix.shard }}}}/{count}"']
    commands["replay"].append(UPLOAD)
    for name, steps in commands.items():
        steps[:0] = [CHECKOUT] if name == "unit" else [CHECKOUT, INSTALL]
    return commands


class Workflow(unittest.TestCase):
    def check_matrix(self, name, job):
        if name not in SUITES and name not in SHARDS:
            self.assertNotIn("strategy", job)
            return
        strategy = fields(job["strategy"])
        self.assertEqual(set(strategy), {"matrix", "fail-fast"})
        self.assertEqual(strategy["fail-fast"], "false")
        matrix = fields(strategy["matrix"])
        if name in SUITES:
            expected = {"suite": SUITES[name].split()}
        else:
            expected = {"shard": list(map(str, range(1, SHARDS[name] + 1)))}
        self.assertEqual({k: items(v) for k, v in matrix.items()}, expected)

    def check_actions(self, name, steps, expected):
        actions = []
        stage = None
        for step in steps:
            if name == "verify" and "env" in step:
                self.assertNotIn("ASIF_INVENTORY", fields(step["env"]))
            if "run" in step:
                if step["run"].startswith("|"):
                    # The output belongs to this step. Preserve shell command boundaries.
                    self.assertEqual(step.get("id"), "audit")
                    command = "\n".join(
                        line.strip() for line in step["run"].splitlines()
                    )
                else:
                    command = " ".join(step["run"].split())
                if command == "df -h .":
                    self.assertEqual(step.get("if", "always()"), "always()")
                    continue
                if command == LINT:
                    self.assertEqual(step.get("if"), "matrix.suite == 'evidence'")
                else:
                    self.assertNotIn("if", step)
                actions.append(command)
                if name == "replay":
                    stage = fields(step["env"])["ASIF_REPLAY_STAGE"]
                continue
            self.assertNotIn("if", step)
            action, _, revision = step["uses"].partition("@")
            self.assertEqual(revision, PINS.get(action), action)
            actions.append(action)
            if action not in (UPLOAD, DOWNLOAD):
                continue
            options = fields(step["with"])
            if action == UPLOAD:
                self.assertEqual(options["include-hidden-files"], "true")
                self.assertEqual(options["if-no-files-found"], "error")
            else:
                self.assertEqual(options.get("digest-mismatch"), "error")
            if name == "assemble" and action == DOWNLOAD:
                self.assertEqual(options["pattern"], "lean-*")
                self.assertEqual(options["merge-multiple"], "false")
                self.assertEqual(options["path"], "build/lean-shards")
            elif name == "replay":
                self.assertEqual(options["name"], "lean-${{ matrix.shard }}")
                self.assertTrue(stage)
                self.assertEqual(options["path"], stage)
            else:
                self.assertEqual(options["name"], "audited-lean")
                self.assertEqual(options["path"], ".lake/build")
        self.assertEqual(actions, expected, name)

    def check_gate(self, job, steps, required):
        self.assertEqual(job["if"], "always()")
        self.assertCountEqual(items(job["needs"]), required)
        self.assertEqual(len(steps), 1)
        self.assertNotIn("if", steps[0])
        env = fields(steps[0]["env"])
        expected = {}
        for name in required:
            flag = "VALIDATION" if name == "validate" else name.upper()
            expected[flag] = f"${{{{ needs.{name}.result }}}}"
        self.assertEqual(env, expected)
        style, *checks = steps[0]["run"].splitlines()
        self.assertEqual(style, "|")
        self.assertCountEqual(
            [" ".join(line.split()) for line in checks],
            [f'test "${flag}" = success' for flag in expected],
        )

    def check_workflow(self, text):
        # Ignore comments, including commands disabled by commenting them out.
        active = (re.sub(r"(^|\s)#.*", "", s).rstrip() for s in text.splitlines())
        workflow = fields("\n".join(s for s in active if s))
        self.assertNotIn("defaults", workflow)
        jobs = fields(workflow["jobs"])
        commands = expected_actions()
        self.assertEqual(set(jobs), {*commands, "check"})
        for name, body in jobs.items():
            job = fields(body)
            self.assertEqual(job.get("runs-on"), "ubuntu-24.04", name)
            self.assertEqual(job.get("timeout-minutes"), str(TIMEOUTS[name]), name)
            self.assertNotIn("continue-on-error", job)
            self.assertNotIn("defaults", job)
            self.check_matrix(name, job)
            # Replace the list marker with a space to preserve indentation.
            blocks = re.split(r"\n(?=- )", job["steps"])
            steps = []
            for block in blocks:
                self.assertTrue(block.startswith("- "))
                steps.append(fields(" " + block[1:]))
            for step in steps:
                self.assertNotIn("continue-on-error", step)
                self.assertNotIn("shell", step)
            if name == "check":
                self.check_gate(job, steps, commands.keys())
            else:
                self.assertNotIn("if", job)
                self.check_actions(name, steps, commands[name])
        assemble = fields(jobs["assemble"])
        verify = fields(jobs["verify"])
        self.assertEqual(assemble["needs"], "replay")
        self.assertEqual(
            fields(assemble["outputs"]),
            {"inventory": "${{ steps.audit.outputs.inventory }}"},
        )
        self.assertEqual(verify["needs"], "assemble")
        self.assertEqual(
            fields(verify["env"]).get("ASIF_INVENTORY"),
            "${{ needs.assemble.outputs.inventory }}",
        )

    def test_workflow_runs_every_part(self):
        text = WORKFLOW.read_text()
        self.check_workflow(text)
        # Column numbers and inline list spacing do not define coverage.
        wider = re.sub(r"(?m)^ +", r"  \g<0>", text)
        self.check_workflow(wider.replace(", ", ",  "))

    def test_rejects_lost_work(self):
        original = WORKFLOW.read_text()
        # A stale expectation would make every negative fixture pass.
        self.check_workflow(original)
        for pattern, edit in (
            (r"ubuntu-24\.04", "ubuntu-22.04"),
            (r"timeout-minutes: 180", "timeout-minutes: 1"),
            (r"(upload-artifact@)[a-f0-9]{40}", r"\1deadbeef"),
            (r"(install-nix-action@)[a-f0-9]{40}", r"\g<1>" + "0" * 40),
            (r"^ *verify: *\n( +)", r"\g<0>continue-on-error: true\n\1"),
            (r"^ *verify: *\n( +)", r"\g<0>if: false\n\1"),
            (
                r"^( *)suite: *\[.*\breal\b.*\]",
                r"\g<0>\n\1exclude:\n\1  - suite: real",
            ),
            (r'^ *test +"\$VERIFY" += +success', r"# \g<0>"),
            (r'^ *test +"\$REPLAY" += +success', r"\g<0> || true"),
            (r"needs\.verify\.result", "needs.assemble.result"),
            (r"^ *- *run: .*lean_artifacts\.py +check ", r"# \g<0>"),
            (r" +--after-use", ""),
            (r"merge-multiple: +false", "merge-multiple: true"),
            (r"digest-mismatch: +error", "digest-mismatch: warn"),
            (r"matrix\.suite == 'evidence'", "matrix.suite == 'none'"),
            (r"make lint", "make lint || true"),
            (r"include-hidden-files: +true", "include-hidden-files: false"),
            (r"path: +\.lake/build", "path: build"),
            (r"- id: audit", "- id: other"),
            (
                r"sha256sum \.lake/build/assembled\.json",
                "sha256sum .lake/build/other.json",
            ),
            (r"(sha256sum .+?\))\n +echo", r"\1 echo"),
            (r"\$GITHUB_OUTPUT", "$GITHUB_ENV"),
            (r"steps\.audit\.outputs\.inventory", "steps.other.outputs.inventory"),
            (r"needs\.assemble\.outputs\.inventory", "needs.assemble.outputs.other"),
            (r' --seal-digest "\$ASIF_INVENTORY"$', ""),
            (r' --seal-digest "\$ASIF_INVENTORY" --after-use$', " --after-use"),
            (
                r'^( *)- run: .*--seal-digest "\$ASIF_INVENTORY"$',
                r"\g<0>\n\1  env:\n\1    ASIF_INVENTORY: stale",
            ),
        ):
            with self.subTest(pattern=pattern):
                changed = re.sub(pattern, edit, original, flags=re.MULTILINE)
                self.assertNotEqual(changed, original)
                with self.assertRaises((AssertionError, ValueError)):
                    self.check_workflow(changed)
