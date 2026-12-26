"""Check the active CI matrix, Lean handoff and final gate without runner access."""

import re
import unittest
from pathlib import Path
from textwrap import dedent

WORKFLOW = Path(__file__).resolve().parents[1] / ".github/workflows/check.yml"
SHARDS = {"math64": 3, "replay": 30, "sweeps": 6}
SUITES = {"validate": "kernels evidence", "verify": "proofs real machine native"}
RUN = "nix develop --command bash tools/ci.sh"
ARTIFACT = "python3 -BO tools/lean_artifacts.py"
UPLOAD = "actions/upload-artifact"
DOWNLOAD = "actions/download-artifact"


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
    commands = {
        "unit": ["python3 -BOu tools/ci.py unit", "python3 -B tools/links.py"],
        "cross": [
            "nix develop .#cross --command bash tests/cross/run-rvv.sh",
            "nix develop .#cross --command python3 -B tests/cross/leaves.py",
        ],
        "validate": [suite],
        "assemble": [
            DOWNLOAD,
            f"{ARTIFACT} install {n}",
            f"{RUN} assemble",
            f"{ARTIFACT} seal {n}",
            UPLOAD,
        ],
        "verify": [
            DOWNLOAD,
            f"{ARTIFACT} check {n}",
            suite,
            f"{ARTIFACT} check {n} --after-use",
        ],
    }
    for job, count in SHARDS.items():
        commands[job] = [f'{RUN} {job} --shard "${{{{ matrix.shard }}}}/{count}"']
    commands["replay"].append(UPLOAD)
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
            if "run" in step:
                command = " ".join(step["run"].split())
                if command.startswith("df -h "):
                    self.assertEqual(step.get("if", "always()"), "always()")
                    continue
                self.assertNotIn("if", step)
                actions.append(command)
                if name == "replay":
                    stage = fields(step["env"])["ASIF_REPLAY_STAGE"]
                continue
            self.assertNotIn("if", step)
            action = step["uses"].partition("@")[0]
            if action not in (UPLOAD, DOWNLOAD):
                continue
            actions.append(action)
            options = fields(step["with"])
            if name == "assemble" and action == DOWNLOAD:
                self.assertEqual(options["pattern"], "lean-*")
                self.assertEqual(options["merge-multiple"], "false")
            elif name == "replay":
                self.assertEqual(options["name"], "lean-${{ matrix.shard }}")
                self.assertTrue(stage)
                self.assertEqual(options["path"], stage)
            else:
                self.assertEqual(options["name"], "audited-lean")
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
        self.assertEqual(fields(jobs["assemble"])["needs"], "replay")
        self.assertEqual(fields(jobs["verify"])["needs"], "assemble")

    def test_workflow_runs_every_part(self):
        text = WORKFLOW.read_text()
        self.check_workflow(text)
        # Column numbers and inline list spacing do not define coverage.
        wider = re.sub(r"(?m)^ +", r"  \g<0>", text)
        self.check_workflow(wider.replace(", ", ",  "))

    def test_rejects_lost_work(self):
        original = WORKFLOW.read_text()
        for pattern, edit in (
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
        ):
            with self.subTest(pattern=pattern):
                changed = re.sub(pattern, edit, original, flags=re.MULTILINE)
                self.assertNotEqual(changed, original)
                with self.assertRaises((AssertionError, ValueError)):
                    self.check_workflow(changed)
