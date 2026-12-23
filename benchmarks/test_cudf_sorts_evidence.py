"""Damaged records of the cuDF sort study must be refused."""

import copy
import itertools
import unittest

import cudf_sorts_evidence as study


class Sessions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {name: study.load(name) for name in study.SESSIONS}
        cls.opened = {
            name: study.opened(what, cls.files[name])
            for name, what in study.SESSIONS.items()
        }
        cls.results = {name: s["result"] for name, s in cls.opened.items()}
        cls.found = study.sessions()

    def refused(self, name, change, why):
        """The change is made after the check of the file's hash, so the content must tell."""
        good = self.results[name]
        cases = [
            dict(c, arms={k: dict(a) for k, a in c["arms"].items()})
            for c in good["run"]["cases"]
        ]
        run = dict(good["run"], cases=cases, meta=dict(good["run"]["meta"]))
        change(run)
        with self.assertRaisesRegex(study.Refused, why):
            study.judge(self.opened[name], dict(good, run=run))

    def cells(self, name):
        for i, c in enumerate(self.results[name]["run"]["cases"]):
            if "skipped" not in c:
                yield i, c

    def test_a_changed_word(self):
        for name in study.SESSIONS:
            for i, c in self.cells(name):
                for arm, a in c["arms"].items():
                    # by 8 units: 1 unit may be the same formula with a fused product
                    pin = f"{int(a['pin'][-1], 16) ^ 8:x}"

                    def change(r, i=i, arm=arm, pin=pin):
                        a = r["cases"][i]["arms"][arm]
                        a["pin"] = a["pin"][:-1] + pin

                    self.refused(name, change, "other words")

    def test_the_sign_of_a_zero(self):
        """Only the arm of a user may lose it."""
        zero, minus = "float64:0", "float64:8000000000000000"
        self.assertTrue(study.same_words(zero, [minus], True))
        self.assertFalse(study.same_words(zero, [minus], False))
        self.assertFalse(study.same_words("float64:1", [minus], True))
        name = study.KINDS["second"]
        i = next(i for i, c in self.cells(name) if c["case"] == "median-z64")
        for arm in "SKB":
            old = self.results[name]["run"]["cases"][i]["arms"][arm]["pin"]
            new = zero if old == minus else minus
            self.refused(
                name,
                lambda r, arm=arm, new=new: r["cases"][i]["arms"][arm].update(pin=new),
                "other words",
            )

    def test_other_inputs(self):
        for name in study.SESSIONS:
            for i, c in self.cells(name):
                for k in c["inputs"]:
                    self.refused(
                        name,
                        lambda r, i=i, k=k: r["cases"][i].update(
                            inputs=r["cases"][i]["inputs"] | {k: "0" * 64}
                        ),
                        "other inputs",
                    )

    def test_a_missing_cell_or_arm(self):
        for name in study.SESSIONS:
            for i, c in self.cells(name):
                self.refused(name, lambda r, i=i: r["cases"].pop(i), "other cells")
                self.refused(
                    name, lambda r, i=i: r["cases"].append(r["cases"][i]), "twice"
                )
                for arm in c["arms"]:
                    self.refused(
                        name,
                        lambda r, i=i, arm=arm: r["cases"][i]["arms"].pop(arm),
                        "other arms",
                    )
            self.refused(name, lambda r: r.pop("complete"), "did not finish")

    def test_a_swapped_arm(self):
        """Two arms change places, also if both have the same words. Only two arms with the
        same median in the log can do that, and then no table changes by it."""
        for name in study.SESSIONS:
            n, equal = 0, 0
            for i, c in self.cells(name):
                for a, b in itertools.combinations(c["arms"], 2):

                    def swap(r, i=i, a=a, b=b):
                        arms = r["cases"][i]["arms"]
                        arms[a], arms[b] = arms[b], arms[a]

                    medians = [f"{study.ms(c['arms'][k]['ns']):.3f}" for k in (a, b)]
                    if medians[0] == medians[1]:
                        equal += 1
                        continue
                    self.refused(name, swap, "median|route|words")
                    n += 1
            self.assertGreater(n, 60)
            self.assertLess(equal, 5)

    def test_samples(self):
        for name in study.SESSIONS:
            i, c = next(self.cells(name))
            ns = c["arms"]["S"]["ns"]
            for new, why in (
                (ns[1:], "samples"),
                ([0, *ns[1:]], "samples"),
                ([2 * t for t in ns], "median"),
            ):
                self.refused(
                    name,
                    lambda r, i=i, new=new: r["cases"][i]["arms"]["S"].update(ns=new),
                    why,
                )
            self.refused(name, lambda r, i=i: r["cases"][i].update(rounds=6), "rounds")

    def test_a_missed_defect(self):
        for name in study.SESSIONS:
            planned = self.opened[name]["plan"]
            seen = 0
            for i, c in self.cells(name):
                for d in c.get("planted", {}):
                    self.refused(
                        name,
                        lambda r, i=i, d=d: r["cases"][i].update(
                            planted=r["cases"][i]["planted"] | {d: "MISSED"}
                        ),
                        "planted",
                    )
                    seen += 1
                if "planted" in c:
                    self.refused(
                        name, lambda r, i=i: r["cases"][i].pop("planted"), "planted"
                    )
            self.assertEqual(seen, sum(map(len, planned.planted.values())))
            for kind, (checks, defects) in planned.fits.items():

                def change(r, name=name, kind=kind, **new):
                    fits = copy.deepcopy(self.results[name]["run"]["fits"])
                    fits[kind].update(new)
                    r["fits"] = fits

                planted = self.results[name]["run"]["fits"][kind]["planted"]
                for d in defects:
                    self.refused(
                        name,
                        lambda r, d=d, was=planted: change(
                            r, planted=was | {d: "MISSED"}
                        ),
                        "planted",
                    )
                for d in study.SAME & set(planted):
                    self.refused(
                        name,
                        lambda r, d=d, was=planted: change(
                            r, planted=was | {d: "caught"}
                        ),
                        "other words",
                    )
                self.refused(
                    name, lambda r, n=checks - 1: change(r, checks=n), "small columns"
                )
                self.refused(
                    name, lambda r: change(r, different=[["x"]]), "small columns"
                )

    def test_the_limits(self):
        """The code that ran in each cell is the one that the limits of the patch ask for."""
        name = study.KINDS["limits"]
        plan = self.opened[name]["plan"]
        routes, shifts = 0, 0
        for i, c in self.cells(name):
            for arm in c["arms"]:
                for route in {"", "radix", "release", "select", "kept"} - {
                    plan.routes[c["case"], c["n"], arm]
                }:
                    self.refused(
                        name,
                        lambda r, i=i, arm=arm, route=route: r["cases"][i]["arms"][
                            arm
                        ].update(route=route),
                        "route",
                    )
                    routes += 1
            for shift in c.get("shifted", {}):
                self.refused(
                    name,
                    lambda r, i=i, shift=shift: r["cases"][i].update(
                        shifted={shift: "MISSED"}
                    ),
                    "off by one",
                )
                self.refused(
                    name, lambda r, i=i: r["cases"][i].pop("shifted"), "off by one"
                )
                shifts += 1
        self.assertGreater(routes, 1000)
        self.assertEqual(shifts, len(plan.shifts))
        limits = self.results[name]["run"]["meta"]["limits"]
        for k in limits:
            self.refused(
                name,
                lambda r, k=k: r["meta"].update(limits=limits | {k: 1}),
                "limits is",
            )
        self.refused(name, lambda r: r["meta"].update(scale=5), "scale is")

    def test_only_the_largest_size_may_be_skipped(self):
        name = study.KINDS["limits"]
        for i, c in self.cells(name):
            skip = lambda r, i=i, c=c: r["cases"].__setitem__(
                i, {"case": c["case"], "n": c["n"], "arms": {}, "skipped": "x"}
            )
            self.refused(
                name, skip, "skipped"
            )  # also the largest: the log has its times

    def test_the_timed_program_is_in_the_tree(self):
        """Comments and layout may differ, a statement, a number or a kernel may not."""
        sent = self.files[study.KINDS["limits"]]["batch.py"]
        tree = study.PROGRAM.read_bytes()
        study.same_program(sent, tree)
        study.same_program(sent, tree + b"\n# a comment\n")
        for old, new in (
            (b"1 << 17", b"1 << 18"),
            (b"if (a == 0) return sign;", b"if (a == 0) return a;"),
            (b"import gc\n", b""),
        ):
            self.assertIn(old, tree)
            with self.assertRaisesRegex(study.Refused, "not the one in benchmarks"):
                study.same_program(sent, tree.replace(old, new, 1))

    def test_a_cell_under_the_rule_is_seen(self):
        found = copy.deepcopy(self.found)
        name = study.KINDS["limits"]
        at = "median-r64", 1 << 22, "D"
        found[name][at] = [100 * t for t in found[name][at]]
        low = {g[1:] for g in study.kept(found) if g[0] < study.LOSS}
        self.assertEqual(low, study.BLOCKED | {(*at[:2], a, "D") for a in "SK"})

    def test_the_claim_has_no_cell_under_the_rule(self):
        """The one that is under it is a quantile, and no table of the claim has quantiles."""
        low = {g[1] for g in study.kept(self.found) if g[0] < study.LOSS}
        self.assertEqual(low, {c[0] for c in study.BLOCKED})
        self.assertFalse(low & set(study.SORTS))
        for name in ("user", "ratios", "small", "times", "limits"):
            for word in ("median", "quartiles", "describe"):
                self.assertNotIn(word, study.tables(self.found)[name])

    def test_another_version(self):
        for name in study.SESSIONS:
            for key, value in {
                "cudf": "26.10.0",
                "pylibcudf": "26.10.0",
                "rmm": "x",
                "source": "0" * 64,
                "device": "NVIDIA A100",
                "fake": True,
            }.items():
                self.refused(
                    name,
                    lambda r, key=key, value=value: r["meta"].update({key: value}),
                    f"{key} is",
                )

    def test_every_file_is_bound(self):
        """One other byte in any file that the result rests on."""
        for name, what in study.SESSIONS.items():
            for member in ("batch.py", "result.json.gz"):
                data = bytearray(self.files[name][member])
                data[len(data) // 2] ^= 1
                with self.assertRaises(
                    (study.Refused, ValueError, OSError, EOFError), msg=member
                ):
                    study.verify(what, self.files[name] | {member: bytes(data)})
            pins = self.files[name]["requirements.txt"].replace(
                b"\ncudf-cu12==26.12.0 ", b"\ncudf-cu12==26.10.0 "
            )
            with self.assertRaisesRegex(study.Refused, "not pinned"):
                study.verify(what, self.files[name] | {"requirements.txt": pins})
            with self.assertRaisesRegex(study.Refused, "holds /home/"):
                study.verify(what, self.files[name] | {"go.sh": b"cd /home/someone\n"})
            with self.assertRaisesRegex(study.Refused, "other files"):
                study.verify(what, self.files[name] | {"more": b""})

    def test_every_line_of_the_log_counts(self):
        for name in study.SESSIONS:
            text = self.files[name]["run.txt"].decode()
            lines = [line for line in text.splitlines() if " rounds, ms " in line]
            self.assertEqual(len(lines), len(list(self.cells(name))))
            for line in lines:
                _, log = study.parse_log(text.replace(line + "\n", ""))
                with self.assertRaises((study.Refused, KeyError), msg=line):
                    study.judge(self.opened[name] | {"log": log}, self.results[name])

    def test_the_refusal(self):
        """The second session was refused for one reason. Another one, or none, is not accepted."""
        name = study.KINDS["second"]
        text = self.files[name]["check.txt"].decode()
        self.assertIn(study.REFUSAL, text)
        for new in (
            text.replace("'onerow'", "'plain'"),
            text.replace(
                study.REFUSAL, study.REFUSAL + "\nsort-f64 2^17 K: other words"
            ),
            "ACCEPTED: all\n",
        ):
            with self.assertRaisesRegex(study.Refused, "refused for"):
                study.verify(
                    study.SESSIONS[name], self.files[name] | {"check.txt": new.encode()}
                )
        first = study.KINDS["first"]
        with self.assertRaisesRegex(study.Refused, "did not accept"):
            study.verify(
                study.SESSIONS[first],
                self.files[first] | {"check.txt": b"REFUSED\nx\n"},
            )

    def test_the_kernels(self):
        opened = dict(self.opened)
        study.same_kernels(opened)
        name = study.KINDS["first"]
        program = self.files[name]["batch.py"].replace(
            b"if (a == 0) return sign;", b"if (a == 0) return a;"
        )
        opened[name] = opened[name] | {"keys": study.key_kernels(program)}
        with self.assertRaisesRegex(study.Refused, "other kernels"):
            study.same_kernels(opened)

    def test_a_loss_is_named(self):
        found = copy.deepcopy(self.found)
        name = study.KINDS["second"]
        before = study.losses(found)
        at = "sort-f64", 1 << 22, "K"
        found[name][at] = [5 * t for t in found[name][at]]
        self.assertEqual(study.losses(found), before | {("second", *at)})

    def test_the_document_has_the_computed_tables(self):
        tables = study.tables(self.found)
        text = "\n\n".join(["# Title", *tables.values(), "It is 4.60 times as fast."])
        study.check_document(text, self.found)
        for old, new in (("| 4.60 |", "| 4.61 |"), ("4.60 times", "99.9 times")):
            self.assertIn(old, text)
            with self.assertRaises(study.Refused):
                study.check_document(text.replace(old, new), self.found)


if __name__ == "__main__":
    unittest.main()
