"""Damaged records of the XLA sort study must be refused."""

import copy
import itertools
import re
import unittest
import zlib

import xla_sorts_evidence as study


class Sessions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = {name: study.load(name) for name in study.SESSIONS}
        cls.opened = {
            name: study.opened(*study.SESSIONS[name], files)
            for name, files in cls.files.items()
        }
        cls.results = {name: s["result"] for name, s in cls.opened.items()}
        cls.found = study.sessions()

    def verify(self, name, member, data):
        files = self.files[name] | {member: data}
        return study.verify(*study.SESSIONS[name], files)

    def refused(self, name, change, why):
        """The change is made after the check of the file's hash, so the content must tell."""
        result = copy.deepcopy(self.results[name])
        change(result)
        with self.assertRaisesRegex(study.Refused, why):
            study.judge(self.opened[name], result)

    def cases(self, name):
        for part, content in self.results[name]["parts"].items():
            for i, c in enumerate(content["cases"]):
                yield part, i, c

    def test_a_changed_word(self):
        for name in study.SESSIONS:
            n = 0
            for part, i, c in self.cases(name):
                for arm, a in c["arms"].items():

                    def change(r, part=part, i=i, arm=arm):
                        a = r["parts"][part]["cases"][i]["arms"][arm]
                        a["hash"] = f"{int(a['hash'][0], 16) ^ 1:x}{a['hash'][1:]}"

                    kind = study.SESSIONS[name][0]
                    free = {"D0", "D3"} if kind == "release" else {"R"}
                    if arm in free:  # its order is its own, so any words are accepted
                        self.assertIsNone(a.get("wrong"))
                        continue
                    self.refused(name, change, "other words|verdict free|verdict ok")
                    n += 1
            self.assertGreater(n, 90)

    def test_other_inputs(self):
        for name in study.SESSIONS:
            for part, i, _ in self.cases(name):
                self.refused(
                    name,
                    lambda r, part=part, i=i: r["parts"][part]["cases"][i].update(
                        inputs="0" * 64
                    ),
                    "other inputs",
                )

    def test_a_missing_case(self):
        for name in study.SESSIONS:
            for part, i, c in self.cases(name):
                self.refused(
                    name,
                    lambda r, part=part, i=i: r["parts"][part]["cases"].pop(i),
                    "other cases",
                )
                for arm in c["arms"]:
                    self.refused(
                        name,
                        lambda r, part=part, i=i, arm=arm: r["parts"][part]["cases"][i][
                            "arms"
                        ].pop(arm),
                        "other arms",
                    )
            self.refused(name, lambda r: r["parts"].pop("rows"), "a set is missing")
            self.refused(
                name, lambda r: r["parts"]["sorts"].pop("complete"), "did not finish"
            )

    def test_a_swapped_arm(self):
        """Two arms change places, also if both have the same path and words."""
        for name in study.SESSIONS:
            n = 0
            for part, i, c in self.cases(name):
                for a, b in itertools.combinations(c["arms"], 2):

                    def swap(r, part=part, i=i, a=a, b=b):
                        arms = r["parts"][part]["cases"][i]["arms"]
                        arms[a], arms[b] = arms[b], arms[a]

                    self.refused(name, swap, "path|median|words|samples|verdict|HLO")
                    n += 1
            self.assertGreater(n, 60)

    def test_samples(self):
        def first(r):
            return r["parts"]["sorts"]["cases"][0]["arms"]

        for name in study.SESSIONS:
            arm = next(iter(first(self.results[name])))
            self.refused(name, lambda r, arm=arm: first(r)[arm]["ns"].pop(), "samples")
            self.refused(
                name,
                lambda r, arm=arm: first(r)[arm]["ns"].__setitem__(3, 0),
                "samples",
            )
            self.refused(
                name,
                lambda r, arm=arm: first(r)[arm].update(
                    ns=[2 * t for t in first(r)[arm]["ns"]]
                ),
                "median",
            )

    def test_another_version(self):
        for name, (_, card, _) in study.SESSIONS.items():
            for key, value in {
                "jaxlib": "0.12.1",
                "jax": "0.12.1",
                "source": "0" * 64,
                "device": study.DEVICE["t4" if card == "l4" else "l4"],
                "platform": "cpu",
                "XLA_FLAGS": "--xla_x=1",
            }.items():
                self.refused(
                    name,
                    lambda r, key=key, value=value: r["parts"]["rows"]["meta"].update(
                        {key: value}
                    ),
                    f"rows: {key} is",
                )
        with self.assertRaisesRegex(study.Refused, "not pinned to"):
            study.verify("release", "t4", "0.12.1", self.files["xla-sorts-release-t4"])

    def test_a_changed_expectation(self):
        """Another expected word, or another word for inputs that two sessions had."""
        for name in study.SESSIONS:
            for part, _, c in self.cases(name):
                size = c["size"] if "size" in c else c["log2n"]
                at = f"{c['case']}/{size}"
                session = self.opened[name] | {
                    "expect": copy.deepcopy(self.opened[name]["expect"])
                }
                want = session["expect"][at]["want"]
                for order in want:
                    want[order] = "0" * 64
                with self.assertRaisesRegex(study.Refused, "other words|verdict"):
                    study.judge(session, self.results[name])
        for one, two in itertools.combinations(self.opened.values(), 2):
            one, two = (copy.deepcopy(s["expect"]) for s in (one, two))
            self.assertLess(len(study.same_words([one, two])), len(one) + len(two))
            two["lex2i/22"]["want"]["gpu"] = "0" * 64
            with self.assertRaisesRegex(study.Refused, "another session"):
                study.same_words([one, two])

    def test_every_file_is_bound(self):
        """One other byte in any file that the result rests on."""
        for name in study.SESSIONS:
            for member in self.files[name]:
                if member in ("go.sh", "expect.json", "run.txt"):
                    continue  # the launcher itself is not bound, the others have a test
                if member == "requirements.txt" and name == "xla-sorts-release-t4":
                    continue  # only its versions are, by the versions that ran
                data = bytearray(self.files[name][member])
                data[len(data) // 2] ^= 1
                with self.assertRaises(
                    (study.Refused, ValueError, OSError, EOFError, KeyError),
                    msg=member,
                ):
                    self.verify(name, member, bytes(data))

    def test_a_damaged_l4_archive(self):
        """One other byte in the packed file, a short file, and files of the T4."""
        name, other = "xla-sorts-main-l4", "xla-sorts-main-t4"
        what = study.SESSIONS[name]
        packed = (study.EVIDENCE / f"{name}.tar.gz").read_bytes()
        study.verify(*what, study.unpack(packed))
        broken = (OSError, EOFError, zlib.error, study.Refused)
        for at in range(10, len(packed), len(packed) // 9):
            data = bytearray(packed)
            data[at] ^= 1
            with self.assertRaises(broken, msg=str(at)):
                study.verify(*what, study.unpack(bytes(data)))
        with self.assertRaises(broken):
            study.unpack(packed[:-9])
        for member, data in self.files[other].items():
            if data == self.files[name][member]:
                continue  # both cards ran the same programs
            with self.assertRaises((study.Refused, KeyError), msg=member):
                self.verify(name, member, data)
            files = {k: v for k, v in self.files[name].items() if k != member}
            with self.assertRaisesRegex(study.Refused, "other files"):
                study.verify(*what, files)
        for card, files in (("t4", name), ("l4", other)):
            with self.assertRaisesRegex(study.Refused, "another card"):
                study.verify("main", card, what[2], self.files[files])

    def test_a_transpose_by_hand_follows_the_table(self):
        """On the L4 it sorts by radix exactly where the patch changes the shape."""
        arms = self.opened["xla-sorts-main-l4"]["arms"]
        paths = {(case, size, arm): path for _, case, size, arm, _, path in arms}
        shapes = {at[:2] for at in paths if at[2] == "T"}
        self.assertEqual(len(shapes), 19)
        for at in shapes:
            want = [1, 0] if (*at, "P") in paths else [0, 1]
            self.assertEqual(paths[*at, "T"], want, at)

    def test_every_line_of_the_log_counts(self):
        for name, (kind, *_) in study.SESSIONS.items():
            text = self.files[name]["run.txt"].decode()
            lines = [
                line
                for line in text.splitlines()
                if re.search(r"^file | radix \d+ sort \d+| rounds, ms ", line)
            ]
            self.assertEqual(
                len(lines),
                2 + len(self.opened[name]["arms"]) + len(list(self.cases(name))),
            )
            for line in lines:
                files, arms, medians = study.parse_log(kind, text.replace(line, ""))
                if line.startswith("file "):
                    self.assertEqual(len(files), 1)
                    continue
                session = self.opened[name] | {"log": (arms, medians)}
                with self.assertRaises((study.Refused, KeyError), msg=line):
                    study.judge(session, self.results[name])

    def test_no_local_path(self):
        for name in study.SESSIONS:
            with self.assertRaisesRegex(study.Refused, "holds /home/"):
                self.verify(name, "go.sh", b"cd /home/someone\n")

    def test_a_loss_is_named(self):
        for card, lost in study.LOSSES.items():
            samples = copy.deepcopy(self.found[f"xla-sorts-main-{card}"])
            self.assertEqual(study.losses(samples), lost)
            at = "grad", "22", "P"
            samples[at] = [5 * t for t in samples[at]]
            self.assertEqual(study.losses(samples), lost | {("grad", "22")})

    def test_ratio(self):
        samples = {("c", "1", "M"): [6, 4, 5], ("c", "1", "P"): [2, 9, 2]}
        self.assertAlmostEqual(study.ratio(samples, "c", "1", "M", "P"), 2.5)
        self.assertIsNone(study.ratio(samples, "c", "1", "M", "F"))

    def test_the_document_has_the_computed_tables(self):
        tables = study.tables(self.found)
        text = "\n\n".join(["# Title", *tables.values(), "It is 4.91 times faster."])
        study.check_document(text, self.found)
        text += " Or 4.12 and 2.52 to 9.38 times."
        study.check_document(text, self.found)
        for old, new in (
            ("| 4.91 |", "| 4.92 |"),
            ("4.91 times", "4.92 times"),
            ("Or 4.12", "Or 4.13"),
            ("| 4.12 |", "| 4.13 |"),
        ):
            self.assertIn(old, text)
            with self.assertRaises(study.Refused):
                study.check_document(text.replace(old, new), self.found)

    def test_paths_are_counted_in_hlo(self):
        text = (
            '  %a = (s32[4], u8[1]) custom-call(%x), custom_call_target="xla.cub_sort"\n'
            "  ROOT %b = s32[4]{0} sort(%x), dimensions={0}, to_apply=%c\n"
        )
        self.assertEqual(study.path_of(text), [1, 1])


class Checks(unittest.TestCase):
    def setUp(self):
        self.record, self.sources = study.recorded()

    def refused(self, why):
        with self.assertRaisesRegex(study.Refused, why):
            study.judge_checks(self.record, self.sources)

    def test_the_record(self):
        study.judge_checks(self.record, self.sources)

    def test_a_changed_source(self):
        for name in self.sources:
            old = self.sources[name]
            self.sources[name] = "0" * 64
            self.refused("other files")
            self.sources[name] = old

    def test_a_wrong_row(self):
        for name, value in {
            "driver": 0,
            "control": 0,
            "decline": 0,
            "words": "different",
            "arms": "other",
            "ordinary": 0,
        }.items():
            for row in self.record[name]:
                old = row[-1]
                row[-1] = value
                with self.assertRaises(study.Refused, msg=f"{name} {row}"):
                    study.judge_checks(self.record, self.sources)
                row[-1] = old
        self.record["jax"]["rows"][-1][1] = 0
        self.refused("the patch for JAX")

    def test_a_missed_defect(self):
        for name in list(self.record["defects"]):
            old = self.record["defects"][name]
            self.record["defects"][name] = [0, 0]
            self.refused(f"{name} was not caught")
            self.record["defects"][name] = old
        self.record["defects"].popitem()
        self.refused("other defects")

    def test_a_missing_part(self):
        for name in ("driver", "control", "decline", "ordinary", "arms"):
            old = self.record[name]
            self.record[name] = []
            with self.assertRaises(study.Refused, msg=name):
                study.judge_checks(self.record, self.sources)
            self.record[name] = old
        for row in list(self.record["arms"]):
            self.record["arms"].remove(row)
            self.refused("an arm twice or missing")
            self.record["arms"].append(self.record["arms"][0])
            self.refused("other arms than planned")
            self.record["arms"][-1] = row
        self.record["words"].pop()
        self.refused("two modes")


if __name__ == "__main__":
    unittest.main()
