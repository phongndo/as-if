"""State a defined-word equality, or lift it to a strict scalar comparison.

Only callers that also check the signature and the operand reads may request
the second statement. The second use of x in x/(y-x) has its own source
variable z. Frozen.once supplies x for it in the defined-word proof.
"""


def statement(width, params, body, reference, proof, *, name=None, repeated=False):
    if name is None:
        return f"""example (x y : BitVec {width}) {params} :
    (
{body}) =
    {reference} := by
{proof}"""
    extra = "z" if repeated else "_"
    return f"""theorem {name} {params} :
    Observation.Frozen.Correct
      (fun (x y : BitVec {width}) =>
{body})
      (fun x y {extra} => {reference}) := by
  apply Observation.Frozen.once.mpr
  intro x y
{proof}"""
