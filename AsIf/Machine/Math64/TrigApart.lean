import AsIf.Machine.Math64.Trig

/-! The contract of `asif_m64_quarter_turns` for a machine that returns its two numbers of 32 bits
in two places, as PTX does. The CPUs return them in one register: `quarter_turns`. -/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_quarter_turns(cosine, u)` with the results `hi`, `lo`, `j` and `q`. -/
def quarter_turns_apart (c : Call) : Callee where
  call := c
  pre := (quarter_turns c).pre
  f
    | 0, [s, u] => (asif_m64_quarter_turns (lo s) u).r.hi
    | 1, [s, u] => (asif_m64_quarter_turns (lo s) u).r.lo
    | 2, [s, u] => up (asif_m64_quarter_turns (lo s) u).j
    | 3, [s, u] => up (asif_m64_quarter_turns (lo s) u).q
    | _, _ => 0#64

end AsIf.Machine.Math64
