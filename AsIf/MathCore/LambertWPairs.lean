import AsIf.MathCore.LambertWDiv

/-! Soundness of the operations on pairs. -/

namespace AsIf.Lam
open MathCore EFT EFT.Lane Grid Alg

theorem dfAddK_sound (hu : Two ah al u) (hv : Two bh bl v) (h : dfAddK ah al bh bl f = true) :
    ∃ s e, Two s e (asif_df_add u v) ∧ f s e = true := by
  obtain ⟨s, e, p, h⟩ := twoSumK_sound hu.hi hv.hi h
  obtain ⟨t, g, q, h⟩ := twoSumK_sound hu.lo hv.lo h
  obtain ⟨l, hl, h⟩ := addK_sound p.lo q.hi h
  obtain ⟨s', l', r, h⟩ := fastK_sound p.hi hl h
  obtain ⟨m, hm, h⟩ := addK_sound r.lo q.lo h
  exact fastK_sound r.hi hm h

theorem dfAddWK_sound (hu : Two ah al u) (hb : Is y b) (h : dfAddWK ah al y f = true) :
    ∃ s e, Two s e (asif_df_add_f u b) ∧ f s e = true := by
  obtain ⟨s, e, p, h⟩ := twoSumK_sound hu.hi hb h
  obtain ⟨l, hl, h⟩ := addK_sound p.lo hu.lo h
  exact fastK_sound p.hi hl h

theorem dfMulK_sound (hu : Two ah al u) (hv : Two bh bl v) (h : dfMulK ah al bh bl f = true) :
    ∃ s e, Two s e (asif_df_mul u v) ∧ f s e = true := by
  obtain ⟨p, e, pe, h⟩ := prodK_sound hu.hi hv.hi h
  obtain ⟨l, hl, h⟩ := fmaK_sound hu.lo hv.hi pe.lo h
  obtain ⟨m, hm, h⟩ := fmaK_sound hu.hi hv.lo hl h
  exact fastK_sound pe.hi hm h

theorem dfMulWK_sound (hu : Two ah al u) (hb : Is y b) (h : dfMulWK ah al y f = true) :
    ∃ s e, Two s e (asif_df_mul_f u b) ∧ f s e = true := by
  obtain ⟨p, e, pe, h⟩ := prodK_sound hu.hi hb h
  obtain ⟨l, hl, h⟩ := fmaK_sound hu.lo hb pe.lo h
  exact fastK_sound pe.hi hl h

theorem dfNegK_sound (hu : Two ah al u) (h : dfNegK ah al f = true) :
    ∃ s e, Two s e ⟨fneg u.hi, fneg u.lo⟩ ∧ f s e = true := by
  obtain ⟨s, hs, h⟩ := negK_sound hu.hi h
  obtain ⟨e, he, h⟩ := negK_sound hu.lo h
  exact ⟨s, e, ⟨hs, he⟩, h⟩

theorem dfDivK_sound (hu : Two ah al u) (hv : Two bh bl v) (h : dfDivK ah al bh bl f = true) :
    ∃ s e, Two s e (asif_df_div u v) ∧ f s e = true := by
  obtain ⟨q1, h1, h⟩ := divK_sound hu.hi hv.hi h
  obtain ⟨_, _, p, h⟩ := dfMulWK_sound hv h1 h
  obtain ⟨_, _, p, h⟩ := dfNegK_sound p h
  obtain ⟨_, _, r1, h⟩ := dfAddK_sound hu p h
  obtain ⟨q2, h2, h⟩ := divK_sound r1.hi hv.hi h
  obtain ⟨_, _, p, h⟩ := dfMulWK_sound hv h2 h
  obtain ⟨_, _, p, h⟩ := dfNegK_sound p h
  obtain ⟨_, _, r2, h⟩ := dfAddK_sound r1 p h
  obtain ⟨q3, h3, h⟩ := divK_sound r2.hi hv.hi h
  obtain ⟨_, _, s, h⟩ := fastK_sound h1 h2 h
  exact dfAddWK_sound s h3 h

end AsIf.Lam
