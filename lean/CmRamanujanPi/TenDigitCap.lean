import Mathlib
import CmRamanujanPi.Density46

/-!
# A presentation with every constant of at most 10 digits and density 16/30 = 53.33 %

Base identity (classical, Ramanujan; not formalised): `1/π = (2√2/9) Σ (10n+1) (4n)!/((n!)^4 12^(4n))`.
With `t = 46464646` and `s = 2`:  `1/π = √8/(9t) · Σ (10t·n + t) (4n)!/((n!)^4 12^(4n))`.
Written constants: radicand 8, prefactor denominator 9t = 418181814, A = 10t = 464646460,
B = t = 46464646, base 12, structural 4.  Every constant has at most 10 digits.
-/

namespace CmRamanujanPi

def t10 : ℕ := 46464646

theorem cap10_instance :
    (cov 8 + cov (9 * t10) + cov (10 * t10) + cov t10 + cov 12 + cov 4 = 16) ∧
    (len 8 + len (9 * t10) + len (10 * t10) + len t10 + len 12 + len 4 = 30) ∧
    (∀ x ∈ [8, 9 * t10, 10 * t10, t10, 12, 4], len x ≤ 10) := by
  refine ⟨by decide, by decide, by decide⟩

/-- value preservation of the presentation: `√8/(9t) = (2√2/9)/t`. -/
theorem cap10_value (t : ℝ) : Real.sqrt 8 / (9 * t) = 2 * Real.sqrt 2 / 9 / t := by
  have h : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp

end CmRamanujanPi

#print axioms CmRamanujanPi.cap10_instance
