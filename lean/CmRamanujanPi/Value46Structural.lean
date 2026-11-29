import Mathlib

/-!
# Structural constants of the trace recurrence are never `±46`

`P_j(x) = 256 (1 - x + x^2)^3 - j x^2 (1 - x)^2` (the λ-orbit polynomial; λ(τ) is a root when
`j = j(τ)`).  If `a x^2 + b x + c` (integer coefficients, `a ≠ 0`) divides `P_j` in `ℤ[x]`, then
`a ∣ 256` and `c ∣ 256`; if moreover the factor is primitive and has complex roots
(`b^2 < 4 a c`), then `b ≠ ±46`.  Since the structural constants of the trace recurrence are
`a` (power denominator, leading coefficient), `c`, `a c`, `-b`, `2`, none of them is `±46`
(`a, c, a c` divide `256^2`, hence are `±` powers of 2).  Valid for **every** integer `j`.
-/

namespace CmRamanujanPi
open Polynomial

noncomputable def Pj (j : ℤ) : ℤ[X] := 256 * (1 - X + X ^ 2) ^ 3 - C j * X ^ 2 * (1 - X) ^ 2

theorem Pj_eval_zero (j : ℤ) : (Pj j).eval 0 = 256 := by
  simp [Pj]

/-- `P_j` is self-reciprocal of degree 6, so its leading coefficient is also 256. -/
theorem Pj_expand (j : ℤ) : Pj j = C 256 * X ^ 6 + (C (-768) * X ^ 5 + C (1536 - j) * X ^ 4 +
    C (2 * j - 1792) * X ^ 3 + C (1536 - j) * X ^ 2 + C (-768) * X + C 256) := by
  simp only [Pj, map_sub, map_neg, map_mul, C_ofNat]
  ring

theorem Pj_natDegree (j : ℤ) : (Pj j).natDegree = 6 := by
  rw [Pj_expand]
  compute_degree!

theorem Pj_leadingCoeff (j : ℤ) : (Pj j).leadingCoeff = 256 := by
  rw [leadingCoeff, Pj_natDegree, Pj_expand]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

theorem factor_coeffs_dvd_256 (j a b c : ℤ) (ha : a ≠ 0) (R : ℤ[X])
    (hfac : Pj j = (C a * X ^ 2 + C b * X + C c) * R) : a ∣ 256 ∧ c ∣ 256 := by
  constructor
  · have h := congrArg leadingCoeff hfac
    rw [leadingCoeff_mul, leadingCoeff_quadratic ha, Pj_leadingCoeff] at h
    exact ⟨R.leadingCoeff, h⟩
  · have h := congrArg (eval 0) hfac
    rw [Pj_eval_zero, eval_mul] at h
    simp at h
    exact ⟨R.eval 0, h⟩

theorem odd_dvd_256 (a : ℤ) (ha : a ∣ 256) (hodd : ¬ (2 : ℤ) ∣ a) : a = 1 ∨ a = -1 := by
  have h1 : a.natAbs ∣ 2 ^ 8 := by
    have := Int.natAbs_dvd_natAbs.mpr ha
    simpa using this
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have hk0 : k = 0 := by
    by_contra hne
    apply hodd
    have : (2 : ℕ) ∣ a.natAbs := by
      rw [hk']; exact dvd_pow_self 2 hne
    exact Int.natAbs_dvd_natAbs.mp (by simpa using this)
  rw [hk0, pow_zero] at hk'
  rcases Int.natAbs_eq a with h | h <;> [left; right] <;> omega

/-- no structural constant `b` (the middle coefficient, = `-T_1`) equals `±46`. -/
theorem middle_coeff_ne_46 (j a b c : ℤ) (ha : a ≠ 0) (R : ℤ[X])
    (hfac : Pj j = (C a * X ^ 2 + C b * X + C c) * R)
    (hprim : Int.gcd (Int.gcd a b) c = 1) (hdisc : b ^ 2 < 4 * a * c) :
    b ≠ 46 ∧ b ≠ -46 := by
  obtain ⟨hadvd, hcdvd⟩ := factor_coeffs_dvd_256 j a b c ha R hfac
  have key : ∀ b' : ℤ, (b' = 46 ∨ b' = -46) → b = b' → False := by
    intro b' hb' hb
    subst hb
    have h2b : (2 : ℤ) ∣ b := by rcases hb' with rfl | rfl <;> norm_num
    -- one of a, c is odd (primitivity)
    have hodd : ¬ (2 : ℤ) ∣ a ∨ ¬ (2 : ℤ) ∣ c := by
      by_contra hcon
      push Not at hcon
      have h1 : (2 : ℤ) ∣ (Int.gcd a b : ℤ) := Int.dvd_coe_gcd hcon.1 h2b
      have h2 : (2 : ℤ) ∣ (Int.gcd (Int.gcd a b) c : ℤ) := Int.dvd_coe_gcd h1 hcon.2
      rw [hprim] at h2
      norm_num at h2
    have hc256 : c ≤ 256 := Int.le_of_dvd (by norm_num) hcdvd
    have hcn : -256 ≤ c := by
      have := Int.le_of_dvd (by norm_num) (Int.neg_dvd.mpr hcdvd); omega
    have ha256 : a ≤ 256 := Int.le_of_dvd (by norm_num) hadvd
    have han : -256 ≤ a := by
      have := Int.le_of_dvd (by norm_num) (Int.neg_dvd.mpr hadvd); omega
    have hb2 : b ^ 2 = 2116 := by rcases hb' with rfl | rfl <;> norm_num
    rcases hodd with h | h
    · rcases odd_dvd_256 a hadvd h with rfl | rfl <;> nlinarith
    · rcases odd_dvd_256 c hcdvd h with rfl | rfl <;> nlinarith
  exact ⟨fun h => key 46 (Or.inl rfl) h, fun h => key (-46) (Or.inr rfl) h⟩

/-- the structural constants `a`, `c`, `a c` are never `±46` (they divide `256^2`). -/
theorem outer_coeffs_ne_46 (j a b c : ℤ) (ha : a ≠ 0) (R : ℤ[X])
    (hfac : Pj j = (C a * X ^ 2 + C b * X + C c) * R) :
    a ≠ 46 ∧ a ≠ -46 ∧ c ≠ 46 ∧ c ≠ -46 ∧ a * c ≠ 46 ∧ a * c ≠ -46 := by
  obtain ⟨hadvd, hcdvd⟩ := factor_coeffs_dvd_256 j a b c ha R hfac
  have hac : a * c ∣ 256 * 256 := mul_dvd_mul hadvd hcdvd
  -- 23 divides 46 but not 65536
  have n23 : ∀ x : ℤ, x ∣ 65536 → x ≠ 46 ∧ x ≠ -46 := by
    intro x hx
    constructor <;> rintro rfl <;> norm_num at hx
  have h256 : ∀ x : ℤ, x ∣ 256 → x ∣ 65536 := fun x hx => dvd_trans hx (by norm_num)
  obtain ⟨h1, h2⟩ := n23 a (h256 a hadvd)
  obtain ⟨h3, h4⟩ := n23 c (h256 c hcdvd)
  obtain ⟨h5, h6⟩ := n23 (a * c) (by simpa using hac)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- the D = -7 instance: `16 x^2 - x + 1` is such a factor (j = -3375). -/
theorem D7_factor : Pj (-3375) = (C 16 * X ^ 2 + C (-1) * X + C 1) *
    ((X ^ 2 - X + 16) * (16 * X ^ 2 - 31 * X + 16)) := by
  simp only [Pj, map_neg, map_one, C_ofNat]
  ring

/-! ## Coprime pairs and the count (normal form) -/

def is46 (x : ℤ) : Bool := x == 46 || x == -46

theorem coprime_not_both_46 (A B : ℤ) (h : Int.gcd A B = 1) : ¬ (is46 A = true ∧ is46 B = true) := by
  rintro ⟨hA, hB⟩
  simp only [is46, Bool.or_eq_true, beq_iff_eq] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> norm_num at h

/-- **Count.** In the normal form (`gcd(A,B) = 1`, `gcd(p,q) = 1`), at most two of
the variable slots `A, B, p, q` equal `±46`; together with `middle_coeff_ne_46`, `outer_coeffs_ne_46` (no structural
constant is `±46`) the total number of value-46 constants is at most 2. -/
theorem value46_count_le_two (A B p q : ℤ) (hAB : Int.gcd A B = 1) (hpq : Int.gcd p q = 1) :
    ([A, B, p, q].countP fun x => is46 x) ≤ 2 := by
  have h1 := coprime_not_both_46 A B hAB
  have h2 := coprime_not_both_46 p q hpq
  simp only [List.countP_cons, List.countP_nil]
  cases hA : is46 A <;> cases hB : is46 B <;> cases hp : is46 p <;> cases hq : is46 q <;>
    simp_all

end CmRamanujanPi

#print axioms CmRamanujanPi.middle_coeff_ne_46
#print axioms CmRamanujanPi.outer_coeffs_ne_46
#print axioms CmRamanujanPi.value46_count_le_two
