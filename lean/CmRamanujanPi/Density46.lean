import Mathlib

/-!
# Literal-"46" density of scaled presentations of a Ramanujan-type identity

Base identity (classical; not formalised here):
`1/π = (√2/4) Σ (6n+1) binom(2n,n)^3 / (-512)^n`.

A scaled presentation writes the growing integer constants `A = 6t`, `B = t` and the
prefactor denominator `M t` (for some fixed integer `M` depending on the rationalisation);
everything else is a fixed constant.  We prove, for **every** `t` and **every** `M`,

  `3 * (cov (6t) + cov t + cov (M t)) ≤ 2 * (len (6t) + len t + len (M t)) + len M + 6`,

where `cov n` is the number of decimal digits of `n` covered by occurrences of the string
"46" and `len n` is the number of decimal digits.  Hence the literal-46 density of these
three constants is at most `2/3 + (len M + 6) / (3 * total length)`: the asymptotic
ceiling 2/3 for this base identity is a theorem.  It is sharp: the family `T j` below
attains it in the limit (`sharp`).

The proof is a transducer / max-mean-cycle certificate: an integer potential `pot` on
the states (carry of 6t, "previous digit of 6t was 6", "previous digit of t was 6") with
`2 w + pot dst ≤ 1 + pot src` on all 240 edges, checked by `decide`.  The potential was
found offline; only its check is part of the proof.

Nothing here depends on the truth of the 1/π identity itself (that is not in Mathlib).
-/

namespace CmRamanujanPi

/-- Occurrences of "46" in a least-significant-first digit list, `p` being the previous
(less significant) digit.  In the usual most-significant-first string, "46" means a `4`
immediately above a `6`, i.e. consecutive list entries `6, 4`. -/
def c46From : ℕ → List ℕ → ℕ
  | _, [] => 0
  | p, b :: l => (if (p == 6 && b == 4) = true then 1 else 0) + c46From b l

/-- number of occurrences of the substring "46" (the sentinel `0` is never `6`). -/
def count46 (l : List ℕ) : ℕ := c46From 0 l

/-- digits of `n` covered by "46" (occurrences of "46" never overlap). -/
def cov (n : ℕ) : ℕ := 2 * count46 (Nat.digits 10 n)

/-- number of decimal digits (`len 0 = 0`). -/
def len (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- schoolbook multiplication by 6 with incoming carry `c`, on lsd-first digits. -/
def run6 : ℕ → List ℕ → List ℕ
  | c, [] => Nat.digits 10 c
  | c, d :: ds => ((6 * d + c) % 10) :: run6 ((6 * d + c) / 10) ds

theorem digits_six_mul_add (t c : ℕ) :
    Nat.digits 10 (6 * t + c) = run6 c (Nat.digits 10 t) := by
  induction t using Nat.strong_induction_on generalizing c with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [run6]
    · have h1 : 0 < 6 * t + c := by omega
      rw [Nat.digits_def' (by norm_num) ht, Nat.digits_def' (by norm_num) h1, run6]
      have e1 : (6 * t + c) % 10 = (6 * (t % 10) + c) % 10 := by omega
      have e2 : (6 * t + c) / 10 = 6 * (t / 10) + (6 * (t % 10) + c) / 10 := by omega
      rw [e1, e2, ih (t / 10) (by omega)]

/-- the integer potential (certificate) on states `(carry, prev6t = 6, prevt = 6)`. -/
def potTable : List (List ℕ) :=
  [[0, 1, 1, 3], [0, 1, 0, 1], [0, 2, 1, 2], [0, 1, 0, 1], [0, 1, 1, 1], [0, 1, 0, 1]]

def pot (c : ℕ) (f6 f1 : Bool) : ℕ :=
  (potTable.getD c []).getD (2 * f6.toNat + f1.toNat) 0

/-- the finite certificate: `2 w + pot(dst) ≤ 1 + pot(src)` on every edge (240 cases). -/
theorem cert : ∀ c, c < 6 → ∀ f6 f1 : Bool, ∀ d, d < 10 →
    2 * ((if (f6 && (6 * d + c) % 10 == 4) = true then 1 else 0) +
        (if (f1 && d == 4) = true then 1 else 0)) +
      pot ((6 * d + c) / 10) ((6 * d + c) % 10 == 6) (d == 6) ≤ 1 + pot c f6 f1 := by
  decide

theorem c46From_le (p : ℕ) (l : List ℕ) : c46From p l ≤ l.length := by
  induction l generalizing p with
  | nil => simp [c46From]
  | cons b l ih =>
    simp only [c46From, List.length_cons]
    have := ih b
    split <;> omega

theorem len_digits_lt_ten (c : ℕ) (hc : c < 10) : (Nat.digits 10 c).length ≤ 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · simp
  · rw [Nat.digits_def' (by norm_num) h]
    have : c / 10 = 0 := by omega
    simp [this]

/-- the potential argument along the run, by induction on the digits of `t`. -/
theorem key (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) (c p6 p1 : ℕ) (hc : c < 6) :
    2 * (c46From p6 (run6 c ds) + c46From p1 ds) ≤
      ds.length + pot c (p6 == 6) (p1 == 6) + 2 := by
  induction ds generalizing c p6 p1 with
  | nil =>
    simp only [run6, c46From, List.length_nil]
    have h1 := c46From_le p6 (Nat.digits 10 c)
    have h2 := len_digits_lt_ten c (by omega)
    omega
  | cons d ds ih =>
    have hd0 : d < 10 := hd d (by simp)
    have ih' := ih (fun x hx => hd x (by simp [hx])) ((6 * d + c) / 10)
      ((6 * d + c) % 10) d (by omega)
    have ce := cert c hc (p6 == 6) (p1 == 6) d hd0
    simp only [run6, c46From, List.length_cons]
    omega

/-- **core inequality**: `cov (6t) + cov t ≤ len t + 2` for every natural number `t`. -/
theorem cov_six_mul_add_cov (t : ℕ) : cov (6 * t) + cov t ≤ len t + 2 := by
  have h := key (Nat.digits 10 t) (fun d hd => Nat.digits_lt_base (by norm_num) hd) 0 0 0
    (by norm_num)
  have e := digits_six_mul_add t 0
  simp only [add_zero] at e
  unfold cov len count46
  rw [e]
  have hp : pot 0 ((0 : ℕ) == 6) ((0 : ℕ) == 6) = 0 := by decide
  rw [hp] at h
  omega

theorem cov_le_len (n : ℕ) : cov n ≤ len n := by
  -- 2 * c46From p l ≤ l.length + [p = 6]
  have gen : ∀ (l : List ℕ) (p : ℕ),
      2 * c46From p l ≤ l.length + (if (p == 6) = true then 1 else 0) := by
    intro l
    induction l with
    | nil => intro p; simp [c46From]
    | cons b l ih =>
      intro p
      have := ih b
      simp only [c46From, List.length_cons]
      by_cases hp : p = 6 <;> by_cases hb : b = 4 <;> by_cases hb6 : b = 6 <;>
        simp_all <;> omega
  have := gen (Nat.digits 10 n) 0
  unfold cov len count46
  simpa using this

theorem len_mono {m n : ℕ} (h : m ≤ n) : len m ≤ len n := Nat.le_length_digits_le 10 m n h

theorem len_mul_le (M t : ℕ) : len (M * t) ≤ len M + len t := by
  unfold len
  rw [Nat.digits_length_le_iff (by norm_num), pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_base_pow_length_digits (by norm_num))
    (Nat.lt_base_pow_length_digits (by norm_num))

/-- **Theorem (2/3 ceiling for the Q = -512 base).**  For every scale `t` and every
denominator multiplier `M`, the "46"-covered digits of `6t`, `t`, `Mt` satisfy
`3·cov ≤ 2·len + len M + 6`, i.e. density ≤ 2/3 + O(1/len t). -/
theorem ceiling_two_thirds (t M : ℕ) :
    3 * (cov (6 * t) + cov t + cov (M * t)) ≤
      2 * (len (6 * t) + len t + len (M * t)) + len M + 6 := by
  have h1 := cov_six_mul_add_cov t
  have h2 := cov_le_len (M * t)
  have h3 : len t ≤ len (6 * t) := len_mono (by omega)
  have h4 := len_mul_le M t
  omega

/-- adding any fixed written constants (radicand, base, structural numbers) keeps the bound
of the same shape: each fixed constant `x` contributes at most `len x` to the error term. -/
theorem ceiling_with_fixed (t M : ℕ) (xs : List ℕ) :
    3 * (cov (6 * t) + cov t + cov (M * t) + (xs.map cov).sum) ≤
      2 * (len (6 * t) + len t + len (M * t) + (xs.map len).sum) + len M + 6 +
        (xs.map len).sum := by
  have h := ceiling_two_thirds t M
  have hx : ∀ ys : List ℕ, (ys.map cov).sum ≤ (ys.map len).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons]; have := cov_le_len y; omega
  have := hx xs
  omega

/-! ## Sharpness: an explicit family attains the ceiling 2/3 in the limit

`blk` = lsd-first digits of `464646`; `N j` = "464646" repeated `j` times; `T j = N j / 6`
(`T 1 = 77441`).
With `M = 60` (rationalisation `s = 15`, `√2/(4t) = √450/(60t)`), the written constants are
`A = 6 T = N`, `B = T`, prefactor denominator `60 T = 10 N`. -/

def blk : List ℕ := [6, 4, 6, 4, 6, 4]

def P (j : ℕ) : List ℕ := (List.replicate j blk).flatten

def N (j : ℕ) : ℕ := Nat.ofDigits 10 (P j)

def T (j : ℕ) : ℕ := N j / 6

theorem P_succ (j : ℕ) : P (j + 1) = blk ++ P j := by
  simp [P, List.replicate_succ, List.flatten_cons]

theorem P_mem (j : ℕ) : ∀ x ∈ P j, x = 4 ∨ x = 6 := by
  intro x hx
  simp only [P, List.mem_flatten, List.mem_replicate] at hx
  obtain ⟨l, ⟨_, rfl⟩, hl⟩ := hx
  simp [blk] at hl
  omega

theorem P_length (j : ℕ) : (P j).length = 6 * j := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [P_succ, List.length_append, ih]; simp [blk]; ring

theorem digits_N (j : ℕ) : Nat.digits 10 (N j) = P j := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro x hx; rcases P_mem j x hx with h | h <;> omega
  · intro h
    rcases P_mem j _ (List.getLast_mem h) with h' | h' <;> omega

theorem c46_P (j : ℕ) (p : ℕ) (hp : p ≠ 6) : c46From p (P j) = 3 * j := by
  induction j generalizing p with
  | zero => simp [P, c46From]
  | succ j ih =>
    rw [P_succ]
    simp only [blk, List.cons_append, List.nil_append, c46From]
    have := ih 4 (by norm_num)
    have hp' : (p == 6) = false := by simpa using hp
    simp [hp', this]
    ring

theorem N_succ (j : ℕ) : N (j + 1) = 464646 + 1000000 * N j := by
  simp only [N, P_succ, Nat.ofDigits_append]
  simp [blk, Nat.ofDigits]

theorem six_dvd_N (j : ℕ) : 6 ∣ N j := by
  induction j with
  | zero => simp [N, P]
  | succ j ih => rw [N_succ]; omega

theorem six_mul_T (j : ℕ) : 6 * T j = N j := Nat.mul_div_cancel' (six_dvd_N j)

theorem cov_N (j : ℕ) : cov (N j) = 6 * j := by
  unfold cov count46; rw [digits_N, c46_P j 0 (by norm_num)]; ring

theorem len_N (j : ℕ) : len (N j) = 6 * j := by
  unfold len; rw [digits_N, P_length]

theorem N_pos (j : ℕ) (hj : 0 < j) : 0 < N j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [N_succ]; omega

theorem digits_ten_mul (n : ℕ) (hn : 0 < n) : Nat.digits 10 (10 * n) = 0 :: Nat.digits 10 n := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  congr 1 <;> [omega; (congr 1; omega)]

theorem sharp (j : ℕ) (hj : 0 < j) :
    2 * (len (6 * T j) + len (T j) + len (60 * T j)) ≤
      3 * (cov (6 * T j) + cov (T j) + cov (60 * T j)) + 2 := by
  have e60 : 60 * T j = 10 * N j := by rw [← six_mul_T]; ring
  have hc60 : cov (60 * T j) = 6 * j := by
    rw [e60]; unfold cov count46; rw [digits_ten_mul _ (N_pos j hj)]
    simp only [c46From]; rw [digits_N, c46_P j 0 (by norm_num)]; simp; ring
  have hl60 : len (60 * T j) = 6 * j + 1 := by
    rw [e60]; unfold len; rw [digits_ten_mul _ (N_pos j hj), List.length_cons, digits_N, P_length]
  have hlt : len (T j) ≤ 6 * j := by
    rw [← len_N j]; apply len_mono; rw [← six_mul_T]; omega
  rw [six_mul_T, cov_N, len_N, hc60, hl60]
  omega

/-- the scale `t = T 5` with `M = 60`: the written constants `450` (radicand), `60 t`, `6 t`,
`t` and two further constants `2` have 60 of their 95 digits covered by "46". -/
theorem instance_60_of_95 :
    cov 450 + cov (60 * T 5) + cov (6 * T 5) + cov (T 5) + cov 2 + cov 2 = 60 ∧
    len 450 + len (60 * T 5) + len (6 * T 5) + len (T 5) + len 2 + len 2 = 95 := by
  refine ⟨by decide, by decide⟩

/-- the presentation is value preserving: `√450 / (60 t) = √2 / (4 t)`. -/
theorem rationalise (t : ℝ) : Real.sqrt 450 / (60 * t) = Real.sqrt 2 / (4 * t) := by
  have h : Real.sqrt 450 = 15 * Real.sqrt 2 := by
    rw [show (450 : ℝ) = 15 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp; ring

/-! ## λ-orbit polynomial for D = -7 (j = -3375): exact factorisation over ℤ -/

open Polynomial in
theorem lambda_orbit_D7 :
    (256 * (1 - X + X ^ 2) ^ 3 - C (-3375 : ℤ) * X ^ 2 * (1 - X) ^ 2 : ℤ[X]) =
      (X ^ 2 - X + 16) * (16 * X ^ 2 - 31 * X + 16) * (16 * X ^ 2 - X + 1) := by
  simp only [map_neg, C_ofNat]
  ring

end CmRamanujanPi

#print axioms CmRamanujanPi.ceiling_two_thirds
#print axioms CmRamanujanPi.sharp
#print axioms CmRamanujanPi.instance_60_of_95
#print axioms CmRamanujanPi.lambda_orbit_D7
