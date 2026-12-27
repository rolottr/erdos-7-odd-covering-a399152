import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Basic definitions and CRT decomposition for Erdős Problem #7

Defines the uncovered residue count `uncoveredCount M res` (OEIS A399152),
its minimum `minUncovered M`, the closed-form deficit `exactFormula a b c q r`
for `M = 3^a * q^b * r^c`, and the exact CRT product equivalence between
`Finset.range (3^a * q^b * r^c)` and `ZMod (3^a) × ZMod (q^b) × ZMod (r^c)`.
-/

namespace Erdos7

/-- The set of residues in `{0, …, M - 1}` left uncovered when one congruence class
`x ≡ res d [ZMOD d]` is removed for every divisor `d > 1` of `M`. -/
def uncoveredSet (M : ℕ) (res : ℕ → ℤ) : Finset ℕ :=
  (Finset.range M).filter (fun x =>
    ∀ d ∈ M.divisors, 1 < d → ¬((x : ℤ) ≡ res d [ZMOD (d : ℤ)]))

/-- Number of residues modulo `M` left uncovered by `res`. -/
def uncoveredCount (M : ℕ) (res : ℕ → ℤ) : ℕ :=
  (uncoveredSet M res).card

/-- The minimum number of uncovered residues modulo `M` over all residue assignments
(OEIS A399152 for odd `M`). -/
noncomputable def minUncovered (M : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ res : ℕ → ℤ, uncoveredCount M res = k}

/-- Quadratic coefficient `C_a` in the exact deficit formula for `3^a * q^b * r^c`. -/
def coeffC : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | a => (17 * 3 ^ (a - 2) - 1) / 2

/-- Geometric sum `∑_{i=0}^{e-1} p^i = (p^e - 1) / (p - 1)`. -/
def geomSum (p e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range e, p ^ i

/-- Signed integer version of the exact uncovered deficit `U(a, b, c, q, r)` for
`M = 3^a * q^b * r^c`. -/
def exactFormulaZ (a b c q r : ℕ) : ℤ :=
  (((3 ^ a + 1) / 2 : ℕ) : ℤ) * (q ^ b : ℤ) * (r ^ c : ℤ)
    - (3 ^ a : ℤ) * (q ^ b : ℤ) * (geomSum r c : ℤ)
    - (3 ^ a : ℤ) * (geomSum q b : ℤ) * (r ^ c : ℤ)
    + (coeffC a : ℤ) * (geomSum q b : ℤ) * (geomSum r c : ℤ)

/-- Natural-number version of the exact uncovered deficit `U(a, b, c, q, r)`. -/
def exactFormula (a b c q r : ℕ) : ℕ :=
  (exactFormulaZ a b c q r).toNat

/-! ### Elementary arithmetic lemmas -/

lemma three_pow_odd (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => decide
  | succ k ih => omega

lemma two_mul_half_three_pow_add_one (a : ℕ) : 2 * ((3 ^ a + 1) / 2) = 3 ^ a + 1 := by
  have h := three_pow_odd a
  omega

lemma two_mul_half_three_pow_sub_one (a : ℕ) : 2 * ((3 ^ a - 1) / 2) = 3 ^ a - 1 := by
  have h := three_pow_odd a
  have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
  omega

lemma two_mul_coeffC_ge3 {a : ℕ} (ha : 3 ≤ a) :
    2 * coeffC a = 17 * 3 ^ (a - 2) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
  have hsub : k + 3 - 2 = k + 1 := by omega
  simp only [coeffC, hsub]
  have hodd : 3 ^ (k + 1) % 2 = 1 := three_pow_odd (k + 1)
  have h1 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by decide)
  omega

lemma geomSum_mul_sub_one (p e : ℕ) (hp : 1 ≤ p) :
    geomSum p e * (p - 1) = p ^ e - 1 := by
  induction e with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Finset.sum_range_succ] at ih ⊢
    rw [add_mul, ih]
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have h2 : p ^ k ≤ p ^ k * p := Nat.le_mul_of_pos_right _ (by omega)
    zify [hp, h1, h2, Nat.one_le_pow (k + 1) p (by omega)]
    ring

lemma geomSum_eq_div (p e : ℕ) (hp : 1 < p) :
    geomSum p e = (p ^ e - 1) / (p - 1) := by
  have h := geomSum_mul_sub_one p e (by omega)
  have hpos : 0 < p - 1 := by omega
  exact Nat.eq_div_of_mul_eq_left hpos.ne' h

lemma geomSum_pos {p e : ℕ} (he : 1 ≤ e) : 0 < geomSum p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [geomSum, Finset.sum_range_succ', pow_zero]
  omega

lemma geomSum_lt_div {p e : ℕ} (hp : 2 ≤ p) :
    (p - 1) * geomSum p e < p ^ e := by
  have h := geomSum_mul_sub_one p e (by omega)
  have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
  rw [mul_comm]
  omega

lemma geomSum_rat_lt {p e : ℕ} (hp : 2 ≤ p) :
    (geomSum p e : ℚ) / (p ^ e : ℚ) < 1 / ((p - 1 : ℕ) : ℚ) := by
  have hpe : (0 : ℚ) < (p ^ e : ℚ) := by positivity
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    have : 0 < p - 1 := by omega
    exact_mod_cast this
  rw [div_lt_div_iff₀ hpe hp1, one_mul]
  exact_mod_cast (by simpa [mul_comm] using geomSum_lt_div (e := e) hp)

lemma geomSum_rat_pos {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) :
    (0 : ℚ) < (geomSum p e : ℚ) / (p ^ e : ℚ) := by
  have h1 : 0 < geomSum p e := geomSum_pos he
  have h2 : 0 < p ^ e := Nat.pow_pos (by omega)
  positivity

lemma geomSum_rat_le_quarter {p e : ℕ} (hp : 5 ≤ p) :
    (geomSum p e : ℚ) / (p ^ e : ℚ) ≤ 1 / 4 := by
  have hlt := geomSum_rat_lt (p := p) (e := e) (by omega)
  have h4 : (4 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by
    have : 4 ≤ p - 1 := by omega
    exact_mod_cast this
  have hdiv : (1 : ℚ) / ((p - 1 : ℕ) : ℚ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) h4
  linarith

lemma geomSum_rat_le_sixth {p e : ℕ} (hp : 7 ≤ p) :
    (geomSum p e : ℚ) / (p ^ e : ℚ) ≤ 1 / 6 := by
  have hlt := geomSum_rat_lt (p := p) (e := e) (by omega)
  have h6 : (6 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by
    have : 6 ≤ p - 1 := by omega
    exact_mod_cast this
  have hdiv : (1 : ℚ) / ((p - 1 : ℕ) : ℚ) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) h6
  linarith

lemma geomSum_rat_eq_sum_inv (p e : ℕ) (hp : 1 ≤ p) :
    (geomSum p e : ℚ) / (p ^ e : ℚ) = ∑ j ∈ Finset.Icc 1 e, (1 : ℚ) / (p ^ j : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hsum : (geomSum p e : ℚ) = ∑ j ∈ Finset.Icc 1 e, (p : ℚ) ^ (e - j) := by
    simp only [geomSum, Nat.cast_sum, Nat.cast_pow]
    refine Finset.sum_bij (fun i _ => e - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro i1 hi1 i2 hi2 h
      simp only [Finset.mem_range] at hi1 hi2
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨e - j, by simp [Finset.mem_range]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      congr 1; omega
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hsplit : (p : ℚ) ^ e = (p : ℚ) ^ (e - j) * (p : ℚ) ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0)]

lemma coeffC_cast_ge3 {a : ℕ} (ha : 3 ≤ a) :
    (coeffC a : ℚ) = (17 * (3 : ℚ) ^ (a - 2) - 1) / 2 := by
  have h := two_mul_coeffC_ge3 ha
  have h1 : 1 ≤ 17 * 3 ^ (a - 2) := by
    have : 1 ≤ 3 ^ (a - 2) := Nat.one_le_pow _ 3 (by decide)
    omega
  have hq : (2 : ℚ) * (coeffC a : ℚ) = 17 * (3 : ℚ) ^ (a - 2) - 1 := by
    have h' : ((2 * coeffC a : ℕ) : ℚ) = ((17 * 3 ^ (a - 2) - 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub h1] at h'
    push_cast at h'
    exact h'
  linarith

lemma exactFormulaZ_cast_rat (a b c q r : ℕ) :
    (exactFormulaZ a b c q r : ℚ) =
      (((3 ^ a + 1 : ℚ) / 2) * (q : ℚ) ^ b * (r : ℚ) ^ c
        - (3 : ℚ) ^ a * (q : ℚ) ^ b * (geomSum r c : ℚ)
        - (3 : ℚ) ^ a * (geomSum q b : ℚ) * (r : ℚ) ^ c
        + (coeffC a : ℚ) * (geomSum q b : ℚ) * (geomSum r c : ℚ)) := by
  unfold exactFormulaZ
  have hhalf : (((3 ^ a + 1) / 2 : ℕ) : ℚ) = ((3 : ℚ) ^ a + 1) / 2 := by
    have h := two_mul_half_three_pow_add_one a
    have hq : (2 : ℚ) * (((3 ^ a + 1) / 2 : ℕ) : ℚ) = (3 : ℚ) ^ a + 1 := by
      have h' : ((2 * ((3 ^ a + 1) / 2) : ℕ) : ℚ) = ((3 ^ a + 1 : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h'
      exact h'
    linarith
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat]
  rw [hhalf]

lemma exactFormulaZ_density_bound {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq : 5 ≤ q) (hr : 5 ≤ r) (hqr : q ≠ r)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r) :
    (53 : ℚ) * ((3 ^ a * q ^ b * r ^ c : ℕ) : ℚ) < 432 * (exactFormulaZ a b c q r : ℚ) := by
  have hq0 : (0 : ℚ) < (q : ℚ) ^ b := by positivity
  have hr0 : (0 : ℚ) < (r : ℚ) ^ c := by positivity
  have h3a0 : (0 : ℚ) < (3 : ℚ) ^ a := by positivity
  set Xq : ℚ := (geomSum q b : ℚ) / (q : ℚ) ^ b
  set Xr : ℚ := (geomSum r c : ℚ) / (r : ℚ) ^ c
  have hXq_pos : 0 < Xq := by
    simpa [Xq, Nat.cast_pow] using geomSum_rat_pos (p := q) (e := b) (by omega) hb
  have hXr_pos : 0 < Xr := by
    simpa [Xr, Nat.cast_pow] using geomSum_rat_pos (p := r) (e := c) (by omega) hc
  have hXq_le : Xq ≤ 1 / 4 := by
    simpa [Xq, Nat.cast_pow] using geomSum_rat_le_quarter (p := q) (e := b) hq
  have hXr_le : Xr ≤ 1 / 4 := by
    simpa [Xr, Nat.cast_pow] using geomSum_rat_le_quarter (p := r) (e := c) hr
  -- Distinct primes >= 5 implies max(q, r) >= 7, so one of Xq, Xr is <= 1/6.
  have hone_sixth : Xq ≤ 1 / 6 ∨ Xr ≤ 1 / 6 := by
    by_cases hq5 : q = 5
    · right
      have hr7 : 7 ≤ r := by
        have h6 : r ≠ 6 := by intro h; rw [h] at hr_prime; exact absurd hr_prime (by decide)
        omega
      simpa [Xr, Nat.cast_pow] using geomSum_rat_le_sixth (p := r) (e := c) hr7
    · left
      have hq7 : 7 ≤ q := by
        have h6 : q ≠ 6 := by intro h; rw [h] at hq_prime; exact absurd hq_prime (by decide)
        omega
      simpa [Xq, Nat.cast_pow] using geomSum_rat_le_sixth (p := q) (e := b) hq7
  -- Prove normalized ratio > 53 / 432
  have hnorm : (53 : ℚ) / 432 <
      (1 / 2 : ℚ) + 1 / (2 * (3 : ℚ) ^ a) - Xq - Xr + ((coeffC a : ℚ) / (3 : ℚ) ^ a) * Xq * Xr := by
    -- First show 1/2 - Xq - Xr + (17/18)*Xq*Xr >= 53/432 on [0, 1/4]x[0, 1/6] (or symmetric).
    have hbase : (53 : ℚ) / 432 ≤ (1 / 2 : ℚ) - Xq - Xr + (17 / 18 : ℚ) * Xq * Xr := by
      rcases hone_sixth with hq6 | hr6
      · -- (1/6 - Xq) >= 0 and (1/4 - Xr) >= 0
        have : (1 / 2 : ℚ) - Xq - Xr + (17 / 18 : ℚ) * Xq * Xr - 53 / 432 =
            (1 / 6 - Xq) * (1 - 17 / 18 * Xr) + (1 / 4 - Xr) * (1 - 17 / 18 * (1 / 6)) := by ring
        nlinarith
      · have : (1 / 2 : ℚ) - Xq - Xr + (17 / 18 : ℚ) * Xq * Xr - 53 / 432 =
            (1 / 4 - Xq) * (1 - 17 / 18 * Xr) + (1 / 6 - Xr) * (1 - 17 / 18 * (1 / 4)) := by ring
        nlinarith
    -- Now compare 1/(2*3^a) + (coeffC a / 3^a - 17/18) * Xq * Xr > 0
    have hdiff : (0 : ℚ) < 1 / (2 * (3 : ℚ) ^ a) + ((coeffC a : ℚ) / (3 : ℚ) ^ a - 17 / 18) * Xq * Xr := by
      by_cases ha1 : a = 1
      · subst ha1
        simp only [coeffC, pow_one]
        nlinarith
      · by_cases ha2 : a = 2
        · subst ha2
          simp only [coeffC]
          norm_num
          nlinarith
        · have ha3 : 3 ≤ a := by omega
          rw [coeffC_cast_ge3 ha3]
          have hpow : (3 : ℚ) ^ a = 9 * (3 : ℚ) ^ (a - 2) := by
            have : a = (a - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          have h3pos : (0 : ℚ) < (3 : ℚ) ^ (a - 2) := by positivity
          have hsimpl :
              1 / (2 * (3 : ℚ) ^ a) +
                (((17 * (3 : ℚ) ^ (a - 2) - 1) / 2) / (3 : ℚ) ^ a - 17 / 18) * Xq * Xr =
              (1 - Xq * Xr) / (2 * (3 : ℚ) ^ a) := by
            rw [hpow]
            field_simp
            ring
          rw [hsimpl]
          apply div_pos
          · nlinarith
          · positivity
    linarith
  -- Multiply hnorm by 432 * 3^a * q^b * r^c
  have hmul : (53 : ℚ) * ((3 : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ c) <
      432 * (((3 : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ c) *
        ((1 / 2 : ℚ) + 1 / (2 * (3 : ℚ) ^ a) - Xq - Xr + ((coeffC a : ℚ) / (3 : ℚ) ^ a) * Xq * Xr)) := by
    have hpos : (0 : ℚ) < (3 : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ c := by positivity
    nlinarith
  have heq : ((3 : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ c) *
      ((1 / 2 : ℚ) + 1 / (2 * (3 : ℚ) ^ a) - Xq - Xr + ((coeffC a : ℚ) / (3 : ℚ) ^ a) * Xq * Xr) =
      (exactFormulaZ a b c q r : ℚ) := by
    rw [exactFormulaZ_cast_rat]
    simp only [Xq, Xr]
    field_simp
    ring
  rw [heq] at hmul
  push_cast
  exact hmul

lemma exactFormula_cast {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq : 5 ≤ q) (hr : 5 ≤ r) (hqr : q ≠ r)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r) :
    (exactFormula a b c q r : ℤ) = exactFormulaZ a b c q r := by
  have h := exactFormulaZ_density_bound ha hb hc hq hr hqr hq_prime hr_prime
  have hpos : (0 : ℚ) < (exactFormulaZ a b c q r : ℚ) := by
    have hm : (0 : ℚ) < ((3 ^ a * q ^ b * r ^ c : ℕ) : ℚ) := by
      have : 0 < 3 ^ a * q ^ b * r ^ c := by positivity
      exact_mod_cast this
    linarith
  have hnonneg : (0 : ℤ) ≤ exactFormulaZ a b c q r := by
    exact_mod_cast hpos.le
  exact Int.toNat_of_nonneg hnonneg

/-! ### Divisors of `3^a * q^b * r^c` and CRT product equivalence -/

lemma coprime_three_of_prime_ge5 {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) : Nat.Coprime 3 p := by
  exact (Nat.coprime_primes (by decide) hp).mpr (by omega)

lemma mem_divisors_three_pow_mul_iff {a b c q r d : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    d ∈ (3 ^ a * q ^ b * r ^ c).divisors ↔
      ∃ i ≤ a, ∃ j ≤ b, ∃ k ≤ c, d = 3 ^ i * q ^ j * r ^ k := by
  have hMpos : 3 ^ a * q ^ b * r ^ c ≠ 0 := by positivity
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, _⟩
    have hc3q : Nat.Coprime (3 ^ a) (q ^ b) :=
      (coprime_three_of_prime_ge5 hq_prime hq5).pow a b
    have hc3r : Nat.Coprime (3 ^ a) (r ^ c) :=
      (coprime_three_of_prime_ge5 hr_prime hr5).pow a c
    have hcqr : Nat.Coprime (q ^ b) (r ^ c) :=
      ((Nat.coprime_primes hq_prime hr_prime).mpr hqr).pow b c
    have hc1 : Nat.Coprime (3 ^ a * q ^ b) (r ^ c) := hc3r.mul_left hcqr
    obtain ⟨d12, d3, hd12, hd3, rfl⟩ := Nat.dvd_mul.mp hdvd
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd12
    rw [Nat.dvd_prime_pow (by decide : Nat.Prime 3)] at hd1
    rw [Nat.dvd_prime_pow hq_prime] at hd2
    rw [Nat.dvd_prime_pow hr_prime] at hd3
    rcases hd1 with ⟨i, hi, rfl⟩
    rcases hd2 with ⟨j, hj, rfl⟩
    rcases hd3 with ⟨k, hk, rfl⟩
    exact ⟨i, hi, j, hj, k, hk, rfl⟩
  · rintro ⟨i, hi, j, hj, k, hk, rfl⟩
    refine ⟨?_, hMpos⟩
    exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 hi) (Nat.pow_dvd_pow q hj))
      (Nat.pow_dvd_pow r hk)

/-- The CRT equivalence `ZMod (m1 * m2 * m3) ≃ ZMod m1 × ZMod m2 × ZMod m3` for pairwise coprime moduli. -/
def crtEquiv3 {m1 m2 m3 : ℕ}
    (h12 : Nat.Coprime m1 m2) (h13 : Nat.Coprime m1 m3) (h23 : Nat.Coprime m2 m3) :
    ZMod (m1 * m2 * m3) ≃ ZMod m1 × ZMod m2 × ZMod m3 :=
  (ZMod.chineseRemainder (h13.mul_left h23)).toEquiv.trans
    (Equiv.prodCongr (ZMod.chineseRemainder h12).toEquiv (Equiv.refl _)) |>.trans
    (Equiv.prodAssoc _ _ _)

lemma crtEquiv3_apply {m1 m2 m3 : ℕ}
    (h12 : Nat.Coprime m1 m2) (h13 : Nat.Coprime m1 m3) (h23 : Nat.Coprime m2 m3)
    (x : ℤ) :
    crtEquiv3 h12 h13 h23 (x : ZMod (m1 * m2 * m3)) =
      ((x : ZMod m1), (x : ZMod m2), (x : ZMod m3)) := by
  simp [crtEquiv3, ZMod.chineseRemainder]

/-- Characterization of `(x : ℤ) ≡ r [ZMOD (d1 * d2 * d3)]` in terms of its three CRT factors. -/
lemma int_modEq_mul3_iff {d1 d2 d3 : ℕ}
    (h12 : Nat.Coprime d1 d2) (h13 : Nat.Coprime d1 d3) (h23 : Nat.Coprime d2 d3)
    (x r : ℤ) :
    x ≡ r [ZMOD ((d1 * d2 * d3 : ℕ) : ℤ)] ↔
      x ≡ r [ZMOD (d1 : ℤ)] ∧ x ≡ r [ZMOD (d2 : ℤ)] ∧ x ≡ r [ZMOD (d3 : ℤ)] := by
  have h12_3 : Nat.Coprime (d1 * d2) d3 := h13.mul_left h23
  rw [Nat.cast_mul, Nat.cast_mul]
  rw [← Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast h12_3)]
  rw [← Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast h12)]
  tauto

/-- Checking `x ≡ r [ZMOD d]` on a `ZMod m` lift when `d ∣ m`. -/
lemma zmod_cast_eq_iff_modEq {d m : ℕ} (hdm : d ∣ m) (x r : ℤ) :
    (ZMod.castHom hdm (ZMod d) (x : ZMod m)) = (r : ZMod d) ↔ x ≡ r [ZMOD (d : ℤ)] := by
  rw [map_intCast, ZMod.intCast_eq_intCast_iff]

/-- Congruence modulo `d` depends only on the residue class in `ZMod m` when `d ∣ m`. -/
def hitsClass {d m : ℕ} (hdm : d ∣ m) (r : ℤ) (x : ZMod m) : Prop :=
  ZMod.castHom hdm (ZMod d) x = (r : ZMod d)

instance {d m : ℕ} (hdm : d ∣ m) (r : ℤ) (x : ZMod m) : Decidable (hitsClass hdm r x) :=
  inferInstanceAs (Decidable (_ = _))

lemma card_filter_hitsClass {d m : ℕ} [NeZero m] [NeZero d] (hdm : d ∣ m) (r : ℤ) :
    (Finset.univ.filter (fun x : ZMod m => hitsClass hdm r x)).card = m / d := by
  -- Use ZMod.castHom_surjective and fibers of a ring homomorphism of finite additive groups!
  have hsurj : Function.Surjective (ZMod.castHom hdm (ZMod d)) :=
    ZMod.ringHom_surjective (ZMod.castHom hdm (ZMod d))
  have hcard : ∀ y : ZMod d,
      (Finset.univ.filter (fun x : ZMod m => ZMod.castHom hdm (ZMod d) x = y)).card =
        (Finset.univ.filter (fun x : ZMod m => ZMod.castHom hdm (ZMod d) x = 0)).card := by
    intro y
    obtain ⟨x0, rfl⟩ := hsurj y
    refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, sub_self]
    · intro x1 _ x2 _ h
      exact sub_left_inj.mp h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z + x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      rw [map_add, hz, zero_add]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := ZMod.castHom hdm (ZMod d)) (s := (Finset.univ : Finset (ZMod m)))
    (t := (Finset.univ : Finset (ZMod d))) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, ZMod.card] at hsum
  have hconst : ∑ y : ZMod d,
      (Finset.univ.filter (fun x : ZMod m => ZMod.castHom hdm (ZMod d) x = y)).card =
      d * (Finset.univ.filter (fun x : ZMod m => hitsClass hdm r x)).card := by
    calc ∑ y : ZMod d, (Finset.univ.filter (fun x : ZMod m => ZMod.castHom hdm (ZMod d) x = y)).card
        = ∑ _y : ZMod d, (Finset.univ.filter (fun x : ZMod m => hitsClass hdm r x)).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hcard y, ← hcard (r : ZMod d)]
          rfl
      _ = d * (Finset.univ.filter (fun x : ZMod m => hitsClass hdm r x)).card := by
          simp [ZMod.card]
  rw [hconst] at hsum
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  exact Nat.eq_div_of_mul_eq_right hdpos.ne' hsum.symm

/-- `hitsClass` at exponent `0` (modulus `p^0 = 1`) is always true. -/
lemma hitsClass_pow_zero {p e : ℕ} (r0 : ℤ) (x : ZMod (p ^ e)) :
    hitsClass (Nat.pow_dvd_pow p (Nat.zero_le e)) r0 x := by
  unfold hitsClass
  haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

lemma sum_three_pow_tail (a s : ℕ) (hs : s ≤ a) :
    ∑ i ∈ Finset.Icc (s + 1) a, 3 ^ (a - i) = (3 ^ (a - s) - 1) / 2 := by
  have hgeom : ∑ i ∈ Finset.Icc (s + 1) a, 3 ^ (a - i) = geomSum 3 (a - s) := by
    unfold geomSum
    refine Finset.sum_bij (fun i _ => a - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨a - k, by simp [Finset.mem_Icc]; omega, by omega⟩
    · intro i _; rfl
  rw [hgeom, geomSum_eq_div 3 (a - s) (by decide)]

lemma sum_three_pow_tail_rat (a s : ℕ) (hs : s ≤ a) :
    ∑ i ∈ Finset.Icc (s + 1) a, ((3 ^ (a - i) : ℕ) : ℚ) = ((3 : ℚ) ^ (a - s) - 1) / 2 := by
  rw [← Nat.cast_sum, sum_three_pow_tail a s hs]
  have h2 := two_mul_half_three_pow_sub_one (a - s)
  have h1 : 1 ≤ 3 ^ (a - s) := Nat.one_le_pow _ 3 (by decide)
  have hq : ((2 * ((3 ^ (a - s) - 1) / 2) : ℕ) : ℚ) = ((3 ^ (a - s) - 1 : ℕ) : ℚ) := by
    exact_mod_cast h2
  rw [Nat.cast_mul, Nat.cast_sub h1] at hq
  push_cast at hq
  linarith

/-- The CRT-product set of uncovered triples `(x, y, z) ∈ ZMod (3^a) × ZMod (q^b) × ZMod (r^c)`. -/
noncomputable def crtUncoveredSet (a b c q r : ℕ)
    [NeZero (3 ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)] (res : ℕ → ℤ) :
    Finset (ZMod (3 ^ a) × ZMod (q ^ b) × ZMod (r ^ c)) :=
  open scoped Classical in
  Finset.univ.filter (fun xyz =>
    ∀ (i : ℕ) (hi : i ≤ a) (j : ℕ) (hj : j ≤ b) (k : ℕ) (hk : k ≤ c),
      (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) →
        ¬(hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * q ^ j * r ^ k)) xyz.1 ∧
          hitsClass (Nat.pow_dvd_pow q hj) (res (3 ^ i * q ^ j * r ^ k)) xyz.2.1 ∧
          hitsClass (Nat.pow_dvd_pow r hk) (res (3 ^ i * q ^ j * r ^ k)) xyz.2.2))

@[simp]
lemma mem_crtUncoveredSet {a b c q r : ℕ}
    [NeZero (3 ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)] {res : ℕ → ℤ}
    {xyz : ZMod (3 ^ a) × ZMod (q ^ b) × ZMod (r ^ c)} :
    xyz ∈ crtUncoveredSet a b c q r res ↔
      ∀ (i : ℕ) (hi : i ≤ a) (j : ℕ) (hj : j ≤ b) (k : ℕ) (hk : k ≤ c),
        (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) →
          ¬(hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * q ^ j * r ^ k)) xyz.1 ∧
            hitsClass (Nat.pow_dvd_pow q hj) (res (3 ^ i * q ^ j * r ^ k)) xyz.2.1 ∧
            hitsClass (Nat.pow_dvd_pow r hk) (res (3 ^ i * q ^ j * r ^ k)) xyz.2.2) := by
  unfold crtUncoveredSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Rewriting `uncoveredCount (3^a * q^b * r^c) res` as a count over the CRT product
`ZMod (3^a) × ZMod (q^b) × ZMod (r^c)`. -/
theorem uncoveredCount_eq_card_crt {a b c q r : ℕ}
    [NeZero (3 ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (res : ℕ → ℤ) :
    uncoveredCount (3 ^ a * q ^ b * r ^ c) res =
      (crtUncoveredSet a b c q r res).card := by
  classical
  unfold crtUncoveredSet
  set m1 := 3 ^ a
  set m2 := q ^ b
  set m3 := r ^ c
  set M := m1 * m2 * m3
  have hMpos : 0 < M := by positivity
  have : NeZero M := ⟨hMpos.ne'⟩
  have h12 : Nat.Coprime m1 m2 := (coprime_three_of_prime_ge5 hq_prime hq5).pow a b
  have h13 : Nat.Coprime m1 m3 := (coprime_three_of_prime_ge5 hr_prime hr5).pow a c
  have h23 : Nat.Coprime m2 m3 := ((Nat.coprime_primes hq_prime hr_prime).mpr hqr).pow b c
  let e : ZMod M ≃ ZMod m1 × ZMod m2 × ZMod m3 := crtEquiv3 h12 h13 h23
  -- Bijection between uncoveredSet M res and the filtered CRT product
  unfold uncoveredCount uncoveredSet
  refine Finset.card_bij (fun x _ => e (x : ZMod M)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hx ⊢
    intro i hi j hj k hk hne
    have hd_mem : 3 ^ i * q ^ j * r ^ k ∈ M.divisors :=
      (mem_divisors_three_pow_mul_iff hq_prime hr_prime hq5 hr5 hqr).mpr ⟨i, hi, j, hj, k, hk, rfl⟩
    have hd_gt1 : 1 < 3 ^ i * q ^ j * r ^ k := by
      rcases hne with hi0 | hj0 | hk0
      · have h3i : 3 ≤ 3 ^ i := by
          calc 3 = 3 ^ 1 := by ring
            _ ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hqb : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
        have hrc : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
        have := Nat.mul_le_mul (Nat.mul_le_mul h3i hqb) hrc
        omega
      · have hqj : 5 ≤ q ^ j := by
          calc 5 ≤ q := hq5
            _ = q ^ 1 := by ring
            _ ≤ q ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have h3a : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by decide)
        have hrc : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
        have := Nat.mul_le_mul (Nat.mul_le_mul h3a hqj) hrc
        omega
      · have hrk : 5 ≤ r ^ k := by
          calc 5 ≤ r := hr5
            _ = r ^ 1 := by ring
            _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h3a : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by decide)
        have hqb : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
        have := Nat.mul_le_mul (Nat.mul_le_mul h3a hqb) hrk
        omega
    have hnot := hx.2 (3 ^ i * q ^ j * r ^ k) hd_mem hd_gt1
    have heval : e (x : ZMod M) = (((x : ℤ) : ZMod m1), ((x : ℤ) : ZMod m2), ((x : ℤ) : ZMod m3)) := by
      simpa using crtEquiv3_apply h12 h13 h23 (x : ℤ)
    rw [heval]
    simp only [hitsClass]
    rw [zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow 3 hi),
      zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow q hj),
      zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow r hk)]
    have hc12 : Nat.Coprime (3 ^ i) (q ^ j) := (coprime_three_of_prime_ge5 hq_prime hq5).pow i j
    have hc13 : Nat.Coprime (3 ^ i) (r ^ k) := (coprime_three_of_prime_ge5 hr_prime hr5).pow i k
    have hc23 : Nat.Coprime (q ^ j) (r ^ k) := ((Nat.coprime_primes hq_prime hr_prime).mpr hqr).pow j k
    rw [← int_modEq_mul3_iff hc12 hc13 hc23]
    exact hnot
  · intro x1 hx1 x2 hx2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
    have hEq : (x1 : ZMod M) = (x2 : ZMod M) := e.injective h
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hx1.1, ZMod.val_natCast_of_lt hx2.1] at hval
    exact hval
  · intro xyz hxyz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
    refine ⟨(e.symm xyz).val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt _, ?_⟩
      intro d hd hd1
      obtain ⟨i, hi, j, hj, k, hk, rfl⟩ :=
        (mem_divisors_three_pow_mul_iff hq_prime hr_prime hq5 hr5 hqr).mp hd
      have hne : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 := by
        by_contra hall
        push Not at hall
        rcases hall with ⟨rfl, rfl, rfl⟩
        simp at hd1
      have hnot := hxyz i hi j hj k hk hne
      let v : ℤ := ((e.symm xyz).val : ℕ)
      have heval : e (v : ZMod M) = xyz := by
        simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val, e.apply_symm_apply]
      have heval2 : e (v : ZMod M) = ((v : ZMod m1), (v : ZMod m2), (v : ZMod m3)) :=
        crtEquiv3_apply h12 h13 h23 v
      have hxyz_eq : xyz = ((v : ZMod m1), (v : ZMod m2), (v : ZMod m3)) := by
        rw [← heval, heval2]
      rw [hxyz_eq] at hnot
      simp only [hitsClass] at hnot
      rw [zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow 3 hi),
        zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow q hj),
        zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow r hk)] at hnot
      have hc12 : Nat.Coprime (3 ^ i) (q ^ j) := (coprime_three_of_prime_ge5 hq_prime hq5).pow i j
      have hc13 : Nat.Coprime (3 ^ i) (r ^ k) := (coprime_three_of_prime_ge5 hr_prime hr5).pow i k
      have hc23 : Nat.Coprime (q ^ j) (r ^ k) := ((Nat.coprime_primes hq_prime hr_prime).mpr hqr).pow j k
      rw [← int_modEq_mul3_iff hc12 hc13 hc23] at hnot
      exact hnot
    · rw [ZMod.natCast_zmod_val, e.apply_symm_apply]

end Erdos7
