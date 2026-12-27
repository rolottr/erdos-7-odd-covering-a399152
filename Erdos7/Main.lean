import Upstream.CoveringSystem
import Erdos7.Basic
import Erdos7.LowerBound
import Erdos7.UpperBound

/-!
# Main Theorems for Erdős Problem #7 (Odd Covering Systems)

Proves in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only):

1. `exact_uncovered_three_pow_mul` / `isLeast_uncovered_three_pow_mul`:
   For all positive integers `a, b, c ≥ 1` and distinct primes `q, r ≥ 5`,
     `u(3^a * q^b * r^c) = exactFormula a b c q r`
   where `u(M) = minUncovered M` is the OEIS A399152 uncovered-residue minimum.
2. `beltran_conjecture_5`:
   Resolves Conjecture 5 of EPAD submission `zuq76p` (2026-12-27):
     `u(27 * q^2 * r) = 14 * q^2 * r - 27 * q^2 - 27 * q * r - 27 * r + 25 * q + 25`.
3. `exact_uncovered_81_q2_r`:
   Resolves the open `a = 4` family of `zuq76p` §6:
     `u(81 * q^2 * r) = 41 * q^2 * r - 81 * q^2 - 81 * q * r - 81 * r + 76 * q + 76`.
4. `exact_uncovered_9_qb_r`:
   Resolves the open `9 * q^b * r` (`b ≥ 1`) family of `zuq76p` §6:
     `(u(9 * q^b * r) : ℤ) = 5 * q^b * r - 9 * q^b - (9 * r - 7) * geomSum q b`.
5. `uniform_density_lower_bound`:
   Sharp uniform density bound `53 * (3^a * q^b * r^c) < 432 * u(3^a * q^b * r^c)`
   (tight as `a, b, c → ∞` for `(q, r) = (5, 7)`).
6. `no_strict_covering_dvd_three_pow_mul` and `no_strict_covering_three_prime_support`:
   Direct corollaries stated on the vendored `FormalConjectures` `StrictCoveringSystem ℤ`
   (ruling out any strict odd covering system supported on `{3, q, r}`).
-/

namespace Erdos7

/-- `exactFormula a b c q r` is the exact least value of `uncoveredCount (3^a * q^b * r^c) res`. -/
theorem isLeast_uncovered_three_pow_mul {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    IsLeast {k : ℕ | ∃ res : ℕ → ℤ, uncoveredCount (3 ^ a * q ^ b * r ^ c) res = k}
      (exactFormula a b c q r) := by
  refine ⟨?_, ?_⟩
  · refine ⟨optRes hq_prime hr_prime hq5 hr5 hqr a, ?_⟩
    exact le_antisymm
      (upper_bound_three_pow_mul ha hb hc hq_prime hr_prime hq5 hr5 hqr)
      (lower_bound_three_pow_mul ha hb hc hq_prime hr_prime hq5 hr5 hqr _)
  · rintro k ⟨res, rfl⟩
    exact lower_bound_three_pow_mul ha hb hc hq_prime hr_prime hq5 hr5 hqr res

/-- Exact formula for OEIS A399152 on the full 5-parameter family `M = 3^a * q^b * r^c`. -/
theorem exact_uncovered_three_pow_mul {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    minUncovered (3 ^ a * q ^ b * r ^ c) = exactFormula a b c q r :=
  (isLeast_uncovered_three_pow_mul ha hb hc hq_prime hr_prime hq5 hr5 hqr).csInf_eq

/-- Resolution of Beltran's Conjecture 5 (EPAD `zuq76p`, 2026-12-27):
`u(27 q^2 r) = 14 q^2 r - 27 q^2 - 27 q r - 27 r + 25 q + 25` for distinct primes `q, r ≥ 5`. -/
theorem beltran_conjecture_5 {q r : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    (minUncovered (27 * q ^ 2 * r) : ℤ) =
      14 * (q : ℤ) ^ 2 * (r : ℤ) - 27 * (q : ℤ) ^ 2 - 27 * (q : ℤ) * (r : ℤ) -
        27 * (r : ℤ) + 25 * (q : ℤ) + 25 := by
  have hM : 27 * q ^ 2 * r = 3 ^ 3 * q ^ 2 * r ^ 1 := by ring
  rw [hM, exact_uncovered_three_pow_mul (by decide) (by decide) (by decide) hq_prime hr_prime hq5 hr5 hqr,
    exactFormula_cast (by decide) (by decide) (by decide) hq5 hr5 hqr hq_prime hr_prime]
  unfold exactFormulaZ coeffC geomSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  norm_num
  ring

/-- Resolution of the open `a = 4` family (`zuq76p` §6):
`u(81 q^2 r) = 41 q^2 r - 81 q^2 - 81 q r - 81 r + 76 q + 76` for distinct primes `q, r ≥ 5`. -/
theorem exact_uncovered_81_q2_r {q r : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    (minUncovered (81 * q ^ 2 * r) : ℤ) =
      41 * (q : ℤ) ^ 2 * (r : ℤ) - 81 * (q : ℤ) ^ 2 - 81 * (q : ℤ) * (r : ℤ) -
        81 * (r : ℤ) + 76 * (q : ℤ) + 76 := by
  have hM : 81 * q ^ 2 * r = 3 ^ 4 * q ^ 2 * r ^ 1 := by ring
  rw [hM, exact_uncovered_three_pow_mul (by decide) (by decide) (by decide) hq_prime hr_prime hq5 hr5 hqr,
    exactFormula_cast (by decide) (by decide) (by decide) hq5 hr5 hqr hq_prime hr_prime]
  unfold exactFormulaZ coeffC geomSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  norm_num
  ring

/-- Resolution of the open `9 q^b r` family (`zuq76p` §6, generalizing `b = 2` to all `b ≥ 1`):
`u(9 q^b r) = 5 q^b r - 9 q^b - (9 r - 7) * geomSum q b`. -/
theorem exact_uncovered_9_qb_r {b q r : ℕ}
    (hb : 1 ≤ b) (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    (minUncovered (9 * q ^ b * r) : ℤ) =
      5 * (q : ℤ) ^ b * (r : ℤ) - 9 * (q : ℤ) ^ b - (9 * (r : ℤ) - 7) * (geomSum q b : ℤ) := by
  have hM : 9 * q ^ b * r = 3 ^ 2 * q ^ b * r ^ 1 := by ring
  rw [hM, exact_uncovered_three_pow_mul (by decide) hb (by decide) hq_prime hr_prime hq5 hr5 hqr,
    exactFormula_cast (by decide) hb (by decide) hq5 hr5 hqr hq_prime hr_prime]
  unfold exactFormulaZ coeffC
  have hsc : geomSum r 1 = 1 := by simp [geomSum]
  rw [hsc]
  norm_num
  ring

/-- Sharp uniform positive density lower bound across the entire 5-parameter family:
`u(3^a q^b r^c) / (3^a q^b r^c) > 53 / 432` (asymptotically tight at `(q, r) = (5, 7)`). -/
theorem uniform_density_lower_bound {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    53 * (3 ^ a * q ^ b * r ^ c) < 432 * minUncovered (3 ^ a * q ^ b * r ^ c) := by
  rw [exact_uncovered_three_pow_mul ha hb hc hq_prime hr_prime hq5 hr5 hqr]
  have hq := exactFormulaZ_density_bound ha hb hc hq5 hr5 hqr hq_prime hr_prime
  have hcast := exactFormula_cast ha hb hc hq5 hr5 hqr hq_prime hr_prime
  have hq' : (53 : ℚ) * ((3 ^ a * q ^ b * r ^ c : ℕ) : ℚ) <
      432 * ((exactFormula a b c q r : ℕ) : ℚ) := by
    have : ((exactFormula a b c q r : ℕ) : ℚ) = (exactFormulaZ a b c q r : ℚ) := by
      exact_mod_cast hcast
    linarith
  exact_mod_cast hq'

/-! ### Corollaries for the Vendored `FormalConjectures` `StrictCoveringSystem ℤ` -/

/-- No `StrictCoveringSystem ℤ` (upstream `FormalConjectures` definition) can have all moduli
dividing `3^a * q^b * r^c` for any `a, b, c ≥ 1` and distinct primes `q, r ≥ 5`. -/
theorem no_strict_covering_dvd_three_pow_mul {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (C : StrictCoveringSystem ℤ)
    (hdvd : ∀ i : C.ι, C.toCoveringSystem.modulus i ∣ 3 ^ a * q ^ b * r ^ c) :
    False := by
  classical
  -- Extend C's residues to a function `res : ℕ → ℤ` using injectivity of `C.modulus`.
  have hmod_inj : Function.Injective C.toCoveringSystem.modulus := by
    intro i j hij
    apply C.injective_moduli
    rw [C.toCoveringSystem.moduli_eq_span_modulus i, C.toCoveringSystem.moduli_eq_span_modulus j, hij]
  let res : ℕ → ℤ := fun d =>
    if h : ∃ i : C.ι, C.toCoveringSystem.modulus i = d then C.residue h.choose else 0
  -- Because C covers ℤ, uncoveredCount (3^a * q^b * r^c) res = 0!
  have hzero : uncoveredCount (3 ^ a * q ^ b * r ^ c) res = 0 := by
    unfold uncoveredCount uncoveredSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    obtain ⟨i, hi⟩ := C.toCoveringSystem.exists_modEq (x : ℤ)
    have hMpos : 3 ^ a * q ^ b * r ^ c ≠ 0 := by positivity
    have hd_mem : C.toCoveringSystem.modulus i ∈ (3 ^ a * q ^ b * r ^ c).divisors :=
      Nat.mem_divisors.mpr ⟨hdvd i, hMpos⟩
    have hd_gt1 : 1 < C.toCoveringSystem.modulus i := C.toCoveringSystem.one_lt_modulus i
    have hex : ∃ j : C.ι, C.toCoveringSystem.modulus j = C.toCoveringSystem.modulus i := ⟨i, rfl⟩
    have hres_eq : res (C.toCoveringSystem.modulus i) = C.residue i := by
      simp only [res, hex, ↓reduceDIte]
      congr 1
      exact hmod_inj hex.choose_spec
    exact hx (C.toCoveringSystem.modulus i) hd_mem hd_gt1 (by rwa [hres_eq])
  -- Contradicts our positive lower bound!
  have hlb := lower_bound_three_pow_mul ha hb hc hq_prime hr_prime hq5 hr5 hqr res
  have hdens := uniform_density_lower_bound ha hb hc hq_prime hr_prime hq5 hr5 hqr
  rw [exact_uncovered_three_pow_mul ha hb hc hq_prime hr_prime hq5 hr5 hqr] at hdens
  have hMpos : 0 < 3 ^ a * q ^ b * r ^ c := by positivity
  omega

/-- No odd `StrictCoveringSystem ℤ` (matching upstream `FormalConjectures/ErdosProblems/7.lean`)
can have every modulus supported on the three primes `{3, q, r}` for distinct primes `q, r ≥ 5`. -/
theorem no_strict_covering_three_prime_support {q r : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (C : StrictCoveringSystem ℤ)
    (_hodd : ∀ i : C.ι, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤)
    (hsupp : ∀ i : C.ι, ∀ p : ℕ, p.Prime → p ∣ C.toCoveringSystem.modulus i → p = 3 ∨ p = q ∨ p = r) :
    False := by
  classical
  have := C.fintypeIndex
  -- Choose uniform exponents a, b, c ≥ 1 bounding the prime-power valuations of all moduli in C.
  let a : ℕ := 1 + Finset.univ.sup (fun i : C.ι => (C.toCoveringSystem.modulus i).factorization 3)
  let b : ℕ := 1 + Finset.univ.sup (fun i : C.ι => (C.toCoveringSystem.modulus i).factorization q)
  let c : ℕ := 1 + Finset.univ.sup (fun i : C.ι => (C.toCoveringSystem.modulus i).factorization r)
  apply no_strict_covering_dvd_three_pow_mul (a := a) (b := b) (c := c)
    (by omega) (by omega) (by omega) hq_prime hr_prime hq5 hr5 hqr C
  intro i
  have hm_ne : C.toCoveringSystem.modulus i ≠ 0 := by
    have := C.toCoveringSystem.one_lt_modulus i; omega
  have hM_ne : 3 ^ a * q ^ b * r ^ c ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hm_ne hM_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ C.toCoveringSystem.modulus i
    · have hf := factorization_three_pow_mul (i := a) (j := b) (k := c) hq_prime hr_prime hq5 hr5 hqr
      rcases hsupp i p hp hpd with hp3 | hpq | hpr
      · rw [hp3, hf.1]
        have hle := Finset.le_sup (f := fun j : C.ι => (C.toCoveringSystem.modulus j).factorization 3) (Finset.mem_univ i)
        omega
      · rw [hpq, hf.2.1]
        have hle := Finset.le_sup (f := fun j : C.ι => (C.toCoveringSystem.modulus j).factorization q) (Finset.mem_univ i)
        omega
      · rw [hpr, hf.2.2]
        have hle := Finset.le_sup (f := fun j : C.ι => (C.toCoveringSystem.modulus j).factorization r) (Finset.mem_univ i)
        omega
    · have h0 : (C.toCoveringSystem.modulus i).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpd
      rw [h0]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

end Erdos7
