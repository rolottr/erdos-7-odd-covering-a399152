import Erdos7.Basic

/-!
# Exact Lower Bound for `u(3^a * q^b * r^c)`

Proves that for all positive integers `a, b, c ≥ 1`, distinct primes `q, r ≥ 5`,
and every residue assignment `res : ℕ → ℤ`,
  `exactFormula a b c q r ≤ uncoveredCount (3^a * q^b * r^c) res`.

The proof has five elementary, self-contained steps:
1. Per-slice inclusion-exclusion over `U₀ ⊆ ZMod (3^a)`.
2. Shallow/deep truncation at 3-adic depth `i ≤ 2` (so shallow measure is `≤ 3 X < 3/4 < 1`).
3. Exact algebraic minimization in the level-0 measures `(μ_B^{(0)}, μ_C^{(0)}) ≤ (X_q, X_r)`.
4. Convex decoupling over `(j, k) ∈ {1..b} × {1..c}` with normalized weights `p_j = q^{-j}/X_q`,
   `q_k = r^{-k}/X_r`.
5. Bilinear 4-corner identity on `[0, 1/4]^2` + finite 9-coset bounds (`19` for `a = 2`,
   `52` for `a = 3`) + exact reduction `Δ_a ≥ 3^{a-3} Δ_3` for `a ≥ 3`.
-/

namespace Erdos7

/-! ### Step 1: Finite 9-coset corner inequalities -/

/-- The corner weight `f(u, v) = (3 - u)(3 - v) - 1 = 8 - 3u - 3v + uv` at `(X_q, X_r) = (1/4, 1/4)`. -/
def cornerWt (u v : ℕ) : ℕ :=
  (3 - u) * (3 - v) - 1

lemma cornerWt_eq_int {u v : ℕ} (hu : u ≤ 2) (hv : v ≤ 2) :
    (cornerWt u v : ℚ) = 8 - 3 * (u : ℚ) - 3 * (v : ℚ) + (u : ℚ) * (v : ℚ) := by
  have hu3 : u ≤ 3 := by omega
  have hv3 : v ≤ 3 := by omega
  have hprod : 1 ≤ (3 - u) * (3 - v) := by
    have : 1 ≤ 3 - u := by omega
    have : 1 ≤ 3 - v := by omega
    nlinarith
  unfold cornerWt
  rw [Nat.cast_sub hprod, Nat.cast_mul, Nat.cast_sub hu3, Nat.cast_sub hv3]
  push_cast
  ring

lemma cornerWt_drop {u0 v0 du dv : ℕ} (hu : u0 ≤ 1) (hv : v0 ≤ 1) (hdu : du ≤ 1) (hdv : dv ≤ 1) :
    cornerWt u0 v0 ≤ cornerWt (u0 + du) (v0 + dv) + du * (3 - v0) + dv * (3 - u0) := by
  unfold cornerWt
  interval_cases u0 <;> interval_cases v0 <;> interval_cases du <;> interval_cases dv <;> decide

/-- Canonical projection `ZMod 9 →+* ZMod 3`. -/
private abbrev π93 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

/-- Indicator of residue class `b (mod 3)` on `ZMod 9`. -/
def ind3 (b : ZMod 3) (t : ZMod 9) : ℕ :=
  if π93 t = b then 1 else 0

/-- Indicator of residue class `b (mod 9)` on `ZMod 9`. -/
def ind9 (b : ZMod 9) (t : ZMod 9) : ℕ :=
  if t = b then 1 else 0

lemma ind3_le_one (b : ZMod 3) (t : ZMod 9) : ind3 b t ≤ 1 := by
  unfold ind3; split_ifs <;> omega

lemma ind9_le_one (b : ZMod 9) (t : ZMod 9) : ind9 b t ≤ 1 := by
  unfold ind9; split_ifs <;> omega

/-- Canonical translation-reduced 9-coset bound for `a = 2` (`a1 = 0, a2 = 1`). -/
private lemma nine_coset_a2_canon (b1 c1 : ZMod 3) (b2 c2 : ZMod 9) :
    19 ≤ ∑ t : ZMod 9,
      (if π93 t = 0 ∨ t = 1 then 0 else 1) *
        cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) := by
  let w : ZMod 9 → ℕ := fun t => if π93 t = 0 ∨ t = 1 then 0 else 1
  change 19 ≤ ∑ t : ZMod 9, w t * cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t)
  -- Linear drop inequality: S0 <= S + dropB(b2) + dropC(c2)
  have hstep :
      ∑ t : ZMod 9, w t * cornerWt (ind3 b1 t) (ind3 c1 t) ≤
        (∑ t : ZMod 9, w t * cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t)) +
        w b2 * (3 - ind3 c1 b2) + w c2 * (3 - ind3 b1 c2) := by
    have hpt : ∀ t : ZMod 9,
        w t * cornerWt (ind3 b1 t) (ind3 c1 t) ≤
          w t * cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) +
          w t * (ind9 b2 t * (3 - ind3 c1 t)) + w t * (ind9 c2 t * (3 - ind3 b1 t)) := by
      intro t
      have hd := cornerWt_drop (ind3_le_one b1 t) (ind3_le_one c1 t) (ind9_le_one b2 t) (ind9_le_one c2 t)
      nlinarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod 9))) fun t _ => hpt t
    simp only [Finset.sum_add_distrib] at hsum
    have hB : ∑ t : ZMod 9, w t * (ind9 b2 t * (3 - ind3 c1 t)) = w b2 * (3 - ind3 c1 b2) := by
      rw [Finset.sum_eq_single b2]
      · simp [ind9]
      · intro t _ ht; simp [ind9, ht]
      · intro h; exact absurd (Finset.mem_univ b2) h
    have hC : ∑ t : ZMod 9, w t * (ind9 c2 t * (3 - ind3 b1 t)) = w c2 * (3 - ind3 b1 c2) := by
      rw [Finset.sum_eq_single c2]
      · simp [ind9]
      · intro t _ ht; simp [ind9, ht]
      · intro h; exact absurd (Finset.mem_univ c2) h
    rw [hB, hC] at hsum
    exact hsum
  have hmax : ∀ b1 c1 : ZMod 3, ∀ b2 c2 : ZMod 9,
      19 + w b2 * (3 - ind3 c1 b2) + w c2 * (3 - ind3 b1 c2) ≤
        ∑ t : ZMod 9, w t * cornerWt (ind3 b1 t) (ind3 c1 t) := by
    intro b1' c1' b2' c2'
    have hBmax : w b2' * (3 - ind3 c1' b2') ≤ (Finset.univ.sup fun t : ZMod 9 => w t * (3 - ind3 c1' t)) :=
      Finset.le_sup (f := fun t : ZMod 9 => w t * (3 - ind3 c1' t)) (Finset.mem_univ b2')
    have hCmax : w c2' * (3 - ind3 b1' c2') ≤ (Finset.univ.sup fun t : ZMod 9 => w t * (3 - ind3 b1' t)) :=
      Finset.le_sup (f := fun t : ZMod 9 => w t * (3 - ind3 b1' t)) (Finset.mem_univ c2')
    have h9 : 19 + (Finset.univ.sup fun t : ZMod 9 => w t * (3 - ind3 c1' t)) +
        (Finset.univ.sup fun t : ZMod 9 => w t * (3 - ind3 b1' t)) ≤
        ∑ t : ZMod 9, w t * cornerWt (ind3 b1' t) (ind3 c1' t) := by
      fin_cases b1' <;> fin_cases c1' <;> decide
    omega
  have := hmax b1 c1 b2 c2
  omega

private lemma zmod9_isUnit_of_cast_ne_zero :
    ∀ x : ZMod 9, π93 x ≠ 0 → IsUnit x := by
  decide

/-- General 9-coset bound for `a = 2` (arbitrary `a1 : ZMod 3`, `a2 : ZMod 9`). -/
theorem nine_coset_a2 (a1 : ZMod 3) (a2 : ZMod 9) (b1 c1 : ZMod 3) (b2 c2 : ZMod 9) :
    19 ≤ ∑ t : ZMod 9,
      (if π93 t = a1 ∨ t = a2 then 0 else 1) *
        cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) := by
  obtain ⟨s0, hs0⟩ : ∃ s0 : ZMod 9, π93 s0 = a1 := ZMod.ringHom_surjective π93 a1
  have hshift :
      ∑ t : ZMod 9, (if π93 t = a1 ∨ t = a2 then 0 else 1) *
          cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) =
      ∑ t : ZMod 9, (if π93 t = 0 ∨ t = a2 - s0 then 0 else 1) *
          cornerWt (ind3 (b1 - a1) t + ind9 (b2 - s0) t) (ind3 (c1 - a1) t + ind9 (c2 - s0) t) := by
    refine Fintype.sum_equiv (Equiv.addRight (-s0)) _ _ fun t => ?_
    change (if π93 t = a1 ∨ t = a2 then 0 else 1) *
        cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) =
      (if π93 (t + -s0) = 0 ∨ t + -s0 = a2 - s0 then 0 else 1) *
        cornerWt (ind3 (b1 - a1) (t + -s0) + ind9 (b2 - s0) (t + -s0))
                 (ind3 (c1 - a1) (t + -s0) + ind9 (c2 - s0) (t + -s0))
    simp only [ind3, ind9, map_add, map_neg, hs0, sub_eq_add_neg]
    have h1 : (π93 t + -a1 = 0) ↔ (π93 t = a1) := by constructor <;> intro h <;> linear_combination h
    have h2 : (t + -s0 = a2 + -s0) ↔ (t = a2) := by constructor <;> intro h <;> linear_combination h
    have h3 : (π93 t + -a1 = b1 + -a1) ↔ (π93 t = b1) := by constructor <;> intro h <;> linear_combination h
    have h4 : (t + -s0 = b2 + -s0) ↔ (t = b2) := by constructor <;> intro h <;> linear_combination h
    have h5 : (π93 t + -a1 = c1 + -a1) ↔ (π93 t = c1) := by constructor <;> intro h <;> linear_combination h
    have h6 : (t + -s0 = c2 + -s0) ↔ (t = c2) := by constructor <;> intro h <;> linear_combination h
    simp only [h1, h2, h3, h4, h5, h6]
  rw [hshift]
  set a2' := a2 - s0
  set b1' := b1 - a1
  set c1' := c1 - a1
  set b2' := b2 - s0
  set c2' := c2 - s0
  by_cases ha20 : π93 a2' = 0
  · refine (nine_coset_a2_canon b1' c1' b2' c2').trans ?_
    refine Finset.sum_le_sum fun t _ => ?_
    refine Nat.mul_le_mul_right _ ?_
    by_cases h0 : π93 t = 0
    · simp only [h0, true_or, ↓reduceIte, le_refl]
    · by_cases ht2 : t = a2'
      · subst ht2; exact absurd ha20 h0
      · simp only [h0, ht2, or_self, ↓reduceIte]; split_ifs <;> omega
  · obtain ⟨u, hu⟩ := zmod9_isUnit_of_cast_ne_zero a2' ha20
    set v : ZMod 9 := ((u⁻¹ : (ZMod 9)ˣ) : ZMod 9)
    have huv : (u : ZMod 9) * v = 1 := Units.mul_inv u
    have hvu : v * (u : ZMod 9) = 1 := Units.inv_mul u
    have hpuv : π93 (u : ZMod 9) * π93 v = 1 := by rw [← map_mul, huv, map_one]
    have hmul_inj3 : ∀ x y : ZMod 3, (π93 v * x = π93 v * y) ↔ x = y := fun x y => by
      constructor
      · intro h
        calc x = (π93 (u : ZMod 9) * π93 v) * x := by rw [hpuv, one_mul]
          _ = π93 (u : ZMod 9) * (π93 v * x) := by ring
          _ = π93 (u : ZMod 9) * (π93 v * y) := by rw [h]
          _ = (π93 (u : ZMod 9) * π93 v) * y := by ring
          _ = y := by rw [hpuv, one_mul]
      · intro h; rw [h]
    have hmul_inj9 : ∀ x y : ZMod 9, (v * x = v * y) ↔ x = y := fun x y => by
      constructor
      · intro h
        calc x = ((u : ZMod 9) * v) * x := by rw [huv, one_mul]
          _ = (u : ZMod 9) * (v * x) := by ring
          _ = (u : ZMod 9) * (v * y) := by rw [h]
          _ = ((u : ZMod 9) * v) * y := by ring
          _ = y := by rw [huv, one_mul]
      · intro h; rw [h]
    have hmul :
        ∑ t : ZMod 9, (if π93 t = 0 ∨ t = a2' then 0 else 1) *
            cornerWt (ind3 b1' t + ind9 b2' t) (ind3 c1' t + ind9 c2' t) =
        ∑ t : ZMod 9, (if π93 t = 0 ∨ t = 1 then 0 else 1) *
            cornerWt (ind3 (π93 v * b1') t + ind9 (v * b2') t)
                     (ind3 (π93 v * c1') t + ind9 (v * c2') t) := by
      refine Fintype.sum_equiv (Units.mulLeft u⁻¹) _ _ fun t => ?_
      change (if π93 t = 0 ∨ t = a2' then 0 else 1) * _ =
        (if π93 (v * t) = 0 ∨ v * t = 1 then 0 else 1) *
          cornerWt (ind3 (π93 v * b1') (v * t) + ind9 (v * b2') (v * t))
                   (ind3 (π93 v * c1') (v * t) + ind9 (v * c2') (v * t))
      simp only [ind3, ind9, map_mul]
      have h1 : (π93 v * π93 t = 0) ↔ (π93 t = 0) := by simpa [mul_zero] using hmul_inj3 (π93 t) 0
      have h2 : (v * t = 1) ↔ (t = a2') := by rw [← hvu, ← hu]; exact hmul_inj9 t (u : ZMod 9)
      simp only [h1, h2, hmul_inj3, hmul_inj9]
    rw [hmul]
    exact nine_coset_a2_canon _ _ _ _

/-- Canonical 9-coset weight for `a = 3` (`a1 = 0, a2 = 1`, arbitrary `a3 : ZMod 9`). -/
private def w3Canon (a3 : ZMod 9) (t : ZMod 9) : ℕ :=
  if π93 t = 0 ∨ t = 1 then 0
  else if t = a3 then 2 else 3

private lemma w3Canon_lin_bound :
    ∀ a3 : ZMod 9, ∀ b1 c1 : ZMod 3, ¬(b1 = 2 ∧ c1 = 2 ∧ (a3 = 4 ∨ a3 = 7)) →
      52 + Finset.univ.sup (fun t : ZMod 9 => w3Canon a3 t * (3 - ind3 c1 t)) +
           Finset.univ.sup (fun t : ZMod 9 => w3Canon a3 t * (3 - ind3 b1 t)) ≤
      ∑ t : ZMod 9, w3Canon a3 t * cornerWt (ind3 b1 t) (ind3 c1 t) := by
  decide

private lemma w3Canon_tight_bound :
    ∀ a3 : ZMod 9, (a3 = 4 ∨ a3 = 7) → ∀ b2 c2 : ZMod 9,
      52 ≤ ∑ t : ZMod 9, w3Canon a3 t * cornerWt (ind3 2 t + ind9 b2 t) (ind3 2 t + ind9 c2 t) := by
  decide

/-- Canonical 9-coset bound for `a = 3` (`a1 = 0, a2 = 1`, any `a3 : ZMod 9`). -/
private lemma nine_coset_a3_canon (a3 : ZMod 9) (b1 c1 : ZMod 3) (b2 c2 : ZMod 9) :
    52 ≤ ∑ t : ZMod 9,
      w3Canon a3 t * cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) := by
  by_cases htight : b1 = 2 ∧ c1 = 2 ∧ (a3 = 4 ∨ a3 = 7)
  · rcases htight with ⟨rfl, rfl, ha3⟩
    exact w3Canon_tight_bound a3 ha3 b2 c2
  · have hstep :
        ∑ t : ZMod 9, w3Canon a3 t * cornerWt (ind3 b1 t) (ind3 c1 t) ≤
          (∑ t : ZMod 9, w3Canon a3 t * cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t)) +
          w3Canon a3 b2 * (3 - ind3 c1 b2) + w3Canon a3 c2 * (3 - ind3 b1 c2) := by
      have hpt : ∀ t : ZMod 9,
          w3Canon a3 t * cornerWt (ind3 b1 t) (ind3 c1 t) ≤
            w3Canon a3 t * cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) +
            w3Canon a3 t * (ind9 b2 t * (3 - ind3 c1 t)) +
            w3Canon a3 t * (ind9 c2 t * (3 - ind3 b1 t)) := by
        intro t
        have hd := cornerWt_drop (ind3_le_one b1 t) (ind3_le_one c1 t) (ind9_le_one b2 t) (ind9_le_one c2 t)
        nlinarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod 9))) fun t _ => hpt t
      simp only [Finset.sum_add_distrib] at hsum
      have hB : ∑ t : ZMod 9, w3Canon a3 t * (ind9 b2 t * (3 - ind3 c1 t)) =
          w3Canon a3 b2 * (3 - ind3 c1 b2) := by
        rw [Finset.sum_eq_single b2]
        · simp [ind9]
        · intro t _ ht; simp [ind9, ht]
        · intro h; exact absurd (Finset.mem_univ b2) h
      have hC : ∑ t : ZMod 9, w3Canon a3 t * (ind9 c2 t * (3 - ind3 b1 t)) =
          w3Canon a3 c2 * (3 - ind3 b1 c2) := by
        rw [Finset.sum_eq_single c2]
        · simp [ind9]
        · intro t _ ht; simp [ind9, ht]
        · intro h; exact absurd (Finset.mem_univ c2) h
      rw [hB, hC] at hsum
      exact hsum
    have hBmax : w3Canon a3 b2 * (3 - ind3 c1 b2) ≤
        Finset.univ.sup (fun t : ZMod 9 => w3Canon a3 t * (3 - ind3 c1 t)) :=
      Finset.le_sup (f := fun t : ZMod 9 => w3Canon a3 t * (3 - ind3 c1 t)) (Finset.mem_univ b2)
    have hCmax : w3Canon a3 c2 * (3 - ind3 b1 c2) ≤
        Finset.univ.sup (fun t : ZMod 9 => w3Canon a3 t * (3 - ind3 b1 t)) :=
      Finset.le_sup (f := fun t : ZMod 9 => w3Canon a3 t * (3 - ind3 b1 t)) (Finset.mem_univ c2)
    have hlin := w3Canon_lin_bound a3 b1 c1 htight
    omega

/-- General 9-coset bound for `a = 3` (arbitrary `a1 : ZMod 3`, `a2 a3 : ZMod 9`). -/
theorem nine_coset_a3 (a1 : ZMod 3) (a2 a3 : ZMod 9) (b1 c1 : ZMod 3) (b2 c2 : ZMod 9) :
    52 ≤ ∑ t : ZMod 9,
      (if π93 t = a1 ∨ t = a2 then 0
       else if t = a3 then 2 else 3) *
        cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) := by
  obtain ⟨s0, hs0⟩ : ∃ s0 : ZMod 9, π93 s0 = a1 := ZMod.ringHom_surjective π93 a1
  have hshift :
      ∑ t : ZMod 9, (if π93 t = a1 ∨ t = a2 then 0 else if t = a3 then 2 else 3) *
          cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) =
      ∑ t : ZMod 9, (if π93 t = 0 ∨ t = a2 - s0 then 0 else if t = a3 - s0 then 2 else 3) *
          cornerWt (ind3 (b1 - a1) t + ind9 (b2 - s0) t) (ind3 (c1 - a1) t + ind9 (c2 - s0) t) := by
    refine Fintype.sum_equiv (Equiv.addRight (-s0)) _ _ fun t => ?_
    change (if π93 t = a1 ∨ t = a2 then 0 else if t = a3 then 2 else 3) *
        cornerWt (ind3 b1 t + ind9 b2 t) (ind3 c1 t + ind9 c2 t) =
      (if π93 (t + -s0) = 0 ∨ t + -s0 = a2 - s0 then 0 else if t + -s0 = a3 - s0 then 2 else 3) *
        cornerWt (ind3 (b1 - a1) (t + -s0) + ind9 (b2 - s0) (t + -s0))
                 (ind3 (c1 - a1) (t + -s0) + ind9 (c2 - s0) (t + -s0))
    simp only [ind3, ind9, map_add, map_neg, hs0, sub_eq_add_neg]
    have h1 : (π93 t + -a1 = 0) ↔ (π93 t = a1) := by constructor <;> intro h <;> linear_combination h
    have h2 : (t + -s0 = a2 + -s0) ↔ (t = a2) := by constructor <;> intro h <;> linear_combination h
    have h2' : (t + -s0 = a3 + -s0) ↔ (t = a3) := by constructor <;> intro h <;> linear_combination h
    have h3 : (π93 t + -a1 = b1 + -a1) ↔ (π93 t = b1) := by constructor <;> intro h <;> linear_combination h
    have h4 : (t + -s0 = b2 + -s0) ↔ (t = b2) := by constructor <;> intro h <;> linear_combination h
    have h5 : (π93 t + -a1 = c1 + -a1) ↔ (π93 t = c1) := by constructor <;> intro h <;> linear_combination h
    have h6 : (t + -s0 = c2 + -s0) ↔ (t = c2) := by constructor <;> intro h <;> linear_combination h
    simp only [h1, h2, h2', h3, h4, h5, h6]
  rw [hshift]
  set a2' := a2 - s0
  set a3' := a3 - s0
  set b1' := b1 - a1
  set c1' := c1 - a1
  set b2' := b2 - s0
  set c2' := c2 - s0
  by_cases ha20 : π93 a2' = 0
  · refine (nine_coset_a3_canon a3' b1' c1' b2' c2').trans ?_
    refine Finset.sum_le_sum fun t _ => ?_
    refine Nat.mul_le_mul_right _ ?_
    unfold w3Canon
    by_cases h0 : π93 t = 0
    · simp only [h0, true_or, ↓reduceIte, le_refl]
    · by_cases ht2 : t = a2'
      · subst ht2; exact absurd ha20 h0
      · simp only [h0, ht2, or_self, ↓reduceIte]; split_ifs <;> omega
  · obtain ⟨u, hu⟩ := zmod9_isUnit_of_cast_ne_zero a2' ha20
    set v : ZMod 9 := ((u⁻¹ : (ZMod 9)ˣ) : ZMod 9)
    have huv : (u : ZMod 9) * v = 1 := Units.mul_inv u
    have hvu : v * (u : ZMod 9) = 1 := Units.inv_mul u
    have hpuv : π93 (u : ZMod 9) * π93 v = 1 := by rw [← map_mul, huv, map_one]
    have hmul_inj3 : ∀ x y : ZMod 3, (π93 v * x = π93 v * y) ↔ x = y := fun x y => by
      constructor
      · intro h
        calc x = (π93 (u : ZMod 9) * π93 v) * x := by rw [hpuv, one_mul]
          _ = π93 (u : ZMod 9) * (π93 v * x) := by ring
          _ = π93 (u : ZMod 9) * (π93 v * y) := by rw [h]
          _ = (π93 (u : ZMod 9) * π93 v) * y := by ring
          _ = y := by rw [hpuv, one_mul]
      · intro h; rw [h]
    have hmul_inj9 : ∀ x y : ZMod 9, (v * x = v * y) ↔ x = y := fun x y => by
      constructor
      · intro h
        calc x = ((u : ZMod 9) * v) * x := by rw [huv, one_mul]
          _ = (u : ZMod 9) * (v * x) := by ring
          _ = (u : ZMod 9) * (v * y) := by rw [h]
          _ = ((u : ZMod 9) * v) * y := by ring
          _ = y := by rw [huv, one_mul]
      · intro h; rw [h]
    have hmul :
        ∑ t : ZMod 9, (if π93 t = 0 ∨ t = a2' then 0 else if t = a3' then 2 else 3) *
            cornerWt (ind3 b1' t + ind9 b2' t) (ind3 c1' t + ind9 c2' t) =
        ∑ t : ZMod 9, w3Canon (v * a3') t *
            cornerWt (ind3 (π93 v * b1') t + ind9 (v * b2') t)
                     (ind3 (π93 v * c1') t + ind9 (v * c2') t) := by
      refine Fintype.sum_equiv (Units.mulLeft u⁻¹) _ _ fun t => ?_
      change (if π93 t = 0 ∨ t = a2' then 0 else if t = a3' then 2 else 3) * _ =
        w3Canon (v * a3') (v * t) *
          cornerWt (ind3 (π93 v * b1') (v * t) + ind9 (v * b2') (v * t))
                   (ind3 (π93 v * c1') (v * t) + ind9 (v * c2') (v * t))
      simp only [ind3, ind9, w3Canon, map_mul]
      have h1 : (π93 v * π93 t = 0) ↔ (π93 t = 0) := by simpa [mul_zero] using hmul_inj3 (π93 t) 0
      have h2 : (v * t = 1) ↔ (t = a2') := by rw [← hvu, ← hu]; exact hmul_inj9 t (u : ZMod 9)
      simp only [h1, h2, hmul_inj3, hmul_inj9]
    rw [hmul]
    exact nine_coset_a3_canon _ _ _ _ _

/-! ### Step 2: Bilinear 4-corner identity and single-pair 3-adic lower bound -/

lemma bilinear_nonneg_on_quarter_box {c0 c1 c2 c3 x y : ℚ}
    (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) (hy0 : 0 ≤ y) (hy4 : y ≤ 1 / 4)
    (h00 : 0 ≤ c0)
    (h10 : 0 ≤ c0 + c1 * (1 / 4))
    (h01 : 0 ≤ c0 + c2 * (1 / 4))
    (h11 : 0 ≤ c0 + c1 * (1 / 4) + c2 * (1 / 4) + c3 * (1 / 4) * (1 / 4)) :
    0 ≤ c0 + c1 * x + c2 * y + c3 * x * y := by
  have hid : c0 + c1 * x + c2 * y + c3 * x * y =
      (1 - 4 * x) * (1 - 4 * y) * c0 +
      (4 * x) * (1 - 4 * y) * (c0 + c1 * (1 / 4)) +
      (1 - 4 * x) * (4 * y) * (c0 + c2 * (1 / 4)) +
      (16 * x * y) * (c0 + c1 * (1 / 4) + c2 * (1 / 4) + c3 * (1 / 4) * (1 / 4)) := by
    ring
  rw [hid]
  have h1 : 0 ≤ (1 - 4 * x) * (1 - 4 * y) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (4 * x) * (1 - 4 * y) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (1 - 4 * x) * (4 * y) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ 16 * x * y := mul_nonneg (by linarith) hy0
  nlinarith

/-- For `a ≥ 2`, the 9-coset fiber weight `w(t) = |{x ∈ U₀ : x ≡ t (mod 9)}|` satisfies the
exact normalized 3-adic lower bound `Δ_a ≥ 0` for all `x, y ∈ [0, 1/4]`. -/
lemma delta_ge_zero_of_ge2 {a : ℕ} (ha : 2 ≤ a)
    (a1 : ZMod 3) (a2 : ZMod 9) (a3 : ZMod 9)
    (b1 c1 : ZMod 3) (b2 c2 : ZMod 9)
    (w : ZMod 9 → ℕ)
    (hw_le : ∀ t : ZMod 9, w t ≤
      if ha3 : 3 ≤ a then
        3 ^ (a - 3) * (if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0
                       else if t = a3 then 2 else 3)
      else
        if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0 else 1)
    (hw_diff :
      ∑ t : ZMod 9,
        ((if ha3 : 3 ≤ a then
            3 ^ (a - 3) * (if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0
                           else if t = a3 then 2 else 3)
          else
            if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0 else 1) - w t) ≤
        if 3 ≤ a then (3 ^ (a - 3) - 1) / 2 else 0)
    {x y : ℚ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) (hy0 : 0 ≤ y) (hy4 : y ≤ 1 / 4) :
    ((3 : ℚ) ^ a + 1) / 2 - (3 : ℚ) ^ a * x - (3 : ℚ) ^ a * y + (coeffC a : ℚ) * x * y ≤
      (∑ t : ZMod 9, (w t : ℚ)) * (1 - x - y)
        - (((3 : ℚ) ^ a - 1) / 2) * x * y
        - (1 - y) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * x
        - (1 - x) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * y
        - x * (1 - y) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 b1 t + ind9 b2 t : ℕ) : ℚ))
        - y * (1 - x) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 c1 t + ind9 c2 t : ℕ) : ℚ))
        + x * y * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 b1 t + ind9 b2 t : ℕ) : ℚ) *
            ((ind3 c1 t + ind9 c2 t : ℕ) : ℚ)) := by
  set π := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  let u : ZMod 9 → ℕ := fun t => ind3 b1 t + ind9 b2 t
  let v : ZMod 9 → ℕ := fun t => ind3 c1 t + ind9 c2 t
  let coeff : ZMod 9 → ℚ := fun t =>
    (1 - x * (1 + (u t : ℚ))) * (1 - y * (1 + (v t : ℚ))) - x * y
  have hcoeff_nonneg : ∀ t : ZMod 9, 0 ≤ coeff t := by
    intro t
    have hu : (u t : ℚ) ≤ 2 := by
      have h1 := ind3_le_one b1 t; have h2 := ind9_le_one b2 t
      exact_mod_cast (show ind3 b1 t + ind9 b2 t ≤ 2 by omega)
    have hv : (v t : ℚ) ≤ 2 := by
      have h1 := ind3_le_one c1 t; have h2 := ind9_le_one c2 t
      exact_mod_cast (show ind3 c1 t + ind9 c2 t ≤ 2 by omega)
    have h1 : (1 / 4 : ℚ) ≤ 1 - x * (1 + (u t : ℚ)) := by nlinarith
    have h2 : (1 / 4 : ℚ) ≤ 1 - y * (1 + (v t : ℚ)) := by nlinarith
    have h3 : x * y ≤ 1 / 16 := by nlinarith
    dsimp only [coeff]
    nlinarith
  have hcoeff_le : ∀ t : ZMod 9, coeff t ≤ 1 - x - y := by
    intro t
    have hu0 : (0 : ℚ) ≤ (u t : ℚ) := Nat.cast_nonneg _
    have hv0 : (0 : ℚ) ≤ (v t : ℚ) := Nat.cast_nonneg _
    have h1 : 1 - x * (1 + (u t : ℚ)) ≤ 1 - x := by nlinarith
    have h2 : 1 - y * (1 + (v t : ℚ)) ≤ 1 - y := by nlinarith
    have h1p : 0 ≤ 1 - x * (1 + (u t : ℚ)) := by
      have hu : (u t : ℚ) ≤ 2 := by
        have h1 := ind3_le_one b1 t; have h2 := ind9_le_one b2 t
        exact_mod_cast (show ind3 b1 t + ind9 b2 t ≤ 2 by omega)
      nlinarith
    have h2p : 0 ≤ 1 - y := by linarith
    dsimp only [coeff]
    nlinarith
  -- Express the w-dependent part of the RHS as `∑ t, (w t : ℚ) * coeff t`.
  have hrhs_eq : ∀ W : ZMod 9 → ℚ,
      (∑ t : ZMod 9, W t) * (1 - x - y)
        - x * (1 - y) * (∑ t : ZMod 9, W t * (u t : ℚ))
        - y * (1 - x) * (∑ t : ZMod 9, W t * (v t : ℚ))
        + x * y * (∑ t : ZMod 9, W t * (u t : ℚ) * (v t : ℚ)) =
      ∑ t : ZMod 9, W t * coeff t := by
    intro W
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [coeff]; ring
  -- Split into a = 2 and a ≥ 3.
  by_cases ha3 : 3 ≤ a
  · -- Case a ≥ 3: define the level-3 base weight `w3_base t ∈ {0, 2, 3}` and `K = 3^(a-3)`.
    set K : ℕ := 3 ^ (a - 3)
    let w3 : ZMod 9 → ℕ := fun t =>
      if π t = a1 ∨ t = a2 then 0 else if t = a3 then 2 else 3
    have hw_le' : ∀ t, w t ≤ K * w3 t := fun t => by simpa [ha3, K, w3, π] using hw_le t
    have hw_diff' : ∑ t : ZMod 9, (K * w3 t - w t) ≤ (K - 1) / 2 := by
      simpa [ha3, K, w3, π] using hw_diff
    -- Bound ∑ t, (K * w3 t - w t) * coeff t ≤ (1 - x - y) * ((K - 1) / 2)
    have hdrop :
        ∑ t : ZMod 9, ((K * w3 t : ℚ) - (w t : ℚ)) * coeff t ≤
          (1 - x - y) * (((K : ℚ) - 1) / 2) := by
      calc ∑ t : ZMod 9, ((K * w3 t : ℚ) - (w t : ℚ)) * coeff t
          ≤ ∑ t : ZMod 9, ((K * w3 t : ℚ) - (w t : ℚ)) * (1 - x - y) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hnn : (0 : ℚ) ≤ (K * w3 t : ℚ) - (w t : ℚ) := by
              have := hw_le' t
              exact sub_nonneg.mpr (by exact_mod_cast this)
            exact mul_le_mul_of_nonneg_left (hcoeff_le t) hnn
        _ = (∑ t : ZMod 9, ((K * w3 t - w t : ℕ) : ℚ)) * (1 - x - y) := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Nat.cast_sub (hw_le' t), Nat.cast_mul]
        _ ≤ (((K - 1) / 2 : ℕ) : ℚ) * (1 - x - y) := by
            have hsum_le : (∑ t : ZMod 9, ((K * w3 t - w t : ℕ) : ℚ)) ≤ (((K - 1) / 2 : ℕ) : ℚ) := by
              rw [← Nat.cast_sum]
              exact_mod_cast hw_diff'
            exact mul_le_mul_of_nonneg_right hsum_le (by linarith)
        _ = (1 - x - y) * (((K : ℚ) - 1) / 2) := by
            have h2 := two_mul_half_three_pow_sub_one (a - 3)
            have h1 : 1 ≤ K := Nat.one_le_pow _ 3 (by decide)
            have hq : (((K - 1) / 2 : ℕ) : ℚ) = ((K : ℚ) - 1) / 2 := by
              have h' : ((2 * ((K - 1) / 2) : ℕ) : ℚ) = ((K - 1 : ℕ) : ℚ) := by
                exact_mod_cast h2
              rw [Nat.cast_mul, Nat.cast_sub h1] at h'
              push_cast at h'
              linarith
            rw [hq, mul_comm]
    -- Now prove the `a = 3` bilinear inequality `0 ≤ Δ₃(w3)` using the 4-corner identity!
    set S0 : ℚ := ∑ t : ZMod 9, (w3 t : ℚ)
    set Su : ℚ := ∑ t : ZMod 9, (w3 t : ℚ) * (u t : ℚ)
    set Sv : ℚ := ∑ t : ZMod 9, (w3 t : ℚ) * (v t : ℚ)
    set Suv : ℚ := ∑ t : ZMod 9, (w3 t : ℚ) * (u t : ℚ) * (v t : ℚ)
    have hS0 : 14 ≤ S0 := by
      have hnat : 14 ≤ ∑ t : ZMod 9, w3 t := by
        dsimp only [w3, π]
        fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> decide
      simpa [S0, Nat.cast_sum] using (show (14 : ℚ) ≤ ((∑ t : ZMod 9, w3 t : ℕ) : ℚ) from by exact_mod_cast hnat)
    have hSu : Su ≤ 12 := by
      have hnat : ∑ t : ZMod 9, w3 t * u t ≤ 12 := by
        have h1 : ∑ t : ZMod 9, w3 t * ind3 b1 t ≤ 9 := by
          have : ∑ t : ZMod 9, w3 t * ind3 b1 t ≤ ∑ t : ZMod 9, 3 * ind3 b1 t :=
            Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (by dsimp [w3]; split_ifs <;> omega)
          have h3 : ∑ t : ZMod 9, 3 * ind3 b1 t = 9 := by fin_cases b1 <;> decide
          omega
        have h2 : ∑ t : ZMod 9, w3 t * ind9 b2 t ≤ 3 := by
          rw [Finset.sum_eq_single b2]
          · simp only [ind9, if_true, mul_one]; dsimp [w3]; split_ifs <;> omega
          · intro t _ ht; simp [ind9, ht]
          · intro h; exact absurd (Finset.mem_univ b2) h
        calc ∑ t : ZMod 9, w3 t * u t
            = (∑ t : ZMod 9, w3 t * ind3 b1 t) + (∑ t : ZMod 9, w3 t * ind9 b2 t) := by
              simp only [u, mul_add, Finset.sum_add_distrib]
          _ ≤ 9 + 3 := add_le_add h1 h2
          _ = 12 := rfl
      have hq : Su = ((∑ t : ZMod 9, w3 t * u t : ℕ) : ℚ) := by
        simp [Su, Nat.cast_sum, Nat.cast_mul]
      rw [hq]; exact_mod_cast hnat
    have hSv : Sv ≤ 12 := by
      have hnat : ∑ t : ZMod 9, w3 t * v t ≤ 12 := by
        have h1 : ∑ t : ZMod 9, w3 t * ind3 c1 t ≤ 9 := by
          have : ∑ t : ZMod 9, w3 t * ind3 c1 t ≤ ∑ t : ZMod 9, 3 * ind3 c1 t :=
            Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (by dsimp [w3]; split_ifs <;> omega)
          have h3 : ∑ t : ZMod 9, 3 * ind3 c1 t = 9 := by fin_cases c1 <;> decide
          omega
        have h2 : ∑ t : ZMod 9, w3 t * ind9 c2 t ≤ 3 := by
          rw [Finset.sum_eq_single c2]
          · simp only [ind9, if_true, mul_one]; dsimp [w3]; split_ifs <;> omega
          · intro t _ ht; simp [ind9, ht]
          · intro h; exact absurd (Finset.mem_univ c2) h
        calc ∑ t : ZMod 9, w3 t * v t
            = (∑ t : ZMod 9, w3 t * ind3 c1 t) + (∑ t : ZMod 9, w3 t * ind9 c2 t) := by
              simp only [v, mul_add, Finset.sum_add_distrib]
          _ ≤ 9 + 3 := add_le_add h1 h2
          _ = 12 := rfl
      have hq : Sv = ((∑ t : ZMod 9, w3 t * v t : ℕ) : ℚ) := by
        simp [Sv, Nat.cast_sum, Nat.cast_mul]
      rw [hq]; exact_mod_cast hnat
    have h52 : 52 ≤ 8 * S0 - 3 * Su - 3 * Sv + Suv := by
      have hnat := nine_coset_a3 a1 a2 a3 b1 c1 b2 c2
      have hq : ((∑ t : ZMod 9, w3 t * cornerWt (u t) (v t) : ℕ) : ℚ) =
          8 * S0 - 3 * Su - 3 * Sv + Suv := by
        simp only [Nat.cast_sum, Nat.cast_mul, S0, Su, Sv, Suv, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hu : u t ≤ 2 := by have h1 := ind3_le_one b1 t; have h2 := ind9_le_one b2 t; dsimp [u]; omega
        have hv : v t ≤ 2 := by have h1 := ind3_le_one c1 t; have h2 := ind9_le_one c2 t; dsimp [v]; omega
        rw [cornerWt_eq_int hu hv]; ring
      rw [← hq]
      exact_mod_cast hnat
    have hDelta3 : 0 ≤ (S0 - 14) + (26 - S0 - Su) * x + (26 - S0 - Sv) * y + (Su + Sv + Suv - 36) * x * y := by
      apply bilinear_nonneg_on_quarter_box hx0 hx4 hy0 hy4
      · linarith
      · linarith
      · linarith
      · linarith
    -- Express `(∑ t, (w3 t : ℚ) * coeff t)` as `S0 - (S0+Su)*x - (S0+Sv)*y + (Su+Sv+Suv)*x*y`.
    have hw3_coeff : ∑ t : ZMod 9, (w3 t : ℚ) * coeff t =
        S0 * (1 - x - y) - x * (1 - y) * Su - y * (1 - x) * Sv + x * y * Suv :=
      (hrhs_eq (fun t => (w3 t : ℚ))).symm
    -- Now combine `K * Δ₃ ≥ 0` with `hdrop` using the exact power identities `3^a = 27 K`, `3^(a-2) = 3 K`!
    have h3a : (3 : ℚ) ^ a = 27 * (K : ℚ) := by
      have : a = (a - 3) + 3 := by omega
      conv_lhs => rw [this, pow_add]
      simp [K]; ring
    have h3a2 : (3 : ℚ) ^ (a - 2) = 3 * (K : ℚ) := by
      have : a - 2 = (a - 3) + 1 := by omega
      conv_lhs => rw [this, pow_add]
      simp [K]; ring
    rw [coeffC_cast_ge3 ha3, h3a, h3a2]
    have hKpos : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
    have hw_sum : ∑ t : ZMod 9, (w t : ℚ) * coeff t =
        (K : ℚ) * (∑ t : ZMod 9, (w3 t : ℚ) * coeff t) -
          ∑ t : ZMod 9, ((K * w3 t : ℚ) - (w t : ℚ)) * coeff t := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_; ring
    -- Rewrite RHS using hrhs_eq
    have hrhs' :
        (∑ t : ZMod 9, (w t : ℚ)) * (1 - x - y)
          - ((27 * (K : ℚ) - 1) / 2) * x * y
          - (1 - y) * ((3 * (K : ℚ) - 1) / 2) * x
          - (1 - x) * ((3 * (K : ℚ) - 1) / 2) * y
          - x * (1 - y) * (∑ t : ZMod 9, (w t : ℚ) * (u t : ℚ))
          - y * (1 - x) * (∑ t : ZMod 9, (w t : ℚ) * (v t : ℚ))
          + x * y * (∑ t : ZMod 9, (w t : ℚ) * (u t : ℚ) * (v t : ℚ)) =
        (∑ t : ZMod 9, (w t : ℚ) * coeff t)
          - ((27 * (K : ℚ) - 1) / 2) * x * y
          - (1 - y) * ((3 * (K : ℚ) - 1) / 2) * x
          - (1 - x) * ((3 * (K : ℚ) - 1) / 2) * y := by
      have := hrhs_eq (fun t => (w t : ℚ))
      linarith
    have hgoal_id :
        (∑ t : ZMod 9, (w t : ℚ) * coeff t)
          - ((27 * (K : ℚ) - 1) / 2) * x * y
          - (1 - y) * ((3 * (K : ℚ) - 1) / 2) * x
          - (1 - x) * ((3 * (K : ℚ) - 1) / 2) * y
        - ((27 * (K : ℚ) + 1) / 2 - 27 * (K : ℚ) * x - 27 * (K : ℚ) * y +
            ((17 * (3 * (K : ℚ)) - 1) / 2) * x * y) =
        (K : ℚ) * ((S0 - 14) + (26 - S0 - Su) * x + (26 - S0 - Sv) * y + (Su + Sv + Suv - 36) * x * y) +
          ((1 - x - y) * (((K : ℚ) - 1) / 2) - ∑ t : ZMod 9, ((K * w3 t : ℚ) - (w t : ℚ)) * coeff t) := by
      rw [hw_sum, hw3_coeff]
      ring
    linarith [mul_nonneg hKpos hDelta3]
  · -- Case a = 2!
    have ha2 : a = 2 := by omega
    subst ha2
    let w2 : ZMod 9 → ℕ := fun t => if π t = a1 ∨ t = a2 then 0 else 1
    have hw_eq : ∀ t, w t = w2 t := by
      have hle : ∀ t, w t ≤ w2 t := fun t => by simpa [w2, π] using hw_le t
      have hdiff0 : ∑ t : ZMod 9, (w2 t - w t) = 0 := by
        have := hw_diff; simp only [show ¬(3 ≤ 2) by decide, ↓reduceDIte, ↓reduceIte] at this
        exact Nat.le_zero.mp this
      intro t
      have h0 : w2 t - w t = 0 :=
        (Finset.sum_eq_zero_iff.mp hdiff0) t (Finset.mem_univ t)
      have := hle t
      omega
    set S0 : ℚ := ∑ t : ZMod 9, (w2 t : ℚ)
    set Su : ℚ := ∑ t : ZMod 9, (w2 t : ℚ) * (u t : ℚ)
    set Sv : ℚ := ∑ t : ZMod 9, (w2 t : ℚ) * (v t : ℚ)
    set Suv : ℚ := ∑ t : ZMod 9, (w2 t : ℚ) * (u t : ℚ) * (v t : ℚ)
    have hS0 : 5 ≤ S0 := by
      have hnat : 5 ≤ ∑ t : ZMod 9, w2 t := by
        dsimp only [w2, π]
        fin_cases a1 <;> fin_cases a2 <;> decide
      simpa [S0, Nat.cast_sum] using (show (5 : ℚ) ≤ ((∑ t : ZMod 9, w2 t : ℕ) : ℚ) from by exact_mod_cast hnat)
    have hSu : Su ≤ 4 := by
      have hnat : ∑ t : ZMod 9, w2 t * u t ≤ 4 := by
        have h1 : ∑ t : ZMod 9, w2 t * ind3 b1 t ≤ 3 := by
          have : ∑ t : ZMod 9, w2 t * ind3 b1 t ≤ ∑ t : ZMod 9, 1 * ind3 b1 t :=
            Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (by dsimp [w2]; split_ifs <;> omega)
          have h3 : ∑ t : ZMod 9, 1 * ind3 b1 t = 3 := by fin_cases b1 <;> decide
          omega
        have h2 : ∑ t : ZMod 9, w2 t * ind9 b2 t ≤ 1 := by
          rw [Finset.sum_eq_single b2]
          · simp only [ind9, if_true, mul_one]; dsimp [w2]; split_ifs <;> omega
          · intro t _ ht; simp [ind9, ht]
          · intro h; exact absurd (Finset.mem_univ b2) h
        calc ∑ t : ZMod 9, w2 t * u t
            = (∑ t : ZMod 9, w2 t * ind3 b1 t) + (∑ t : ZMod 9, w2 t * ind9 b2 t) := by
              simp only [u, mul_add, Finset.sum_add_distrib]
          _ ≤ 3 + 1 := add_le_add h1 h2
          _ = 4 := rfl
      have hq : Su = ((∑ t : ZMod 9, w2 t * u t : ℕ) : ℚ) := by
        simp [Su, Nat.cast_sum, Nat.cast_mul]
      rw [hq]; exact_mod_cast hnat
    have hSv : Sv ≤ 4 := by
      have hnat : ∑ t : ZMod 9, w2 t * v t ≤ 4 := by
        have h1 : ∑ t : ZMod 9, w2 t * ind3 c1 t ≤ 3 := by
          have : ∑ t : ZMod 9, w2 t * ind3 c1 t ≤ ∑ t : ZMod 9, 1 * ind3 c1 t :=
            Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (by dsimp [w2]; split_ifs <;> omega)
          have h3 : ∑ t : ZMod 9, 1 * ind3 c1 t = 3 := by fin_cases c1 <;> decide
          omega
        have h2 : ∑ t : ZMod 9, w2 t * ind9 c2 t ≤ 1 := by
          rw [Finset.sum_eq_single c2]
          · simp only [ind9, if_true, mul_one]; dsimp [w2]; split_ifs <;> omega
          · intro t _ ht; simp [ind9, ht]
          · intro h; exact absurd (Finset.mem_univ c2) h
        calc ∑ t : ZMod 9, w2 t * v t
            = (∑ t : ZMod 9, w2 t * ind3 c1 t) + (∑ t : ZMod 9, w2 t * ind9 c2 t) := by
              simp only [v, mul_add, Finset.sum_add_distrib]
          _ ≤ 3 + 1 := add_le_add h1 h2
          _ = 4 := rfl
      have hq : Sv = ((∑ t : ZMod 9, w2 t * v t : ℕ) : ℚ) := by
        simp [Sv, Nat.cast_sum, Nat.cast_mul]
      rw [hq]; exact_mod_cast hnat
    have h19 : 19 ≤ 8 * S0 - 3 * Su - 3 * Sv + Suv := by
      have hnat := nine_coset_a2 a1 a2 b1 c1 b2 c2
      have hq : ((∑ t : ZMod 9, w2 t * cornerWt (u t) (v t) : ℕ) : ℚ) =
          8 * S0 - 3 * Su - 3 * Sv + Suv := by
        simp only [Nat.cast_sum, Nat.cast_mul, S0, Su, Sv, Suv, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hu : u t ≤ 2 := by have h1 := ind3_le_one b1 t; have h2 := ind9_le_one b2 t; dsimp [u]; omega
        have hv : v t ≤ 2 := by have h1 := ind3_le_one c1 t; have h2 := ind9_le_one c2 t; dsimp [v]; omega
        rw [cornerWt_eq_int hu hv]; ring
      rw [← hq]
      exact_mod_cast hnat
    have hDelta2 : 0 ≤ (S0 - 5) + (9 - S0 - Su) * x + (9 - S0 - Sv) * y + (Su + Sv + Suv - 11) * x * y := by
      apply bilinear_nonneg_on_quarter_box hx0 hx4 hy0 hy4
      · linarith
      · linarith
      · linarith
      · linarith
    have hw_sub : (∑ t : ZMod 9, (w t : ℚ)) = S0 ∧
        (∑ t : ZMod 9, (w t : ℚ) * (u t : ℚ)) = Su ∧
        (∑ t : ZMod 9, (w t : ℚ) * (v t : ℚ)) = Sv ∧
        (∑ t : ZMod 9, (w t : ℚ) * (u t : ℚ) * (v t : ℚ)) = Suv := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Finset.sum_congr rfl fun t _ => by rw [hw_eq t]
    rcases hw_sub with ⟨h0, h1, h2, h3⟩
    have hcoeff2 : (coeffC 2 : ℚ) = 7 := by norm_num [coeffC]
    rw [h0, h1, h2, h3, hcoeff2]
    simp only [Nat.sub_self, pow_zero]
    have h_id :
        S0 * (1 - x - y) - ((3 : ℚ) ^ 2 - 1) / 2 * x * y - (1 - y) * ((1 - 1) / 2) * x -
          (1 - x) * ((1 - 1) / 2) * y - x * (1 - y) * Su - y * (1 - x) * Sv + x * y * Suv -
        (((3 : ℚ) ^ 2 + 1) / 2 - (3 : ℚ) ^ 2 * x - (3 : ℚ) ^ 2 * y + (7 : ℚ) * x * y) =
        (S0 - 5) + (9 - S0 - Su) * x + (9 - S0 - Sv) * y + (Su + Sv + Suv - 11) * x * y := by
      ring
    linarith

/-! ### Step 3: Auxiliary cardinality & algebraic truncation lemmas -/

private lemma slice_truncation_alg {μB0 μC0 p1 p2 q1 q2 αh αd βh βd : ℚ}
    (hp1_ge : μB0 ≤ p1) (hq1_ge : μC0 ≤ q1)
    (hp1_le : p1 ≤ μB0 + αh) (hq1_le : q1 ≤ μC0 + βh)
    (hp2_nn : 0 ≤ p2) (hq2_nn : 0 ≤ q2)
    (hp2_le : p2 ≤ αd) (hq2_le : q2 ≤ βd)
    (hp1_lt1 : μB0 + αh ≤ 3 / 4) (hq1_lt1 : μC0 + βh ≤ 3 / 4)
    (hμB0_le1 : μB0 ≤ 1) (hμC0_le1 : μC0 ≤ 1) :
    (1 - μB0) * (1 - μC0) - (αh + αd) * (1 - μC0) - (βh + βd) * (1 - μB0) + αh * βh ≤
      (1 - (p1 + p2)) * (1 - (q1 + q2)) := by
  have hexp : (1 - (p1 + p2)) * (1 - (q1 + q2)) =
      (1 - p1) * (1 - q1) - p2 * (1 - q1) - q2 * (1 - p1) + p2 * q2 := by ring
  have hprod_ge : (1 - μB0 - αh) * (1 - μC0 - βh) ≤ (1 - p1) * (1 - q1) := by nlinarith
  have h1 : p2 * (1 - q1) ≤ αd * (1 - μC0) := by nlinarith
  have h2 : q2 * (1 - p1) ≤ βd * (1 - μB0) := by nlinarith
  have h3 : (1 - μB0 - αh) * (1 - μC0 - βh) - αd * (1 - μC0) - βd * (1 - μB0) =
      (1 - μB0) * (1 - μC0) - (αh + αd) * (1 - μC0) - (βh + βd) * (1 - μB0) + αh * βh := by ring
  nlinarith [mul_nonneg hp2_nn hq2_nn]

/-- Per-slice cardinality inequality for `E_B ⊆ B`, `E_C ⊆ C`, `E_{BC} ⊆ B × C`. -/
lemma slice_uncovered_card_ge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (EB : Finset α) (EC : Finset β) (EBC : Finset (α × β)) :
    ((Fintype.card α : ℚ) - (EB.card : ℚ)) * ((Fintype.card β : ℚ) - (EC.card : ℚ)) - (EBC.card : ℚ) ≤
      (((Finset.univ : Finset (α × β)).filter
        (fun p => p.1 ∉ EB ∧ p.2 ∉ EC ∧ p ∉ EBC)).card : ℚ) := by
  set R : Finset (α × β) := (Finset.univ \ EB) ×ˢ (Finset.univ \ EC)
  have hRcard : R.card = (Fintype.card α - EB.card) * (Fintype.card β - EC.card) := by
    simp [R, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hsub : R \ EBC ⊆ (Finset.univ : Finset (α × β)).filter (fun p => p.1 ∉ EB ∧ p.2 ∉ EC ∧ p ∉ EBC) := by
    intro p hp
    simp only [Finset.mem_sdiff, R, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hcard1 : R.card - EBC.card ≤ (R \ EBC).card := Finset.le_card_sdiff EBC R
  have hcard2 : (R \ EBC).card ≤
      ((Finset.univ : Finset (α × β)).filter (fun p => p.1 ∉ EB ∧ p.2 ∉ EC ∧ p ∉ EBC)).card :=
    Finset.card_le_card hsub
  have hnat : R.card ≤
      ((Finset.univ : Finset (α × β)).filter (fun p => p.1 ∉ EB ∧ p.2 ∉ EC ∧ p ∉ EBC)).card + EBC.card := by
    omega
  have hEB : EB.card ≤ Fintype.card α := Finset.card_le_univ EB
  have hEC : EC.card ≤ Fintype.card β := Finset.card_le_univ EC
  have hq : (R.card : ℚ) ≤
      (((Finset.univ : Finset (α × β)).filter (fun p => p.1 ∉ EB ∧ p.2 ∉ EC ∧ p ∉ EBC)).card : ℚ) +
        (EBC.card : ℚ) := by
    exact_mod_cast hnat
  rw [hRcard, Nat.cast_mul, Nat.cast_sub hEB, Nat.cast_sub hEC] at hq
  linarith

private lemma min_μ_alg {U0c Xq Xr μB0 μC0 Sα Sβ t3a : ℚ}
    (hU0 : (t3a + 1) / 2 ≤ U0c)
    (hXq0 : 0 ≤ Xq) (hXq4 : Xq ≤ 1 / 4) (hXr0 : 0 ≤ Xr) (hXr4 : Xr ≤ 1 / 4)
    (hμB : μB0 ≤ Xq) (hμC : μC0 ≤ Xr)
    (hSα : Sα ≤ ((t3a - 1) / 2) * Xq) (hSβ : Sβ ≤ ((t3a - 1) / 2) * Xr)
    (ht3 : 1 ≤ t3a) :
    U0c * (1 - Xq) * (1 - Xr) - Sα * (1 - Xr) - Sβ * (1 - Xq) ≤
      U0c * (1 - μB0) * (1 - μC0) - Sα * (1 - μC0) - Sβ * (1 - μB0) := by
  have h1 : 0 ≤ U0c * (1 - Xr) - Sβ := by nlinarith
  have h2 : 0 ≤ U0c * (1 - Xq) - Sα := by nlinarith
  have hU0nn : 0 ≤ U0c := by linarith
  have hδB : 0 ≤ Xq - μB0 := by linarith
  have hδC : 0 ≤ Xr - μC0 := by linarith
  have hid :
      (U0c * (1 - μB0) * (1 - μC0) - Sα * (1 - μC0) - Sβ * (1 - μB0)) -
      (U0c * (1 - Xq) * (1 - Xr) - Sα * (1 - Xr) - Sβ * (1 - Xq)) =
      (Xq - μB0) * (U0c * (1 - Xr) - Sβ) + (Xr - μC0) * (U0c * (1 - Xq) - Sα) +
        (Xq - μB0) * (Xr - μC0) * U0c := by ring
  nlinarith [mul_nonneg hδB h1, mul_nonneg hδC h2, mul_nonneg (mul_nonneg hδB hδC) hU0nn]

private lemma step3_alg {U0c Xq Xr μB0 μC0 Sαh Sαd Sβh Sβd Qhat SEBC t3a t3s : ℚ}
    (hmin_μ : U0c * (1 - Xq) * (1 - Xr) - (Sαh + Sαd) * (1 - Xr) - (Sβh + Sβd) * (1 - Xq) ≤
      U0c * (1 - μB0) * (1 - μC0) - (Sαh + Sαd) * (1 - μC0) - (Sβh + Sβd) * (1 - μB0))
    (hsum_EBC : SEBC ≤ (U0c + (t3a - 1) / 2) * Xq * Xr)
    (hd1 : (1 - Xr) * Sαd ≤ (1 - Xr) * (((t3s - 1) / 2) * Xq))
    (hd2 : (1 - Xq) * Sβd ≤ (1 - Xq) * (((t3s - 1) / 2) * Xr)) :
    U0c * (1 - Xq - Xr)
      - ((t3a - 1) / 2) * Xq * Xr
      - (1 - Xr) * ((t3s - 1) / 2) * Xq
      - (1 - Xq) * ((t3s - 1) / 2) * Xr
      - (1 - Xr) * Sαh
      - (1 - Xq) * Sβh
      + Qhat ≤
    U0c * ((1 - μB0) * (1 - μC0))
      - (Sαh + Sαd) * (1 - μC0)
      - (Sβh + Sβd) * (1 - μB0)
      + Qhat - SEBC := by
  linarith

private lemma step3_ha1_alg {U0c Xq Xr Sαh Sβh Qhat : ℚ}
    (hXq0 : 0 ≤ Xq) (hXq4 : Xq ≤ 1 / 4) (hXr0 : 0 ≤ Xr) (hXr4 : Xr ≤ 1 / 4)
    (hU0 : 2 ≤ U0c) (hα : Sαh ≤ Xq) (hβ : Sβh ≤ Xr) (hQ : 0 ≤ Qhat) :
    2 - 3 * Xq - 3 * Xr + Xq * Xr ≤
      U0c * (1 - Xq - Xr) - Xq * Xr - (1 - Xr) * Sαh - (1 - Xq) * Sβh + Qhat := by
  nlinarith

/-! ### Step 4: Main Lower Bound Theorem -/

set_option maxHeartbeats 800000 in
theorem lower_bound_three_pow_mul {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (res : ℕ → ℤ) :
    exactFormula a b c q r ≤ uncoveredCount (3 ^ a * q ^ b * r ^ c) res := by
  classical
  have h3a_pos : 0 < 3 ^ a := Nat.pow_pos (by decide)
  have hqb_pos : 0 < q ^ b := Nat.pow_pos (by omega)
  have hrc_pos : 0 < r ^ c := Nat.pow_pos (by omega)
  haveI : NeZero (3 ^ a) := ⟨h3a_pos.ne'⟩
  haveI : NeZero (q ^ b) := ⟨hqb_pos.ne'⟩
  haveI : NeZero (r ^ c) := ⟨hrc_pos.ne'⟩
  have hqb_q : (0 : ℚ) < (q : ℚ) ^ b := by positivity
  have hrc_q : (0 : ℚ) < (r : ℚ) ^ c := by positivity
  -- It suffices to prove the rational inequality `(exactFormulaZ : ℚ) ≤ (uncoveredCount : ℚ)`
  suffices hrat : (exactFormulaZ a b c q r : ℚ) ≤ (uncoveredCount (3 ^ a * q ^ b * r ^ c) res : ℚ) by
    have hcast := exactFormula_cast ha hb hc hq5 hr5 hqr hq_prime hr_prime
    have hq' : ((exactFormula a b c q r : ℕ) : ℚ) ≤ (uncoveredCount (3 ^ a * q ^ b * r ^ c) res : ℚ) := by
      have : ((exactFormula a b c q r : ℕ) : ℚ) = (exactFormulaZ a b c q r : ℚ) := by
        exact_mod_cast hcast
      linarith
    exact_mod_cast hq'
  -- Rewrite uncoveredCount via CRT bijection
  rw [uncoveredCount_eq_card_crt hq_prime hr_prime hq5 hr5 hqr res]
  -- Define U0 ⊆ ZMod (3^a): slices not covered by any 3^i (1 ≤ i ≤ a).
  let hitA : (i : ℕ) → i ≤ a → ZMod (3 ^ a) → Prop :=
    fun i hi x => hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i)) x
  let U0 : Finset (ZMod (3 ^ a)) :=
    Finset.univ.filter (fun x => ∀ i : ℕ, (hi : i ≤ a) → 1 ≤ i → ¬ hitA i hi x)
  -- For each x ∈ U0, define EB0, EB2 x, EB x ⊆ ZMod (q^b), EC0, EC2 x, EC x ⊆ ZMod (r^c), EBC x.
  let Bcls : (i j : ℕ) → i ≤ a → j ≤ b → ZMod (3 ^ a) → Finset (ZMod (q ^ b)) :=
    fun i j hi hj x =>
      if hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * q ^ j)) x then
        Finset.univ.filter (fun y => hitsClass (Nat.pow_dvd_pow q hj) (res (3 ^ i * q ^ j)) y)
      else ∅
  let Ccls : (i k : ℕ) → i ≤ a → k ≤ c → ZMod (3 ^ a) → Finset (ZMod (r ^ c)) :=
    fun i k hi hk x =>
      if hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * r ^ k)) x then
        Finset.univ.filter (fun z => hitsClass (Nat.pow_dvd_pow r hk) (res (3 ^ i * r ^ k)) z)
      else ∅
  let BCcls : (i j k : ℕ) → i ≤ a → j ≤ b → k ≤ c → ZMod (3 ^ a) → Finset (ZMod (q ^ b) × ZMod (r ^ c)) :=
    fun i j k hi hj hk x =>
      if hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * q ^ j * r ^ k)) x then
        (Finset.univ.filter (fun y => hitsClass (Nat.pow_dvd_pow q hj) (res (3 ^ i * q ^ j * r ^ k)) y)) ×ˢ
        (Finset.univ.filter (fun z => hitsClass (Nat.pow_dvd_pow r hk) (res (3 ^ i * q ^ j * r ^ k)) z))
      else ∅
  let EB0 : Finset (ZMod (q ^ b)) :=
    (Finset.Icc 1 b).attach.biUnion (fun j => Bcls 0 j.1 (Nat.zero_le a) (Finset.mem_Icc.mp j.2).2 0)
  have hhit0 : ∀ (r0 : ℤ) (x : ZMod (3 ^ a)), hitsClass (Nat.pow_dvd_pow 3 (Nat.zero_le a)) r0 x :=
    hitsClass_pow_zero
  have hBcls0 : ∀ j hj (x : ZMod (3 ^ a)), Bcls 0 j (Nat.zero_le a) hj x = Bcls 0 j (Nat.zero_le a) hj 0 := by
    intro j hj x; simp [Bcls, hhit0]
  have hCcls0 : ∀ k hk (x : ZMod (3 ^ a)), Ccls 0 k (Nat.zero_le a) hk x = Ccls 0 k (Nat.zero_le a) hk 0 := by
    intro k hk x; simp [Ccls, hhit0]
  let EC0 : Finset (ZMod (r ^ c)) :=
    (Finset.Icc 1 c).attach.biUnion (fun k => Ccls 0 k.1 (Nat.zero_le a) (Finset.mem_Icc.mp k.2).2 0)
  let sMax : ℕ := min a 2
  let EB2 : ZMod (3 ^ a) → Finset (ZMod (q ^ b)) := fun x =>
    (Finset.Icc 0 sMax).attach.biUnion fun i =>
      (Finset.Icc 1 b).attach.biUnion fun j =>
        Bcls i.1 j.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)) (Finset.mem_Icc.mp j.2).2 x
  let EB : ZMod (3 ^ a) → Finset (ZMod (q ^ b)) := fun x =>
    (Finset.Icc 0 a).attach.biUnion fun i =>
      (Finset.Icc 1 b).attach.biUnion fun j =>
        Bcls i.1 j.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2 x
  let EC2 : ZMod (3 ^ a) → Finset (ZMod (r ^ c)) := fun x =>
    (Finset.Icc 0 sMax).attach.biUnion fun i =>
      (Finset.Icc 1 c).attach.biUnion fun k =>
        Ccls i.1 k.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)) (Finset.mem_Icc.mp k.2).2 x
  let EC : ZMod (3 ^ a) → Finset (ZMod (r ^ c)) := fun x =>
    (Finset.Icc 0 a).attach.biUnion fun i =>
      (Finset.Icc 1 c).attach.biUnion fun k =>
        Ccls i.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp k.2).2 x
  let EBC : ZMod (3 ^ a) → Finset (ZMod (q ^ b) × ZMod (r ^ c)) := fun x =>
    (Finset.Icc 0 a).attach.biUnion fun i =>
      (Finset.Icc 1 b).attach.biUnion fun j =>
        (Finset.Icc 1 c).attach.biUnion fun k =>
          BCcls i.1 j.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2 (Finset.mem_Icc.mp k.2).2 x
  -- Step A: Show the CRT uncovered count is ≥ ∑ x ∈ U0, |{(y,z) | y ∉ EB x ∧ z ∉ EC x ∧ (y,z) ∉ EBC x}|
  have hcrt_ge_sum :
      ∑ x ∈ U0,
        ((Finset.univ : Finset (ZMod (q ^ b) × ZMod (r ^ c))).filter
          (fun p => p.1 ∉ EB x ∧ p.2 ∉ EC x ∧ p ∉ EBC x)).card ≤
      (crtUncoveredSet a b c q r res).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun s => (s.1, s.2)) ?_ ?_
    · intro ⟨x, y, z⟩ hs
      have hs' := Finset.mem_sigma.mp hs
      have hxU0 := (Finset.mem_filter.mp hs'.1).2
      have hp := (Finset.mem_filter.mp hs'.2).2
      rcases hp with ⟨hyEB, hzEC, hyzEBC⟩
      dsimp only
      rw [Finset.mem_coe, mem_crtUncoveredSet]
      intro i hi j hj k hk hne ⟨h1, h2, h3⟩
      by_cases hj0 : j = 0
      · subst hj0
        by_cases hk0 : k = 0
        · subst hk0
          have hi1 : 1 ≤ i := by omega
          exact hxU0 i hi hi1 (by simpa [hitA] using h1)
        · have hk1 : 1 ≤ k := by omega
          apply hzEC
          simp only [EC, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
          refine ⟨i, ⟨Nat.zero_le i, hi⟩, k, ⟨hk1, hk⟩, ?_⟩
          simp only [Ccls, pow_zero, mul_one] at h1 h3 ⊢
          rw [if_pos h1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      · have hj1 : 1 ≤ j := by omega
        by_cases hk0 : k = 0
        · subst hk0
          apply hyEB
          simp only [EB, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
          refine ⟨i, ⟨Nat.zero_le i, hi⟩, j, ⟨hj1, hj⟩, ?_⟩
          simp only [Bcls, pow_zero, mul_one] at h1 h2 ⊢
          rw [if_pos h1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        · have hk1 : 1 ≤ k := by omega
          apply hyzEBC
          simp only [EBC, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
          refine ⟨i, ⟨Nat.zero_le i, hi⟩, j, ⟨hj1, hj⟩, k, ⟨hk1, hk⟩, ?_⟩
          simp only [BCcls]
          rw [if_pos h1]
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩
    · intro s1 _ s2 _ h
      cases s1; cases s2; simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
  -- Divide everything by `q^b * r^c` and define normalized measures!
  set Xq : ℚ := (geomSum q b : ℚ) / (q : ℚ) ^ b
  set Xr : ℚ := (geomSum r c : ℚ) / (r : ℚ) ^ c
  have hXq_pos : 0 < Xq := by simpa [Xq, Nat.cast_pow] using geomSum_rat_pos (p := q) (e := b) (by omega) hb
  have hXr_pos : 0 < Xr := by simpa [Xr, Nat.cast_pow] using geomSum_rat_pos (p := r) (e := c) (by omega) hc
  have hXq_le : Xq ≤ 1 / 4 := by simpa [Xq, Nat.cast_pow] using geomSum_rat_le_quarter (p := q) (e := b) hq5
  have hXr_le : Xr ≤ 1 / 4 := by simpa [Xr, Nat.cast_pow] using geomSum_rat_le_quarter (p := r) (e := c) hr5
  have hXq_sum : Xq = ∑ j ∈ Finset.Icc 1 b, (1 : ℚ) / (q : ℚ) ^ j := by
    simpa [Xq, Nat.cast_pow] using geomSum_rat_eq_sum_inv q b (by omega)
  have hXr_sum : Xr = ∑ k ∈ Finset.Icc 1 c, (1 : ℚ) / (r : ℚ) ^ k := by
    simpa [Xr, Nat.cast_pow] using geomSum_rat_eq_sum_inv r c (by omega)
  -- Measure helper bounds
  have hBcls_card : ∀ i j hi hj x,
      ((Bcls i j hi hj x).card : ℚ) / (q : ℚ) ^ b =
        (if hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * q ^ j)) x then 1 else 0) *
          ((1 : ℚ) / (q : ℚ) ^ j) := by
    intro i j hi hj x
    haveI : NeZero (q ^ j) := ⟨(Nat.pow_pos (by omega : 0 < q)).ne'⟩
    dsimp only [Bcls]
    split_ifs with h
    · rw [card_filter_hitsClass (Nat.pow_dvd_pow q hj)]
      have hdiv : q ^ b / q ^ j = q ^ (b - j) := by
        rw [Nat.pow_div hj (by omega)]
      rw [hdiv, one_mul, Nat.cast_pow]
      have hmul : (q : ℚ) ^ b = (q : ℚ) ^ (b - j) * (q : ℚ) ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [hmul, div_mul_eq_div_div, div_self (by positivity)]
    · simp
  have hCcls_card : ∀ i k hi hk x,
      ((Ccls i k hi hk x).card : ℚ) / (r : ℚ) ^ c =
        (if hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * r ^ k)) x then 1 else 0) *
          ((1 : ℚ) / (r : ℚ) ^ k) := by
    intro i k hi hk x
    haveI : NeZero (r ^ k) := ⟨(Nat.pow_pos (by omega : 0 < r)).ne'⟩
    dsimp only [Ccls]
    split_ifs with h
    · rw [card_filter_hitsClass (Nat.pow_dvd_pow r hk)]
      have hdiv : r ^ c / r ^ k = r ^ (c - k) := by
        rw [Nat.pow_div hk (by omega)]
      rw [hdiv, one_mul, Nat.cast_pow]
      have hmul : (r : ℚ) ^ c = (r : ℚ) ^ (c - k) * (r : ℚ) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hmul, div_mul_eq_div_div, div_self (by positivity)]
    · simp
  have hBCcls_card : ∀ i j k hi hj hk x,
      ((BCcls i j k hi hj hk x).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c) =
        (if hitsClass (Nat.pow_dvd_pow 3 hi) (res (3 ^ i * q ^ j * r ^ k)) x then 1 else 0) *
          (((1 : ℚ) / (q : ℚ) ^ j) * ((1 : ℚ) / (r : ℚ) ^ k)) := by
    intro i j k hi hj hk x
    haveI : NeZero (q ^ j) := ⟨(Nat.pow_pos (by omega : 0 < q)).ne'⟩
    haveI : NeZero (r ^ k) := ⟨(Nat.pow_pos (by omega : 0 < r)).ne'⟩
    dsimp only [BCcls]
    split_ifs with h
    · rw [Finset.card_product, Nat.cast_mul, card_filter_hitsClass (Nat.pow_dvd_pow q hj),
        card_filter_hitsClass (Nat.pow_dvd_pow r hk),
        Nat.pow_div hj (by omega), Nat.pow_div hk (by omega), Nat.cast_pow, Nat.cast_pow, one_mul]
      have hmq : (q : ℚ) ^ b = (q : ℚ) ^ (b - j) * (q : ℚ) ^ j := by rw [← pow_add]; congr 1; omega
      have hmr : (r : ℚ) ^ c = (r : ℚ) ^ (c - k) * (r : ℚ) ^ k := by rw [← pow_add]; congr 1; omega
      rw [hmq, hmr]
      field_simp
    · simp
  -- Define shallow and deep indicator sums α̂(x), α_deep(x), β̂(x), β_deep(x)
  let αhat : ZMod (3 ^ a) → ℚ := fun x =>
    ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
      (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
          (res (3 ^ i.1 * q ^ j.1)) x then 1 else 0) * ((1 : ℚ) / (q : ℚ) ^ j.1)
  let αdeep : ZMod (3 ^ a) → ℚ := fun x =>
    ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
      (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
          (res (3 ^ i.1 * q ^ j.1)) x then 1 else 0) * ((1 : ℚ) / (q : ℚ) ^ j.1)
  let βhat : ZMod (3 ^ a) → ℚ := fun x =>
    ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
      (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
          (res (3 ^ i.1 * r ^ k.1)) x then 1 else 0) * ((1 : ℚ) / (r : ℚ) ^ k.1)
  let βdeep : ZMod (3 ^ a) → ℚ := fun x =>
    ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
      (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
          (res (3 ^ i.1 * r ^ k.1)) x then 1 else 0) * ((1 : ℚ) / (r : ℚ) ^ k.1)
  -- Define μB0, μC0
  set μB0 : ℚ := (EB0.card : ℚ) / (q : ℚ) ^ b
  set μC0 : ℚ := (EC0.card : ℚ) / (r : ℚ) ^ c
  have hμB0_nonneg : 0 ≤ μB0 := div_nonneg (Nat.cast_nonneg _) hqb_q.le
  have hμC0_nonneg : 0 ≤ μC0 := div_nonneg (Nat.cast_nonneg _) hrc_q.le
  have hμB0_le : μB0 ≤ Xq := by
    have h1 : (EB0.card : ℚ) ≤ ∑ j ∈ (Finset.Icc 1 b).attach,
        ((Bcls 0 j.1 (Nat.zero_le a) (Finset.mem_Icc.mp j.2).2 0).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc μB0 ≤ (∑ j ∈ (Finset.Icc 1 b).attach,
            ((Bcls 0 j.1 (Nat.zero_le a) (Finset.mem_Icc.mp j.2).2 0).card : ℚ)) / (q : ℚ) ^ b :=
          div_le_div_of_nonneg_right h1 hqb_q.le
      _ = ∑ j ∈ (Finset.Icc 1 b).attach,
            ((Bcls 0 j.1 (Nat.zero_le a) (Finset.mem_Icc.mp j.2).2 0).card : ℚ) / (q : ℚ) ^ b :=
          Finset.sum_div _ _ _
      _ = ∑ j ∈ (Finset.Icc 1 b).attach, (1 : ℚ) / (q : ℚ) ^ j.1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hBcls_card 0 j.1 (Nat.zero_le a) (Finset.mem_Icc.mp j.2).2 0, if_pos (hhit0 _ _), one_mul]
      _ = Xq := by rw [hXq_sum, Finset.sum_attach (Finset.Icc 1 b) (fun j => (1 : ℚ) / (q : ℚ) ^ j)]
  have hμC0_le : μC0 ≤ Xr := by
    have h1 : (EC0.card : ℚ) ≤ ∑ k ∈ (Finset.Icc 1 c).attach,
        ((Ccls 0 k.1 (Nat.zero_le a) (Finset.mem_Icc.mp k.2).2 0).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc μC0 ≤ (∑ k ∈ (Finset.Icc 1 c).attach,
            ((Ccls 0 k.1 (Nat.zero_le a) (Finset.mem_Icc.mp k.2).2 0).card : ℚ)) / (r : ℚ) ^ c :=
          div_le_div_of_nonneg_right h1 hrc_q.le
      _ = ∑ k ∈ (Finset.Icc 1 c).attach,
            ((Ccls 0 k.1 (Nat.zero_le a) (Finset.mem_Icc.mp k.2).2 0).card : ℚ) / (r : ℚ) ^ c :=
          Finset.sum_div _ _ _
      _ = ∑ k ∈ (Finset.Icc 1 c).attach, (1 : ℚ) / (r : ℚ) ^ k.1 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hCcls_card 0 k.1 (Nat.zero_le a) (Finset.mem_Icc.mp k.2).2 0, if_pos (hhit0 _ _), one_mul]
      _ = Xr := by rw [hXr_sum, Finset.sum_attach (Finset.Icc 1 c) (fun k => (1 : ℚ) / (r : ℚ) ^ k)]
  have hEB0_sub_EB2 : ∀ x, EB0 ⊆ EB2 x := by
    intro x y hy
    simp only [EB0, EB2, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc] at hy ⊢
    rcases hy with ⟨j, hj, hyj⟩
    refine ⟨0, ⟨le_refl 0, Nat.zero_le sMax⟩, j, hj, ?_⟩
    rwa [hBcls0 j hj.2 x]
  have hEB2_sub_EB : ∀ x, EB2 x ⊆ EB x := by
    intro x y hy
    simp only [EB2, EB, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc] at hy ⊢
    rcases hy with ⟨i, hi, j, hj, hyij⟩
    exact ⟨i, ⟨hi.1, le_trans hi.2 (min_le_left a 2)⟩, j, hj, hyij⟩
  have hEC0_sub_EC2 : ∀ x, EC0 ⊆ EC2 x := by
    intro x z hz
    simp only [EC0, EC2, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨k, hk, hzk⟩
    refine ⟨0, ⟨le_refl 0, Nat.zero_le sMax⟩, k, hk, ?_⟩
    rwa [hCcls0 k hk.2 x]
  have hEC2_sub_EC : ∀ x, EC2 x ⊆ EC x := by
    intro x z hz
    simp only [EC2, EC, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨i, hi, k, hk, hzik⟩
    exact ⟨i, ⟨hi.1, le_trans hi.2 (min_le_left a 2)⟩, k, hk, hzik⟩
  have hEB2_diff : ∀ x, (((EB2 x \ EB0).card : ℚ) / (q : ℚ) ^ b) ≤ αhat x := by
    intro x
    have hsub : EB2 x \ EB0 ⊆
        (Finset.Icc 1 sMax).attach.biUnion fun i =>
          (Finset.Icc 1 b).attach.biUnion fun j =>
            Bcls i.1 j.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)) (Finset.mem_Icc.mp j.2).2 x := by
      intro y hy
      simp only [Finset.mem_sdiff, EB2, EB0, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Icc] at hy ⊢
      rcases hy with ⟨⟨i, ⟨hi0, his⟩, j, hj, hyij⟩, hnot⟩
      by_cases hi : i = 0
      · subst hi; exfalso; apply hnot; exact ⟨j, hj, by rwa [← hBcls0 j hj.2 x]⟩
      · exact ⟨i, ⟨by omega, his⟩, j, hj, hyij⟩
    have hc : ((EB2 x \ EB0).card : ℚ) ≤
        ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
          ((Bcls i.1 j.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2))
            (Finset.mem_Icc.mp j.2).2 x).card : ℚ) := by
      have h1 : (EB2 x \ EB0).card ≤
          ((Finset.Icc 1 sMax).attach.biUnion fun i =>
            (Finset.Icc 1 b).attach.biUnion fun j =>
              Bcls i.1 j.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2))
                (Finset.mem_Icc.mp j.2).2 x).card := Finset.card_le_card hsub
      have h2 := h1.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      exact_mod_cast h2
    calc ((EB2 x \ EB0).card : ℚ) / (q : ℚ) ^ b
        ≤ (∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
            ((Bcls i.1 j.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2))
              (Finset.mem_Icc.mp j.2).2 x).card : ℚ)) / (q : ℚ) ^ b :=
          div_le_div_of_nonneg_right hc hqb_q.le
      _ = αhat x := by
          dsimp only [αhat]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ =>
            hBcls_card i.1 j.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2))
              (Finset.mem_Icc.mp j.2).2 x
  have hEB_deep : ∀ x, (((EB x \ EB2 x).card : ℚ) / (q : ℚ) ^ b) ≤ αdeep x := by
    intro x
    have hsub : EB x \ EB2 x ⊆
        (Finset.Icc (sMax + 1) a).attach.biUnion fun i =>
          (Finset.Icc 1 b).attach.biUnion fun j =>
            Bcls i.1 j.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2 x := by
      intro y hy
      simp only [Finset.mem_sdiff, EB, EB2, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Icc] at hy ⊢
      rcases hy with ⟨⟨i, ⟨hi0, hia⟩, j, hj, hyij⟩, hnot⟩
      by_cases his : i ≤ sMax
      · exfalso; exact hnot ⟨i, ⟨hi0, his⟩, j, hj, hyij⟩
      · exact ⟨i, ⟨by omega, hia⟩, j, hj, hyij⟩
    have hc : ((EB x \ EB2 x).card : ℚ) ≤
        ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
          ((Bcls i.1 j.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2 x).card : ℚ) := by
      have h1 := (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      exact_mod_cast h1
    calc ((EB x \ EB2 x).card : ℚ) / (q : ℚ) ^ b
        ≤ (∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
            ((Bcls i.1 j.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2 x).card : ℚ)) / (q : ℚ) ^ b :=
          div_le_div_of_nonneg_right hc hqb_q.le
      _ = αdeep x := by
          dsimp only [αdeep]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ =>
            hBcls_card i.1 j.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2 x
  have hEC2_diff : ∀ x, (((EC2 x \ EC0).card : ℚ) / (r : ℚ) ^ c) ≤ βhat x := by
    intro x
    have hsub : EC2 x \ EC0 ⊆
        (Finset.Icc 1 sMax).attach.biUnion fun i =>
          (Finset.Icc 1 c).attach.biUnion fun k =>
            Ccls i.1 k.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)) (Finset.mem_Icc.mp k.2).2 x := by
      intro z hz
      simp only [Finset.mem_sdiff, EC2, EC0, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Icc] at hz ⊢
      rcases hz with ⟨⟨i, ⟨hi0, his⟩, k, hk, hzik⟩, hnot⟩
      by_cases hi : i = 0
      · subst hi; exfalso; apply hnot; exact ⟨k, hk, by rwa [← hCcls0 k hk.2 x]⟩
      · exact ⟨i, ⟨by omega, his⟩, k, hk, hzik⟩
    have hc : ((EC2 x \ EC0).card : ℚ) ≤
        ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
          ((Ccls i.1 k.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2))
            (Finset.mem_Icc.mp k.2).2 x).card : ℚ) := by
      have h1 := (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      exact_mod_cast h1
    calc ((EC2 x \ EC0).card : ℚ) / (r : ℚ) ^ c
        ≤ (∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
            ((Ccls i.1 k.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2))
              (Finset.mem_Icc.mp k.2).2 x).card : ℚ)) / (r : ℚ) ^ c :=
          div_le_div_of_nonneg_right hc hrc_q.le
      _ = βhat x := by
          dsimp only [βhat]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ =>
            hCcls_card i.1 k.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2))
              (Finset.mem_Icc.mp k.2).2 x
  have hEC_deep : ∀ x, (((EC x \ EC2 x).card : ℚ) / (r : ℚ) ^ c) ≤ βdeep x := by
    intro x
    have hsub : EC x \ EC2 x ⊆
        (Finset.Icc (sMax + 1) a).attach.biUnion fun i =>
          (Finset.Icc 1 c).attach.biUnion fun k =>
            Ccls i.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp k.2).2 x := by
      intro z hz
      simp only [Finset.mem_sdiff, EC, EC2, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Icc] at hz ⊢
      rcases hz with ⟨⟨i, ⟨hi0, hia⟩, k, hk, hzik⟩, hnot⟩
      by_cases his : i ≤ sMax
      · exfalso; exact hnot ⟨i, ⟨hi0, his⟩, k, hk, hzik⟩
      · exact ⟨i, ⟨by omega, hia⟩, k, hk, hzik⟩
    have hc : ((EC x \ EC2 x).card : ℚ) ≤
        ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
          ((Ccls i.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp k.2).2 x).card : ℚ) := by
      have h1 := (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      exact_mod_cast h1
    calc ((EC x \ EC2 x).card : ℚ) / (r : ℚ) ^ c
        ≤ (∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
            ((Ccls i.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp k.2).2 x).card : ℚ)) / (r : ℚ) ^ c :=
          div_le_div_of_nonneg_right hc hrc_q.le
      _ = βdeep x := by
          dsimp only [βdeep]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ =>
            hCcls_card i.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp k.2).2 x
  have hαhat_le : ∀ x, αhat x ≤ 2 * Xq := by
    intro x
    calc αhat x
        ≤ ∑ _i ∈ (Finset.Icc 1 sMax).attach, ∑ j ∈ (Finset.Icc 1 b).attach, (1 : ℚ) / (q : ℚ) ^ j.1 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · rw [one_mul]
          · rw [zero_mul]; exact div_nonneg zero_le_one (by positivity)
      _ = ((Finset.Icc 1 sMax).card : ℚ) * Xq := by
          have hinner : ∑ j ∈ (Finset.Icc 1 b).attach, (1 : ℚ) / (q : ℚ) ^ j.1 = Xq := by
            rw [hXq_sum, Finset.sum_attach (Finset.Icc 1 b) (fun j => (1 : ℚ) / (q : ℚ) ^ j)]
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, hinner]
      _ ≤ 2 * Xq := by
          have hs : (Finset.Icc 1 sMax).card ≤ 2 := by
            rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hXq_pos.le
  have hβhat_le : ∀ x, βhat x ≤ 2 * Xr := by
    intro x
    calc βhat x
        ≤ ∑ _i ∈ (Finset.Icc 1 sMax).attach, ∑ k ∈ (Finset.Icc 1 c).attach, (1 : ℚ) / (r : ℚ) ^ k.1 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · rw [one_mul]
          · rw [zero_mul]; exact div_nonneg zero_le_one (by positivity)
      _ = ((Finset.Icc 1 sMax).card : ℚ) * Xr := by
          have hinner : ∑ k ∈ (Finset.Icc 1 c).attach, (1 : ℚ) / (r : ℚ) ^ k.1 = Xr := by
            rw [hXr_sum, Finset.sum_attach (Finset.Icc 1 c) (fun k => (1 : ℚ) / (r : ℚ) ^ k)]
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, hinner]
      _ ≤ 2 * Xr := by
          have hs : (Finset.Icc 1 sMax).card ≤ 2 := by
            rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hXr_pos.le
  have hslice : ∀ x ∈ U0,
      (1 - μB0) * (1 - μC0) - (αhat x + αdeep x) * (1 - μC0) - (βhat x + βdeep x) * (1 - μB0)
        + αhat x * βhat x - ((EBC x).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c) ≤
      (((Finset.univ : Finset (ZMod (q ^ b) × ZMod (r ^ c))).filter
          (fun p => p.1 ∉ EB x ∧ p.2 ∉ EC x ∧ p ∉ EBC x)).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c) := by
    intro x _
    have hcard := slice_uncovered_card_ge (EB x) (EC x) (EBC x)
    simp only [ZMod.card, Nat.cast_pow] at hcard
    have hdiv : (1 - ((EB x).card : ℚ) / (q : ℚ) ^ b) * (1 - ((EC x).card : ℚ) / (r : ℚ) ^ c) -
        ((EBC x).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c) ≤
        (((Finset.univ : Finset (ZMod (q ^ b) × ZMod (r ^ c))).filter
          (fun p => p.1 ∉ EB x ∧ p.2 ∉ EC x ∧ p ∉ EBC x)).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c) := by
      have hdiv' := div_le_div_of_nonneg_right hcard (mul_pos hqb_q hrc_q).le
      convert hdiv' using 1
      field_simp
    refine le_trans ?_ hdiv
    set p1 : ℚ := ((EB2 x).card : ℚ) / (q : ℚ) ^ b
    set p2 : ℚ := ((EB x \ EB2 x).card : ℚ) / (q : ℚ) ^ b
    set q1 : ℚ := ((EC2 x).card : ℚ) / (r : ℚ) ^ c
    set q2 : ℚ := ((EC x \ EC2 x).card : ℚ) / (r : ℚ) ^ c
    have hp_sum : ((EB x).card : ℚ) / (q : ℚ) ^ b = p1 + p2 := by
      have h := Finset.card_sdiff_add_card_eq_card (hEB2_sub_EB x)
      have hq' : ((EB x \ EB2 x).card : ℚ) + ((EB2 x).card : ℚ) = ((EB x).card : ℚ) := by exact_mod_cast h
      dsimp only [p1, p2]; rw [← add_div, add_comm, hq']
    have hq_sum : ((EC x).card : ℚ) / (r : ℚ) ^ c = q1 + q2 := by
      have h := Finset.card_sdiff_add_card_eq_card (hEC2_sub_EC x)
      have hq' : ((EC x \ EC2 x).card : ℚ) + ((EC2 x).card : ℚ) = ((EC x).card : ℚ) := by exact_mod_cast h
      dsimp only [q1, q2]; rw [← add_div, add_comm, hq']
    have hp1_ge : μB0 ≤ p1 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (hEB0_sub_EB2 x)) hqb_q.le
    have hq1_ge : μC0 ≤ q1 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (hEC0_sub_EC2 x)) hrc_q.le
    have hp1_le : p1 ≤ μB0 + αhat x := by
      have h := Finset.card_sdiff_add_card_eq_card (hEB0_sub_EB2 x)
      have hq' : ((EB2 x \ EB0).card : ℚ) + (EB0.card : ℚ) = ((EB2 x).card : ℚ) := by exact_mod_cast h
      have hdiff := hEB2_diff x
      have : p1 = μB0 + ((EB2 x \ EB0).card : ℚ) / (q : ℚ) ^ b := by
        dsimp only [p1, μB0]; rw [← add_div, add_comm, hq']
      linarith
    have hq1_le : q1 ≤ μC0 + βhat x := by
      have h := Finset.card_sdiff_add_card_eq_card (hEC0_sub_EC2 x)
      have hq' : ((EC2 x \ EC0).card : ℚ) + (EC0.card : ℚ) = ((EC2 x).card : ℚ) := by exact_mod_cast h
      have hdiff := hEC2_diff x
      have : q1 = μC0 + ((EC2 x \ EC0).card : ℚ) / (r : ℚ) ^ c := by
        dsimp only [q1, μC0]; rw [← add_div, add_comm, hq']
      linarith
    have hp2_nn : 0 ≤ p2 := div_nonneg (Nat.cast_nonneg _) hqb_q.le
    have hq2_nn : 0 ≤ q2 := div_nonneg (Nat.cast_nonneg _) hrc_q.le
    have hp2_le : p2 ≤ αdeep x := hEB_deep x
    have hq2_le : q2 ≤ βdeep x := hEC_deep x
    have hp1_lt1 : μB0 + αhat x ≤ 3 / 4 := by linarith [hαhat_le x]
    have hq1_lt1 : μC0 + βhat x ≤ 3 / 4 := by linarith [hβhat_le x]
    rw [hp_sum, hq_sum]
    have hmain := slice_truncation_alg hp1_ge hq1_ge hp1_le hq1_le hp2_nn hq2_nn hp2_le hq2_le
      hp1_lt1 hq1_lt1 (by linarith) (by linarith)
    linarith
  -- Sum hslice over x ∈ U0
  have hsum_slice := Finset.sum_le_sum hslice
  -- Bound |U0| ≥ (3^a + 1)/2
  have hU0_ge : ((3 : ℚ) ^ a + 1) / 2 ≤ (U0.card : ℚ) := by
    have hcomp : Finset.univ \ U0 ⊆
        (Finset.Icc 1 a).attach.biUnion fun i =>
          Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA i.1 (Finset.mem_Icc.mp i.2).2 x) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U0, Finset.mem_filter, not_forall,
        Classical.not_not, Finset.mem_biUnion, Finset.mem_attach, Subtype.exists, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨i, hi, hi1, hhit⟩
      exact ⟨i, ⟨hi1, hi⟩, hhit⟩
    have hcomp_card : (Finset.univ \ U0).card ≤ (3 ^ a - 1) / 2 := by
      calc (Finset.univ \ U0).card
          ≤ ((Finset.Icc 1 a).attach.biUnion fun i =>
              Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA i.1 (Finset.mem_Icc.mp i.2).2 x)).card :=
            Finset.card_le_card hcomp
        _ ≤ ∑ i ∈ (Finset.Icc 1 a).attach,
              (Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA i.1 (Finset.mem_Icc.mp i.2).2 x)).card :=
            Finset.card_biUnion_le
        _ = ∑ i ∈ (Finset.Icc 1 a).attach, 3 ^ (a - i.1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            haveI : NeZero (3 ^ i.1) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
            rw [card_filter_hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2),
              Nat.pow_div (Finset.mem_Icc.mp i.2).2 (by decide)]
        _ = ∑ i ∈ Finset.Icc 1 a, 3 ^ (a - i) :=
            Finset.sum_attach (Finset.Icc 1 a) (fun i => 3 ^ (a - i))
        _ = (3 ^ a - 1) / 2 := by simpa using sum_three_pow_tail a 0 (Nat.zero_le a)
    have htot : U0.card + (Finset.univ \ U0).card = 3 ^ a := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U0), Finset.card_univ, ZMod.card]
    have h2 := two_mul_half_three_pow_sub_one a
    have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
    have hU0_nat : 3 ^ a + 1 ≤ 2 * U0.card := by omega
    have hq' : ((3 ^ a + 1 : ℕ) : ℚ) ≤ ((2 * U0.card : ℕ) : ℚ) := by exact_mod_cast hU0_nat
    push_cast at hq'
    linarith
  -- Bound sums of αhat+αdeep, βhat+βdeep, αdeep, βdeep, and EBC over x ∈ U0!
  have hsum_hit : ∀ (i : ℕ) (hi : i ≤ a) (r0 : ℤ),
      ∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 hi) r0 x then (1 : ℚ) else 0) ≤
        ((3 ^ (a - i) : ℕ) : ℚ) := by
    intro i hi r0
    haveI : NeZero (3 ^ i) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
    calc ∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 hi) r0 x then (1 : ℚ) else 0)
        ≤ ∑ x : ZMod (3 ^ a), (if hitsClass (Nat.pow_dvd_pow 3 hi) r0 x then (1 : ℚ) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => by split_ifs <;> norm_num
      _ = ((Finset.univ.filter (fun x : ZMod (3 ^ a) => hitsClass (Nat.pow_dvd_pow 3 hi) r0 x)).card : ℚ) := by
          rw [Finset.sum_boole]
      _ = ((3 ^ (a - i) : ℕ) : ℚ) := by
          rw [card_filter_hitsClass (Nat.pow_dvd_pow 3 hi), Nat.pow_div hi (by decide)]
  -- Bound ∑_{x ∈ U0} αdeep x ≤ ((3^(a - sMax) - 1)/2) * Xq
  have hsum_αdeep : ∑ x ∈ U0, αdeep x ≤ (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xq := by
    have hswap : ∑ x ∈ U0, αdeep x =
        ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
          (∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
              (res (3 ^ i.1 * q ^ j.1)) x then (1 : ℚ) else 0)) * ((1 : ℚ) / (q : ℚ) ^ j.1) := by
      simp only [αdeep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
    rw [hswap]
    calc _ ≤ ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
            ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (q : ℚ) ^ j.1) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (hsum_hit i.1 (Finset.mem_Icc.mp i.2).2 _) (by positivity)
      _ = (∑ i ∈ Finset.Icc (sMax + 1) a, ((3 ^ (a - i) : ℕ) : ℚ)) * Xq := by
          have hinner : ∀ i : {x // x ∈ Finset.Icc (sMax + 1) a},
              ∑ j ∈ (Finset.Icc 1 b).attach, ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (q : ℚ) ^ j.1) =
              ((3 ^ (a - i.1) : ℕ) : ℚ) * Xq := fun i => by
            rw [← Finset.mul_sum, hXq_sum, Finset.sum_attach (Finset.Icc 1 b) (fun j => (1 : ℚ) / (q : ℚ) ^ j)]
          simp only [hinner, ← Finset.sum_mul]
          rw [Finset.sum_attach (Finset.Icc (sMax + 1) a) (fun i => ((3 ^ (a - i) : ℕ) : ℚ))]
      _ = (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xq := by
          rw [sum_three_pow_tail_rat a sMax (min_le_left a 2)]
  have hsum_βdeep : ∑ x ∈ U0, βdeep x ≤ (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xr := by
    have hswap : ∑ x ∈ U0, βdeep x =
        ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
          (∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
              (res (3 ^ i.1 * r ^ k.1)) x then (1 : ℚ) else 0)) * ((1 : ℚ) / (r : ℚ) ^ k.1) := by
      simp only [βdeep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
    rw [hswap]
    calc _ ≤ ∑ i ∈ (Finset.Icc (sMax + 1) a).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
            ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ k.1) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right (hsum_hit i.1 (Finset.mem_Icc.mp i.2).2 _) (by positivity)
      _ = (∑ i ∈ Finset.Icc (sMax + 1) a, ((3 ^ (a - i) : ℕ) : ℚ)) * Xr := by
          have hinner : ∀ i : {x // x ∈ Finset.Icc (sMax + 1) a},
              ∑ k ∈ (Finset.Icc 1 c).attach, ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ k.1) =
              ((3 ^ (a - i.1) : ℕ) : ℚ) * Xr := fun i => by
            rw [← Finset.mul_sum, hXr_sum, Finset.sum_attach (Finset.Icc 1 c) (fun k => (1 : ℚ) / (r : ℚ) ^ k)]
          simp only [hinner, ← Finset.sum_mul]
          rw [Finset.sum_attach (Finset.Icc (sMax + 1) a) (fun i => ((3 ^ (a - i) : ℕ) : ℚ))]
      _ = (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xr := by
          rw [sum_three_pow_tail_rat a sMax (min_le_left a 2)]
  -- Also bound total Sα = ∑_{x ∈ U0} (αhat x + αdeep x) ≤ ((3^a - 1)/2) * Xq, and similarly Sβ
  have hsum_αhat_le : ∑ x ∈ U0, αhat x ≤ (((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2) * Xq := by
    have hswap : ∑ x ∈ U0, αhat x =
        ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
          (∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
              (res (3 ^ i.1 * q ^ j.1)) x then (1 : ℚ) else 0)) * ((1 : ℚ) / (q : ℚ) ^ j.1) := by
      simp only [αhat]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
    rw [hswap]
    have hIcc_split : ∑ i ∈ Finset.Icc 1 sMax, ((3 ^ (a - i) : ℕ) : ℚ) =
        ((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2 := by
      have h1 := sum_three_pow_tail_rat a 0 (Nat.zero_le a)
      have h2 := sum_three_pow_tail_rat a sMax (min_le_left a 2)
      have hdisj : Disjoint (Finset.Icc 1 sMax) (Finset.Icc (sMax + 1) a) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_Icc] at hi1 hi2; omega
      have hunion : Finset.Icc 1 sMax ∪ Finset.Icc (sMax + 1) a = Finset.Icc 1 a := by
        ext i; simp only [Finset.mem_union, Finset.mem_Icc]; have := min_le_left a 2; omega
      have hsum_u : (∑ i ∈ Finset.Icc 1 sMax, ((3 ^ (a - i) : ℕ) : ℚ)) +
          (∑ i ∈ Finset.Icc (sMax + 1) a, ((3 ^ (a - i) : ℕ) : ℚ)) =
          ∑ i ∈ Finset.Icc 1 a, ((3 ^ (a - i) : ℕ) : ℚ) := by
        rw [← Finset.sum_union hdisj, hunion]
      simp only [Nat.sub_zero, zero_add] at h1
      linarith
    calc _ ≤ ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
            ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (q : ℚ) ^ j.1) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right
            (hsum_hit i.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)) _) (by positivity)
      _ = (∑ i ∈ Finset.Icc 1 sMax, ((3 ^ (a - i) : ℕ) : ℚ)) * Xq := by
          have hinner : ∀ i : {x // x ∈ Finset.Icc 1 sMax},
              ∑ j ∈ (Finset.Icc 1 b).attach, ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (q : ℚ) ^ j.1) =
              ((3 ^ (a - i.1) : ℕ) : ℚ) * Xq := fun i => by
            rw [← Finset.mul_sum, hXq_sum, Finset.sum_attach (Finset.Icc 1 b) (fun j => (1 : ℚ) / (q : ℚ) ^ j)]
          simp only [hinner, ← Finset.sum_mul]
          rw [Finset.sum_attach (Finset.Icc 1 sMax) (fun i => ((3 ^ (a - i) : ℕ) : ℚ))]
      _ = (((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2) * Xq := by rw [hIcc_split]
  have hsum_βhat_le : ∑ x ∈ U0, βhat x ≤ (((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2) * Xr := by
    have hswap : ∑ x ∈ U0, βhat x =
        ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
          (∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
              (res (3 ^ i.1 * r ^ k.1)) x then (1 : ℚ) else 0)) * ((1 : ℚ) / (r : ℚ) ^ k.1) := by
      simp only [βhat]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
    rw [hswap]
    have hIcc_split : ∑ i ∈ Finset.Icc 1 sMax, ((3 ^ (a - i) : ℕ) : ℚ) =
        ((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2 := by
      have h1 := sum_three_pow_tail_rat a 0 (Nat.zero_le a)
      have h2 := sum_three_pow_tail_rat a sMax (min_le_left a 2)
      have hdisj : Disjoint (Finset.Icc 1 sMax) (Finset.Icc (sMax + 1) a) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_Icc] at hi1 hi2; omega
      have hunion : Finset.Icc 1 sMax ∪ Finset.Icc (sMax + 1) a = Finset.Icc 1 a := by
        ext i; simp only [Finset.mem_union, Finset.mem_Icc]; have := min_le_left a 2; omega
      have hsum_u : (∑ i ∈ Finset.Icc 1 sMax, ((3 ^ (a - i) : ℕ) : ℚ)) +
          (∑ i ∈ Finset.Icc (sMax + 1) a, ((3 ^ (a - i) : ℕ) : ℚ)) =
          ∑ i ∈ Finset.Icc 1 a, ((3 ^ (a - i) : ℕ) : ℚ) := by
        rw [← Finset.sum_union hdisj, hunion]
      simp only [Nat.sub_zero, zero_add] at h1
      linarith
    calc _ ≤ ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
            ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ k.1) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right
            (hsum_hit i.1 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)) _) (by positivity)
      _ = (∑ i ∈ Finset.Icc 1 sMax, ((3 ^ (a - i) : ℕ) : ℚ)) * Xr := by
          have hinner : ∀ i : {x // x ∈ Finset.Icc 1 sMax},
              ∑ k ∈ (Finset.Icc 1 c).attach, ((3 ^ (a - i.1) : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ k.1) =
              ((3 ^ (a - i.1) : ℕ) : ℚ) * Xr := fun i => by
            rw [← Finset.mul_sum, hXr_sum, Finset.sum_attach (Finset.Icc 1 c) (fun k => (1 : ℚ) / (r : ℚ) ^ k)]
          simp only [hinner, ← Finset.sum_mul]
          rw [Finset.sum_attach (Finset.Icc 1 sMax) (fun i => ((3 ^ (a - i) : ℕ) : ℚ))]
      _ = (((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2) * Xr := by rw [hIcc_split]
  -- Bound ∑_{x ∈ U0} |EBC x| / (q^b r^c) ≤ (|U0| + (3^a - 1)/2) * Xq * Xr
  have hsum_EBC :
      ∑ x ∈ U0, ((EBC x).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c) ≤
        ((U0.card : ℚ) + ((3 : ℚ) ^ a - 1) / 2) * Xq * Xr := by
    have hpt : ∀ x ∈ U0, ((EBC x).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c) ≤
        ∑ i ∈ (Finset.Icc 0 a).attach, ∑ j ∈ (Finset.Icc 1 b).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
          (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
              (res (3 ^ i.1 * q ^ j.1 * r ^ k.1)) x then (1 : ℚ) else 0) *
            (((1 : ℚ) / (q : ℚ) ^ j.1) * ((1 : ℚ) / (r : ℚ) ^ k.1)) := by
      intro x _
      have hc : ((EBC x).card : ℚ) ≤
          ∑ i ∈ (Finset.Icc 0 a).attach, ∑ j ∈ (Finset.Icc 1 b).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
            ((BCcls i.1 j.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2
              (Finset.mem_Icc.mp k.2).2 x).card : ℚ) := by
        have h1 : (EBC x).card ≤
            ∑ i ∈ (Finset.Icc 0 a).attach, ∑ j ∈ (Finset.Icc 1 b).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
              (BCcls i.1 j.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2
                (Finset.mem_Icc.mp k.2).2 x).card :=
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ =>
            Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        exact_mod_cast h1
      calc ((EBC x).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c)
          ≤ (∑ i ∈ (Finset.Icc 0 a).attach, ∑ j ∈ (Finset.Icc 1 b).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
              ((BCcls i.1 j.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2
                (Finset.mem_Icc.mp k.2).2 x).card : ℚ)) / ((q : ℚ) ^ b * (r : ℚ) ^ c) :=
            div_le_div_of_nonneg_right hc (mul_pos hqb_q hrc_q).le
        _ = _ := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ =>
              hBCcls_card i.1 j.1 k.1 (Finset.mem_Icc.mp i.2).2 (Finset.mem_Icc.mp j.2).2
                (Finset.mem_Icc.mp k.2).2 x
    calc ∑ x ∈ U0, ((EBC x).card : ℚ) / ((q : ℚ) ^ b * (r : ℚ) ^ c)
        ≤ ∑ x ∈ U0, ∑ i ∈ (Finset.Icc 0 a).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
            ∑ k ∈ (Finset.Icc 1 c).attach,
              (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
                  (res (3 ^ i.1 * q ^ j.1 * r ^ k.1)) x then (1 : ℚ) else 0) *
                (((1 : ℚ) / (q : ℚ) ^ j.1) * ((1 : ℚ) / (r : ℚ) ^ k.1)) :=
          Finset.sum_le_sum hpt
      _ = ∑ i ∈ (Finset.Icc 0 a).attach, ∑ j ∈ (Finset.Icc 1 b).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
            (∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
                (res (3 ^ i.1 * q ^ j.1 * r ^ k.1)) x then (1 : ℚ) else 0)) *
              (((1 : ℚ) / (q : ℚ) ^ j.1) * ((1 : ℚ) / (r : ℚ) ^ k.1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul]
      _ ≤ ∑ i ∈ (Finset.Icc 0 a).attach, ∑ j ∈ (Finset.Icc 1 b).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
            (if i.1 = 0 then (U0.card : ℚ) else ((3 ^ (a - i.1) : ℕ) : ℚ)) *
              (((1 : ℚ) / (q : ℚ) ^ j.1) * ((1 : ℚ) / (r : ℚ) ^ k.1)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          split_ifs with hi0
          · calc ∑ x ∈ U0, (if hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2)
                    (res (3 ^ i.1 * q ^ j.1 * r ^ k.1)) x then (1 : ℚ) else 0)
                ≤ ∑ _x ∈ U0, (1 : ℚ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
              _ = (U0.card : ℚ) := by simp
          · exact hsum_hit i.1 (Finset.mem_Icc.mp i.2).2 _
      _ = (∑ i ∈ Finset.Icc 0 a, if i = 0 then (U0.card : ℚ) else ((3 ^ (a - i) : ℕ) : ℚ)) * Xq * Xr := by
          have hinner : ∀ i : {x // x ∈ Finset.Icc 0 a},
              ∑ j ∈ (Finset.Icc 1 b).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
                (if i.1 = 0 then (U0.card : ℚ) else ((3 ^ (a - i.1) : ℕ) : ℚ)) *
                  (((1 : ℚ) / (q : ℚ) ^ j.1) * ((1 : ℚ) / (r : ℚ) ^ k.1)) =
                (if i.1 = 0 then (U0.card : ℚ) else ((3 ^ (a - i.1) : ℕ) : ℚ)) * (Xq * Xr) := fun i => by
            have hk_sum : ∀ j : {x // x ∈ Finset.Icc 1 b},
                ∑ k ∈ (Finset.Icc 1 c).attach,
                  (if i.1 = 0 then (U0.card : ℚ) else ((3 ^ (a - i.1) : ℕ) : ℚ)) *
                    (((1 : ℚ) / (q : ℚ) ^ j.1) * ((1 : ℚ) / (r : ℚ) ^ k.1)) =
                  (if i.1 = 0 then (U0.card : ℚ) else ((3 ^ (a - i.1) : ℕ) : ℚ)) *
                    ((1 : ℚ) / (q : ℚ) ^ j.1) * Xr := fun j => by
              simp only [← mul_assoc, ← Finset.mul_sum, hXr_sum]
              rw [Finset.sum_attach (Finset.Icc 1 c) (fun k => (1 : ℚ) / (r : ℚ) ^ k)]
            simp only [hk_sum, ← Finset.sum_mul, ← Finset.mul_sum, hXq_sum]
            rw [Finset.sum_attach (Finset.Icc 1 b) (fun j => (1 : ℚ) / (q : ℚ) ^ j)]
            ring
          simp only [hinner, ← Finset.sum_mul, mul_assoc]
          congr 1
          exact Finset.sum_attach (Finset.Icc 0 a) (fun i => if i = 0 then (U0.card : ℚ) else ((3 ^ (a - i) : ℕ) : ℚ))
      _ = ((U0.card : ℚ) + ((3 : ℚ) ^ a - 1) / 2) * Xq * Xr := by
          have h0 : Finset.Icc 0 a = insert 0 (Finset.Icc 1 a) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h0, Finset.sum_insert (by simp)]
          simp only [↓reduceIte]
          have htail : ∑ i ∈ Finset.Icc 1 a, (if i = 0 then (U0.card : ℚ) else ((3 ^ (a - i) : ℕ) : ℚ)) =
              ((3 : ℚ) ^ a - 1) / 2 := by
            calc _ = ∑ i ∈ Finset.Icc 1 a, ((3 ^ (a - i) : ℕ) : ℚ) := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have : i ≠ 0 := by simp only [Finset.mem_Icc] at hi; omega
                  simp [this]
              _ = ((3 : ℚ) ^ a - 1) / 2 := by simpa using sum_three_pow_tail_rat a 0 (Nat.zero_le a)
          rw [htail]
  -- Step 3: Minimize in `(μB0, μC0)` at `(Xq, Xr)`!
  set Sα : ℚ := ∑ x ∈ U0, (αhat x + αdeep x)
  set Sβ : ℚ := ∑ x ∈ U0, (βhat x + βdeep x)
  have hSα_le : Sα ≤ (((3 : ℚ) ^ a - 1) / 2) * Xq := by
    calc Sα = (∑ x ∈ U0, αhat x) + (∑ x ∈ U0, αdeep x) := Finset.sum_add_distrib
      _ ≤ (((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2) * Xq +
          (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xq := add_le_add hsum_αhat_le hsum_αdeep
      _ = (((3 : ℚ) ^ a - 1) / 2) * Xq := by ring
  have hSβ_le : Sβ ≤ (((3 : ℚ) ^ a - 1) / 2) * Xr := by
    calc Sβ = (∑ x ∈ U0, βhat x) + (∑ x ∈ U0, βdeep x) := Finset.sum_add_distrib
      _ ≤ (((3 : ℚ) ^ a - (3 : ℚ) ^ (a - sMax)) / 2) * Xr +
          (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xr := add_le_add hsum_βhat_le hsum_βdeep
      _ = (((3 : ℚ) ^ a - 1) / 2) * Xr := by ring
  have h3a_ge1 : (1 : ℚ) ≤ (3 : ℚ) ^ a := by exact_mod_cast Nat.one_le_pow a 3 (by decide)
  have hmin_μ :
      (U0.card : ℚ) * (1 - Xq) * (1 - Xr) - Sα * (1 - Xr) - Sβ * (1 - Xq) ≤
        (U0.card : ℚ) * (1 - μB0) * (1 - μC0) - Sα * (1 - μC0) - Sβ * (1 - μB0) :=
    min_μ_alg hU0_ge hXq_pos.le hXq_le hXr_pos.le hXr_le hμB0_le hμC0_le hSα_le hSβ_le h3a_ge1
  -- Combine Steps 1-3 to get the clean normalized lower bound!
  have hstep3 :
      (U0.card : ℚ) * (1 - Xq - Xr)
        - (((3 : ℚ) ^ a - 1) / 2) * Xq * Xr
        - (1 - Xr) * (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xq
        - (1 - Xq) * (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xr
        - (1 - Xr) * (∑ x ∈ U0, αhat x)
        - (1 - Xq) * (∑ x ∈ U0, βhat x)
        + ∑ x ∈ U0, αhat x * βhat x ≤
      (∑ x ∈ U0,
        (((Finset.univ : Finset (ZMod (q ^ b) × ZMod (r ^ c))).filter
          (fun p => p.1 ∉ EB x ∧ p.2 ∉ EC x ∧ p ∉ EBC x)).card : ℚ)) / ((q : ℚ) ^ b * (r : ℚ) ^ c) := by
    rw [Finset.sum_div]
    refine le_trans ?_ hsum_slice
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul]
    have hSα_eq : ∑ x ∈ U0, (αhat x + αdeep x) = (∑ x ∈ U0, αhat x) + (∑ x ∈ U0, αdeep x) :=
      Finset.sum_add_distrib
    have hSβ_eq : ∑ x ∈ U0, (βhat x + βdeep x) = (∑ x ∈ U0, βhat x) + (∑ x ∈ U0, βdeep x) :=
      Finset.sum_add_distrib
    have h1Xr : 0 ≤ 1 - Xr := by linarith
    have h1Xq : 0 ≤ 1 - Xq := by linarith
    have hd1 : (1 - Xr) * (∑ x ∈ U0, αdeep x) ≤ (1 - Xr) * ((((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xq) :=
      mul_le_mul_of_nonneg_left hsum_αdeep h1Xr
    have hd2 : (1 - Xq) * (∑ x ∈ U0, βdeep x) ≤ (1 - Xq) * ((((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xr) :=
      mul_le_mul_of_nonneg_left hsum_βdeep h1Xq
    have hmin_μ' : (U0.card : ℚ) * (1 - Xq) * (1 - Xr) -
          ((∑ x ∈ U0, αhat x) + (∑ x ∈ U0, αdeep x)) * (1 - Xr) -
          ((∑ x ∈ U0, βhat x) + (∑ x ∈ U0, βdeep x)) * (1 - Xq) ≤
        (U0.card : ℚ) * (1 - μB0) * (1 - μC0) -
          ((∑ x ∈ U0, αhat x) + (∑ x ∈ U0, αdeep x)) * (1 - μC0) -
          ((∑ x ∈ U0, βhat x) + (∑ x ∈ U0, βdeep x)) * (1 - μB0) := by
      simpa only [Sα, Sβ, hSα_eq, hSβ_eq] using hmin_μ
    exact step3_alg hmin_μ' hsum_EBC hd1 hd2
  -- Now prove the normalized target ≤ LHS of hstep3!
  have hnorm_target :
      ((3 : ℚ) ^ a + 1) / 2 - (3 : ℚ) ^ a * Xq - (3 : ℚ) ^ a * Xr + (coeffC a : ℚ) * Xq * Xr ≤
      (U0.card : ℚ) * (1 - Xq - Xr)
        - (((3 : ℚ) ^ a - 1) / 2) * Xq * Xr
        - (1 - Xr) * (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xq
        - (1 - Xq) * (((3 : ℚ) ^ (a - sMax) - 1) / 2) * Xr
        - (1 - Xr) * (∑ x ∈ U0, αhat x)
        - (1 - Xq) * (∑ x ∈ U0, βhat x)
        + ∑ x ∈ U0, αhat x * βhat x := by
    by_cases ha1 : a = 1
    · -- Case a = 1: one-line algebraic bound!
      subst ha1
      have hs1 : sMax = 1 := rfl
      have hαβ_nn : 0 ≤ ∑ x ∈ U0, αhat x * βhat x :=
        Finset.sum_nonneg fun x _ => mul_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      simp only [hs1, coeffC, pow_one, Nat.sub_self, pow_zero] at hU0_ge hsum_αhat_le hsum_βhat_le ⊢
      norm_num at hU0_ge hsum_αhat_le hsum_βhat_le ⊢
      exact step3_ha1_alg hXq_pos.le hXq_le hXr_pos.le hXr_le (by exact_mod_cast hU0_ge) hsum_αhat_le hsum_βhat_le hαβ_nn
    · -- Case a ≥ 2: convex decoupling over (j, k) + delta_ge_zero_of_ge2!
      have ha2 : 2 ≤ a := by omega
      have hs2 : sMax = 2 := by dsimp [sMax]; omega
      rw [hs2]
      -- Define normalized weights p_j = (1/q^j)/Xq, q_k = (1/r^k)/Xr
      let pj : ℕ → ℚ := fun j => ((1 : ℚ) / (q : ℚ) ^ j) / Xq
      let qk : ℕ → ℚ := fun k => ((1 : ℚ) / (r : ℚ) ^ k) / Xr
      have hpj_nn : ∀ j, 0 ≤ pj j := fun j => by positivity
      have hqk_nn : ∀ k, 0 ≤ qk k := fun k => by positivity
      have hpj_sum : ∑ j ∈ Finset.Icc 1 b, pj j = 1 := by
        simp only [pj, ← Finset.sum_div, ← hXq_sum, div_self hXq_pos.ne']
      have hqk_sum : ∑ k ∈ Finset.Icc 1 c, qk k = 1 := by
        simp only [qk, ← Finset.sum_div, ← hXr_sum, div_self hXr_pos.ne']
      -- Define the 9-coset fiber weight w(t) = |{x ∈ U0 : castHom x = t}|
      have h9dvd : 9 ∣ 3 ^ a := by
        have : (9 : ℕ) = 3 ^ 2 := by decide
        rw [this]; exact Nat.pow_dvd_pow 3 ha2
      let proj9 := ZMod.castHom h9dvd (ZMod 9)
      let proj3 := ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)) (ZMod 3)
      have hproj3_comp : ∀ x : ZMod (3 ^ a),
          ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (proj9 x) = proj3 x := by
        intro x
        have : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).comp proj9 = proj3 :=
          ZMod.castHom_comp _ _
        exact RingHom.congr_fun this x
      let w : ZMod 9 → ℕ := fun t => (U0.filter (fun x => proj9 x = t)).card
      have hw_sum : ∑ t : ZMod 9, (w t : ℚ) = (U0.card : ℚ) := by
        rw [← Nat.cast_sum]
        congr 1
        exact (Finset.card_eq_sum_card_fiberwise (f := proj9) (s := U0) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)).symm
      -- Express αhat x and βhat x in terms of `ind3` and `ind9` on `proj9 x`!
      let b1Of : ℕ → ZMod 3 := fun j => (res (3 * q ^ j) : ZMod 3)
      let b2Of : ℕ → ZMod 9 := fun j => (res (9 * q ^ j) : ZMod 9)
      let c1Of : ℕ → ZMod 3 := fun k => (res (3 * r ^ k) : ZMod 3)
      let c2Of : ℕ → ZMod 9 := fun k => (res (9 * r ^ k) : ZMod 9)
      have hαhat_eq : ∀ x : ZMod (3 ^ a),
          αhat x = Xq * ∑ j ∈ Finset.Icc 1 b, pj j *
            ((ind3 (b1Of j) (proj9 x) + ind9 (b2Of j) (proj9 x) : ℕ) : ℚ) := by
        intro x
        have h12 : ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ j ∈ (Finset.Icc 1 b).attach,
              (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
                  (res (3 ^ i.1 * q ^ j.1)) x then (1 : ℚ) else 0) * ((1 : ℚ) / (q : ℚ) ^ j.1) =
            ∑ j ∈ Finset.Icc 1 b,
              ((ind3 (b1Of j) (proj9 x) + ind9 (b2Of j) (proj9 x) : ℕ) : ℚ) * ((1 : ℚ) / (q : ℚ) ^ j) := by
          rw [Finset.sum_comm]
          have hinner : ∀ j : {x // x ∈ Finset.Icc 1 b},
              ∑ i ∈ (Finset.Icc 1 sMax).attach,
                (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
                    (res (3 ^ i.1 * q ^ j.1)) x then (1 : ℚ) else 0) * ((1 : ℚ) / (q : ℚ) ^ j.1) =
              ((ind3 (b1Of j.1) (proj9 x) + ind9 (b2Of j.1) (proj9 x) : ℕ) : ℚ) * ((1 : ℚ) / (q : ℚ) ^ j.1) := by
            intro j
            rw [← Finset.sum_mul]
            congr 1
            have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 sMax := by simp [hs2]
            have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 sMax := by simp [hs2]
            have hset : (Finset.Icc 1 sMax).attach = {⟨1, hmem1⟩, ⟨2, hmem2⟩} := by
              ext ⟨i, hi⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
                Subtype.mk.injEq, true_iff]; simp only [Finset.mem_Icc, hs2] at hi; omega
            rw [hset, Finset.sum_pair (by intro h; cases h)]
            simp only [pow_one, show (3 : ℕ) ^ 2 = 9 by decide, Nat.cast_add]
            congr 1
            · dsimp only [ind3]
              rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              refine if_congr ?_ rfl rfl
              dsimp only [hitsClass, b1Of, proj3, π93]
              rw [hproj3_comp]
            · dsimp only [ind9]
              rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              refine if_congr ?_ rfl rfl
              dsimp only [hitsClass, b2Of, proj9]; rfl
          simp only [hinner]
          exact Finset.sum_attach (Finset.Icc 1 b) (fun j =>
            ((ind3 (b1Of j) (proj9 x) + ind9 (b2Of j) (proj9 x) : ℕ) : ℚ) * ((1 : ℚ) / (q : ℚ) ^ j))
        dsimp only [αhat]
        rw [h12, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [pj]
        field_simp [hXq_pos.ne']
      have hβhat_eq : ∀ x : ZMod (3 ^ a),
          βhat x = Xr * ∑ k ∈ Finset.Icc 1 c, qk k *
            ((ind3 (c1Of k) (proj9 x) + ind9 (c2Of k) (proj9 x) : ℕ) : ℚ) := by
        intro x
        have h12 : ∑ i ∈ (Finset.Icc 1 sMax).attach, ∑ k ∈ (Finset.Icc 1 c).attach,
              (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
                  (res (3 ^ i.1 * r ^ k.1)) x then (1 : ℚ) else 0) * ((1 : ℚ) / (r : ℚ) ^ k.1) =
            ∑ k ∈ Finset.Icc 1 c,
              ((ind3 (c1Of k) (proj9 x) + ind9 (c2Of k) (proj9 x) : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ k) := by
          rw [Finset.sum_comm]
          have hinner : ∀ k : {x // x ∈ Finset.Icc 1 c},
              ∑ i ∈ (Finset.Icc 1 sMax).attach,
                (if hitsClass (Nat.pow_dvd_pow 3 (le_trans (Finset.mem_Icc.mp i.2).2 (min_le_left a 2)))
                    (res (3 ^ i.1 * r ^ k.1)) x then (1 : ℚ) else 0) * ((1 : ℚ) / (r : ℚ) ^ k.1) =
              ((ind3 (c1Of k.1) (proj9 x) + ind9 (c2Of k.1) (proj9 x) : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ k.1) := by
            intro k
            rw [← Finset.sum_mul]
            congr 1
            have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 sMax := by simp [hs2]
            have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 sMax := by simp [hs2]
            have hset : (Finset.Icc 1 sMax).attach = {⟨1, hmem1⟩, ⟨2, hmem2⟩} := by
              ext ⟨i, hi⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
                Subtype.mk.injEq, true_iff]; simp only [Finset.mem_Icc, hs2] at hi; omega
            rw [hset, Finset.sum_pair (by intro h; cases h)]
            simp only [pow_one, show (3 : ℕ) ^ 2 = 9 by decide, Nat.cast_add]
            congr 1
            · dsimp only [ind3]
              rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              refine if_congr ?_ rfl rfl
              dsimp only [hitsClass, c1Of, proj3, π93]
              rw [hproj3_comp]
            · dsimp only [ind9]
              rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              refine if_congr ?_ rfl rfl
              dsimp only [hitsClass, c2Of, proj9]; rfl
          simp only [hinner]
          exact Finset.sum_attach (Finset.Icc 1 c) (fun k =>
            ((ind3 (c1Of k) (proj9 x) + ind9 (c2Of k) (proj9 x) : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ k))
        dsimp only [βhat]
        rw [h12, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [qk]
        field_simp [hXr_pos.ne']
      -- Fiber sum identity for any function of `proj9 x`
      have hfiber_sum : ∀ f : ZMod 9 → ℚ,
          ∑ x ∈ U0, f (proj9 x) = ∑ t : ZMod 9, (w t : ℚ) * f t := by
        intro f
        rw [← Finset.sum_fiberwise_of_maps_to (g := proj9) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have : ∀ x ∈ U0.filter (fun x => proj9 x = t), f (proj9 x) = f t := fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      -- Verify the two hypotheses `hw_le` and `hw_diff` for `delta_ge_zero_of_ge2`!
      let a1 : ZMod 3 := (res 3 : ZMod 3)
      let a2 : ZMod 9 := (res 9 : ZMod 9)
      let a3 : ZMod 9 := (res 27 : ZMod 9)
      have hw_bounds :
          (∀ t : ZMod 9, w t ≤
            if ha3 : 3 ≤ a then
              3 ^ (a - 3) * (if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0
                             else if t = a3 then 2 else 3)
            else
              if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0 else 1) ∧
          (∑ t : ZMod 9,
            ((if ha3 : 3 ≤ a then
                3 ^ (a - 3) * (if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0
                               else if t = a3 then 2 else 3)
              else
                if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0 else 1) - w t) ≤
            if 3 ≤ a then (3 ^ (a - 3) - 1) / 2 else 0) := by
        -- Compare U0 with U0_top (defined by removing A1, A2, and if a >= 3 also A3).
        by_cases ha3 : 3 ≤ a
        · simp only [ha3, ↓reduceDIte, ↓reduceIte]
          let U0_3 : Finset (ZMod (3 ^ a)) :=
            Finset.univ.filter (fun x =>
              ¬ hitA 1 (by omega) x ∧ ¬ hitA 2 ha2 x ∧ ¬ hitA 3 ha3 x)
          have hU0_sub : U0 ⊆ U0_3 := by
            intro x hx
            simp only [U0, U0_3, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨hx 1 (by omega) (le_refl 1), hx 2 ha2 (by decide), hx 3 ha3 (by decide)⟩
          have hfiber3 : ∀ t : ZMod 9,
              (U0_3.filter (fun x => proj9 x = t)).card =
                3 ^ (a - 3) * (if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0
                               else if t = a3 then 2 else 3) := by
            intro t
            have h27dvd : 27 ∣ 3 ^ a := by
              rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact Nat.pow_dvd_pow 3 ha3
            haveI : NeZero (3 ^ 3) := ⟨by decide⟩
            haveI : NeZero (9 : ℕ) := ⟨by decide⟩
            by_cases hkill : ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2
            · rw [if_pos hkill, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx hxt
              simp only [U0_3, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rcases hkill with h1 | h2
              · apply hx.1
                simp only [hitA, hitsClass, pow_one]
                rw [← hproj3_comp x, hxt]; exact h1
              · apply hx.2.1
                simp only [hitA, hitsClass, show (3 : ℕ) ^ 2 = 9 by decide]
                exact hxt.trans h2
            · rw [if_neg hkill]
              -- All x with proj9 x = t automatically avoid A1 and A2!
              have heq_f : U0_3.filter (fun x => proj9 x = t) =
                  (Finset.univ.filter (fun x : ZMod (3 ^ a) => proj9 x = t)) \
                  (Finset.univ.filter (fun x : ZMod (3 ^ a) => proj9 x = t ∧ hitA 3 ha3 x)) := by
                ext x
                simp only [U0_3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨_, _, h3⟩, hxt⟩; exact ⟨hxt, fun h => h3 h.2⟩
                · rintro ⟨hxt, hnot⟩
                  refine ⟨⟨?_, ?_, fun h3 => hnot ⟨hxt, h3⟩⟩, hxt⟩
                  · intro h1; apply hkill; left
                    rw [← hxt, hproj3_comp]; exact h1
                  · intro h2; apply hkill; right
                    rw [← hxt]; exact h2
              rw [heq_f, Finset.card_sdiff_of_subset
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)]
              have hcard_t : (Finset.univ.filter (fun x : ZMod (3 ^ a) => proj9 x = t)).card = 3 ^ (a - 2) := by
                have := card_filter_hitsClass (d := 9) (m := 3 ^ a) h9dvd (t.val : ℤ)
                have htv : ((t.val : ℤ) : ZMod 9) = t := by simp
                simp only [hitsClass, htv] at this
                rw [this, show (9 : ℕ) = 3 ^ 2 by decide, Nat.pow_div ha2 (by decide)]
              have h3a2 : 3 ^ (a - 2) = 3 ^ (a - 3) * 3 := by
                rw [show a - 2 = (a - 3) + 1 by omega, pow_succ]
              split_ifs with hta3
              · -- t = a3: every x with hitA 3 ha3 x has proj9 x = a3 = t!
                have hA3_sub : Finset.univ.filter (fun x : ZMod (3 ^ a) => proj9 x = t ∧ hitA 3 ha3 x) =
                    Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA 3 ha3 x) := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · exact And.right
                  · intro h3
                    refine ⟨?_, h3⟩
                    have hcomp : (ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9)).comp
                        (ZMod.castHom h27dvd (ZMod 27)) = proj9 := ZMod.castHom_comp _ _
                    rw [← RingHom.congr_fun hcomp x]
                    have h3' : ZMod.castHom h27dvd (ZMod 27) x = (res 27 : ZMod 27) := by
                      simpa [hitA, hitsClass, show (3 : ℕ) ^ 3 = 27 by decide] using h3
                    rw [RingHom.comp_apply, h3', map_intCast, hta3]
                rw [hA3_sub, hcard_t, h3a2]
                have hcard3 : (Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA 3 ha3 x)).card = 3 ^ (a - 3) := by
                  rw [card_filter_hitsClass (Nat.pow_dvd_pow 3 ha3), Nat.pow_div ha3 (by decide)]
                rw [hcard3]; omega
              · -- t ≠ a3: no x has proj9 x = t ∧ hitA 3 ha3 x!
                have hemp : Finset.univ.filter (fun x : ZMod (3 ^ a) => proj9 x = t ∧ hitA 3 ha3 x) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro x _ ⟨hxt, h3⟩
                  apply hta3
                  have hcomp : (ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9)).comp
                      (ZMod.castHom h27dvd (ZMod 27)) = proj9 := ZMod.castHom_comp _ _
                  rw [← hxt, ← RingHom.congr_fun hcomp x]
                  have h3' : ZMod.castHom h27dvd (ZMod 27) x = (res 27 : ZMod 27) := by
                    simpa [hitA, hitsClass, show (3 : ℕ) ^ 3 = 27 by decide] using h3
                  rw [RingHom.comp_apply, h3', map_intCast]
                rw [hemp, Finset.card_empty, Nat.sub_zero, hcard_t, h3a2]
          refine ⟨fun t => ?_, ?_⟩
          · rw [← hfiber3 t]
            exact Finset.card_le_card (Finset.filter_subset_filter _ hU0_sub)
          · have hdiff_eq : ∀ t : ZMod 9,
                (U0_3.filter (fun x => proj9 x = t)).card - w t =
                  ((U0_3 \ U0).filter (fun x => proj9 x = t)).card := fun t => by
              have hdisj : Disjoint (U0.filter (fun x => proj9 x = t))
                  ((U0_3 \ U0).filter (fun x => proj9 x = t)) :=
                Finset.disjoint_filter_filter disjoint_sdiff_self_right
              have hunion : U0.filter (fun x => proj9 x = t) ∪ (U0_3 \ U0).filter (fun x => proj9 x = t) =
                  U0_3.filter (fun x => proj9 x = t) := by
                rw [← Finset.filter_union, Finset.union_sdiff_of_subset hU0_sub]
              have hcard := Finset.card_union_of_disjoint hdisj
              rw [hunion] at hcard
              dsimp only [w]; omega
            calc ∑ t : ZMod 9, (3 ^ (a - 3) * (if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0
                    else if t = a3 then 2 else 3) - w t)
                = ∑ t : ZMod 9, ((U0_3 \ U0).filter (fun x => proj9 x = t)).card := by
                  refine Finset.sum_congr rfl fun t _ => by rw [← hfiber3 t, hdiff_eq t]
              _ = (U0_3 \ U0).card :=
                  (Finset.card_eq_sum_card_fiberwise (f := proj9) (s := U0_3 \ U0) (t := Finset.univ)
                    (fun _ _ => Finset.mem_univ _)).symm
              _ ≤ (3 ^ (a - 3) - 1) / 2 := by
                  have hsub : U0_3 \ U0 ⊆ (Finset.Icc 4 a).attach.biUnion fun i =>
                      Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA i.1 (Finset.mem_Icc.mp i.2).2 x) := by
                    intro x hx
                    simp only [Finset.mem_sdiff, U0_3, U0, Finset.mem_filter, Finset.mem_univ, true_and,
                      not_forall, Classical.not_not, Finset.mem_biUnion, Finset.mem_attach, Subtype.exists,
                      Finset.mem_Icc] at hx ⊢
                    rcases hx with ⟨⟨h1, h2, h3⟩, ⟨i, hi, hi1, hhit⟩⟩
                    have hi4 : 4 ≤ i := by
                      by_contra hlt
                      interval_cases i
                      · exact h1 hhit
                      · exact h2 hhit
                      · exact h3 hhit
                    exact ⟨i, ⟨hi4, hi⟩, hhit⟩
                  calc (U0_3 \ U0).card
                      ≤ ∑ i ∈ (Finset.Icc 4 a).attach,
                          (Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA i.1 (Finset.mem_Icc.mp i.2).2 x)).card :=
                        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
                    _ = ∑ i ∈ Finset.Icc 4 a, 3 ^ (a - i) := by
                        have : ∀ i : {x // x ∈ Finset.Icc 4 a},
                            (Finset.univ.filter (fun x : ZMod (3 ^ a) => hitA i.1 (Finset.mem_Icc.mp i.2).2 x)).card =
                              3 ^ (a - i.1) := fun i => by
                          haveI : NeZero (3 ^ i.1) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
                          rw [card_filter_hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp i.2).2),
                            Nat.pow_div (Finset.mem_Icc.mp i.2).2 (by decide)]
                        simp only [this]
                        exact Finset.sum_attach (Finset.Icc 4 a) (fun i => 3 ^ (a - i))
                    _ = (3 ^ (a - 3) - 1) / 2 := sum_three_pow_tail a 3 ha3
        · -- Case a = 2
          have ha2' : a = 2 := by omega
          subst ha2'
          simp only [show ¬(3 ≤ 2) by decide, ↓reduceDIte, ↓reduceIte]
          have hw_exact : ∀ t : ZMod 9,
              w t = if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then 0 else 1 := by
            intro t
            dsimp only [w]
            have hproj_id : proj9 = RingHom.id (ZMod 9) := ZMod.castHom_self
            have heq_f : U0.filter (fun x => proj9 x = t) =
                if ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = a1 ∨ t = a2 then ∅ else {t} := by
              ext x
              rw [hproj_id]; simp only [RingHom.id_apply, Finset.mem_filter, U0, Finset.mem_univ, true_and]
              split_ifs with hkill
              · simp only [Finset.notMem_empty, iff_false, not_and]
                intro hx hxt; subst hxt
                rcases hkill with h1 | h2
                · exact hx 1 (by decide) (by decide) (by simpa [hitA, hitsClass, pow_one] using h1)
                · exact hx 2 (by decide) (by decide) (by simpa [hitA, hitsClass] using h2)
              · simp only [Finset.mem_singleton]
                constructor
                · exact And.right
                · rintro rfl
                  refine ⟨?_, rfl⟩
                  intro i hi hi1 hhit
                  interval_cases i
                  · exact hkill (Or.inl (by simpa [hitA, hitsClass, pow_one] using hhit))
                  · exact hkill (Or.inr (by simpa [hitA, hitsClass] using hhit))
            rw [heq_f]; split_ifs <;> simp
          exact ⟨fun t => (hw_exact t).le, by simp [hw_exact]⟩
      -- Now apply convex combination of `delta_ge_zero_of_ge2` over `(j, k) ∈ Icc 1 b × Icc 1 c`!
      have hpair : ∀ j ∈ Finset.Icc 1 b, ∀ k ∈ Finset.Icc 1 c,
          ((3 : ℚ) ^ a + 1) / 2 - (3 : ℚ) ^ a * Xq - (3 : ℚ) ^ a * Xr + (coeffC a : ℚ) * Xq * Xr ≤
            (∑ t : ZMod 9, (w t : ℚ)) * (1 - Xq - Xr)
              - (((3 : ℚ) ^ a - 1) / 2) * Xq * Xr
              - (1 - Xr) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xq
              - (1 - Xq) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xr
              - Xq * (1 - Xr) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ))
              - Xr * (1 - Xq) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ))
              + Xq * Xr * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ) *
                  ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ)) := fun j _ k _ =>
        delta_ge_zero_of_ge2 ha2 a1 a2 a3 (b1Of j) (c1Of k) (b2Of j) (c2Of k) w
          hw_bounds.1 hw_bounds.2 hXq_pos.le hXq_le hXr_pos.le hXr_le
      have hconv :
          ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k *
            (((3 : ℚ) ^ a + 1) / 2 - (3 : ℚ) ^ a * Xq - (3 : ℚ) ^ a * Xr + (coeffC a : ℚ) * Xq * Xr) ≤
          ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k *
            ((∑ t : ZMod 9, (w t : ℚ)) * (1 - Xq - Xr)
              - (((3 : ℚ) ^ a - 1) / 2) * Xq * Xr
              - (1 - Xr) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xq
              - (1 - Xq) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xr
              - Xq * (1 - Xr) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ))
              - Xr * (1 - Xq) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ))
              + Xq * Xr * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ) *
                  ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ))) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hpair j hj k hk) (mul_nonneg (hpj_nn j) (hqk_nn k))
      -- Simplify LHS and RHS of `hconv` using `∑ pj = 1`, `∑ qk = 1`, `hw_sum`, `hfiber_sum`!
      have hconv_lhs :
          ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k *
            (((3 : ℚ) ^ a + 1) / 2 - (3 : ℚ) ^ a * Xq - (3 : ℚ) ^ a * Xr + (coeffC a : ℚ) * Xq * Xr) =
          ((3 : ℚ) ^ a + 1) / 2 - (3 : ℚ) ^ a * Xq - (3 : ℚ) ^ a * Xr + (coeffC a : ℚ) * Xq * Xr := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hqk_sum, mul_one, hpj_sum, one_mul]
      have hsum_αhat_fib :
          ∑ x ∈ U0, αhat x = Xq * ∑ j ∈ Finset.Icc 1 b, pj j *
            (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ)) := by
        simp only [hαhat_eq, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hfiber_sum (fun t => ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ))]
      have hsum_βhat_fib :
          ∑ x ∈ U0, βhat x = Xr * ∑ k ∈ Finset.Icc 1 c, qk k *
            (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ)) := by
        simp only [hβhat_eq, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, hfiber_sum (fun t => ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ))]
      have hsum_αβ_fib :
          ∑ x ∈ U0, αhat x * βhat x =
            Xq * Xr * ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k *
              (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ) *
                ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ)) := by
        have hpt : ∀ x : ZMod (3 ^ a),
            αhat x * βhat x = Xq * Xr * ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k *
              (((ind3 (b1Of j) (proj9 x) + ind9 (b2Of j) (proj9 x) : ℕ) : ℚ) *
               ((ind3 (c1Of k) (proj9 x) + ind9 (c2Of k) (proj9 x) : ℕ) : ℚ)) := fun x => by
          rw [hαhat_eq x, hβhat_eq x]
          have hmul : (∑ j ∈ Finset.Icc 1 b, pj j * ((ind3 (b1Of j) (proj9 x) + ind9 (b2Of j) (proj9 x) : ℕ) : ℚ)) *
              (∑ k ∈ Finset.Icc 1 c, qk k * ((ind3 (c1Of k) (proj9 x) + ind9 (c2Of k) (proj9 x) : ℕ) : ℚ)) =
              ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k *
                (((ind3 (b1Of j) (proj9 x) + ind9 (b2Of j) (proj9 x) : ℕ) : ℚ) *
                 ((ind3 (c1Of k) (proj9 x) + ind9 (c2Of k) (proj9 x) : ℕ) : ℚ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [← hmul]; ring
        simp only [hpt, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, hfiber_sum (fun t =>
          ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ) * ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ))]
        congr 1
        refine Finset.sum_congr rfl fun t _ => by ring
      have hconv_rhs :
          ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k *
            ((∑ t : ZMod 9, (w t : ℚ)) * (1 - Xq - Xr)
              - (((3 : ℚ) ^ a - 1) / 2) * Xq * Xr
              - (1 - Xr) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xq
              - (1 - Xq) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xr
              - Xq * (1 - Xr) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ))
              - Xr * (1 - Xq) * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ))
              + Xq * Xr * (∑ t : ZMod 9, (w t : ℚ) * ((ind3 (b1Of j) t + ind9 (b2Of j) t : ℕ) : ℚ) *
                  ((ind3 (c1Of k) t + ind9 (c2Of k) t : ℕ) : ℚ))) =
          (U0.card : ℚ) * (1 - Xq - Xr)
            - (((3 : ℚ) ^ a - 1) / 2) * Xq * Xr
            - (1 - Xr) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xq
            - (1 - Xq) * (((3 : ℚ) ^ (a - 2) - 1) / 2) * Xr
            - (1 - Xr) * (∑ x ∈ U0, αhat x)
            - (1 - Xq) * (∑ x ∈ U0, βhat x)
            + ∑ x ∈ U0, αhat x * βhat x := by
        rw [hw_sum, hsum_αhat_fib, hsum_βhat_fib, hsum_αβ_fib]
        have hdist : ∀ x y1 y2 y3 y4 y5 y6 y7 : ℚ,
            x * (y1 - y2 - y3 - y4 - y5 - y6 + y7) =
              x * y1 - x * y2 - x * y3 - x * y4 - x * y5 - x * y6 + x * y7 :=
          fun _ _ _ _ _ _ _ _ => by ring
        simp only [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hconst : ∀ C : ℚ, ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k * C = C := fun C => by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hqk_sum, mul_one, hpj_sum, one_mul]
        have hJ : ∀ F : ℕ → ℚ,
            ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k * (Xq * (1 - Xr) * F j) =
              (1 - Xr) * (Xq * ∑ j ∈ Finset.Icc 1 b, pj j * F j) := fun F => by
          have : ∀ j ∈ Finset.Icc 1 b,
              ∑ k ∈ Finset.Icc 1 c, pj j * qk k * (Xq * (1 - Xr) * F j) =
                (1 - Xr) * (Xq * (pj j * F j)) := fun j _ => by
            have h1 : ∀ k, pj j * qk k * (Xq * (1 - Xr) * F j) = qk k * ((1 - Xr) * (Xq * (pj j * F j))) :=
              fun k => by ring
            simp only [h1, ← Finset.sum_mul, hqk_sum, one_mul]
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← Finset.mul_sum]
        have hK : ∀ G : ℕ → ℚ,
            ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k * (Xr * (1 - Xq) * G k) =
              (1 - Xq) * (Xr * ∑ k ∈ Finset.Icc 1 c, qk k * G k) := fun G => by
          have : ∀ j ∈ Finset.Icc 1 b,
              ∑ k ∈ Finset.Icc 1 c, pj j * qk k * (Xr * (1 - Xq) * G k) =
                pj j * ((1 - Xq) * (Xr * ∑ k ∈ Finset.Icc 1 c, qk k * G k)) := fun j _ => by
            have h1 : ∀ k, pj j * qk k * (Xr * (1 - Xq) * G k) =
                pj j * ((1 - Xq) * (Xr * (qk k * G k))) := fun k => by ring
            simp only [h1, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hpj_sum, one_mul]
        have hJK : ∀ H : ℕ → ℕ → ℚ,
            ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k * (Xq * Xr * H j k) =
              Xq * Xr * ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 c, pj j * qk k * H j k := fun H => by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hconst, hconst, hconst, hconst, hJ, hK, hJK]
      rw [hconv_lhs, hconv_rhs] at hconv
      exact hconv
  -- Multiply by `q^b * r^c` and conclude!
  have hcombined := le_trans hnorm_target hstep3
  have hmul := mul_le_mul_of_nonneg_right hcombined (mul_pos hqb_q hrc_q).le
  rw [div_mul_cancel₀ _ (mul_pos hqb_q hrc_q).ne'] at hmul
  have hlhs_eq :
      (((3 : ℚ) ^ a + 1) / 2 - (3 : ℚ) ^ a * Xq - (3 : ℚ) ^ a * Xr + (coeffC a : ℚ) * Xq * Xr) *
        ((q : ℚ) ^ b * (r : ℚ) ^ c) = (exactFormulaZ a b c q r : ℚ) := by
    rw [exactFormulaZ_cast_rat]
    dsimp only [Xq, Xr]
    field_simp
    ring
  rw [hlhs_eq] at hmul
  have hcrt_q :
      ∑ x ∈ U0,
        (((Finset.univ : Finset (ZMod (q ^ b) × ZMod (r ^ c))).filter
          (fun p => p.1 ∉ EB x ∧ p.2 ∉ EC x ∧ p ∉ EBC x)).card : ℚ) ≤
      ((crtUncoveredSet a b c q r res).card : ℚ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hcrt_ge_sum
  exact le_trans hmul hcrt_q

end Erdos7
