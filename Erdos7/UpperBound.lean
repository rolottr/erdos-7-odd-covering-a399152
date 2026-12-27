import Erdos7.Basic

/-!
# Explicit Upper-Bound Construction for `u(3^a * q^b * r^c)`

Constructs an explicit residue assignment `optRes a b c q r : ℕ → ℤ` (one congruence class
modulo every divisor `d > 1` of `3^a * q^b * r^c`) and proves:
  `uncoveredCount (3^a * q^b * r^c) (optRes a b c q r) ≤ exactFormula a b c q r`.

The construction combines:
1. A base-`p` spine packing `packRes p t j = (t + 1) * p^(j - 1) - 1 (mod p^j)` giving 4
   pairwise-disjoint packs (`t ∈ {0, 1, 2, 3}`), each of exact size `geomSum p e` in `ZMod (p^e)`.
2. A 3-adic spine partition of `ZMod (3^a)` into `A_1..A_a`, `F_1..F_a`, and `S_tip`, with
   deep `B_m` (`m ≥ 3`) packed pairwise-disjointly inside `F_2` and `C_2` placed inside `F_1`.
-/

namespace Erdos7

/-! ### Part 1: Base-`p` spine packing of 4 disjoint packs in `ZMod (p^e)` -/

/-- Explicit residue `(t + 1) * p^(j - 1) - 1` modulo `p^j` for copy `t ∈ {0, 1, 2, 3}`. -/
def packRes (p t j : ℕ) : ℤ :=
  ((t + 1 : ℕ) : ℤ) * (p : ℤ) ^ (j - 1) - 1

/-- The residue class of `packRes p t j (mod p^j)` lifted to `ZMod (p^e)`. -/
def packCell (p e t j : ℕ) [NeZero (p ^ e)] (hj : j ≤ e) : Finset (ZMod (p ^ e)) :=
  Finset.univ.filter (fun y => hitsClass (Nat.pow_dvd_pow p hj) (packRes p t j) y)

/-- The union of `packCell p e t j` over `1 ≤ j ≤ e` (one complete pack for copy `t`). -/
def packUnion (p e : ℕ) [NeZero (p ^ e)] (t : ℕ) : Finset (ZMod (p ^ e)) :=
  (Finset.Icc 1 e).attach.biUnion (fun j => packCell p e t j.1 (Finset.mem_Icc.mp j.2).2)

lemma packCell_disjoint {p e t1 t2 j1 j2 : ℕ} [NeZero (p ^ e)]
    (hp : 5 ≤ p) (ht1 : t1 < 4) (ht2 : t2 < 4)
    (hj1_1 : 1 ≤ j1) (hj1_e : j1 ≤ e) (hj2_1 : 1 ≤ j2) (hj2_e : j2 ≤ e)
    (hne : t1 ≠ t2 ∨ j1 ≠ j2) :
    Disjoint (packCell p e t1 j1 hj1_e) (packCell p e t2 j2 hj2_e) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  simp only [packCell, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
  have hcast : ((y.val : ℤ) : ZMod (p ^ e)) = y := by simp
  rw [← hcast] at hy1 hy2
  have hmod1 : (y.val : ℤ) ≡ packRes p t1 j1 [ZMOD ((p ^ j1 : ℕ) : ℤ)] :=
    (zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow p hj1_e) (y.val : ℤ) _).mp hy1
  have hmod2 : (y.val : ℤ) ≡ packRes p t2 j2 [ZMOD ((p ^ j2 : ℕ) : ℤ)] :=
    (zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow p hj2_e) (y.val : ℤ) _).mp hy2
  -- Rewrite in terms of y.val + 1 ≡ (t + 1) * p^(j - 1) [ZMOD p^j]
  have hdvd1 : (p : ℤ) ^ j1 ∣ ((y.val : ℤ) + 1) - ((t1 + 1 : ℕ) : ℤ) * (p : ℤ) ^ (j1 - 1) := by
    have h := (Int.modEq_iff_dvd.mp hmod1.symm)
    simpa [packRes, Nat.cast_pow, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have hdvd2 : (p : ℤ) ^ j2 ∣ ((y.val : ℤ) + 1) - ((t2 + 1 : ℕ) : ℤ) * (p : ℤ) ^ (j2 - 1) := by
    have h := (Int.modEq_iff_dvd.mp hmod2.symm)
    simpa [packRes, Nat.cast_pow, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  -- Helper: p^j ∣ (t + 1) * p^(j - 1) is impossible for 1 ≤ j and t < 4 < p - 1
  have hnot_dvd : ∀ t j : ℕ, t < 4 → 1 ≤ j → ¬((p : ℤ) ^ j ∣ ((t + 1 : ℕ) : ℤ) * (p : ℤ) ^ (j - 1)) := by
    intro t j ht hj h
    have hsplit : (p : ℤ) ^ j = (p : ℤ) * (p : ℤ) ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    rw [hsplit] at h
    have hpos : (p : ℤ) ^ (j - 1) ≠ 0 := by positivity
    have hpdvd : (p : ℤ) ∣ ((t + 1 : ℕ) : ℤ) := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : ((t + 1 : ℕ) : ℤ) * (p : ℤ) ^ (j - 1) = ((p : ℤ) * k) * (p : ℤ) ^ (j - 1) := by
        linarith
      exact mul_right_cancel₀ hpos this
    have hnat : p ∣ t + 1 := by exact_mod_cast hpdvd
    have hle := Nat.le_of_dvd (by omega) hnat
    omega
  by_cases hj : j1 = j2
  · subst hj
    have hsub : (p : ℤ) ^ j1 ∣ (((t2 + 1 : ℕ) : ℤ) - ((t1 + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j1 - 1) := by
      have h := dvd_sub hdvd1 hdvd2
      convert h using 1; ring
    have hsplit : (p : ℤ) ^ j1 = (p : ℤ) * (p : ℤ) ^ (j1 - 1) := by
      conv_lhs => rw [show j1 = (j1 - 1) + 1 by omega, pow_succ']
    rw [hsplit] at hsub
    have hpos : (p : ℤ) ^ (j1 - 1) ≠ 0 := by positivity
    have hpdvd : (p : ℤ) ∣ ((t2 + 1 : ℕ) : ℤ) - ((t1 + 1 : ℕ) : ℤ) := by
      rcases hsub with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : (((t2 + 1 : ℕ) : ℤ) - ((t1 + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j1 - 1) =
          ((p : ℤ) * k) * (p : ℤ) ^ (j1 - 1) := by linarith
      exact mul_right_cancel₀ hpos this
    rcases hpdvd with ⟨k, hk⟩
    have hne_t : t1 ≠ t2 := by rcases hne with h | h; exact h; exact absurd rfl h
    have hk0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have h1 : (p : ℤ) * 1 ≤ (p : ℤ) * |k| := mul_le_mul_of_nonneg_left hk1 (by omega)
    have h2 : |(p : ℤ) * k| = (p : ℤ) * |k| := by rw [abs_mul, abs_of_nonneg (by omega)]
    rw [← hk] at h2
    have h3 : |((t2 + 1 : ℕ) : ℤ) - ((t1 + 1 : ℕ) : ℤ)| ≤ 3 := by rw [abs_le]; omega
    linarith
  · -- j1 ≠ j2: WLOG by symmetry compare j1 < j2 vs j2 < j1
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · -- j1 ≤ j2 - 1, so p^j1 ∣ p^(j2 - 1) and p^j1 ∣ p^j2
      have h1 : (p : ℤ) ^ j1 ∣ (p : ℤ) ^ j2 := pow_dvd_pow (p : ℤ) hlt.le
      have h2 : (p : ℤ) ^ j1 ∣ (p : ℤ) ^ (j2 - 1) := pow_dvd_pow (p : ℤ) (by omega)
      have hy_dvd : (p : ℤ) ^ j1 ∣ (y.val : ℤ) + 1 := by
        have ha := dvd_trans h1 hdvd2
        have hb := dvd_mul_of_dvd_right h2 ((t2 + 1 : ℕ) : ℤ)
        have := dvd_add ha hb
        simpa using this
      have hcontra : (p : ℤ) ^ j1 ∣ ((t1 + 1 : ℕ) : ℤ) * (p : ℤ) ^ (j1 - 1) := by
        have := dvd_sub hy_dvd hdvd1
        simpa using this
      exact hnot_dvd t1 j1 ht1 hj1_1 hcontra
    · have h1 : (p : ℤ) ^ j2 ∣ (p : ℤ) ^ j1 := pow_dvd_pow (p : ℤ) hgt.le
      have h2 : (p : ℤ) ^ j2 ∣ (p : ℤ) ^ (j1 - 1) := pow_dvd_pow (p : ℤ) (by omega)
      have hy_dvd : (p : ℤ) ^ j2 ∣ (y.val : ℤ) + 1 := by
        have ha := dvd_trans h1 hdvd1
        have hb := dvd_mul_of_dvd_right h2 ((t1 + 1 : ℕ) : ℤ)
        have := dvd_add ha hb
        simpa using this
      have hcontra : (p : ℤ) ^ j2 ∣ ((t2 + 1 : ℕ) : ℤ) * (p : ℤ) ^ (j2 - 1) := by
        have := dvd_sub hy_dvd hdvd2
        simpa using this
      exact hnot_dvd t2 j2 ht2 hj2_1 hcontra

lemma packUnion_disjoint {p e t1 t2 : ℕ} [NeZero (p ^ e)] (hp : 5 ≤ p) (ht1 : t1 < 4) (ht2 : t2 < 4) (hne : t1 ≠ t2) :
    Disjoint (packUnion p e t1) (packUnion p e t2) := by
  unfold packUnion
  rw [Finset.disjoint_biUnion_left]
  intro j1 _
  rw [Finset.disjoint_biUnion_right]
  intro j2 _
  exact packCell_disjoint hp ht1 ht2 (Finset.mem_Icc.mp j1.2).1 (Finset.mem_Icc.mp j1.2).2
    (Finset.mem_Icc.mp j2.2).1 (Finset.mem_Icc.mp j2.2).2 (Or.inl hne)

lemma packUnion_card {p e t : ℕ} [NeZero (p ^ e)] (hp : 5 ≤ p) (ht : t < 4) :
    (packUnion p e t).card = geomSum p e := by
  unfold packUnion
  rw [Finset.card_biUnion]
  · calc ∑ j ∈ (Finset.Icc 1 e).attach, (packCell p e t j.1 (Finset.mem_Icc.mp j.2).2).card
        = ∑ j ∈ (Finset.Icc 1 e).attach, p ^ (e - j.1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          haveI : NeZero (p ^ j.1) := ⟨(Nat.pow_pos (by omega : 0 < p)).ne'⟩
          rw [packCell, card_filter_hitsClass (Nat.pow_dvd_pow p (Finset.mem_Icc.mp j.2).2),
            Nat.pow_div (Finset.mem_Icc.mp j.2).2 (by omega)]
      _ = ∑ j ∈ Finset.Icc 1 e, p ^ (e - j) := Finset.sum_attach (Finset.Icc 1 e) (fun j => p ^ (e - j))
      _ = geomSum p e := by
          unfold geomSum
          refine Finset.sum_bij (fun j _ => e - j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
          · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
          · intro i hi; simp only [Finset.mem_range] at hi
            exact ⟨e - i, by simp [Finset.mem_Icc]; omega, by omega⟩
          · intro j _; rfl
  · intro j1 _ j2 _ hne
    have hne_val : j1.1 ≠ j2.1 := fun h => hne (Subtype.ext h)
    exact packCell_disjoint hp ht ht (Finset.mem_Icc.mp j1.2).1 (Finset.mem_Icc.mp j1.2).2
      (Finset.mem_Icc.mp j2.2).1 (Finset.mem_Icc.mp j2.2).2 (Or.inr hne_val)

/-! ### Part 2: 3-adic spine residues and exact partition of `ZMod (3^a)` -/

/-- `A_m`: `2x + 1 ≡ 3^(m - 1) (mod 3^m)`. -/
def resA (m : ℕ) : ℤ := (((3 ^ (m - 1) - 1) / 2 : ℕ) : ℤ)

/-- `F_m`: `2x + 1 ≡ -3^(m - 1) ≡ 2 * 3^(m - 1) (mod 3^m)`. -/
def resF (m : ℕ) : ℤ := ((3 ^ m - (3 ^ (m - 1) + 1) / 2 : ℕ) : ℤ)

/-- `S_tip`: `2x + 1 ≡ 0 (mod 3^a)`. -/
def resTip (a : ℕ) : ℤ := (((3 ^ a - 1) / 2 : ℕ) : ℤ)

/-- Deep `B_m` (`m ≥ 3`) inside `F_2` (`7 mod 9`): `x ≡ 7 + 9 * ((3^(m-3) - 1) / 2) (mod 3^m)`. -/
def resBDeep (m : ℕ) : ℤ := (7 + 9 * ((3 ^ (m - 3) - 1) / 2) : ℕ)

lemma two_mul_resA_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 * resA m + 1 = (3 : ℤ) ^ (m - 1) := by
  unfold resA
  have h2 := two_mul_half_three_pow_sub_one (m - 1)
  have h1 : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ 3 (by decide)
  have hz : (2 : ℤ) * (((3 ^ (m - 1) - 1) / 2 : ℕ) : ℤ) = (3 : ℤ) ^ (m - 1) - 1 := by
    have h' : ((2 * ((3 ^ (m - 1) - 1) / 2) : ℕ) : ℤ) = ((3 ^ (m - 1) - 1 : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_sub h1] at h'
    push_cast at h'
    exact h'
  linarith

lemma two_mul_resF_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 * resF m + 1 = 2 * (3 : ℤ) ^ m - (3 : ℤ) ^ (m - 1) := by
  unfold resF
  have h2 := two_mul_half_three_pow_add_one (m - 1)
  have hle : (3 ^ (m - 1) + 1) / 2 ≤ 3 ^ m := by
    have : 3 ^ m = 3 * 3 ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ 3 (by decide)
    omega
  have hz : ((3 ^ m - (3 ^ (m - 1) + 1) / 2 : ℕ) : ℤ) =
      (3 : ℤ) ^ m - (((3 ^ (m - 1) + 1) / 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle, Nat.cast_pow]; norm_num
  have hz2 : (2 : ℤ) * (((3 ^ (m - 1) + 1) / 2 : ℕ) : ℤ) = (3 : ℤ) ^ (m - 1) + 1 := by
    have h' : ((2 * ((3 ^ (m - 1) + 1) / 2) : ℕ) : ℤ) = ((3 ^ (m - 1) + 1 : ℕ) : ℤ) := by
      exact_mod_cast h2
    push_cast at h'
    exact h'
  rw [hz]; linarith

lemma two_mul_resTip_add_one (a : ℕ) :
    2 * resTip a + 1 = (3 : ℤ) ^ a := by
  unfold resTip
  have h2 := two_mul_half_three_pow_sub_one a
  have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow _ 3 (by decide)
  have hz : (2 : ℤ) * (((3 ^ a - 1) / 2 : ℕ) : ℤ) = (3 : ℤ) ^ a - 1 := by
    have h' : ((2 * ((3 ^ a - 1) / 2) : ℕ) : ℤ) = ((3 ^ a - 1 : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_sub h1] at h'
    push_cast at h'
    exact h'
  linarith

lemma hitsClass_iff_two_mul {a m : ℕ} (hm : m ≤ a) (r0 : ℤ) (x : ZMod (3 ^ a)) :
    hitsClass (Nat.pow_dvd_pow 3 hm) r0 x ↔
      (3 : ℤ) ^ m ∣ (2 * (x.val : ℤ) + 1) - (2 * r0 + 1) := by
  have : NeZero (3 ^ a) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
  have hcast : ((x.val : ℤ) : ZMod (3 ^ a)) = x := by simp
  have hlhs : hitsClass (Nat.pow_dvd_pow 3 hm) r0 x ↔
      ZMod.castHom (Nat.pow_dvd_pow 3 hm) (ZMod (3 ^ m)) ((x.val : ℤ) : ZMod (3 ^ a)) = (r0 : ZMod (3 ^ m)) := by
    unfold hitsClass; rw [hcast]
  rw [hlhs, zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow 3 hm), Int.modEq_iff_dvd]
  have heq : (2 * (x.val : ℤ) + 1) - (2 * r0 + 1) = 2 * ((x.val : ℤ) - r0) := by ring
  rw [heq]
  have hcop : IsCoprime ((3 : ℤ) ^ m) 2 := by
    have : Nat.Coprime (3 ^ m) 2 := (by decide : Nat.Coprime 3 2).pow_left m
    exact_mod_cast this.isCoprime
  constructor
  · intro h
    have h' : (3 : ℤ) ^ m ∣ (x.val : ℤ) - r0 := by
      have : (r0 - (x.val : ℤ)) = -((x.val : ℤ) - r0) := by ring
      rw [Nat.cast_pow] at h; rw [this, dvd_neg] at h; exact h
    exact dvd_mul_of_dvd_right h' 2
  · intro h
    have h' : (3 : ℤ) ^ m ∣ (x.val : ℤ) - r0 := hcop.dvd_of_dvd_mul_left h
    rw [Nat.cast_pow]
    have : r0 - (x.val : ℤ) = -((x.val : ℤ) - r0) := by ring
    rw [this, dvd_neg]; exact h'

/-- Every `x : ZMod (3^a)` lies in `A_m`, or `F_m` (for some `1 ≤ m ≤ a`), or `S_tip a`. -/
lemma three_adic_exhaustive {a : ℕ} (x : ZMod (3 ^ a)) :
    (∃ (m : ℕ) (hm : m ≤ a), 1 ≤ m ∧ hitsClass (Nat.pow_dvd_pow 3 hm) (resA m) x) ∨
    (∃ (m : ℕ) (hm : m ≤ a), 1 ≤ m ∧ hitsClass (Nat.pow_dvd_pow 3 hm) (resF m) x) ∨
    hitsClass (dvd_refl (3 ^ a)) (resTip a) x := by
  haveI : NeZero (3 ^ a) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
  -- Let N = 2 * x.val + 1 > 0. Check whether 3^a ∣ N.
  set N : ℕ := 2 * x.val + 1
  by_cases hdiv : 3 ^ a ∣ N
  · right; right
    rw [hitsClass_iff_two_mul (le_refl a), two_mul_resTip_add_one]
    have h1 : (3 : ℤ) ^ a ∣ (N : ℤ) := by exact_mod_cast hdiv
    have h2 : (N : ℤ) = 2 * (x.val : ℤ) + 1 := by simp [N]
    rw [← h2]
    exact dvd_sub h1 (dvd_refl _)
  · -- Take maximal k < a with 3^k ∣ N (using Finset.max' of {k ≤ a | 3^k ∣ N})
    let S := (Finset.range a).filter (fun k => 3 ^ k ∣ N)
    have h0mem : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, pow_zero, one_dvd, and_true]
      by_contra ha0
      have ha_eq : a = 0 := by omega
      subst ha_eq; exact hdiv (by simp)
    have hSne : S.Nonempty := ⟨0, h0mem⟩
    let k := S.max' hSne
    have hk_mem : k ∈ S := Finset.max'_mem S hSne
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk_mem
    have hka : k < a := hk_mem.1
    have hkdvd : 3 ^ k ∣ N := hk_mem.2
    have hk1_ndvd : ¬(3 ^ (k + 1) ∣ N) := by
      intro hd
      by_cases hlt : k + 1 < a
      · have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hd⟩
        have hle := Finset.le_max' S (k + 1) hmem
        omega
      · have heq : k + 1 = a := by omega
        rw [heq] at hd; exact hdiv hd
    obtain ⟨q, hq⟩ := hkdvd
    have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by
      have hne0 : q % 3 ≠ 0 := by
        intro h0
        apply hk1_ndvd
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
        refine ⟨t, ?_⟩
        rw [hq, ht, pow_succ]; ring
      omega
    have hm1 : 1 ≤ k + 1 := by omega
    have hma : k + 1 ≤ a := by omega
    rcases hq3 with hq1 | hq2
    · left
      refine ⟨k + 1, hma, hm1, ?_⟩
      rw [hitsClass_iff_two_mul hma, two_mul_resA_add_one hm1]
      have hN : (2 * (x.val : ℤ) + 1) = (3 : ℤ) ^ k * (q : ℤ) := by
        have : (N : ℤ) = (3 : ℤ) ^ k * (q : ℤ) := by exact_mod_cast hq
        simpa [N] using this
      rw [hN, Nat.add_sub_cancel]
      have hsub : (3 : ℤ) ^ k * (q : ℤ) - (3 : ℤ) ^ k = (3 : ℤ) ^ k * ((q : ℤ) - 1) := by ring
      rw [hsub, pow_succ]
      have h3q : (3 : ℤ) ∣ (q : ℤ) - 1 := by omega
      exact mul_dvd_mul (dvd_refl _) h3q
    · right; left
      refine ⟨k + 1, hma, hm1, ?_⟩
      rw [hitsClass_iff_two_mul hma, two_mul_resF_add_one hm1]
      have hN : (2 * (x.val : ℤ) + 1) = (3 : ℤ) ^ k * (q : ℤ) := by
        have : (N : ℤ) = (3 : ℤ) ^ k * (q : ℤ) := by exact_mod_cast hq
        simpa [N] using this
      rw [hN, Nat.add_sub_cancel]
      have hsub : (3 : ℤ) ^ k * (q : ℤ) - (2 * (3 : ℤ) ^ (k + 1) - (3 : ℤ) ^ k) =
          (3 : ℤ) ^ k * ((q : ℤ) + 1) - 2 * (3 : ℤ) ^ (k + 1) := by ring
      rw [hsub]
      refine dvd_sub ?_ (dvd_mul_of_dvd_right (dvd_refl _) 2)
      rw [pow_succ]
      have h3q : (3 : ℤ) ∣ (q : ℤ) + 1 := by omega
      exact mul_dvd_mul (dvd_refl _) h3q

/-- `F_m` (`1 ≤ m ≤ a`) and `S_tip a` are pairwise disjoint from each other and from all `A_m`. -/
lemma resA_disjoint_resF {a m1 m2 : ℕ} (hm1_1 : 1 ≤ m1) (hm1 : m1 ≤ a)
    (hm2_1 : 1 ≤ m2) (hm2 : m2 ≤ a) (x : ZMod (3 ^ a)) :
    ¬(hitsClass (Nat.pow_dvd_pow 3 hm1) (resA m1) x ∧
      hitsClass (Nat.pow_dvd_pow 3 hm2) (resF m2) x) := by
  rintro ⟨h1, h2⟩
  rw [hitsClass_iff_two_mul hm1, two_mul_resA_add_one hm1_1] at h1
  rw [hitsClass_iff_two_mul hm2, two_mul_resF_add_one hm2_1] at h2
  set N : ℤ := 2 * (x.val : ℤ) + 1
  -- Case split on m1 vs m2:
  rcases lt_trichotomy m1 m2 with hlt | rfl | hgt
  · -- m1 ≤ m2 - 1 ⇒ 3^m1 ∣ 3^(m2 - 1) and 3^m1 ∣ 3^m2 ⇒ 3^m1 ∣ N ⇒ 3^m1 ∣ 3^(m1 - 1), absurd!
    have hd1 : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ m2 := pow_dvd_pow 3 hlt.le
    have hd2 : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ (m2 - 1) := pow_dvd_pow 3 (by omega)
    have hN : (3 : ℤ) ^ m1 ∣ N := by
      have ha := dvd_trans hd1 h2
      have hb : (3 : ℤ) ^ m1 ∣ 2 * (3 : ℤ) ^ m2 - (3 : ℤ) ^ (m2 - 1) :=
        dvd_sub (dvd_mul_of_dvd_right hd1 2) hd2
      have := dvd_add ha hb; simpa using this
    have hc : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ (m1 - 1) := by
      have := dvd_sub hN h1; simpa using this
    have hnat : 3 ^ m1 ∣ 3 ^ (m1 - 1) := by exact_mod_cast hc
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hnat
    have hltp : 3 ^ (m1 - 1) < 3 ^ m1 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · -- m1 = m2 ⇒ 3^m1 ∣ 2 * 3^(m1 - 1), absurd!
    have hd : (3 : ℤ) ^ m1 ∣ 2 * (3 : ℤ) ^ m1 - 2 * (3 : ℤ) ^ (m1 - 1) := by
      have := dvd_sub h1 h2; convert this using 1; ring
    have hc : (3 : ℤ) ^ m1 ∣ 2 * (3 : ℤ) ^ (m1 - 1) := by
      have := dvd_sub (dvd_mul_of_dvd_right (dvd_refl _) 2) hd
      simpa using this
    have hnat : 3 ^ m1 ∣ 2 * 3 ^ (m1 - 1) := by exact_mod_cast hc
    have hle := Nat.le_of_dvd (by positivity) hnat
    have h3 : 3 ^ m1 = 3 * 3 ^ (m1 - 1) := by
      conv_lhs => rw [show m1 = (m1 - 1) + 1 by omega, pow_succ']
    have hp : 1 ≤ 3 ^ (m1 - 1) := Nat.one_le_pow _ 3 (by decide)
    omega
  · have hd1 : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ m1 := pow_dvd_pow 3 hgt.le
    have hd2 : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ (m1 - 1) := pow_dvd_pow 3 (by omega)
    have hN : (3 : ℤ) ^ m2 ∣ N := by
      have ha := dvd_trans hd1 h1
      have := dvd_add ha hd2; simpa using this
    have hc : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ (m2 - 1) := by
      have h0 : (3 : ℤ) ^ m2 ∣ 2 * (3 : ℤ) ^ m2 - (3 : ℤ) ^ (m2 - 1) := by
        have := dvd_sub hN h2; simpa using this
      have := dvd_sub (dvd_mul_of_dvd_right (dvd_refl _) 2) h0; simpa using this
    have hnat : 3 ^ m2 ∣ 3 ^ (m2 - 1) := by exact_mod_cast hc
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hnat
    have hltp : 3 ^ (m2 - 1) < 3 ^ m2 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

lemma resF_disjoint_resF {a m1 m2 : ℕ} (hm1_1 : 1 ≤ m1) (hm1 : m1 ≤ a)
    (hm2_1 : 1 ≤ m2) (hm2 : m2 ≤ a) (hne : m1 ≠ m2) (x : ZMod (3 ^ a)) :
    ¬(hitsClass (Nat.pow_dvd_pow 3 hm1) (resF m1) x ∧
      hitsClass (Nat.pow_dvd_pow 3 hm2) (resF m2) x) := by
  rintro ⟨h1, h2⟩
  rw [hitsClass_iff_two_mul hm1, two_mul_resF_add_one hm1_1] at h1
  rw [hitsClass_iff_two_mul hm2, two_mul_resF_add_one hm2_1] at h2
  set N : ℤ := 2 * (x.val : ℤ) + 1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd1 : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ m2 := pow_dvd_pow 3 hlt.le
    have hd2 : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ (m2 - 1) := pow_dvd_pow 3 (by omega)
    have hN : (3 : ℤ) ^ m1 ∣ N := by
      have ha := dvd_trans hd1 h2
      have hb := dvd_sub (dvd_mul_of_dvd_right hd1 2) hd2
      have := dvd_add ha hb; simpa using this
    have hc : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ (m1 - 1) := by
      have h0 : (3 : ℤ) ^ m1 ∣ 2 * (3 : ℤ) ^ m1 - (3 : ℤ) ^ (m1 - 1) := by
        have := dvd_sub hN h1; simpa using this
      have := dvd_sub (dvd_mul_of_dvd_right (dvd_refl _) 2) h0; simpa using this
    have hnat : 3 ^ m1 ∣ 3 ^ (m1 - 1) := by exact_mod_cast hc
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hnat
    have hltp : 3 ^ (m1 - 1) < 3 ^ m1 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · have hd1 : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ m1 := pow_dvd_pow 3 hgt.le
    have hd2 : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ (m1 - 1) := pow_dvd_pow 3 (by omega)
    have hN : (3 : ℤ) ^ m2 ∣ N := by
      have ha := dvd_trans hd1 h1
      have hb := dvd_sub (dvd_mul_of_dvd_right hd1 2) hd2
      have := dvd_add ha hb; simpa using this
    have hc : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ (m2 - 1) := by
      have h0 : (3 : ℤ) ^ m2 ∣ 2 * (3 : ℤ) ^ m2 - (3 : ℤ) ^ (m2 - 1) := by
        have := dvd_sub hN h2; simpa using this
      have := dvd_sub (dvd_mul_of_dvd_right (dvd_refl _) 2) h0; simpa using this
    have hnat : 3 ^ m2 ∣ 3 ^ (m2 - 1) := by exact_mod_cast hc
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hnat
    have hltp : 3 ^ (m2 - 1) < 3 ^ m2 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

lemma resTip_disjoint_resF {a m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ a) (x : ZMod (3 ^ a)) :
    ¬(hitsClass (dvd_refl (3 ^ a)) (resTip a) x ∧
      hitsClass (Nat.pow_dvd_pow 3 hm) (resF m) x) := by
  rintro ⟨h1, h2⟩
  rw [hitsClass_iff_two_mul (le_refl a), two_mul_resTip_add_one] at h1
  rw [hitsClass_iff_two_mul hm, two_mul_resF_add_one hm1] at h2
  have hN : (3 : ℤ) ^ m ∣ 2 * (x.val : ℤ) + 1 := by
    have hd := dvd_trans (pow_dvd_pow (3 : ℤ) hm) h1
    have := dvd_add hd (pow_dvd_pow (3 : ℤ) hm)
    simpa using this
  have hc : (3 : ℤ) ^ m ∣ (3 : ℤ) ^ (m - 1) := by
    have h0 : (3 : ℤ) ^ m ∣ 2 * (3 : ℤ) ^ m - (3 : ℤ) ^ (m - 1) := by
      have := dvd_sub hN h2; simpa using this
    have := dvd_sub (dvd_mul_of_dvd_right (dvd_refl _) 2) h0; simpa using this
  have hnat : 3 ^ m ∣ 3 ^ (m - 1) := by exact_mod_cast hc
  have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hnat
  have hltp : 3 ^ (m - 1) < 3 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- Deep `B_m` (`3 ≤ m ≤ a`) lies inside `F_2` (`7 mod 9`). -/
lemma resBDeep_mem_F2 {a m : ℕ} (hm3 : 3 ≤ m) (hma : m ≤ a) (x : ZMod (3 ^ a))
    (hx : hitsClass (Nat.pow_dvd_pow 3 hma) (resBDeep m) x) :
    hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)) (resF 2) x := by
  haveI : NeZero (3 ^ a) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
  have hcast : ((x.val : ℤ) : ZMod (3 ^ a)) = x := by simp
  rw [← hcast] at hx ⊢
  change (ZMod.castHom _ (ZMod (3 ^ m)) _ = _) at hx
  change (ZMod.castHom _ (ZMod (3 ^ 2)) _ = _)
  rw [zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow 3 hma)] at hx
  rw [zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a))]
  have h1 : (x.val : ℤ) ≡ resBDeep m [ZMOD ((3 ^ 2 : ℕ) : ℤ)] :=
    hx.of_dvd (by exact_mod_cast Nat.pow_dvd_pow 3 (by omega : 2 ≤ m))
  have h2 : resBDeep m ≡ resF 2 [ZMOD ((3 ^ 2 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    unfold resBDeep resF
    have : (resF 2 : ℤ) = 7 := by decide
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    refine ⟨-(((3 ^ (m - 3) - 1) / 2 : ℕ) : ℤ), ?_⟩
    norm_num
  exact h1.trans h2

/-- Deep `B_m` (`3 ≤ m ≤ a`) are pairwise disjoint! -/
lemma resBDeep_disjoint {a m1 m2 : ℕ} (hm1_3 : 3 ≤ m1) (hm1 : m1 ≤ a)
    (hm2_3 : 3 ≤ m2) (hm2 : m2 ≤ a) (hne : m1 ≠ m2) (x : ZMod (3 ^ a)) :
    ¬(hitsClass (Nat.pow_dvd_pow 3 hm1) (resBDeep m1) x ∧
      hitsClass (Nat.pow_dvd_pow 3 hm2) (resBDeep m2) x) := by
  rintro ⟨h1, h2⟩
  rw [hitsClass_iff_two_mul hm1] at h1
  rw [hitsClass_iff_two_mul hm2] at h2
  have hb : ∀ m, 3 ≤ m → 2 * resBDeep m + 1 = 15 + 9 * ((3 : ℤ) ^ (m - 3) - 1) := by
    intro m hm
    unfold resBDeep
    have h2m := two_mul_half_three_pow_sub_one (m - 3)
    have h1m : 1 ≤ 3 ^ (m - 3) := Nat.one_le_pow _ 3 (by decide)
    have hz : (2 : ℤ) * (((3 ^ (m - 3) - 1) / 2 : ℕ) : ℤ) = (3 : ℤ) ^ (m - 3) - 1 := by
      have h' : ((2 * ((3 ^ (m - 3) - 1) / 2) : ℕ) : ℤ) = ((3 ^ (m - 3) - 1 : ℕ) : ℤ) := by
        exact_mod_cast h2m
      rw [Nat.cast_mul, Nat.cast_sub h1m] at h'; push_cast at h'; exact h'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
  rw [hb m1 hm1_3] at h1
  rw [hb m2 hm2_3] at h2
  set M : ℤ := 2 * (x.val : ℤ) + 1 - 6
  have h1' : (3 : ℤ) ^ m1 ∣ M - (3 : ℤ) ^ (m1 - 1) := by
    have hpow : 9 * (3 : ℤ) ^ (m1 - 3) = (3 : ℤ) ^ (m1 - 1) := by
      conv_rhs => rw [show m1 - 1 = (m1 - 3) + 2 by omega, pow_add]
      ring
    convert h1 using 1; dsimp only [M]; rw [← hpow]; ring
  have h2' : (3 : ℤ) ^ m2 ∣ M - (3 : ℤ) ^ (m2 - 1) := by
    have hpow : 9 * (3 : ℤ) ^ (m2 - 3) = (3 : ℤ) ^ (m2 - 1) := by
      conv_rhs => rw [show m2 - 1 = (m2 - 3) + 2 by omega, pow_add]
      ring
    convert h2 using 1; dsimp only [M]; rw [← hpow]; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd1 : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ m2 := pow_dvd_pow 3 hlt.le
    have hd2 : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ (m2 - 1) := pow_dvd_pow 3 (by omega)
    have hM : (3 : ℤ) ^ m1 ∣ M := by
      have := dvd_add (dvd_trans hd1 h2') hd2; simpa using this
    have hc : (3 : ℤ) ^ m1 ∣ (3 : ℤ) ^ (m1 - 1) := by
      have := dvd_sub hM h1'; simpa using this
    have hnat : 3 ^ m1 ∣ 3 ^ (m1 - 1) := by exact_mod_cast hc
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hnat
    have hltp : 3 ^ (m1 - 1) < 3 ^ m1 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · have hd1 : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ m1 := pow_dvd_pow 3 hgt.le
    have hd2 : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ (m1 - 1) := pow_dvd_pow 3 (by omega)
    have hM : (3 : ℤ) ^ m2 ∣ M := by
      have := dvd_add (dvd_trans hd1 h1') hd2; simpa using this
    have hc : (3 : ℤ) ^ m2 ∣ (3 : ℤ) ^ (m2 - 1) := by
      have := dvd_sub hM h2'; simpa using this
    have hnat : 3 ^ m2 ∣ 3 ^ (m2 - 1) := by exact_mod_cast hc
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hnat
    have hltp : 3 ^ (m2 - 1) < 3 ^ m2 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

/-- `2 mod 9` lies inside `F_1` (`2 mod 3`). -/
lemma hits_two_mod9_mem_F1 {a : ℕ} (ha : 2 ≤ a) (x : ZMod (3 ^ a))
    (hx : hitsClass (Nat.pow_dvd_pow 3 ha) (2 : ℤ) x) :
    hitsClass (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)) (resF 1) x := by
  haveI : NeZero (3 ^ a) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
  have hcast : ((x.val : ℤ) : ZMod (3 ^ a)) = x := by simp
  rw [← hcast] at hx ⊢
  change (ZMod.castHom _ (ZMod (3 ^ 2)) _ = _) at hx
  change (ZMod.castHom _ (ZMod (3 ^ 1)) _ = _)
  rw [zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow 3 ha)] at hx
  rw [zmod_cast_eq_iff_modEq (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a))]
  have h1 : (x.val : ℤ) ≡ 2 [ZMOD ((3 ^ 1 : ℕ) : ℤ)] :=
    hx.of_dvd (by exact_mod_cast Nat.pow_dvd_pow 3 (by decide : 1 ≤ 2))
  have h2 : (resF 1 : ℤ) = 2 := by decide
  rw [h2]; exact h1

/-! ### Part 3: Definition of the Optimal Residue Assignment `optRes` -/

/-- The 3-adic target residue for divisor `3^i * q^j * r^k`. -/
def optR3 (a i j k : ℕ) : ℤ :=
  if j = 0 ∧ k = 0 then resA i
  else if j ≠ 0 ∧ k = 0 then
    if i = 0 then 0
    else if i = 1 then resF 1
    else if i = 2 then resF 2
    else resBDeep i
  else if j = 0 ∧ k ≠ 0 then
    if i = 0 then 0
    else if a = 1 then resTip 1
    else if a = 2 then (if i = 1 then resF 1 else resTip 2)
    else (if i = 1 then resF 1 else if i = 2 then 2 else resF i)
  else
    if i = 0 then 0
    else resF i

/-- The `q`-pack copy index `t ∈ {0, 1, 2, 3}` for divisor `3^i * q^j * r^k` (`j ≥ 1`). -/
def optCopyQ (a i j k : ℕ) : ℕ :=
  if k = 0 then
    if i = 0 then 0
    else if i ≤ 2 then 1
    else 2
  else
    if i = 0 then 3
    else if a ≥ 3 ∧ i = 2 then 3
    else 2

/-- The `r`-pack copy index `s ∈ {0, 1, 2, 3}` for divisor `3^i * q^j * r^k` (`k ≥ 1`). -/
def optCopyR (a i j k : ℕ) : ℕ :=
  if j = 0 then
    if i = 0 then 0
    else if a ≥ 3 ∧ i = 2 then 2
    else 1
  else
    if a ≥ 3 ∧ i = 2 then 2
    else 3

/-- CRT lift combining `(r3 mod 3^i, rq mod q^j, rr mod r^k)` into a single integer modulo `3^i * q^j * r^k`. -/
def crtLift3 (i j k : ℕ) {q r : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (r3 rq rr : ℤ) : ℤ :=
  let h12 : Nat.Coprime (3 ^ i) (q ^ j) := (coprime_three_of_prime_ge5 hq_prime hq5).pow i j
  let h13 : Nat.Coprime (3 ^ i) (r ^ k) := (coprime_three_of_prime_ge5 hr_prime hr5).pow i k
  let h23 : Nat.Coprime (q ^ j) (r ^ k) := ((Nat.coprime_primes hq_prime hr_prime).mpr hqr).pow j k
  ((crtEquiv3 h12 h13 h23).symm ((r3 : ZMod (3 ^ i)), (rq : ZMod (q ^ j)), (rr : ZMod (r ^ k)))).val

lemma crtLift3_modEq (i j k : ℕ) {q r : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (r3 rq rr : ℤ) :
    ((crtLift3 i j k hq_prime hr_prime hq5 hr5 hqr r3 rq rr : ℤ) : ZMod (3 ^ i)) = (r3 : ZMod (3 ^ i)) ∧
    ((crtLift3 i j k hq_prime hr_prime hq5 hr5 hqr r3 rq rr : ℤ) : ZMod (q ^ j)) = (rq : ZMod (q ^ j)) ∧
    ((crtLift3 i j k hq_prime hr_prime hq5 hr5 hqr r3 rq rr : ℤ) : ZMod (r ^ k)) = (rr : ZMod (r ^ k)) := by
  have h12 : Nat.Coprime (3 ^ i) (q ^ j) := (coprime_three_of_prime_ge5 hq_prime hq5).pow i j
  have h13 : Nat.Coprime (3 ^ i) (r ^ k) := (coprime_three_of_prime_ge5 hr_prime hr5).pow i k
  have h23 : Nat.Coprime (q ^ j) (r ^ k) := ((Nat.coprime_primes hq_prime hr_prime).mpr hqr).pow j k
  have hMpos : 0 < 3 ^ i * q ^ j * r ^ k := by positivity
  have : NeZero (3 ^ i * q ^ j * r ^ k) := ⟨hMpos.ne'⟩
  set z : ZMod (3 ^ i * q ^ j * r ^ k) :=
    (crtEquiv3 h12 h13 h23).symm ((r3 : ZMod (3 ^ i)), (rq : ZMod (q ^ j)), (rr : ZMod (r ^ k)))
  have hval : ((z.val : ℤ) : ZMod (3 ^ i * q ^ j * r ^ k)) = z := by simp
  have happ : crtEquiv3 h12 h13 h23 ((z.val : ℤ) : ZMod (3 ^ i * q ^ j * r ^ k)) =
      ((r3 : ZMod (3 ^ i)), (rq : ZMod (q ^ j)), (rr : ZMod (r ^ k))) := by
    rw [hval, Equiv.apply_symm_apply]
  rw [crtEquiv3_apply] at happ
  simp only [Prod.mk.injEq] at happ
  exact ⟨happ.1, happ.2.1, happ.2.2⟩

/-- The explicit optimal residue assignment `optRes` on all natural numbers `d`. -/
noncomputable def optRes {q r : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) (a : ℕ) (d : ℕ) : ℤ :=
  let i := d.factorization 3
  let j := d.factorization q
  let k := d.factorization r
  crtLift3 i j k hq_prime hr_prime hq5 hr5 hqr
    (optR3 a i j k)
    (packRes q (optCopyQ a i j k) j)
    (packRes r (optCopyR a i j k) k)

lemma factorization_three_pow_mul {i j k q r : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    (3 ^ i * q ^ j * r ^ k).factorization 3 = i ∧
    (3 ^ i * q ^ j * r ^ k).factorization q = j ∧
    (3 ^ i * q ^ j * r ^ k).factorization r = k := by
  have h3p : Nat.Prime 3 := by decide
  have h1 : (3 ^ i * q ^ j) ≠ 0 := by positivity
  have h2 : r ^ k ≠ 0 := by positivity
  have h3 : 3 ^ i ≠ 0 := by positivity
  have h4 : q ^ j ≠ 0 := by positivity
  rw [Nat.factorization_mul h1 h2, Nat.factorization_mul h3 h4,
    h3p.factorization_pow, hq_prime.factorization_pow, hr_prime.factorization_pow]
  have h3q : (3 : ℕ) ≠ q := by omega
  have h3r : (3 : ℕ) ≠ r := by omega
  simp [Finsupp.add_apply, Finsupp.single_apply, h3q, h3q.symm, h3r, h3r.symm, hqr, hqr.symm]

lemma optRes_hits {a b c q r i j k : ℕ}
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) :
    (∀ x : ZMod (3 ^ a),
      hitsClass (Nat.pow_dvd_pow 3 hi) (optRes hq_prime hr_prime hq5 hr5 hqr a (3 ^ i * q ^ j * r ^ k)) x ↔
      hitsClass (Nat.pow_dvd_pow 3 hi) (optR3 a i j k) x) ∧
    (∀ y : ZMod (q ^ b),
      hitsClass (Nat.pow_dvd_pow q hj) (optRes hq_prime hr_prime hq5 hr5 hqr a (3 ^ i * q ^ j * r ^ k)) y ↔
      hitsClass (Nat.pow_dvd_pow q hj) (packRes q (optCopyQ a i j k) j) y) ∧
    (∀ z : ZMod (r ^ c),
      hitsClass (Nat.pow_dvd_pow r hk) (optRes hq_prime hr_prime hq5 hr5 hqr a (3 ^ i * q ^ j * r ^ k)) z ↔
      hitsClass (Nat.pow_dvd_pow r hk) (packRes r (optCopyR a i j k) k) z) := by
  have hf := factorization_three_pow_mul (i := i) (j := j) (k := k) hq_prime hr_prime hq5 hr5 hqr
  have hopt : optRes hq_prime hr_prime hq5 hr5 hqr a (3 ^ i * q ^ j * r ^ k) =
      crtLift3 i j k hq_prime hr_prime hq5 hr5 hqr
        (optR3 a i j k) (packRes q (optCopyQ a i j k) j) (packRes r (optCopyR a i j k) k) := by
    unfold optRes; simp only [hf.1, hf.2.1, hf.2.2]
  have hmod := crtLift3_modEq i j k hq_prime hr_prime hq5 hr5 hqr
    (optR3 a i j k) (packRes q (optCopyQ a i j k) j) (packRes r (optCopyR a i j k) k)
  rw [hopt]
  refine ⟨fun x => ?_, fun y => ?_, fun z => ?_⟩ <;> simp only [hitsClass, hmod.1, hmod.2.1, hmod.2.2]

/-! ### Part 4: Per-slice upper bound helper for disjoint pack unions -/

/-- Cardinality of the complement of `u` disjoint `q`-packs, `v` disjoint `r`-packs, and `w`
disjoint `(q, r)`-product boxes outside the stripes. -/
lemma slice_disjoint_packs_card {q b r c : ℕ} [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r)
    (T : Finset ℕ) (S : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hT4 : ∀ t ∈ T, t < 4) (hS4 : ∀ s ∈ S, s < 4)
    (hP4 : ∀ p ∈ P, p.1 < 4 ∧ p.2 < 4)
    (hPT : ∀ p ∈ P, p.1 ∉ T) (hPS : ∀ p ∈ P, p.2 ∉ S) :
    ((((Finset.univ : Finset (ZMod (q ^ b))) \ (T.biUnion (packUnion q b))) ×ˢ
      ((Finset.univ : Finset (ZMod (r ^ c))) \ (S.biUnion (packUnion r c)))) \
      (P.biUnion (fun p => packUnion q b p.1 ×ˢ packUnion r c p.2))).card =
    (q ^ b - T.card * geomSum q b) * (r ^ c - S.card * geomSum r c) -
      P.card * (geomSum q b * geomSum r c) := by
  set UT := T.biUnion (packUnion q b)
  set US := S.biUnion (packUnion r c)
  set UP := P.biUnion (fun p => packUnion q b p.1 ×ˢ packUnion r c p.2)
  have hUT_card : UT.card = T.card * geomSum q b := by
    rw [Finset.card_biUnion]
    · calc ∑ t ∈ T, (packUnion q b t).card = ∑ _t ∈ T, geomSum q b :=
            Finset.sum_congr rfl fun t ht => packUnion_card hq5 (hT4 t ht)
        _ = T.card * geomSum q b := by simp
    · intro t1 ht1 t2 ht2 hne
      exact packUnion_disjoint hq5 (hT4 t1 ht1) (hT4 t2 ht2) hne
  have hUS_card : US.card = S.card * geomSum r c := by
    rw [Finset.card_biUnion]
    · calc ∑ s ∈ S, (packUnion r c s).card = ∑ _s ∈ S, geomSum r c :=
            Finset.sum_congr rfl fun s hs => packUnion_card hr5 (hS4 s hs)
        _ = S.card * geomSum r c := by simp
    · intro s1 hs1 s2 hs2 hne
      exact packUnion_disjoint hr5 (hS4 s1 hs1) (hS4 s2 hs2) hne
  have hUP_card : UP.card = P.card * (geomSum q b * geomSum r c) := by
    rw [Finset.card_biUnion]
    · calc ∑ p ∈ P, (packUnion q b p.1 ×ˢ packUnion r c p.2).card
          = ∑ _p ∈ P, geomSum q b * geomSum r c := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.card_product, packUnion_card hq5 (hP4 p hp).1, packUnion_card hr5 (hP4 p hp).2]
        _ = P.card * (geomSum q b * geomSum r c) := by simp
    · intro p1 hp1 p2 hp2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro yz h1 h2
      simp only [Finset.mem_product] at h1 h2
      by_cases h1eq : p1.1 = p2.1
      · have h2ne : p1.2 ≠ p2.2 := fun h2eq => hne (Prod.ext h1eq h2eq)
        exact Finset.disjoint_left.mp (packUnion_disjoint hr5 (hP4 p1 hp1).2 (hP4 p2 hp2).2 h2ne) h1.2 h2.2
      · exact Finset.disjoint_left.mp (packUnion_disjoint hq5 (hP4 p1 hp1).1 (hP4 p2 hp2).1 h1eq) h1.1 h2.1
  have hUP_sub : UP ⊆ (Finset.univ \ UT) ×ˢ (Finset.univ \ US) := by
    intro yz hyz
    simp only [UP, Finset.mem_biUnion, Finset.mem_product] at hyz
    rcases hyz with ⟨p, hp, hy, hz⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · intro hUT
      simp only [UT, Finset.mem_biUnion] at hUT
      rcases hUT with ⟨t, ht, hyt⟩
      have hne : p.1 ≠ t := fun h => hPT p hp (h ▸ ht)
      exact Finset.disjoint_left.mp (packUnion_disjoint hq5 (hP4 p hp).1 (hT4 t ht) hne) hy hyt
    · intro hUS
      simp only [US, Finset.mem_biUnion] at hUS
      rcases hUS with ⟨s, hs, hzs⟩
      have hne : p.2 ≠ s := fun h => hPS p hp (h ▸ hs)
      exact Finset.disjoint_left.mp (packUnion_disjoint hr5 (hP4 p hp).2 (hS4 s hs) hne) hz hzs
  rw [Finset.card_sdiff_of_subset hUP_sub, Finset.card_product,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_univ, ZMod.card, ZMod.card, hUT_card, hUS_card, hUP_card]

/-! ### Part 5: Main Upper Bound Theorem -/

/-- Helper to cast a single slice's uncovered count to `ℤ` without underflow. -/
lemma slice_formula_cast {q b r c u v w : ℕ} (hq5 : 5 ≤ q) (hr5 : 5 ≤ r)
    (hu : u ≤ 3) (hv : v ≤ 3) (huv : u + v ≤ 5) (hw : w ≤ 2) :
    (((q ^ b - u * geomSum q b) * (r ^ c - v * geomSum r c) -
        w * (geomSum q b * geomSum r c) : ℕ) : ℤ) =
    ((q : ℤ) ^ b - (u : ℤ) * (geomSum q b : ℤ)) * ((r : ℤ) ^ c - (v : ℤ) * (geomSum r c : ℤ)) -
      (w : ℤ) * ((geomSum q b : ℤ) * (geomSum r c : ℤ)) := by
  have hqb : 4 * geomSum q b < q ^ b := by
    have := geomSum_lt_div (p := q) (e := b) (by omega)
    have : 4 ≤ q - 1 := by omega
    nlinarith
  have hrc : 4 * geomSum r c < r ^ c := by
    have := geomSum_lt_div (p := r) (e := c) (by omega)
    have : 4 ≤ r - 1 := by omega
    nlinarith
  have hu_le : u * geomSum q b ≤ q ^ b := by nlinarith
  have hv_le : v * geomSum r c ≤ r ^ c := by nlinarith
  have hprod_ge : w * (geomSum q b * geomSum r c) ≤ (q ^ b - u * geomSum q b) * (r ^ c - v * geomSum r c) := by
    by_cases hu2 : u ≤ 2
    · have hu_m : u * geomSum q b ≤ 2 * geomSum q b := Nat.mul_le_mul_right _ hu2
      have hv_m : v * geomSum r c ≤ 3 * geomSum r c := Nat.mul_le_mul_right _ hv
      have h1 : 2 * geomSum q b ≤ q ^ b - u * geomSum q b := by omega
      have h2 : geomSum r c ≤ r ^ c - v * geomSum r c := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have hw_m : w * (geomSum q b * geomSum r c) ≤ 2 * (geomSum q b * geomSum r c) :=
        Nat.mul_le_mul_right _ hw
      linarith
    · have hv2 : v ≤ 2 := by omega
      have hu_m : u * geomSum q b ≤ 3 * geomSum q b := Nat.mul_le_mul_right _ hu
      have hv_m : v * geomSum r c ≤ 2 * geomSum r c := Nat.mul_le_mul_right _ hv2
      have h1 : geomSum q b ≤ q ^ b - u * geomSum q b := by omega
      have h2 : 2 * geomSum r c ≤ r ^ c - v * geomSum r c := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have hw_m : w * (geomSum q b * geomSum r c) ≤ 2 * (geomSum q b * geomSum r c) :=
        Nat.mul_le_mul_right _ hw
      linarith
  rw [Nat.cast_sub hprod_ge, Nat.cast_mul, Nat.cast_sub hu_le, Nat.cast_sub hv_le]
  push_cast
  ring

/-- Helper: if `(x, y, z) ∈ crtUncoveredSet ... optRes`, then `(y, z)` avoids every active pack in slice `x`. -/
private lemma slice_card_le_of_active {a b c q r : ℕ}
    [NeZero (3 ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (x : ZMod (3 ^ a))
    (T : Finset ℕ) (S : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hT4 : ∀ t ∈ T, t < 4) (hS4 : ∀ s ∈ S, s < 4)
    (hP4 : ∀ p ∈ P, p.1 < 4 ∧ p.2 < 4)
    (hPT : ∀ p ∈ P, p.1 ∉ T) (hPS : ∀ p ∈ P, p.2 ∉ S)
    (hT_cov : ∀ t ∈ T, ∀ j ∈ Finset.Icc 1 b,
      ∃ (i : ℕ) (hi : i ≤ a), optCopyQ a i j 0 = t ∧
        hitsClass (Nat.pow_dvd_pow 3 hi) (optR3 a i j 0) x)
    (hS_cov : ∀ s ∈ S, ∀ k ∈ Finset.Icc 1 c,
      ∃ (i : ℕ) (hi : i ≤ a), optCopyR a i 0 k = s ∧
        hitsClass (Nat.pow_dvd_pow 3 hi) (optR3 a i 0 k) x)
    (hP_cov : ∀ p ∈ P, ∀ j ∈ Finset.Icc 1 b, ∀ k ∈ Finset.Icc 1 c,
      ∃ (i : ℕ) (hi : i ≤ a), optCopyQ a i j k = p.1 ∧ optCopyR a i j k = p.2 ∧
        hitsClass (Nat.pow_dvd_pow 3 hi) (optR3 a i j k) x) :
    ((crtUncoveredSet a b c q r (optRes hq_prime hr_prime hq5 hr5 hqr a)).filter
      (fun xyz => xyz.1 = x)).card ≤
    (q ^ b - T.card * geomSum q b) * (r ^ c - S.card * geomSum r c) -
      P.card * (geomSum q b * geomSum r c) := by
  classical
  rw [← slice_disjoint_packs_card hq5 hr5 T S P hT4 hS4 hP4 hPT hPS]
  refine Finset.card_le_card_of_injOn (fun xyz => xyz.2) ?_ ?_
  · intro ⟨x', y, z⟩ hxyz
    have hxyz_f := Finset.mem_filter.mp hxyz
    have huncov := mem_crtUncoveredSet.mp hxyz_f.1
    have hx_eq : x' = x := hxyz_f.2
    subst hx_eq
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
    · intro hyT
      simp only [Finset.mem_biUnion, packUnion, Finset.mem_attach, true_and, Subtype.exists] at hyT
      rcases hyT with ⟨t, ht, j, hj, hyj⟩
      obtain ⟨i, hi, hcopy, hhit3⟩ := hT_cov t ht j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjb : j ≤ b := (Finset.mem_Icc.mp hj).2
      have hopt := optRes_hits (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr hi hjb (Nat.zero_le c)
      apply huncov i hi j hjb 0 (Nat.zero_le c) (Or.inr (Or.inl (by omega)))
      refine ⟨(hopt.1 x').mpr hhit3, (hopt.2.1 y).mpr ?_, hitsClass_pow_zero _ z⟩
      rw [hcopy]
      exact (Finset.mem_filter.mp hyj).2
    · intro hzS
      simp only [Finset.mem_biUnion, packUnion, Finset.mem_attach, true_and, Subtype.exists] at hzS
      rcases hzS with ⟨s, hs, k, hk, hzk⟩
      obtain ⟨i, hi, hcopy, hhit3⟩ := hS_cov s hs k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
      have hopt := optRes_hits (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr hi (Nat.zero_le b) hkc
      apply huncov i hi 0 (Nat.zero_le b) k hkc (Or.inr (Or.inr (by omega)))
      refine ⟨(hopt.1 x').mpr hhit3, hitsClass_pow_zero _ y, (hopt.2.2 z).mpr ?_⟩
      rw [hcopy]
      exact (Finset.mem_filter.mp hzk).2
    · intro hyzP
      simp only [Finset.mem_biUnion, Finset.mem_product, packUnion, Finset.mem_attach, true_and, Subtype.exists] at hyzP
      rcases hyzP with ⟨p, hp, ⟨j, hj, hyj⟩, ⟨k, hk, hzk⟩⟩
      obtain ⟨i, hi, hcq, hcr, hhit3⟩ := hP_cov p hp j hj k hk
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjb : j ≤ b := (Finset.mem_Icc.mp hj).2
      have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
      have hopt := optRes_hits (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr hi hjb hkc
      apply huncov i hi j hjb k hkc (Or.inr (Or.inl (by omega)))
      refine ⟨(hopt.1 x').mpr hhit3, (hopt.2.1 y).mpr ?_, (hopt.2.2 z).mpr ?_⟩
      · rw [hcq]; exact (Finset.mem_filter.mp hyj).2
      · rw [hcr]; exact (Finset.mem_filter.mp hzk).2
  · intro s1 hs1 s2 hs2 h
    have hx1 : s1.1 = x := (Finset.mem_filter.mp hs1).2
    have hx2 : s2.1 = x := (Finset.mem_filter.mp hs2).2
    exact Prod.ext (hx1.trans hx2.symm) h

/-- Every slice covered by some `A_m` (`1 ≤ m ≤ a`) contributes `0` to `crtUncoveredSet`. -/
private lemma slice_card_zero_of_resA {a b c q r : ℕ}
    [NeZero (3 ^ a)] [NeZero (q ^ b)] [NeZero (r ^ c)]
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (x : ZMod (3 ^ a)) (m : ℕ) (hm1 : 1 ≤ m) (hma : m ≤ a)
    (hx : hitsClass (Nat.pow_dvd_pow 3 hma) (resA m) x) :
    ((crtUncoveredSet a b c q r (optRes hq_prime hr_prime hq5 hr5 hqr a)).filter
      (fun xyz => xyz.1 = x)).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨x', y, z⟩ hxyz hx'
  simp only at hx'; subst hx'
  have huncov := mem_crtUncoveredSet.mp hxyz
  have hopt := optRes_hits (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr hma (Nat.zero_le b) (Nat.zero_le c)
  apply huncov m hma 0 (Nat.zero_le b) 0 (Nat.zero_le c) (Or.inl (by omega))
  refine ⟨(hopt.1 x').mpr ?_, hitsClass_pow_zero _ y, hitsClass_pow_zero _ z⟩
  simpa [optR3] using hx

/-- Explicit expansion of a sum over `ZMod (3 ^ 2)`. -/
private lemma sum_zmod_3sq (f : ZMod (3 ^ 2) → ℕ) :
    ∑ x : ZMod (3 ^ 2), f x =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have huniv : (Finset.univ : Finset (ZMod (3 ^ 2))) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [huniv,
    Finset.sum_insert (by decide : (0 : ZMod (3 ^ 2)) ∉ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_insert (by decide : (1 : ZMod (3 ^ 2)) ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_insert (by decide : (2 : ZMod (3 ^ 2)) ∉ ({3, 4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_insert (by decide : (3 : ZMod (3 ^ 2)) ∉ ({4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_insert (by decide : (4 : ZMod (3 ^ 2)) ∉ ({5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_insert (by decide : (5 : ZMod (3 ^ 2)) ∉ ({6, 7, 8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_insert (by decide : (6 : ZMod (3 ^ 2)) ∉ ({7, 8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_insert (by decide : (7 : ZMod (3 ^ 2)) ∉ ({8} : Finset (ZMod (3 ^ 2)))),
    Finset.sum_singleton]
  ring

/-- Upper bound theorem: our explicit `optRes` achieves `uncoveredCount ≤ exactFormula` for
all `a, b, c ≥ 1` and distinct primes `q, r ≥ 5`. -/
theorem upper_bound_three_pow_mul {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    uncoveredCount (3 ^ a * q ^ b * r ^ c) (optRes hq_prime hr_prime hq5 hr5 hqr a) ≤
      exactFormula a b c q r := by
  classical
  haveI : NeZero (3 ^ a) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
  haveI : NeZero (q ^ b) := ⟨(Nat.pow_pos (by omega : 0 < q)).ne'⟩
  haveI : NeZero (r ^ c) := ⟨(Nat.pow_pos (by omega : 0 < r)).ne'⟩
  set res := optRes hq_prime hr_prime hq5 hr5 hqr a
  rw [uncoveredCount_eq_card_crt hq_prime hr_prime hq5 hr5 hqr res]
  -- Write total cardinality as sum over slices x : ZMod (3^a)
  have hfib : (crtUncoveredSet a b c q r res).card =
      ∑ x : ZMod (3 ^ a), ((crtUncoveredSet a b c q r res).filter (fun xyz => xyz.1 = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := crtUncoveredSet a b c q r res)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  set Sb := geomSum q b
  set Sc := geomSum r c
  let sliceCard : ZMod (3 ^ a) → ℕ := fun x =>
    ((crtUncoveredSet a b c q r res).filter (fun xyz => xyz.1 = x)).card
  -- Helper: integer cast suffices since exactFormula = exactFormulaZ.toNat and exactFormulaZ > 0
  suffices hz : ((∑ x : ZMod (3 ^ a), sliceCard x : ℕ) : ℤ) ≤ exactFormulaZ a b c q r by
    have hcast := exactFormula_cast ha hb hc hq5 hr5 hqr hq_prime hr_prime
    rw [← hcast] at hz
    exact_mod_cast hz
  -- Define target per-slice upper bound function `cap x` for the three regimes: a = 1, a = 2, a ≥ 3!
  by_cases ha1 : a = 1
  · subst ha1
    -- Pieces of ZMod 3: A1 = {0}, F1 = {2}, S_tip = {1}!
    have hF1 : sliceCard (resF 1 : ZMod 3) ≤ (q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc) := by
      have hcard := slice_card_le_of_active (a := 1) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
        (resF 1 : ZMod 3) {0, 1} {0} {(3, 3), (2, 3)}
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun t ht j hj => by
          have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact ⟨0, Nat.zero_le 1, by simp [optCopyQ], hitsClass_pow_zero _ _⟩
          · exact ⟨1, le_refl 1, by simp [optCopyQ], by simp [optR3, hj0, hitsClass]⟩)
        (fun s hs k hk => by
          simp only [Finset.mem_singleton] at hs; subst hs
          exact ⟨0, Nat.zero_le 1, by simp [optCopyR], hitsClass_pow_zero _ _⟩)
        (fun p hp j hj k hk => by
          have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
          have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨0, Nat.zero_le 1, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
          · exact ⟨1, le_refl 1, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], by simp [optR3, hj0, hk0, hitsClass]⟩)
      simpa [sliceCard, res, Sb, Sc] using hcard
    have hTip : sliceCard (resTip 1 : ZMod 3) ≤ (q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 1 * (Sb * Sc) := by
      have hcard := slice_card_le_of_active (a := 1) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
        (resTip 1 : ZMod 3) {0} {0, 1} {(3, 3)}
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun t ht j hj => by
          simp only [Finset.mem_singleton] at ht; subst ht
          exact ⟨0, Nat.zero_le 1, by simp [optCopyQ], hitsClass_pow_zero _ _⟩)
        (fun s hs k hk => by
          have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact ⟨0, Nat.zero_le 1, by simp [optCopyR], hitsClass_pow_zero _ _⟩
          · exact ⟨1, le_refl 1, by simp [optCopyR], by simp [optR3, hk0, hitsClass]⟩)
        (fun p hp j hj k hk => by
          have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
          have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
          simp only [Finset.mem_singleton] at hp; subst hp
          exact ⟨0, Nat.zero_le 1, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩)
      simpa [sliceCard, res, Sb, Sc] using hcard
    have hA1 : sliceCard (resA 1 : ZMod 3) = 0 :=
      slice_card_zero_of_resA hq_prime hr_prime hq5 hr5 hqr (resA 1 : ZMod 3) 1 (le_refl 1) (le_refl 1)
        (by simp [hitsClass])
    have hsum3 : ∑ x : ZMod (3 ^ 1), sliceCard x =
        sliceCard 0 + sliceCard 1 + sliceCard 2 := by
      change ∑ x : Fin 3, sliceCard x = _
      rw [Fin.sum_univ_three]
      rfl
    have hA1' : (resA 1 : ZMod (3 ^ 1)) = 0 := by decide
    have hTip' : (resTip 1 : ZMod (3 ^ 1)) = 1 := by decide
    have hF1' : (resF 1 : ZMod (3 ^ 1)) = 2 := by decide
    rw [hA1'] at hA1; rw [hTip'] at hTip; rw [hF1'] at hF1
    have hle_nat : ∑ x : ZMod (3 ^ 1), sliceCard x ≤
        ((q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 1 * (Sb * Sc)) +
        ((q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc)) := by
      rw [hsum3, hA1]; omega
    have hle_z : ((∑ x : ZMod (3 ^ 1), sliceCard x : ℕ) : ℤ) ≤
        ((((q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 1 * (Sb * Sc) : ℕ) : ℤ)) +
        ((((q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc) : ℕ) : ℤ)) := by
      exact_mod_cast hle_nat
    rw [slice_formula_cast hq5 hr5 (by decide) (by decide) (by decide) (by decide),
      slice_formula_cast hq5 hr5 (by decide) (by decide) (by decide) (by decide)] at hle_z
    refine le_trans hle_z ?_
    unfold exactFormulaZ coeffC
    norm_num
    linarith
  · by_cases ha2 : a = 2
    · subst ha2
      -- Pieces of ZMod 9: A1 = {0,3,6}, A2 = {1}, F1 = {2,5,8}, F2 = {7}, S_tip = {4}!
      have hA1 : ∀ x : ZMod (3 ^ 2), hitsClass (Nat.pow_dvd_pow 3 (by decide : 1 ≤ 2)) (resA 1) x → sliceCard x = 0 :=
        fun x hx => slice_card_zero_of_resA (a := 2) hq_prime hr_prime hq5 hr5 hqr x 1 (le_refl 1) (by decide) hx
      have hA2 : sliceCard (resA 2 : ZMod (3 ^ 2)) = 0 :=
        slice_card_zero_of_resA (a := 2) hq_prime hr_prime hq5 hr5 hqr (resA 2 : ZMod (3 ^ 2)) 2 (by decide) (le_refl 2)
          (by simp [hitsClass])
      have hF1 : ∀ x : ZMod (3 ^ 2), hitsClass (Nat.pow_dvd_pow 3 (by decide : 1 ≤ 2)) (resF 1) x →
          sliceCard x ≤ (q ^ b - 2 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc) := by
        intro x hx
        have hcard := slice_card_le_of_active (a := 2) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          x {0, 1} {0, 1} {(3, 3), (2, 3)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact ⟨0, Nat.zero_le 2, by simp [optCopyQ], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by decide, by simp [optCopyQ], by simpa [optR3, hj0] using hx⟩)
          (fun s hs k hk => by
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact ⟨0, Nat.zero_le 2, by simp [optCopyR], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by decide, by simp [optCopyR], by simpa [optR3, hk0] using hx⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨0, Nat.zero_le 2, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by decide, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], by simpa [optR3, hj0, hk0] using hx⟩)
        simpa [sliceCard, res, Sb, Sc] using hcard
      have hF2 : sliceCard (resF 2 : ZMod (3 ^ 2)) ≤ (q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc) := by
        have hcard := slice_card_le_of_active (a := 2) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          (resF 2 : ZMod (3 ^ 2)) {0, 1} {0} {(3, 3), (2, 3)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact ⟨0, Nat.zero_le 2, by simp [optCopyQ], hitsClass_pow_zero _ _⟩
            · exact ⟨2, le_refl 2, by simp [optCopyQ], by simp [optR3, hj0, hitsClass]⟩)
          (fun s hs k hk => by
            simp only [Finset.mem_singleton] at hs; subst hs
            exact ⟨0, Nat.zero_le 2, by simp [optCopyR], hitsClass_pow_zero _ _⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨0, Nat.zero_le 2, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
            · exact ⟨2, le_refl 2, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], by simp [optR3, hj0, hk0, hitsClass]⟩)
        simpa [sliceCard, res, Sb, Sc] using hcard
      have hTip : sliceCard (resTip 2 : ZMod (3 ^ 2)) ≤ (q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 1 * (Sb * Sc) := by
        have hcard := slice_card_le_of_active (a := 2) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          (resTip 2 : ZMod (3 ^ 2)) {0} {0, 1} {(3, 3)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            simp only [Finset.mem_singleton] at ht; subst ht
            exact ⟨0, Nat.zero_le 2, by simp [optCopyQ], hitsClass_pow_zero _ _⟩)
          (fun s hs k hk => by
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact ⟨0, Nat.zero_le 2, by simp [optCopyR], hitsClass_pow_zero _ _⟩
            · exact ⟨2, le_refl 2, by simp [optCopyR], by simp [optR3, hk0, hitsClass]⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_singleton] at hp; subst hp
            exact ⟨0, Nat.zero_le 2, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩)
        simpa [sliceCard, res, Sb, Sc] using hcard
      have hsum9' : ∑ x : ZMod (3 ^ 2), sliceCard x =
          sliceCard 0 + sliceCard 1 + sliceCard 2 + sliceCard 3 + sliceCard 4 +
          sliceCard 5 + sliceCard 6 + sliceCard 7 + sliceCard 8 :=
        sum_zmod_3sq sliceCard
      have h0 : sliceCard 0 = 0 := hA1 0 (by decide)
      have h3 : sliceCard 3 = 0 := hA1 3 (by decide)
      have h6 : sliceCard 6 = 0 := hA1 6 (by decide)
      have h1 : sliceCard 1 = 0 := by simpa [show (resA 2 : ZMod (3 ^ 2)) = 1 by decide] using hA2
      have h2 : sliceCard 2 ≤ (q ^ b - 2 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc) := hF1 2 (by decide)
      have h5 : sliceCard 5 ≤ (q ^ b - 2 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc) := hF1 5 (by decide)
      have h8 : sliceCard 8 ≤ (q ^ b - 2 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc) := hF1 8 (by decide)
      have h7 : sliceCard 7 ≤ (q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc) := by
        simpa [show (resF 2 : ZMod (3 ^ 2)) = 7 by decide] using hF2
      have h4 : sliceCard 4 ≤ (q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 1 * (Sb * Sc) := by
        simpa [show (resTip 2 : ZMod (3 ^ 2)) = 4 by decide] using hTip
      have hle_nat : ∑ x : ZMod (3 ^ 2), sliceCard x ≤
          3 * ((q ^ b - 2 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc)) +
          ((q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc)) +
          ((q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 1 * (Sb * Sc)) := by
        rw [hsum9', h0, h1, h3, h6]; omega
      have hle_z : ((∑ x : ZMod (3 ^ 2), sliceCard x : ℕ) : ℤ) ≤
          3 * (((q ^ b - 2 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc) : ℕ) : ℤ) +
          (((q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc) : ℕ) : ℤ) +
          (((q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 1 * (Sb * Sc) : ℕ) : ℤ) := by
        exact_mod_cast hle_nat
      rw [slice_formula_cast hq5 hr5 (by decide) (by decide) (by decide) (by decide),
        slice_formula_cast hq5 hr5 (by decide) (by decide) (by decide) (by decide),
        slice_formula_cast hq5 hr5 (by decide) (by decide) (by decide) (by decide)] at hle_z
      refine le_trans hle_z ?_
      unfold exactFormulaZ coeffC
      norm_num
      linarith
    · -- Case a ≥ 3! Partition the uncovered slices into 6 explicit disjoint pieces!
      have ha3 : 3 ≤ a := by omega
      set N : ℕ := 3 ^ (a - 2)
      -- Define the 6 disjoint piece Finsets in ZMod (3^a):
      let P_C2 : Finset (ZMod (3 ^ a)) :=
        Finset.univ.filter (fun x => hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)) (2 : ℤ) x)
      let P_F1 : Finset (ZMod (3 ^ a)) :=
        (Finset.univ.filter (fun x => hitsClass (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)) (resF 1) x)) \ P_C2
      let P_Bdeep : Finset (ZMod (3 ^ a)) :=
        (Finset.Icc 3 a).attach.biUnion fun m =>
          Finset.univ.filter (fun x => hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp m.2).2) (resBDeep m.1) x)
      let P_F2 : Finset (ZMod (3 ^ a)) :=
        (Finset.univ.filter (fun x => hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)) (resF 2) x)) \ P_Bdeep
      let P_Fdeep : Finset (ZMod (3 ^ a)) :=
        (Finset.Icc 3 a).attach.biUnion fun m =>
          Finset.univ.filter (fun x => hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp m.2).2) (resF m.1) x)
      let P_Tip : Finset (ZMod (3 ^ a)) :=
        Finset.univ.filter (fun x => hitsClass (dvd_refl (3 ^ a)) (resTip a) x)
      -- Exact cardinalities of the 6 pieces:
      have hcard_C2 : P_C2.card = N := by
        haveI : NeZero (3 ^ 2) := ⟨by decide⟩
        rw [card_filter_hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)),
          Nat.pow_div (by omega : 2 ≤ a) (by decide)]
      have hC2_sub : P_C2 ⊆ Finset.univ.filter (fun x : ZMod (3 ^ a) =>
          hitsClass (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)) (resF 1) x) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hits_two_mod9_mem_F1 (by omega) x (Finset.mem_filter.mp hx).2⟩
      have hcard_F1 : P_F1.card = 2 * N := by
        haveI : NeZero (3 ^ 1) := ⟨by decide⟩
        rw [Finset.card_sdiff_of_subset hC2_sub, card_filter_hitsClass (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)),
          Nat.pow_div (by omega : 1 ≤ a) (by decide), hcard_C2]
        have : 3 ^ (a - 1) = 3 * N := by
          conv_lhs => rw [show a - 1 = (a - 2) + 1 by omega, pow_succ']
        omega
      have hBdeep_sub : P_Bdeep ⊆ Finset.univ.filter (fun x : ZMod (3 ^ a) =>
          hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)) (resF 2) x) := by
        intro x hx
        simp only [P_Bdeep, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ] at hx ⊢
        rcases hx with ⟨m, hm, hxm⟩
        exact resBDeep_mem_F2 (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 x hxm
      have hcard_Bdeep : P_Bdeep.card = (N - 1) / 2 := by
        rw [Finset.card_biUnion]
        · calc ∑ m ∈ (Finset.Icc 3 a).attach,
                (Finset.univ.filter (fun x : ZMod (3 ^ a) =>
                  hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp m.2).2) (resBDeep m.1) x)).card
              = ∑ m ∈ (Finset.Icc 3 a).attach, 3 ^ (a - m.1) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                haveI : NeZero (3 ^ m.1) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
                rw [card_filter_hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp m.2).2),
                  Nat.pow_div (Finset.mem_Icc.mp m.2).2 (by decide)]
            _ = ∑ m ∈ Finset.Icc 3 a, 3 ^ (a - m) := Finset.sum_attach (Finset.Icc 3 a) (fun m => 3 ^ (a - m))
            _ = (N - 1) / 2 := by simpa [N] using sum_three_pow_tail a 2 (by omega)
        · intro m1 _ m2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact resBDeep_disjoint (Finset.mem_Icc.mp m1.2).1 (Finset.mem_Icc.mp m1.2).2
            (Finset.mem_Icc.mp m2.2).1 (Finset.mem_Icc.mp m2.2).2 (fun h => hne (Subtype.ext h)) x
            ⟨(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2⟩
      have hcard_F2 : P_F2.card = (N + 1) / 2 := by
        haveI : NeZero (3 ^ 2) := ⟨by decide⟩
        rw [Finset.card_sdiff_of_subset hBdeep_sub, card_filter_hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)),
          Nat.pow_div (by omega : 2 ≤ a) (by decide), hcard_Bdeep]
        have h2 := two_mul_half_three_pow_sub_one (a - 2)
        have h1 : 1 ≤ N := Nat.one_le_pow _ 3 (by decide)
        have hodd := three_pow_odd (a - 2)
        change N - (N - 1) / 2 = (N + 1) / 2
        omega
      have hcard_Fdeep : P_Fdeep.card = (N - 1) / 2 := by
        rw [Finset.card_biUnion]
        · calc ∑ m ∈ (Finset.Icc 3 a).attach,
                (Finset.univ.filter (fun x : ZMod (3 ^ a) =>
                  hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp m.2).2) (resF m.1) x)).card
              = ∑ m ∈ (Finset.Icc 3 a).attach, 3 ^ (a - m.1) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                haveI : NeZero (3 ^ m.1) := ⟨(Nat.pow_pos (by decide : 0 < 3)).ne'⟩
                rw [card_filter_hitsClass (Nat.pow_dvd_pow 3 (Finset.mem_Icc.mp m.2).2),
                  Nat.pow_div (Finset.mem_Icc.mp m.2).2 (by decide)]
            _ = ∑ m ∈ Finset.Icc 3 a, 3 ^ (a - m) := Finset.sum_attach (Finset.Icc 3 a) (fun m => 3 ^ (a - m))
            _ = (N - 1) / 2 := by simpa [N] using sum_three_pow_tail a 2 (by omega)
        · intro m1 _ m2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact resF_disjoint_resF (by have := (Finset.mem_Icc.mp m1.2).1; omega) (Finset.mem_Icc.mp m1.2).2
            (by have := (Finset.mem_Icc.mp m2.2).1; omega) (Finset.mem_Icc.mp m2.2).2
            (fun h => hne (Subtype.ext h)) x ⟨(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2⟩
      have hcard_Tip : P_Tip.card = 1 := by
        rw [card_filter_hitsClass (dvd_refl (3 ^ a)), Nat.div_self (Nat.pow_pos (by decide))]
      -- Slice bounds on each of the 6 pieces:
      let bF1 := (q ^ b - 2 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc)
      let bC2 := (q ^ b - 2 * Sb) * (r ^ c - 3 * Sc) - 2 * (Sb * Sc)
      let bF2 := (q ^ b - 2 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc)
      let bBdeep := (q ^ b - 3 * Sb) * (r ^ c - 1 * Sc) - 2 * (Sb * Sc)
      let bFdeep := (q ^ b - 1 * Sb) * (r ^ c - 2 * Sc) - 2 * (Sb * Sc)
      let bTip := (q ^ b - 1 * Sb) * (r ^ c - 1 * Sc) - 1 * (Sb * Sc)
      have hb_F1 : ∀ x ∈ P_F1, sliceCard x ≤ bF1 := by
        intro x hx
        have hx1 : hitsClass (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)) (resF 1) x :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        have hcard := slice_card_le_of_active (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          x {0, 1} {0, 1} {(3, 3), (2, 3)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by omega, by simp [optCopyQ], by simpa [optR3, hj0] using hx1⟩)
          (fun s hs k hk => by
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            have ha_ne1 : a ≠ 1 := by omega
            have ha_ne2 : a ≠ 2 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyR], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by omega, by simp [optCopyR], by simpa [optR3, hk0, ha_ne1, ha_ne2] using hx1⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by omega, by simp [optCopyQ, hk0], by simp [optCopyR, hj0],
                by simpa [optR3, hj0, hk0] using hx1⟩)
        simpa [bF1] using hcard
      have hb_C2 : ∀ x ∈ P_C2, sliceCard x ≤ bC2 := by
        intro x hx
        have hx2 : hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)) (2 : ℤ) x :=
          (Finset.mem_filter.mp hx).2
        have hx1 : hitsClass (Nat.pow_dvd_pow 3 (by omega : 1 ≤ a)) (resF 1) x :=
          hits_two_mod9_mem_F1 (by omega) x hx2
        have hcard := slice_card_le_of_active (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          x {0, 1} {0, 1, 2} {(3, 3), (2, 3)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by omega, by simp [optCopyQ], by simpa [optR3, hj0] using hx1⟩)
          (fun s hs k hk => by
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            have ha_ne1 : a ≠ 1 := by omega
            have ha_ne2 : a ≠ 2 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyR], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by omega, by simp [optCopyR], by simpa [optR3, hk0, ha_ne1, ha_ne2] using hx1⟩
            · exact ⟨2, by omega, by simp [optCopyR, ha3], by simpa [optR3, hk0, ha_ne1, ha_ne2] using hx2⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
            · exact ⟨1, by omega, by simp [optCopyQ, hk0], by simp [optCopyR, hj0],
                by simpa [optR3, hj0, hk0] using hx1⟩)
        simpa [bC2] using hcard
      have hb_F2 : ∀ x ∈ P_F2, sliceCard x ≤ bF2 := by
        intro x hx
        have hx2 : hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)) (resF 2) x :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        have hcard := slice_card_le_of_active (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          x {0, 1} {0} {(3, 3), (3, 2)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ], hitsClass_pow_zero _ _⟩
            · exact ⟨2, by omega, by simp [optCopyQ], by simpa [optR3, hj0] using hx2⟩)
          (fun s hs k hk => by
            simp only [Finset.mem_singleton] at hs; subst hs
            exact ⟨0, Nat.zero_le a, by simp [optCopyR], hitsClass_pow_zero _ _⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
            · exact ⟨2, by omega, by simp [optCopyQ, hk0, ha3], by simp [optCopyR, hj0, ha3],
                by simpa [optR3, hj0, hk0] using hx2⟩)
        simpa [bF2] using hcard
      have hb_Bdeep : ∀ x ∈ P_Bdeep, sliceCard x ≤ bBdeep := by
        intro x hx
        have hx2 : hitsClass (Nat.pow_dvd_pow 3 (by omega : 2 ≤ a)) (resF 2) x :=
          (Finset.mem_filter.mp (hBdeep_sub hx)).2
        simp only [P_Bdeep, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ] at hx
        rcases hx with ⟨m, hm, hxm⟩
        have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
        have hma : m ≤ a := (Finset.mem_Icc.mp hm).2
        have hcard := slice_card_le_of_active (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          x {0, 1, 2} {0} {(3, 3), (3, 2)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ], hitsClass_pow_zero _ _⟩
            · exact ⟨2, by omega, by simp [optCopyQ], by simpa [optR3, hj0] using hx2⟩
            · exact ⟨m, hma, by simp [optCopyQ, show m ≠ 0 by omega, show ¬(m ≤ 2) by omega],
                by simpa [optR3, hj0, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega] using hxm⟩)
          (fun s hs k hk => by
            simp only [Finset.mem_singleton] at hs; subst hs
            exact ⟨0, Nat.zero_le a, by simp [optCopyR], hitsClass_pow_zero _ _⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
            · exact ⟨2, by omega, by simp [optCopyQ, hk0, ha3], by simp [optCopyR, hj0, ha3],
                by simpa [optR3, hj0, hk0] using hx2⟩)
        simpa [bBdeep] using hcard
      have hb_Fdeep : ∀ x ∈ P_Fdeep, sliceCard x ≤ bFdeep := by
        intro x hx
        simp only [P_Fdeep, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ] at hx
        rcases hx with ⟨m, hm, hxm⟩
        have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
        have hma : m ≤ a := (Finset.mem_Icc.mp hm).2
        have hcard := slice_card_le_of_active (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          x {0} {0, 1} {(3, 3), (2, 3)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            simp only [Finset.mem_singleton] at ht; subst ht
            exact ⟨0, Nat.zero_le a, by simp [optCopyQ], hitsClass_pow_zero _ _⟩)
          (fun s hs k hk => by
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            have ha_ne1 : a ≠ 1 := by omega
            have ha_ne2 : a ≠ 2 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyR], hitsClass_pow_zero _ _⟩
            · exact ⟨m, hma, by simp [optCopyR, show m ≠ 0 by omega, show m ≠ 2 by omega],
                by simpa [optR3, hk0, ha_ne1, ha_ne2, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega] using hxm⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact ⟨0, Nat.zero_le a, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩
            · exact ⟨m, hma, by simp [optCopyQ, hk0, show m ≠ 0 by omega, show m ≠ 2 by omega],
                by simp [optCopyR, hj0, show m ≠ 2 by omega],
                by simpa [optR3, hj0, hk0, show m ≠ 0 by omega] using hxm⟩)
        simpa [bFdeep] using hcard
      have hb_Tip : ∀ x ∈ P_Tip, sliceCard x ≤ bTip := by
        intro x _
        have hcard := slice_card_le_of_active (a := a) (b := b) (c := c) hq_prime hr_prime hq5 hr5 hqr
          x {0} {0} {(3, 3)}
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun t ht j hj => by
            simp only [Finset.mem_singleton] at ht; subst ht
            exact ⟨0, Nat.zero_le a, by simp [optCopyQ], hitsClass_pow_zero _ _⟩)
          (fun s hs k hk => by
            simp only [Finset.mem_singleton] at hs; subst hs
            exact ⟨0, Nat.zero_le a, by simp [optCopyR], hitsClass_pow_zero _ _⟩)
          (fun p hp j hj k hk => by
            have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            simp only [Finset.mem_singleton] at hp; subst hp
            exact ⟨0, Nat.zero_le a, by simp [optCopyQ, hk0], by simp [optCopyR, hj0], hitsClass_pow_zero _ _⟩)
        simpa [bTip] using hcard
      -- Every x : ZMod (3^a) either has sliceCard x = 0 (lies in some A_m) or lies in one of the 6 pieces!
      have hpointwise : ∀ x : ZMod (3 ^ a),
          sliceCard x ≤
            (if x ∈ P_F1 then bF1 else 0) + (if x ∈ P_C2 then bC2 else 0) +
            (if x ∈ P_F2 then bF2 else 0) + (if x ∈ P_Bdeep then bBdeep else 0) +
            (if x ∈ P_Fdeep then bFdeep else 0) + (if x ∈ P_Tip then bTip else 0) := by
        intro x
        rcases three_adic_exhaustive x with ⟨m, hma, hm1, hxA⟩ | ⟨m, hma, hm1, hxF⟩ | hxTip
        · have h0 : sliceCard x = 0 := slice_card_zero_of_resA (a := a) hq_prime hr_prime hq5 hr5 hqr x m hm1 hma hxA
          rw [h0]; exact Nat.zero_le _
        · by_cases hm_1 : m = 1
          · subst hm_1
            by_cases hC2 : x ∈ P_C2
            · have := hb_C2 x hC2; simp only [hC2, ↓reduceIte]; omega
            · have hF1 : x ∈ P_F1 := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩, hC2⟩
              have := hb_F1 x hF1; simp only [hF1, ↓reduceIte]; omega
          · by_cases hm_2 : m = 2
            · subst hm_2
              by_cases hB : x ∈ P_Bdeep
              · have := hb_Bdeep x hB; simp only [hB, ↓reduceIte]; omega
              · have hF2 : x ∈ P_F2 := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩, hB⟩
                have := hb_F2 x hF2; simp only [hF2, ↓reduceIte]; omega
            · have hFd : x ∈ P_Fdeep := by
                simp only [P_Fdeep, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
                  Finset.mem_filter, Finset.mem_univ]
                exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, hma⟩, hxF⟩
              have := hb_Fdeep x hFd; simp only [hFd, ↓reduceIte]; omega
        · have hT : x ∈ P_Tip := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxTip⟩
          have := hb_Tip x hT; simp only [hT, ↓reduceIte]; omega
      -- Sum hpointwise over all x : ZMod (3^a)!
      have hsum_le : ∑ x : ZMod (3 ^ a), sliceCard x ≤
          P_F1.card * bF1 + P_C2.card * bC2 + P_F2.card * bF2 +
          P_Bdeep.card * bBdeep + P_Fdeep.card * bFdeep + P_Tip.card * bTip := by
        calc ∑ x : ZMod (3 ^ a), sliceCard x
            ≤ ∑ x : ZMod (3 ^ a),
                ((if x ∈ P_F1 then bF1 else 0) + (if x ∈ P_C2 then bC2 else 0) +
                 (if x ∈ P_F2 then bF2 else 0) + (if x ∈ P_Bdeep then bBdeep else 0) +
                 (if x ∈ P_Fdeep then bFdeep else 0) + (if x ∈ P_Tip then bTip else 0)) :=
              Finset.sum_le_sum fun x _ => hpointwise x
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_const, smul_eq_mul]
      rw [hcard_F1, hcard_C2, hcard_F2, hcard_Bdeep, hcard_Fdeep, hcard_Tip] at hsum_le
      -- Cast to ℤ and prove the exact ring identity!
      have hsum_z : ((∑ x : ZMod (3 ^ a), sliceCard x : ℕ) : ℤ) ≤
          (2 * (N : ℤ)) * (bF1 : ℤ) + (N : ℤ) * (bC2 : ℤ) +
          (((N + 1) / 2 : ℕ) : ℤ) * (bF2 : ℤ) + (((N - 1) / 2 : ℕ) : ℤ) * (bBdeep : ℤ) +
          (((N - 1) / 2 : ℕ) : ℤ) * (bFdeep : ℤ) + 1 * (bTip : ℤ) := by
        exact_mod_cast hsum_le
      have hbF1_z : (bF1 : ℤ) = ((q : ℤ) ^ b - 2 * (Sb : ℤ)) * ((r : ℤ) ^ c - 2 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ)) :=
        by simpa [bF1] using slice_formula_cast (q := q) (b := b) (r := r) (c := c) hq5 hr5 (u := 2) (v := 2) (w := 2) (by decide) (by decide) (by decide) (by decide)
      have hbC2_z : (bC2 : ℤ) = ((q : ℤ) ^ b - 2 * (Sb : ℤ)) * ((r : ℤ) ^ c - 3 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ)) :=
        by simpa [bC2] using slice_formula_cast (q := q) (b := b) (r := r) (c := c) hq5 hr5 (u := 2) (v := 3) (w := 2) (by decide) (by decide) (by decide) (by decide)
      have hbF2_z : (bF2 : ℤ) = ((q : ℤ) ^ b - 2 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ)) :=
        by simpa [bF2] using slice_formula_cast (q := q) (b := b) (r := r) (c := c) hq5 hr5 (u := 2) (v := 1) (w := 2) (by decide) (by decide) (by decide) (by decide)
      have hbBd_z : (bBdeep : ℤ) = ((q : ℤ) ^ b - 3 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ)) :=
        by simpa [bBdeep] using slice_formula_cast (q := q) (b := b) (r := r) (c := c) hq5 hr5 (u := 3) (v := 1) (w := 2) (by decide) (by decide) (by decide) (by decide)
      have hbFd_z : (bFdeep : ℤ) = ((q : ℤ) ^ b - 1 * (Sb : ℤ)) * ((r : ℤ) ^ c - 2 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ)) :=
        by simpa [bFdeep] using slice_formula_cast (q := q) (b := b) (r := r) (c := c) hq5 hr5 (u := 1) (v := 2) (w := 2) (by decide) (by decide) (by decide) (by decide)
      have hbTp_z : (bTip : ℤ) = ((q : ℤ) ^ b - 1 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 1 * ((Sb : ℤ) * (Sc : ℤ)) :=
        by simpa [bTip] using slice_formula_cast (q := q) (b := b) (r := r) (c := c) hq5 hr5 (u := 1) (v := 1) (w := 1) (by decide) (by decide) (by decide) (by decide)
      rw [hbF1_z, hbC2_z, hbF2_z, hbBd_z, hbFd_z, hbTp_z] at hsum_z
      -- Prove the RHS equals exactFormulaZ a b c q r by doubling (multiply by 2 in ℤ)!
      have h2eq :
          2 * ((2 * (N : ℤ)) * (((q : ℤ) ^ b - 2 * (Sb : ℤ)) * ((r : ℤ) ^ c - 2 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) +
               (N : ℤ) * (((q : ℤ) ^ b - 2 * (Sb : ℤ)) * ((r : ℤ) ^ c - 3 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) +
               (((N + 1) / 2 : ℕ) : ℤ) * (((q : ℤ) ^ b - 2 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) +
               (((N - 1) / 2 : ℕ) : ℤ) * (((q : ℤ) ^ b - 3 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) +
               (((N - 1) / 2 : ℕ) : ℤ) * (((q : ℤ) ^ b - 1 * (Sb : ℤ)) * ((r : ℤ) ^ c - 2 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) +
               1 * (((q : ℤ) ^ b - 1 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 1 * ((Sb : ℤ) * (Sc : ℤ)))) =
          2 * exactFormulaZ a b c q r := by
        unfold exactFormulaZ
        have h3a_N : (3 : ℤ) ^ a = 9 * (N : ℤ) := by
          have : 3 ^ a = 9 * N := by
            rw [show a = (a - 2) + 2 by omega, pow_add]; norm_num [N]; ring
          exact_mod_cast this
        have h2half_a : (2 : ℤ) * (((3 ^ a + 1) / 2 : ℕ) : ℤ) = 9 * (N : ℤ) + 1 := by
          have h := two_mul_half_three_pow_add_one a
          have hz' : (2 : ℤ) * (((3 ^ a + 1) / 2 : ℕ) : ℤ) = (3 : ℤ) ^ a + 1 := by exact_mod_cast h
          rw [hz', h3a_N]
        have h2half_Np : (2 : ℤ) * (((N + 1) / 2 : ℕ) : ℤ) = (N : ℤ) + 1 := by
          exact_mod_cast two_mul_half_three_pow_add_one (a - 2)
        have h2half_Nm : (2 : ℤ) * (((N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) - 1 := by
          have h := two_mul_half_three_pow_sub_one (a - 2)
          have h1 : 1 ≤ N := Nat.one_le_pow _ 3 (by decide)
          have hz' : ((2 * ((N - 1) / 2) : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) := by exact_mod_cast h
          rw [Nat.cast_mul, Nat.cast_sub h1] at hz'; push_cast at hz'; exact hz'
        have h2C : (2 : ℤ) * (coeffC a : ℤ) = 17 * (N : ℤ) - 1 := by
          have h := two_mul_coeffC_ge3 ha3
          have h1 : 1 ≤ 17 * N := by have : 1 ≤ N := Nat.one_le_pow _ 3 (by decide); omega
          have hz' : ((2 * coeffC a : ℕ) : ℤ) = ((17 * N - 1 : ℕ) : ℤ) := by exact_mod_cast h
          rw [Nat.cast_mul, Nat.cast_sub h1] at hz'; push_cast at hz'; exact hz'
        linear_combination
          (((q : ℤ) ^ b - 2 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) * h2half_Np +
          (((q : ℤ) ^ b - 3 * (Sb : ℤ)) * ((r : ℤ) ^ c - 1 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) * h2half_Nm +
          (((q : ℤ) ^ b - 1 * (Sb : ℤ)) * ((r : ℤ) ^ c - 2 * (Sc : ℤ)) - 2 * ((Sb : ℤ) * (Sc : ℤ))) * h2half_Nm -
          ((q : ℤ) ^ b * (r : ℤ) ^ c) * h2half_a +
          (2 * (q : ℤ) ^ b * (Sc : ℤ) + 2 * (Sb : ℤ) * (r : ℤ) ^ c) * h3a_N -
          ((Sb : ℤ) * (Sc : ℤ)) * h2C
      linarith

end Erdos7

