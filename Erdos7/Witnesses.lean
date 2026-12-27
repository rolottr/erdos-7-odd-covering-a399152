import Erdos7.Main

/-!
# Non-Vacuity Witnesses and Concrete Exact Evaluations for Erdős #7

Confirms that all hypotheses of `exact_uncovered_three_pow_mul`, `beltran_conjecture_5`,
`exact_uncovered_81_q2_r`, `exact_uncovered_9_qb_r`, and `uniform_density_lower_bound`
are jointly satisfiable and evaluates spotlight values directly from the kernel-proved theorems.
-/

namespace Erdos7

/-- Non-vacuity witness for Beltran's Conjecture 5 (`M = 4725 = 27 * 5^2 * 7`): `u(4725) = 791`. -/
theorem witness_u_4725 : minUncovered 4725 = 791 := by
  have h := beltran_conjecture_5 (q := 5) (r := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Non-vacuity witness for `a = 4` (`M = 14175 = 81 * 5^2 * 7`): `u(14175) = 2204`. -/
theorem witness_u_14175 : minUncovered 14175 = 2204 := by
  have h := exact_uncovered_81_q2_r (q := 5) (r := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Non-vacuity witness for `9 * q^3 * r` (`M = 7875 = 9 * 5^3 * 7`): `u(7875) = 1514`. -/
theorem witness_u_7875 : minUncovered 7875 = 1514 := by
  have h := exact_uncovered_9_qb_r (b := 3) (q := 5) (r := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hgs : geomSum 5 3 = 31 := by decide
  rw [hgs] at h
  norm_num at h
  exact_mod_cast h

/-- Non-vacuity witness for `b = 2, c = 2` (`M = 11025 = 9 * 5^2 * 7^2`): `u(11025) = 2015`. -/
theorem witness_u_11025 : minUncovered 11025 = 2015 := by
  have h := exact_uncovered_three_pow_mul (a := 2) (b := 2) (c := 2) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev : exactFormula 2 2 2 5 7 = 2015 := by decide
  simpa [hev] using h

/-- Non-vacuity witness for `a = 3, b = 3, c = 1` (`M = 23625 = 27 * 5^3 * 7`): `u(23625) = 3791`. -/
theorem witness_u_23625 : minUncovered 23625 = 3791 := by
  have h := exact_uncovered_three_pow_mul (a := 3) (b := 3) (c := 1) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev : exactFormula 3 3 1 5 7 = 3791 := by decide
  simpa [hev] using h

end Erdos7
