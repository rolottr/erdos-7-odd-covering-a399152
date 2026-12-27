# EPAD Submission Note — Erdős Problem #7 (PARTIAL)

- **Problem:** Erdős Problem #7 (existence of a finite covering system of $\mathbb{Z}$ with distinct odd moduli $> 1$).
- **Claimed Status:** **PARTIAL** (the unrestricted Erdős–Selfridge odd covering system question remains open).
- **Verification:** Complete Lean 4 kernel-verified proof (`v4.34.1` / Mathlib `v4.34.1`, zero `sorry`, zero `admit`, zero `native_decide`, `leanchecker` replayed, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) and deterministic Python Gate-0 verifier (`verify_erdos7.py`, checking <!-- const:direct_witness_cases -->19<!-- /const --> direct $\mathbb{Z}/M\mathbb{Z}$ CRT witnesses and <!-- const:density_grid_cases -->875<!-- /const -->-case density grid) with direction-aware negative-control `--self-test`.

The corollaries use the vendored, declaration-identical `StrictCoveringSystem ℤ` and the upstream oddness predicate. The referee checked statement fidelity by restatement and mutation. The package has no pinned FormalConjectures dependency and uses no `--bridge` check.

## Statement of Results

For any integer $M \ge 1$, let $u(M)$ denote OEIS A399152: the minimum number of residues in $\{0, \dots, M - 1\}$ left uncovered when choosing one congruence class $x \equiv r_d \pmod{d}$ for every divisor $d > 1$ of $M$. Write $S(p, e) = (p^e - 1)/(p - 1)$ and define
$$C_1 = <!-- const:C_1 -->1<!-- /const -->, \qquad C_2 = <!-- const:C_2 -->7<!-- /const -->, \qquad C_a = \frac{17 \cdot 3^{a-2} - 1}{2} \quad (a \ge 3),$$
giving $C_3 = <!-- const:C_3 -->25<!-- /const -->$, $C_4 = <!-- const:C_4 -->76<!-- /const -->$, and $C_5 = <!-- const:C_5 -->229<!-- /const -->$.

1. **Unified 5-Parameter Exact Theorem (`Erdos7.exact_uncovered_three_pow_mul`, `Erdos7.isLeast_uncovered_three_pow_mul`):**
   For every $a, b, c \ge 1$ and all distinct primes $q, r \ge 5$,
   $$u(3^a q^b r^c) = \frac{3^a + 1}{2}\, q^b r^c - 3^a q^b S(r, c) - 3^a S(q, b)\, r^c + C_a\, S(q, b)\, S(r, c).$$
2. **Resolution of Beltran's Conjecture 5 (`Erdos7.beltran_conjecture_5`):**
   $$u(27 q^2 r) = 14 q^2 r - 27 q^2 - 27 q r - 27 r + <!-- const:C_3 -->25<!-- /const --> q + <!-- const:C_3 -->25<!-- /const --> \qquad (\text{e.g. } u(4725) = <!-- const:u_4725 -->791<!-- /const -->).$$
3. **Resolution of Beltran's Open §6 Families (`Erdos7.exact_uncovered_81_q2_r`, `Erdos7.exact_uncovered_9_qb_r`):**
   $$u(81 q^2 r) = 41 q^2 r - 81 q^2 - 81 q r - 81 r + <!-- const:C_4 -->76<!-- /const --> q + <!-- const:C_4 -->76<!-- /const --> \qquad (\text{e.g. } u(14175) = <!-- const:u_14175 -->2204<!-- /const -->),$$
   $$u(9 q^b r) = 5 q^b r - 9 q^b - (9 r - <!-- const:C_2 -->7<!-- /const -->)\, S(q, b) \qquad (\text{e.g. } u(7875) = <!-- const:u_7875 -->1514<!-- /const -->).$$
4. **Sharp Uniform Density Bound (`Erdos7.uniform_density_lower_bound`):**
   $$<!-- const:density_num -->53<!-- /const --> \cdot (3^a q^b r^c) < <!-- const:density_den -->432<!-- /const --> \cdot u(3^a q^b r^c)$$
   for all $a, b, c \ge 1$ and distinct primes $q, r \ge 5$ (sharpness follows by a hand calculation as $a, b, c \to \infty$ at $(q, r) = (5, 7)$).
5. **Classical `StrictCoveringSystem ℤ` Corollaries (`Erdos7.no_strict_covering_dvd_three_pow_mul`, `Erdos7.no_strict_covering_three_prime_support`):**
   No strict odd covering system of $\mathbb{Z}$ (using the vendored `FormalConjectures` `StrictCoveringSystem ℤ` definition and oddness predicate `¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤`) can have all moduli supported on $\{3, q, r\}$ for distinct primes $q, r \ge 5$.

   This formalizes a classical consequence of Berger–Felzenbaum–Fraenkel (1987). Here it follows quantitatively from the exact formula. Support on these three odd primes already implies oddness, so the argument `_hodd` is redundant.

## Prior work

Fang’s unrefereed [formula](https://hexagonmath.org/abs/2611.01337v1) for $b=c=1$ includes the same coefficient $C_a=(3^a-1)/2+D_a$. This work extends that formula to arbitrary positive $b$ and $c$.

The independent referee compared the formula with [Nursec22b’s finite computation](https://github.com/teorth/erdosproblems/issues/797) (680 of 680 matches) and [Beltran’s tables](https://github.com/Mandrilsquad1441/erdos-resultados/tree/main/erdos7/datos) (2,843 of 2,843 matches). These finite checks corroborate the proof.

- **Classical literature:** Berger–Felzenbaum–Fraenkel (1987, $\omega(L) \ge 6$), Hough–Nielsen (2019, $3 \mid L$), and Balister–Bollobás–Morris–Sahasrabudhe–Tiba (2021/2022, $9 \mid L$ or $15 \mid L$, no squarefree odd covering) prove qualitative non-existence ($u(M) > 0$) rather than exact closed-form formulas for $u(M)$.
- **Recent EPAD & preprint partial results on A399152 / Erdős #7:**
  - `pvkba6` (thealex9817, 2026-12-22): finite exclusion for moduli $\le 17$.
  - `sbyabr` (David Balsa, 2026-12-24): exact $u(M)$ for odd $M \in [413, 801]$ and squarefree $u(pqr)$.
  - `zuq76p` (Juan Beltran, 2026-12-27): prose proof of the single slice $u(9 q^2 r)$ ($a = 2, b = 2, c = 1$) and finite table for odd $M \le 30001$; explicitly leaves $u(27 q^2 r)$ as **open Conjecture 5** and leaves $u(3^a q^2 r)$ ($a \ge 4$) and $u(9 q^3 r)$ open in §6.
  - Fang (`hexagon:2611.01337v1`, 2026-11-29, unrefereed prose): proves the $b = c = 1$ subfamily $u(3^a q r)$.
- **Advance:** This work proves in Lean 4 the unified 5-parameter exact formula covering **all** $(a, b, c) \in \mathbb{Z}_{\ge 1}^3$ simultaneously, resolves Beltran's open Conjecture 5 and both open §6 families in full generality, establishes the sharp $<!-- const:density_num -->53<!-- /const -->/<!-- const:density_den -->432<!-- /const -->$ uniform density lower bound, and provides a machine-checked Lean 4 proof with zero `sorry`/`native_decide` and direct `StrictCoveringSystem ℤ` corollaries.

## Proof Method & Spotlight Exact Values

- **Upper bound (`Erdos7/UpperBound.lean`):** A base-$p$ spine packing $\mathrm{packRes}(p, t, j) = (t+1) p^{j-1} - 1 \pmod{p^j}$ ($t \in \{0, 1, 2, 3\}$) produces four pairwise-disjoint residue packs in $\mathbb{Z}/p^e\mathbb{Z}$ of exact cardinality $S(p, e)$. Lifting these via CRT across an explicit 3-adic spine partition of $\mathbb{Z}/3^a\mathbb{Z}$ attains the exact formula.
- **Lower bound (`Erdos7/LowerBound.lean`):** Combines per-slice inclusion-exclusion over the pure-3-power uncovered set, 3-adic depth truncation at $i \le 2$, convex decoupling over $(j, k) \in \{1, \dots, b\} \times \{1, \dots, c\}$, an exact 4-corner bilinear identity on $[0, 1/4]^2$, exhaustive finite 9-coset corner bounds ($<!-- const:corner_bound_a2 -->19<!-- /const -->$ at $a = 2$ and $<!-- const:corner_bound_a3 -->52<!-- /const -->$ at $a = 3$), and an exact depth-lifting reduction $\Delta_a(w) \ge 3^{a-3} \Delta_3(\tilde{w})$ for $a \ge 3$.
- **Verified Exact Values (`Erdos7/Witnesses.lean` and `verify_erdos7.py`):**
  - $u(1575) = u(9 \cdot 5^2 \cdot 7) = <!-- const:u_1575 -->314<!-- /const -->$, $u(2205) = u(9 \cdot 7^2 \cdot 5) = <!-- const:u_2205 -->480<!-- /const -->$,
  - $u(4725) = u(27 \cdot 5^2 \cdot 7) = <!-- const:u_4725 -->791<!-- /const -->$ (`witness_u_4725`), $u(6615) = u(27 \cdot 7^2 \cdot 5) = <!-- const:u_6615 -->1227<!-- /const -->$,
  - $u(7875) = u(9 \cdot 5^3 \cdot 7) = <!-- const:u_7875 -->1514<!-- /const -->$ (`witness_u_7875`), $u(11025) = u(9 \cdot 5^2 \cdot 7^2) = <!-- const:u_11025 -->2015<!-- /const -->$ (`witness_u_11025`),
  - $u(14175) = u(81 \cdot 5^2 \cdot 7) = <!-- const:u_14175 -->2204<!-- /const -->$ (`witness_u_14175`), $u(19845) = u(81 \cdot 7^2 \cdot 5) = <!-- const:u_19845 -->3444<!-- /const -->$,
  - $u(23625) = u(27 \cdot 5^3 \cdot 7) = <!-- const:u_23625 -->3791<!-- /const -->$ (`witness_u_23625`), $u(33075) = u(27 \cdot 5^2 \cdot 7^2) = <!-- const:u_33075 -->5012<!-- /const -->$,
  - $u(42525) = u(243 \cdot 5^2 \cdot 7) = <!-- const:u_42525 -->6443<!-- /const -->$.
