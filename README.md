# Erdős Problem #7 (Partial Result): Exact Uncovered-Residue Formula for $3^a q^b r^c$ in Lean 4

> **Preliminary release · PARTIAL progress on Erdős #7.** The unrestricted Erdős–Selfridge odd covering system question (Erdős Problem #7: whether there exists a finite covering system of $\mathbb{Z}$ with distinct odd moduli $> 1$) remains **open**. This repository formalizes and kernel-verifies in Lean 4 an exact 5-parameter closed-form theorem for the minimum uncovered-residue function $u(M)$ (OEIS [A399152](https://oeis.org/A399152)) on the infinite family $M = 3^a q^b r^c$, together with a strict uniform density bound.

**Review status (2026-12-27).** An independent blind adversarial AI audit reproduced the Lean build, kernel replay, axiom checks and Python verifier. The review covered the formal theorem and restricted statement. No human peer review is claimed.

Fang’s unrefereed [formula](https://hexagonmath.org/abs/2611.01337v1) for $b=c=1$ includes the same coefficient $C_a=(3^a-1)/2+D_a$. This work extends that formula to arbitrary positive $b$ and $c$. [Juan Beltran](https://erdosproblemaday.com/submission/zuq76p) proved the $9q^2r$ case and posed Conjecture 5 and the §6 questions addressed below.

## Main Theorems (Kernel-Verified in Lean 4)

For a positive integer $M$, let $u(M) = \mathrm{minUncovered}(M)$ denote the minimum over all assignments $\mathrm{res} : \mathbb{N} \to \mathbb{Z}$ (one congruence class $x \equiv \mathrm{res}(d) \pmod{d}$ for each divisor $d > 1$ of $M$) of the number of residues $x \in \{0, \dots, M-1\}$ left uncovered (OEIS A399152). Define
$$S(p, e) = \frac{p^e - 1}{p - 1} = \sum_{j=0}^{e-1} p^j, \qquad
C_a = \begin{cases}
<!-- const:C_1 -->1<!-- /const --> & a = 1, \\
<!-- const:C_2 -->7<!-- /const --> & a = 2, \\
\dfrac{17 \cdot 3^{a-2} - 1}{2} & a \ge 3
\end{cases}$$
(so $C_3 = <!-- const:C_3 -->25<!-- /const -->$, $C_4 = <!-- const:C_4 -->76<!-- /const -->$, $C_5 = <!-- const:C_5 -->229<!-- /const -->$).

1. **Unified 5-Parameter Exact Theorem** (`Erdos7.exact_uncovered_three_pow_mul`, `Erdos7.isLeast_uncovered_three_pow_mul`):
   For all positive integers $a, b, c \ge 1$ and all distinct primes $q, r \ge 5$,
   $$u(3^a q^b r^c) = \frac{3^a + 1}{2}\, q^b r^c - 3^a q^b S(r, c) - 3^a S(q, b)\, r^c + C_a\, S(q, b)\, S(r, c).$$

2. **Resolution of Beltran's Conjecture 5** (`Erdos7.beltran_conjecture_5`):
   For all distinct primes $q, r \ge 5$,
   $$u(27 q^2 r) = 14 q^2 r - 27 q^2 - 27 q r - 27 r + <!-- const:C_3 -->25<!-- /const --> q + <!-- const:C_3 -->25<!-- /const -->.$$

3. **Resolution of the Open $a = 4$ and $9 q^b r$ Families** (`Erdos7.exact_uncovered_81_q2_r`, `Erdos7.exact_uncovered_9_qb_r`):
   For all distinct primes $q, r \ge 5$ and every $b \ge 1$,
   $$u(81 q^2 r) = 41 q^2 r - 81 q^2 - 81 q r - 81 r + <!-- const:C_4 -->76<!-- /const --> q + <!-- const:C_4 -->76<!-- /const -->,$$
   $$u(9 q^b r) = 5 q^b r - 9 q^b - (9 r - <!-- const:C_2 -->7<!-- /const -->)\, S(q, b).$$

4. **Sharp Uniform Positive Density Lower Bound** (`Erdos7.uniform_density_lower_bound`):
   For all $a, b, c \ge 1$ and distinct primes $q, r \ge 5$,
   $$<!-- const:density_num -->53<!-- /const --> \cdot (3^a q^b r^c) < <!-- const:density_den -->432<!-- /const --> \cdot u(3^a q^b r^c),$$
   i.e., $u(M)/M > <!-- const:density_num -->53<!-- /const -->/<!-- const:density_den -->432<!-- /const --> \approx 0.122685$, which is asymptotically sharp as $a, b, c \to \infty$ at $(q, r) = (5, 7)$.

5. **Known consequence formalized for `StrictCoveringSystem ℤ`** (`Erdos7.no_strict_covering_dvd_three_pow_mul`, `Erdos7.no_strict_covering_three_prime_support`):
   Using the vendored `StrictCoveringSystem ℤ` structure from `google-deepmind/formal-conjectures` (`Upstream/CoveringSystem.lean`), no strict covering system of $\mathbb{Z}$ can have all moduli dividing $3^a q^b r^c$, nor can any odd `StrictCoveringSystem ℤ` have every modulus supported on $\{3, q, r\}$ for distinct primes $q, r \ge 5$.

   This formalizes a classical consequence of Berger–Felzenbaum–Fraenkel (1987). Here it follows quantitatively from the exact formula. Support on these three odd primes already implies oddness, so the argument `_hodd` is redundant.

The corollaries use the vendored, declaration-identical `StrictCoveringSystem ℤ` and the upstream oddness predicate. The referee checked statement fidelity by restatement and mutation. The package has no pinned FormalConjectures dependency and uses no `--bridge` check.

## Prior work (2026-12-27)

The classical literature rules out odd covering systems with fewer than 6 prime factors (Berger–Felzenbaum–Fraenkel, 1987), requires $3 \mid L$ (Hough–Nielsen, 2019), and requires $9 \mid L$ or $15 \mid L$ while ruling out all squarefree odd coverings (Balister–Bollobás–Morris–Sahasrabudhe–Tiba, 2021/2022). Those theorems establish qualitative non-existence (`u(M) > 0`), not exact closed-form evaluations of OEIS A399152.

Recent partial results specifically targeting OEIS A399152 / Erdős #7 include:
- **thealex9817** (EPAD `pvkba6`, 2026-12-22): finite exclusion of distinct odd moduli $\le 17$.
- **David Balsa** (EPAD `sbyabr`, 2026-12-24): exact $u(M)$ for odd $M \in [413, 801]$ and squarefree $u(pqr)$.
- **Nursec22b** (`teorth/erdosproblems#797`, 2026-12-24): finite computation of A399152 up to $M = 9007$.
- **Chengyi Fang** (`hexagon:2611.01337v1`, 2026-11-29, unrefereed prose): exact formula for the $b = c = 1$ subfamily $u(3^a q r)$.
- **Juan Beltran** (EPAD `zuq76p`, 2026-12-27, prose): exact formula for the single-exponent slice $u(9 q^2 r)$ ($a = 2, b = 2, c = 1$) plus finite computation for odd $M \le 30001$; explicitly leaves $u(27 q^2 r)$ as **open Conjecture 5** and leaves $u(3^a q^2 r)$ ($a \ge 4$) and $u(9 q^3 r)$ as **open questions in §6**.

The independent referee compared the formula with [Nursec22b’s finite computation](https://github.com/teorth/erdosproblems/issues/797) (680 of 680 matches) and [Beltran’s tables](https://github.com/Mandrilsquad1441/erdos-resultados/tree/main/erdos7/datos) (2,843 of 2,843 matches). These finite checks corroborate the proof.

**Scope of the extension**
- Unifies and strictly generalizes both Fang ($b = c = 1$) and Beltran ($a = 2, b = 2, c = 1$) to **all** exponents $a, b, c \ge 1$ simultaneously.
- Proves Beltran's open Conjecture 5 ($u(27 q^2 r)$) and resolves both open §6 families ($u(3^a q^2 r)$ for all $a \ge 4$, explaining the $-3(q+1)$ shift at $a = 4$, and $u(9 q^b r)$ for all $b \ge 2$, explaining the $6r + 142$ excess at $9 \cdot 5^3 \cdot r$).
- Establishes the asymptotically tight uniform density lower bound $u(M)/M > <!-- const:density_num -->53<!-- /const -->/<!-- const:density_den -->432<!-- /const -->$ across the entire 5-parameter family.
- Supplies a complete, **sorry-free, `native_decide`-free Lean 4 kernel proof** (standard axioms `propext`, `Classical.choice`, `Quot.sound` only) for the exact formula and its corollaries.

The main Lean declaration in [Main.lean](Erdos7/Main.lean) is

```lean
theorem exact_uncovered_three_pow_mul {a b c q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq_prime : Nat.Prime q) (hr_prime : Nat.Prime r)
    (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r) :
    minUncovered (3 ^ a * q ^ b * r ^ c) = exactFormula a b c q r
```

## Proof Architecture

- **Upper bound (`Erdos7/UpperBound.lean`):** Uses a base-$p$ spine packing $\mathrm{packRes}(p, t, j) = (t+1) p^{j-1} - 1 \pmod{p^j}$ ($t \in \{0, 1, 2, 3\}$), yielding four pairwise-disjoint residue packs in $\mathbb{Z}/p^e\mathbb{Z}$, each of exact cardinality $S(p, e)$. Lifting these packs via CRT across a 3-adic spine partition of $\mathbb{Z}/3^a\mathbb{Z}$ (for $a \ge 3$, incorporating deep blocks inside the $3 \pmod 9$ branch and an extra $2 \pmod 9$ slice) achieves $u(3^a q^b r^c) \le \mathrm{exactFormula}(a, b, c, q, r)$.
- **Lower bound (`Erdos7/LowerBound.lean`):**
  1. Per-slice inclusion-exclusion over the uncovered 3-adic residue set $U_0 \subseteq \mathbb{Z}/3^a\mathbb{Z}$ after removing pure 3-power classes.
  2. Truncation at 3-adic depth $i \le 2$ using $\mu(E_B^{\le 2}(x)) \le 3 X_q < 3/4 < 1$.
  3. Exact algebraic minimization at level 0 and convex decoupling over $(j, k) \in \{1, \dots, b\} \times \{1, \dots, c\}$ with weights $p_j = q^{-j}/X_q$ and $q_k = r^{-k}/X_r$.
  4. Exact 4-corner bilinear identity on $[0, 1/4]^2$ combined with exhaustive finite 9-coset corner bounds ($<!-- const:corner_bound_a2 -->19<!-- /const -->$ for $a = 2$ and $<!-- const:corner_bound_a3 -->52<!-- /const -->$ for $a = 3$) and the exact depth-lifting reduction $\Delta_a(w) \ge 3^{a-3} \Delta_3(\tilde{w})$ for $a \ge 3$.
- **Non-vacuity witnesses (`Erdos7/Witnesses.lean`):** Evaluates spotlight instances directly from the proved theorems:
  - $u(4725) = u(27 \cdot 5^2 \cdot 7) = <!-- const:u_4725 -->791<!-- /const -->$ (`witness_u_4725`),
  - $u(14175) = u(81 \cdot 5^2 \cdot 7) = <!-- const:u_14175 -->2204<!-- /const -->$ (`witness_u_14175`),
  - $u(7875) = u(9 \cdot 5^3 \cdot 7) = <!-- const:u_7875 -->1514<!-- /const -->$ (`witness_u_7875`),
  - $u(11025) = u(9 \cdot 5^2 \cdot 7^2) = <!-- const:u_11025 -->2015<!-- /const -->$ (`witness_u_11025`),
  - $u(23625) = u(27 \cdot 5^3 \cdot 7) = <!-- const:u_23625 -->3791<!-- /const -->$ (`witness_u_23625`).

## Repository Layout

- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: pinned Lean `v4.34.1` / Mathlib `v4.34.1` build configuration.
- `Upstream/CoveringSystem.lean`: adapted from `google-deepmind/formal-conjectures` (`d4a01f25`, Apache-2.0; see `NOTICE`). The structure declarations are verbatim. The module header was adapted, a docstring typo corrected, and the `[ErGr80]` note and unused theorem `one_le_sum_inv_modulus` omitted.
- `Erdos7/Basic.lean`: core definitions (`uncoveredCount`, `minUncovered`, `geomSum`, `coeffC`, `exactFormula`, `exactFormulaZ`) and density bound algebra.
- `Erdos7/UpperBound.lean`: explicit CRT spine-packing construction proving `minUncovered (3^a * q^b * r^c) ≤ exactFormula a b c q r`.
- `Erdos7/LowerBound.lean`: inclusion-exclusion, truncation, convex decoupling, finite 9-coset corner bounds, and depth-3 reduction proving `exactFormula a b c q r ≤ uncoveredCount (3^a * q^b * r^c) res`.
- `Erdos7/Main.lean`: main theorems, Beltran Conjecture 5, open §6 families, uniform density bound, and upstream `StrictCoveringSystem ℤ` corollaries.
- `Erdos7/Witnesses.lean`: concrete non-vacuity evaluations derived from `Erdos7.Main`.
- `verify_erdos7.py`, `constants.json`, `gate0_receipt.json`: deterministic Python verifier checking the finite 9-coset corner bounds, <!-- const:direct_witness_cases -->19<!-- /const --> direct $\mathbb{Z}/M\mathbb{Z}$ CRT witnesses, and <!-- const:density_grid_cases -->875<!-- /const -->-case density grid, with direction-aware `--self-test`.
- `statement_check.md`: statement-fidelity audit against upstream `FormalConjectures/ErdosProblems/7.lean`.
- `lean_gate_receipt.txt`: full `lean_gate.py` (`lake build` + `leanchecker` + out-of-band axiom audit) and planted-mutation rejection transcript.

## What is not claimed

The unrestricted question is outside this theorem. Lean proves the strict density inequality. Sharpness follows by hand from the formula, since at $(q,r)=(5,7)$ the ratio tends to $1/2-1/4-1/6+17/(18·4·6)=53/432$ as all three exponents grow. The Python verifier checks finite cases. The Lean lower bound establishes minimality.

## How to verify

Install elan and Python 3, then run `./verify.sh`. This is also the CI entry point. It checks the frozen hashes, regenerates the constants in a temporary directory, tests the control and all three faults, builds both targets and runs `leanchecker` on all six local modules.

To run individual checks use the following commands.

```sh
# 1. Build the Lean 4 project (Lean v4.34.1 / Mathlib v4.34.1)
lake build Erdos7.Main Erdos7.Witnesses

# 2. Run the deterministic Gate-0 Python verifier and negative-control self-test
python3 verify_erdos7.py --self-test
python3 verify_erdos7.py --write-constants constants.json
```

All Lean 4 theorems compile cleanly with zero `sorry`, zero `admit`, zero `native_decide`, pass `leanchecker` kernel replay, and depend solely on the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (see `lean_gate_receipt.txt`).

## AI involvement

Gemini developed the formalization and verifier. Claude Opus 5.5 conducted the independent blind review. Codex prepared the release and reran verification. The results are preliminary and subject to further review.

## License

Original work is available under the [MIT License](LICENSE). The vendored Formal Conjectures code retains its [Apache 2.0 license](LICENSE-APACHE). See [NOTICE](NOTICE) for attribution.
