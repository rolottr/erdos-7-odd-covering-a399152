# Statement Check — Erdős Problem #7 Partial Theorem (`Erdos7`)

- **Upstream formal statement:** `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/7.lean` at commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`:
  ```lean
  theorem erdos_7 :
      ∃ (C : StrictCoveringSystem ℤ), ∀ i,
        ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤
  ```
- **Upstream structure file:** `FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean` at commit `d4a01f25e87cae80c9ca2713a88b493a85915b21`. The structure declarations are verbatim. The module header was adapted, a docstring typo corrected, and the `[ErGr80]` note and unused theorem `one_le_sum_inv_modulus` omitted.
- **Fidelity:** Partial result (`PARTIAL` — does NOT claim to settle `Erdos7.erdos_7`).
  - `Erdos7.minUncovered M` formalizes the exact OEIS A399152 uncovered-residue minimum `u(M)`: the infimum over all assignments `res : ℕ → ℤ` of one congruence class `x ≡ res d [ZMOD d]` for each divisor `d > 1` of `M` of the number of uncovered residues `x ∈ {0, …, M - 1}`.
  - `Erdos7.no_strict_covering_dvd_three_pow_mul` and `Erdos7.no_strict_covering_three_prime_support` use `StrictCoveringSystem ℤ` and the exact upstream oddness predicate `¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤` directly.
- The corollaries use the vendored, declaration-identical `StrictCoveringSystem ℤ` and the upstream oddness predicate. The referee checked statement fidelity by restatement and mutation. The package has no pinned FormalConjectures dependency and uses no `--bridge` check. The referee’s altered support and altered oddness tests both failed at the expected application. This formalizes a classical consequence of Berger–Felzenbaum–Fraenkel (1987). Here it follows quantitatively from the exact formula. Support on these three odd primes already implies oddness, so the argument `_hodd` is redundant.
- **Non-vacuity witnesses (`Erdos7/Witnesses.lean`):**
  - `witness_u_4725`: jointly satisfies `(a=3, b=2, c=1, q=5, r=7)` and yields `minUncovered 4725 = 791` (Beltran Conjecture 5).
  - `witness_u_14175`: jointly satisfies `(a=4, b=2, c=1, q=5, r=7)` and yields `minUncovered 14175 = 2204`.
  - `witness_u_7875`: jointly satisfies `(a=2, b=3, c=1, q=5, r=7)` and yields `minUncovered 7875 = 1514`.
  - `witness_u_11025`: jointly satisfies `(a=2, b=2, c=2, q=5, r=7)` and yields `minUncovered 11025 = 2015`.
  - `witness_u_23625`: jointly satisfies `(a=3, b=3, c=1, q=5, r=7)` and yields `minUncovered 23625 = 3791`.
- **Honest scope:** The unrestricted Erdős–Selfridge odd covering system question (`Erdos7.erdos_7`) remains open. Our theorem settles the exact uncovered deficit `u(3^a q^b r^c)` for all positive integers `a, b, c ≥ 1` and distinct primes `q, r ≥ 5`, together with the sharp uniform density lower bound `u(M)/M > 53/432`.
