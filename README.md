# JSP-000250 / Erdős Problem #294 — Complete Lean 4 Formalization

A complete, clean-room, zero-`sorry`, zero-`native_decide`, zero-warning Lean 4 (`v4.35.0-rc2` + Mathlib `v4.35.0-rc2`) formalization of **Erdős Problem #294 (`JSP-000250`)**, proving **all four theorems** from `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/294.lean` (commit `9c07ad104a66d835e6318480010d5c17f940adec`):

1. **Main Theorem (`Erdos294.erdos_294`):** Proves both bounds for $t(N)$, the least positive integer $t$ with no unit-fraction representation $1 = \frac{1}{n_1} + \cdots + \frac{1}{n_k}$ with $t = n_1 < \cdots < n_k \le N$:
   $$\frac{N}{(\log N)(\log\log N)^3(\log\log\log N)^6} \ll t(N) \ll \frac{N}{\log N}$$
   (establishing `∃ K : ℝ` explicitly with `K = 6`).
2. **Erdős–Graham Upper Bound (`Erdos294.erdos_294.variants.erdos_graham_upper`):** Proves $t(N) \ll \frac{N}{\log N}$.
3. **Base Case (`Erdos294.hasUnitFractionSolution_one`):** Proves `HasUnitFractionSolution 1 N` for $N \ge 1$.
4. **Trivial Bound (`Erdos294.t_le_succ`):** Proves $t(N) \le N + 1$.

- **Lean formalization author:** Ryan Bethencourt (`@rbethencourt`), developed with **Open Recursion Lean Gen 14/15** AI assistance under human direction and paranoid 6-kernel verification.
- **Mathematical solvers:** Paul Erdős and Ronald L. Graham (1980, upper bound); Yang P. Liu and Mehtaab Sawhney (2024, `arXiv:2404.07113`, Theorem 1.6, lower bound) *(no mathematical solver claim is made by the formalization author)*.

## Target Statements (`Challenge.lean`)

Matching `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/294.lean` word-for-word:

```lean
def HasUnitFractionSolution (m N : ℕ) : Prop :=
  ∃ s : Finset ℕ, m ∈ s ∧ (∀ n ∈ s, m ≤ n ∧ n ≤ N) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1

noncomputable def t (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ HasUnitFractionSolution m N}

theorem hasUnitFractionSolution_one {N : ℕ} (hN : 1 ≤ N) : HasUnitFractionSolution 1 N

theorem t_le_succ (N : ℕ) : t N ≤ N + 1

theorem erdos_294 :
    (∃ K : ℝ, (fun N : ℕ => (N : ℝ) / (Real.log N * Real.log (Real.log N) ^ 3 *
        Real.log (Real.log (Real.log N)) ^ K)) ≪ (fun N : ℕ => (t N : ℝ))) ∧
    ((fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N))

theorem erdos_294.variants.erdos_graham_upper :
    (fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N)
```

## Proof Architecture (100% Elementary, Self-Contained Over Mathlib)

1. **`Erdos294/Defs.lean`**: Core definitions (`HasUnitFractionSolution`, `t`, `recSumQ`, `recSumR`), `hasUnitFractionSolution_one`, `t_le_succ`, `t_le_of_not_hasUnitFractionSolution`, `le_t_of_forall_hasUnitFractionSolution`, and explicit unit-fraction solutions for $m \in \{1, 2, 3, 4, 5\}$.
2. **`Erdos294/UpperBound.lean`**: Proves the $p$-adic / prime-divisibility obstruction (`not_hasUnitFractionSolution_of_prime_lcm`), Chebyshev's $\mathrm{lcm}(1, \ldots, n) \le e^{6n}$ via `Chebyshev.psi_le_const_mul_self`, and `erdos_294.variants.erdos_graham_upper`.
3. **`Erdos294/PrimeBounds.lean`**: Defines `bigOmega`, `maxExp`, `IsSmooth`, `QSet`, `QVal`, `goodSet`, and `primeBand`. Proves iterated-Bertrand prime avoidance (`exists_prime_in_interval_not_mem`), primorial and prime-counting wrappers over Mathlib's Chebyshev bounds, Markov's inequality on $\sum_{n \le N} \Omega(n)$, smooth-set density (`eventually_goodSet_density_and_recSum`: $|A| \ge 0.90 N$ and $2 \le R(A) \le 3$), and `eventually_card_primeBand_ge`.
4. **`Erdos294/Fourier.lean`**: Defines `eChar`, `hRange`, and finite Bernoulli product weights `bernWeight`. Proves character orthogonality (`sum_eChar_hRange`), product expansions, an elementary finite Bernoulli Chernoff bound (`sum_bernWeight_abs_sub_ge_one_le`), cosine decay bounds (`norm_bernFactor_le_exp`), argument bounds (`re_prod_nonneg_of_sum_arg_le`), and the major-arc lower bound (`major_arc_lower_bound`).
5. **`Erdos294/MinorArcs.lean`**: Formalizes the minor-arc prime-power divisibility and counting argument (`fourier_minor_decay`, `eventually_minor_params`, `exists_good_pPrime`, `exists_r_multiplier`, `exists_multiple_in_AParam`, `eventually_exists_div_in_Ih`, and `eventually_minor_arc_upper_bound`: total minor-arc Fourier norm sum $\le 1/4$).
6. **`Erdos294/Main.lean`**: Combines major arcs, minor arcs, and the Chernoff bound to prove Lemma 4.1 (`eventually_exists_subset_recSumQ_eq`), executes a unified two-scale construction for all $6 \le m < T(N)$ (with $K = 6$), and assembles `erdos_294`.

## Reproduction & Verification

```bash
lake build
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos294.hasUnitFractionSolution_one
#print axioms Erdos294.t_le_succ
#print axioms Erdos294.erdos_294
#print axioms Erdos294.erdos_294.variants.erdos_graham_upper
EOF
# Expected for all theorems: [propext, Classical.choice, Quot.sound]

python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake comparator --inadvisably-no-sandbox --paranoid
```
