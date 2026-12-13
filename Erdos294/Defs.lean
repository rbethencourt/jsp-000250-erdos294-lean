module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic

/-!
# Core Definitions and Small Base Cases for Erdős Problem #294 (JSP-000250)
-/

@[expose] public section

open Filter

namespace Erdos294

/-- `HasUnitFractionSolution m N` says that $1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ for some
integers $m=n_1<\cdots<n_k\leq N$: the $n_i$ form a finite set `s` whose least element is `m`. -/
def HasUnitFractionSolution (m N : ℕ) : Prop :=
  ∃ s : Finset ℕ, m ∈ s ∧ (∀ n ∈ s, m ≤ n ∧ n ≤ N) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1

/-- $t(N)$: the least positive integer $t$ such that there is no solution to
$1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ with $t=n_1<\cdots<n_k\leq N$. The set of candidates
contains $N+1$, so `sInf` is a true minimum. -/
noncomputable def t (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ HasUnitFractionSolution m N}

/-- Reciprocal sum `R(s) = ∑_{n ∈ s} 1 / n` in `ℚ`. -/
def recSumQ (s : Finset ℕ) : ℚ :=
  ∑ n ∈ s, (1 : ℚ) / n

/-- Reciprocal sum `R(s) = ∑_{n ∈ s} 1 / n` in `ℝ`. -/
noncomputable def recSumR (s : Finset ℕ) : ℝ :=
  ∑ n ∈ s, (1 : ℝ) / n

theorem recSumQ_cast_eq_recSumR (s : Finset ℕ) : (recSumQ s : ℝ) = recSumR s := by
  simp [recSumQ, recSumR]

/-- For $N\geq 1$ the solution $1=\frac11$ shows that $t=1$ is not a candidate. -/
theorem hasUnitFractionSolution_one {N : ℕ} (hN : 1 ≤ N) : HasUnitFractionSolution 1 N :=
  ⟨{1}, by simp, by simpa using hN, by simp⟩

/-- The set defining $t(N)$ contains $N+1$, so $t(N)\leq N+1$. -/
theorem t_le_succ (N : ℕ) : t N ≤ N + 1 :=
  Nat.sInf_le ⟨Nat.succ_pos N, fun h => by
    obtain ⟨s, hs, hall, -⟩ := h
    have := (hall _ hs).2
    omega⟩

theorem t_le_of_not_hasUnitFractionSolution {m N : ℕ} (hm : 0 < m)
    (h : ¬ HasUnitFractionSolution m N) : t N ≤ m :=
  Nat.sInf_le ⟨hm, h⟩

theorem le_t_of_forall_hasUnitFractionSolution {B N : ℕ}
    (h : ∀ m, 1 ≤ m → m < B → HasUnitFractionSolution m N) : B ≤ t N := by
  have hne : {m : ℕ | 0 < m ∧ ¬ HasUnitFractionSolution m N}.Nonempty :=
    ⟨N + 1, Nat.succ_pos N, fun ⟨s, hs, hall, _⟩ => by have := (hall _ hs).2; omega⟩
  have hmem := Nat.sInf_mem hne
  by_contra hlt
  push Not at hlt
  exact hmem.2 (h _ hmem.1 hlt)

theorem hasUnitFractionSolution_two {N : ℕ} (hN : 6 ≤ N) : HasUnitFractionSolution 2 N := by
  refine ⟨{2, 3, 6}, by simp, ?_, by norm_num⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  omega

theorem hasUnitFractionSolution_three {N : ℕ} (hN : 20 ≤ N) : HasUnitFractionSolution 3 N := by
  refine ⟨{3, 4, 5, 6, 20}, by simp, ?_, by norm_num⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  omega

theorem hasUnitFractionSolution_four {N : ℕ} (hN : 120 ≤ N) : HasUnitFractionSolution 4 N := by
  refine ⟨{4, 5, 6, 8, 9, 12, 18, 120}, by simp, ?_, by norm_num⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  omega

theorem hasUnitFractionSolution_five {N : ℕ} (hN : 24 ≤ N) : HasUnitFractionSolution 5 N := by
  refine ⟨{5, 6, 8, 9, 10, 12, 15, 18, 20, 24}, by simp, ?_, by norm_num⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  omega

theorem hasUnitFractionSolution_small {m N : ℕ} (hN : 120 ≤ N) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    HasUnitFractionSolution m N := by
  interval_cases m
  · exact hasUnitFractionSolution_one (by omega)
  · exact hasUnitFractionSolution_two (by omega)
  · exact hasUnitFractionSolution_three (by omega)
  · exact hasUnitFractionSolution_four (by omega)
  · exact hasUnitFractionSolution_five (by omega)

end Erdos294
