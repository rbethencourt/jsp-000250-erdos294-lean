module

public import Erdos294.Defs
public import Erdos294.UpperBound
public import Erdos294.PrimeBounds
public import Erdos294.Fourier
public import Erdos294.MinorArcs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Main Lower Bound and Final Assembly for Erdős Problem #294 (JSP-000250)

This module proves:
1. `eventually_exists_subset_recSumQ_eq` (Lemma 4.1 of Liu–Sawhney): for all sufficiently
   large `N` and every integer `x ∈ [Q(N)/3, Q(N)]`, there exists `B ⊆ A(N)` with
   `∑_{n ∈ B} 1 / n = x / Q(N)`.
2. `erdos_294_lower`: `N / (log N * (log log N)^3 * (log log log N)^6) ≪ t N`, via a
   unified two-scale construction for `6 ≤ m < T(N)` and explicit solutions for `1 ≤ m ≤ 5`.
3. `erdos_294`: exact matching theorem statement for `JSP-000250` / Erdős Problem #294.
-/

@[expose] public section

open scoped BigOperators
open Filter Finset

local notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

namespace Erdos294

/-! ### Step 1: Subset-sum existence for unit fractions (Lemma 4.1) -/

private theorem eventually_SParam_tendsto : Tendsto SParam atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, b ≤ SParam N := by
    filter_upwards [eventually_minor_params, hlog.eventually (eventually_ge_atTop (b : ℝ))] with N hpar hge
    have h1 : (b : ℝ) ≤ (SParam N : ℝ) := by linarith [hpar.2.2.2.2.2.2.2.1]
    exact_mod_cast h1
  exact Filter.eventually_atTop.mp hev

private theorem eventually_Q_bounds :
    ∀ᶠ N : ℕ in atTop,
      MParam N ≤ QParam N ∧
      2 * Real.exp (-((MParam N : ℝ) ^ 2) / (4 * (N : ℝ))) < 1 / (2 * (QParam N : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hprim := eventually_SParam_tendsto.eventually eventually_exp_half_le_primorial
  filter_upwards [eventually_minor_params, hprim,
    hlog.eventually (eventually_ge_atTop 10),
    hll.eventually (eventually_ge_atTop 10)] with N hpar hprimN hlog10 hll10
  obtain ⟨hN10, hMpos, _, _, _, hS_le_N, _, h200log_le_S, _, _, _, _, _, _, _, _, _⟩ := hpar
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hQ_pos : 0 < QParam N := QVal_pos _ _
  have hQ_pos_r : (0 : ℝ) < (QParam N : ℝ) := Nat.cast_pos.mpr hQ_pos
  -- Lower bound `MParam N ≤ N ≤ QParam N` via `exp(SParam N / 2) ≤ primorial (SParam N) ≤ QParam N`.
  have hprim_le_Q : primorial (SParam N) ≤ QParam N :=
    Nat.le_of_dvd hQ_pos (primorial_dvd_QVal (by omega : 1 ≤ BParam N))
  have hM_le_Q : MParam N ≤ QParam N := by
    have hN_le_exp : (N : ℝ) ≤ Real.exp ((SParam N : ℝ) / 2) := by
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp ((SParam N : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
    have hN_le_Q : (N : ℝ) ≤ (QParam N : ℝ) :=
      le_trans (le_trans hN_le_exp hprimN) (Nat.cast_le.mpr hprim_le_Q)
    have hMN : MParam N ≤ N := Nat.div_le_self N 16
    have : (MParam N : ℝ) ≤ (QParam N : ℝ) := le_trans (Nat.cast_le.mpr hMN) hN_le_Q
    exact_mod_cast this
  -- Upper bound `QParam N ≤ exp (6 * SParam N)` via `QVal_dvd_lcmUpto` + `lcmUpto_le_exp_six_mul`.
  have hQ_le_exp : (QParam N : ℝ) ≤ Real.exp (6 * (SParam N : ℝ)) := by
    have hdvd : QParam N ∣ Nat.lcmUpto (SParam N) := QVal_dvd_lcmUpto _ _
    have hlcm_pos : 0 < Nat.lcmUpto (SParam N) :=
      Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)
    have hle : QParam N ≤ Nat.lcmUpto (SParam N) := Nat.le_of_dvd hlcm_pos hdvd
    exact le_trans (Nat.cast_le.mpr hle) (lcmUpto_le_exp_six_mul (SParam N))
  have hS_le : (SParam N : ℝ) ≤ (N : ℝ) / 10 ^ 39 := by
    have h1 : (SParam N : ℝ) ≤
        (N : ℝ) / (10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5) :=
      Nat.floor_le (by positivity)
    have hden : (10 ^ 39 : ℝ) ≤
        10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5 := by
      have ha : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
      have hb : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 5 := one_le_pow₀ (by linarith)
      have hc : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5 := by
        simpa using mul_le_mul ha hb (by norm_num) (by positivity)
      calc (10 ^ 39 : ℝ) = 10 ^ 39 * 1 := (mul_one _).symm
        _ ≤ 10 ^ 39 * ((Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5) :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5 := by ring
    exact le_trans h1 (div_le_div_of_nonneg_left hNpos.le (by norm_num) hden)
  have hM_ge : (N : ℝ) / 17 ≤ (MParam N : ℝ) := by
    have : N ≤ 17 * MParam N := by unfold MParam; omega
    have : (N : ℝ) ≤ 17 * (MParam N : ℝ) := by exact_mod_cast this
    linarith
  have hM2_ge : (N : ℝ) / 1200 ≤ (MParam N : ℝ) ^ 2 / (4 * (N : ℝ)) := by
    have hsq : ((N : ℝ) / 17) ^ 2 ≤ (MParam N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_ge 2
    have hdiv : ((N : ℝ) / 17) ^ 2 / (4 * (N : ℝ)) ≤ (MParam N : ℝ) ^ 2 / (4 * (N : ℝ)) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hsimp : ((N : ℝ) / 17) ^ 2 / (4 * (N : ℝ)) = (N : ℝ) / 1156 := by
      field_simp; ring
    linarith
  have hchernoff : 2 * Real.exp (-((MParam N : ℝ) ^ 2) / (4 * (N : ℝ))) < 1 / (2 * (QParam N : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hprod : 2 * Real.exp (-((MParam N : ℝ) ^ 2) / (4 * (N : ℝ))) * (2 * (QParam N : ℝ)) ≤
        4 * Real.exp (6 * (SParam N : ℝ) - (MParam N : ℝ) ^ 2 / (4 * (N : ℝ))) := by
      have hneg : -((MParam N : ℝ) ^ 2) / (4 * (N : ℝ)) = -((MParam N : ℝ) ^ 2 / (4 * (N : ℝ))) := by ring
      rw [hneg]
      calc 2 * Real.exp (-((MParam N : ℝ) ^ 2 / (4 * (N : ℝ)))) * (2 * (QParam N : ℝ))
          = 4 * ((QParam N : ℝ) * Real.exp (-((MParam N : ℝ) ^ 2 / (4 * (N : ℝ))))) := by ring
        _ ≤ 4 * (Real.exp (6 * (SParam N : ℝ)) * Real.exp (-((MParam N : ℝ) ^ 2 / (4 * (N : ℝ))))) := by
            gcongr
        _ = 4 * Real.exp (6 * (SParam N : ℝ) - (MParam N : ℝ) ^ 2 / (4 * (N : ℝ))) := by
            rw [← Real.exp_add, sub_eq_add_neg]
    have hexp_le : 6 * (SParam N : ℝ) - (MParam N : ℝ) ^ 2 / (4 * (N : ℝ)) ≤ -4 := by
      have hN10_r : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith
    have h4exp : 4 * Real.exp (-4 : ℝ) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 4)]
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have hpow : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      linarith [show (4 : ℝ) < (2.7182818283 : ℝ) ^ 4 by norm_num]
    have hle2 : 4 * Real.exp (6 * (SParam N : ℝ) - (MParam N : ℝ) ^ 2 / (4 * (N : ℝ))) ≤
        4 * Real.exp (-4 : ℝ) := by gcongr
    linarith
  exact ⟨hM_le_Q, hchernoff⟩

/-- Lemma 4.1 (Liu–Sawhney): for all sufficiently large `N` and every integer `x` with
`Q(N) / 3 ≤ x ≤ Q(N)`, there is a subset `B ⊆ AParam N` whose reciprocal sum equals `x / Q(N)`. -/
theorem eventually_exists_subset_recSumQ_eq :
    ∀ᶠ N : ℕ in atTop,
      ∀ x : ℕ, (QParam N : ℝ) / 3 ≤ (x : ℝ) → (x : ℝ) ≤ (QParam N : ℝ) →
        ∃ B : Finset ℕ, B ⊆ AParam N ∧ recSumQ B = (x : ℚ) / (QParam N : ℚ) := by
  have hS_lo : ∀ᶠ N : ℕ in atTop, (N : ℝ) / (Real.log (N : ℝ)) ^ 5 ≤ (SParam N : ℝ) := by
    filter_upwards [eventually_minor_params] with N hpar
    exact hpar.2.2.2.2.2.2.1
  have hS_hi : ∀ᶠ N : ℕ in atTop, SParam N ≤ N := by
    filter_upwards [eventually_minor_params] with N hpar
    exact hpar.2.2.2.2.2.1
  have hgood := eventually_goodSet_density_and_recSum SParam hS_lo hS_hi
  filter_upwards [eventually_minor_params, hgood, major_arc_lower_bound,
    eventually_minor_arc_upper_bound, eventually_Q_bounds] with
      N hpar hgd hmaj hmin ⟨hM_le_Q, hchernoff⟩
  obtain ⟨hN10, hMpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hpar
  dsimp only at hgd
  obtain ⟨hAcard, hrec_ge, hrec_le⟩ := hgd
  intro x hx_lo hx_hi
  set M := MParam N
  set Q := QParam N
  set A := AParam N
  have hAeq : goodSet (N / 16) N (SParam N) ⌊1000 * Real.log (Real.log (N : ℝ))⌋₊ = A := rfl
  rw [hAeq] at hAcard hrec_ge hrec_le
  have hQ_pos : 0 < Q := QVal_pos _ _
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hM_le_N : M ≤ N := Nat.div_le_self N 16
  have hM_ge : (N : ℝ) / 17 ≤ (M : ℝ) := by
    have : N ≤ 17 * M := by unfold M MParam; omega
    have : (N : ℝ) ≤ 17 * (M : ℝ) := by exact_mod_cast this
    linarith
  have hA_sub : A ⊆ Finset.Icc M N := Finset.filter_subset _ _
  have hrec_pos : (0 : ℝ) < recSumR A := by linarith
  -- Choose Bernoulli probability `p = (x / Q) / recSumR A ∈ [1/10, 1/2]`.
  set p : ℝ := ((x : ℝ) / (Q : ℝ)) / recSumR A
  have hxQ_lo : (1 / 3 : ℝ) ≤ (x : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos_r]; linarith
  have hxQ_hi : (x : ℝ) / (Q : ℝ) ≤ 1 := by
    rw [div_le_one hQ_pos_r]; exact hx_hi
  have hp_lo : (1 / 10 : ℝ) ≤ p := by
    have h1 : (1 / 9 : ℝ) ≤ ((x : ℝ) / (Q : ℝ)) / recSumR A := by
      rw [le_div_iff₀ hrec_pos]; linarith
    linarith
  have hp_hi : p ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hrec_pos]; linarith
  have hp_rec : (x : ℝ) / (Q : ℝ) = p * recSumR A := by
    dsimp only [p]
    field_simp
  -- Every `n ∈ A` divides `Q`.
  have hn_dvd_Q : ∀ n ∈ A, n ∣ Q := by
    intro n hn
    have hmem := mem_filter.mp hn
    have hn_ne : n ≠ 0 := by have := (mem_Icc.mp hmem.1).1; omega
    exact dvd_QVal_of_smooth hn_ne hmem.2.1 hmem.2.2.1
  -- For any `B ⊆ A`, `qNum B := ∑ n ∈ B, Q / n` satisfies `recSumQ B = qNum B / Q`.
  let qNum : Finset ℕ → ℕ := fun B => ∑ n ∈ B, Q / n
  have hqNum_Q : ∀ B ∈ A.powerset, recSumQ B = (qNum B : ℚ) / (Q : ℚ) := by
    intro B hB
    have hBsub : B ⊆ A := Finset.mem_powerset.mp hB
    have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    rw [eq_div_iff hQ0]
    unfold recSumQ
    rw [Finset.sum_mul]
    simp only [qNum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hdvd : n ∣ Q := hn_dvd_Q n (hBsub hn)
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hQ_pos))
    have hmul : ((Q / n : ℕ) : ℚ) * (n : ℚ) = (Q : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
    field_simp
    linarith
  have hqNum_R : ∀ B ∈ A.powerset, recSumR B = (qNum B : ℝ) / (Q : ℝ) := by
    intro B hB
    rw [← recSumQ_cast_eq_recSumR, hqNum_Q B hB]
    push_cast; rfl
  -- Fourier identity:
  -- `∑ B ∈ A.powerset, bernWeight A p B * (if Q ∣ qNum B - x then Q else 0)`
  -- `= ∑ h ∈ hRange Q, eChar (-h * x / Q) * ∏ n ∈ A, ((1 - p) + p * eChar (h / n))`.
  let F : ℤ → ℂ := fun h =>
    eChar (-((h : ℝ) * (x : ℝ) / (Q : ℝ))) *
      ∏ n ∈ A, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))
  have hFourier :
      ((Q : ℝ) * ∑ B ∈ A.powerset.filter (fun B => (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ))),
          bernWeight A p B) =
      ∑ h ∈ hRange Q, (F h).re := by
    have hC :
        (∑ B ∈ A.powerset, (bernWeight A p B : ℂ) *
          (if (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ)) then (Q : ℂ) else 0)) =
        ∑ h ∈ hRange Q, F h := by
      have hLHS :
          (∑ B ∈ A.powerset, (bernWeight A p B : ℂ) *
            (if (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ)) then (Q : ℂ) else 0)) =
          ∑ B ∈ A.powerset, ∑ h ∈ hRange Q,
            (bernWeight A p B : ℂ) *
              eChar ((h : ℝ) * (((qNum B : ℤ) - (x : ℤ) : ℤ) : ℝ) / (Q : ℝ)) := by
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← sum_eChar_hRange hQ_pos ((qNum B : ℤ) - (x : ℤ)), Finset.mul_sum]
      rw [hLHS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hterm : ∀ B ∈ A.powerset,
          (bernWeight A p B : ℂ) *
            eChar ((h : ℝ) * (((qNum B : ℤ) - (x : ℤ) : ℤ) : ℝ) / (Q : ℝ)) =
          eChar (-((h : ℝ) * (x : ℝ) / (Q : ℝ))) *
            ((bernWeight A p B : ℂ) * ∏ n ∈ B, eChar ((h : ℝ) / (n : ℝ))) := by
        intro B hB
        have harg : (h : ℝ) * (((qNum B : ℤ) - (x : ℤ) : ℤ) : ℝ) / (Q : ℝ) =
            -((h : ℝ) * (x : ℝ) / (Q : ℝ)) + ∑ n ∈ B, ((h : ℝ) / (n : ℝ)) := by
          have hsum : ∑ n ∈ B, ((h : ℝ) / (n : ℝ)) = (h : ℝ) * ((qNum B : ℝ) / (Q : ℝ)) := by
            rw [← hqNum_R B hB]
            unfold recSumR
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
          rw [hsum]
          push_cast
          ring
        rw [harg, eChar_add, eChar_sum]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernWeight_mul_prod_complex]
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum, Complex.re_sum] at hre
    have hLHS_re :
        (∑ B ∈ A.powerset, ((bernWeight A p B : ℂ) *
          (if (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ)) then (Q : ℂ) else 0)).re) =
        (Q : ℝ) * ∑ B ∈ A.powerset.filter (fun B => (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ))),
          bernWeight A p B := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      split_ifs <;> simp [mul_comm]
    linarith
  -- Split `hRange Q` into `Smaj` (`2 * |h| ≤ M`) and `Hminor` (`M < 2 * |h|`).
  set Smaj := (hRange Q).filter (fun h => 2 * |h| ≤ (M : ℤ))
  set Hminor := (hRange Q).filter (fun h => (M : ℤ) < 2 * |h|)
  have hpart : hRange Q = Smaj ∪ Hminor := by
    ext h; simp only [Smaj, Hminor, mem_union, mem_filter]; constructor
    · intro hh
      by_cases hle : 2 * |h| ≤ (M : ℤ)
      · left; exact ⟨hh, hle⟩
      · right; exact ⟨hh, by omega⟩
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
  have hdisj : Disjoint Smaj Hminor := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    omega
  have hmaj_ge : (3 / 4 : ℝ) ≤ ∑ h ∈ Smaj, (F h).re :=
    hmaj M Q (x : ℤ) A p hM_ge hM_le_N hM_le_Q hA_sub hAcard hp_lo hp_hi (by simpa using hp_rec)
  have hmin_ge : -(1 / 4 : ℝ) ≤ ∑ h ∈ Hminor, (F h).re := by
    have h1 : ∑ h ∈ Hminor, ‖F h‖ ≤ 1 / 4 := by
      have hnorm : ∀ h ∈ Hminor,
          ‖F h‖ = ‖∏ n ∈ A, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))‖ := by
        intro h _
        dsimp only [F]
        rw [norm_mul, norm_eChar, one_mul]
      rw [Finset.sum_congr rfl hnorm]
      exact hmin p hp_lo hp_hi
    have h2 : -(∑ h ∈ Hminor, ‖F h‖) ≤ ∑ h ∈ Hminor, (F h).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun h _ => ?_
      linarith [(abs_le.mp (Complex.abs_re_le_norm (F h))).1]
    linarith
  have hsum_ge : (1 / 2 : ℝ) ≤
      (Q : ℝ) * ∑ B ∈ A.powerset.filter (fun B => (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ))),
        bernWeight A p B := by
    rw [hFourier, hpart, Finset.sum_union hdisj]
    linarith
  have hprob_ge : 1 / (2 * (Q : ℝ)) ≤
      ∑ B ∈ A.powerset.filter (fun B => (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ))),
        bernWeight A p B := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Compare against Chernoff tail `|recSumR B - x / Q| ≥ 1`.
  have htail_lt :
      ∑ B ∈ A.powerset.filter (fun B => 1 ≤ |recSumR B - (x : ℝ) / (Q : ℝ)|), bernWeight A p B <
      1 / (2 * (Q : ℝ)) := by
    rw [hp_rec]
    exact lt_of_le_of_lt
      (sum_bernWeight_abs_sub_ge_one_le hMpos hM_le_N hA_sub (by linarith) (by linarith))
      hchernoff
  -- Hence there exists `B ∈ A.powerset` with `Q ∣ qNum B - x` AND `|recSumR B - x / Q| < 1`.
  set Scong := A.powerset.filter (fun B => (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ)))
  set Sfar := A.powerset.filter (fun B => 1 ≤ |recSumR B - (x : ℝ) / (Q : ℝ)|)
  have hnot_sub : ¬ Scong ⊆ Sfar := by
    intro hsub
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun B _ _ => bernWeight_nonneg (A := A) (p := p) (by linarith) (by linarith) B)
    linarith
  obtain ⟨B, hBcong, hBnotfar⟩ := Finset.not_subset.mp hnot_sub
  have hBpow : B ∈ A.powerset := (mem_filter.mp hBcong).1
  have hBdvd : (Q : ℤ) ∣ ((qNum B : ℤ) - (x : ℤ)) := (mem_filter.mp hBcong).2
  have hBnear : |recSumR B - (x : ℝ) / (Q : ℝ)| < 1 := by
    by_contra hge
    push Not at hge
    exact hBnotfar (mem_filter.mpr ⟨hBpow, hge⟩)
  have hdiff_lt : |((qNum B : ℤ) - (x : ℤ))| < (Q : ℤ) := by
    rw [hqNum_R B hBpow, ← sub_div, abs_div, abs_of_pos hQ_pos_r, div_lt_one hQ_pos_r] at hBnear
    exact_mod_cast hBnear
  have hqNum_eq : qNum B = x := by
    have hsub0 : (qNum B : ℤ) - (x : ℤ) = 0 := by
      by_contra hne
      have hpos : 0 < |(qNum B : ℤ) - (x : ℤ)| := abs_pos.mpr hne
      have hdvd_abs : (Q : ℤ) ∣ |(qNum B : ℤ) - (x : ℤ)| := by
        rcases le_or_gt 0 ((qNum B : ℤ) - (x : ℤ)) with h | h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_neg h, dvd_neg]
      have hle := Int.le_of_dvd hpos hdvd_abs
      omega
    omega
  refine ⟨B, Finset.mem_powerset.mp hBpow, ?_⟩
  rw [hqNum_Q B hBpow, hqNum_eq]

/-! ### Step 2: Unified two-scale lower bound `t(N) ≫ N / (log N (log log N)^3 (log log log N)^6)` -/

private theorem log_ge_four_of_ge_100 {n : ℕ} (hn : 100 ≤ n) : (4 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.le_log_iff_exp_le hn_pos]
  have h272 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h4e : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h4e]
  have hpow : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ h272 (Real.exp_pos 1).le (by norm_num)
  have h100_le : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [show (2.72 : ℝ) ^ 4 < 100 by norm_num]

private theorem log_log_ge_one_of_ge_100 {n : ℕ} (hn : 100 ≤ n) :
    (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
  have h4 := log_ge_four_of_ge_100 hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private theorem eventually_ll9_small :
    ∀ᶠ N : ℕ in atTop,
      2 * 10 ^ 44 * (Real.log (Real.log (N : ℝ))) ^ 3 *
        (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 ≤ Real.log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  have h1 := (isLittleO_log_rpow_rpow_atTop ((9 : ℕ) : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hlog
  rw [Asymptotics.isLittleO_iff] at h1
  filter_upwards [h1 (show (0 : ℝ) < 1 / (2 * 10 ^ 44) by norm_num),
    hlog.eventually (eventually_ge_atTop 10),
    hll.eventually (eventually_ge_atTop 2),
    hlll.eventually (eventually_ge_atTop 1)] with N hN hlog10 hll2 hlll1
  have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by linarith
  have hlll_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hll_nn _),
    abs_of_nonneg (by linarith : 0 ≤ Real.log (N : ℝ))] at hN
  rw [Real.rpow_natCast] at hN
  have hpow9 : (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 ≤
      (Real.log (Real.log (N : ℝ))) ^ 9 := by
    calc (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6
        ≤ (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 6 := by gcongr
      _ = (Real.log (Real.log (N : ℝ))) ^ 9 := by ring
  have h2 : 2 * 10 ^ 44 * ((Real.log (Real.log (N : ℝ))) ^ 3 *
      (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6) ≤
      2 * 10 ^ 44 * ((1 / (2 * 10 ^ 44 : ℝ)) * Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_left (le_trans hpow9 hN) (by norm_num)
  linarith

private theorem eventually_log2_le_S :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ 2 ≤ (SParam N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h7 := (isLittleO_log_rpow_rpow_atTop ((7 : ℕ) : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop
  rw [Asymptotics.isLittleO_iff] at h7
  filter_upwards [h7 (show (0 : ℝ) < 1 by norm_num), eventually_minor_params,
    hlog.eventually (eventually_ge_atTop 10), eventually_ge_atTop 2] with N hN hpar hlog10 hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _), abs_of_nonneg hNpos.le] at hN
  rw [Real.rpow_natCast, one_mul] at hN
  have hSlo := hpar.2.2.2.2.2.2.1
  have hdiv : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 5)]
    have : (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 7 := by ring
    linarith
  linarith

private theorem eventually_den_small :
    ∀ᶠ N : ℕ in atTop,
      2 * 10 ^ 46 * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
        (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 ≤ (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  have h10 := (isLittleO_log_rpow_rpow_atTop ((10 : ℕ) : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop
  rw [Asymptotics.isLittleO_iff] at h10
  filter_upwards [h10 (show (0 : ℝ) < 1 / (2 * 10 ^ 46) by norm_num),
    hlog.eventually (eventually_ge_atTop 10),
    hll.eventually (eventually_ge_atTop 2),
    hlll.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with N hN hlog10 hll2 hlll1 hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hlog_pos) (by linarith)
  have hlll_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)) hll_le
  simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _), abs_of_nonneg hNpos.le] at hN
  rw [Real.rpow_natCast] at hN
  have hpow : Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
      (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 ≤ (Real.log (N : ℝ)) ^ 10 := by
    calc Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6
        ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 3 * (Real.log (N : ℝ)) ^ 6 := by gcongr
      _ = (Real.log (N : ℝ)) ^ 10 := by ring
  have hmul : 2 * 10 ^ 46 * (Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
      (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6) ≤
      2 * 10 ^ 46 * ((1 / (2 * 10 ^ 46 : ℝ)) * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left (le_trans hpow hN) (by norm_num)
  linarith

/-- Two-scale assembly: given Lemma 4.1 at scales `Ntilde` and `N` with `Qtilde ∣ Q` and
`100 * m ≤ Qtilde`, constructs a unit fraction solution starting at `m`. -/
private theorem hasUnitFractionSolution_two_scale {N Ntilde m : ℕ}
    (hN : 10000 ≤ N) (hNtilde : 100 ≤ Ntilde) (hm6 : 6 ≤ m)
    (h100m : 100 * m ≤ N) (hNtilde_le : Ntilde ≤ N / (100 * m))
    (hQtilde_dvd : QParam Ntilde ∣ QParam N) (h100m_Qtilde : 100 * m ≤ QParam Ntilde)
    (hL1 : ∀ x : ℕ, (QParam Ntilde : ℝ) / 3 ≤ (x : ℝ) → (x : ℝ) ≤ (QParam Ntilde : ℝ) →
      ∃ B : Finset ℕ, B ⊆ AParam Ntilde ∧ recSumQ B = (x : ℚ) / (QParam Ntilde : ℚ))
    (hL2 : ∀ x : ℕ, (QParam N : ℝ) / 3 ≤ (x : ℝ) → (x : ℝ) ≤ (QParam N : ℝ) →
      ∃ B : Finset ℕ, B ⊆ AParam N ∧ recSumQ B = (x : ℚ) / (QParam N : ℚ)) :
    HasUnitFractionSolution m N := by
  set Qtilde : ℕ := QParam Ntilde
  set Q : ℕ := QParam N
  have hQtilde_pos : 0 < Qtilde := QVal_pos _ _
  have hQ_pos : 0 < Q := QVal_pos _ _
  set a : ℕ := (4 * Qtilde) / (3 * m) + 1
  have h3m_pos : 0 < 3 * m := by omega
  have ham_lo : 4 * Qtilde < 3 * (a * m) := by
    have hlt := Nat.lt_div_mul_add (a := 4 * Qtilde) h3m_pos
    dsimp only [a]; nlinarith
  have ham_hi : a * m ≤ 2 * Qtilde := by
    have hdiv : 3 * m * ((4 * Qtilde) / (3 * m)) ≤ 4 * Qtilde := by
      rw [mul_comm]; exact Nat.div_mul_le_self (4 * Qtilde) (3 * m)
    have h3am : 3 * (a * m) ≤ 4 * Qtilde + 3 * m := by dsimp only [a]; nlinarith
    omega
  set s1 : ℕ := a * m - Qtilde
  have hs1_lo : (Qtilde : ℝ) / 3 ≤ (s1 : ℝ) := by
    have : Qtilde ≤ 3 * s1 := by omega
    have : (Qtilde : ℝ) ≤ 3 * (s1 : ℝ) := by exact_mod_cast this
    linarith
  have hs1_hi : (s1 : ℝ) ≤ (Qtilde : ℝ) := by exact_mod_cast (by omega : s1 ≤ Qtilde)
  obtain ⟨B1, hB1_sub, hB1_sum⟩ := hL1 s1 hs1_lo hs1_hi
  set S1 : Finset ℕ := B1.image (fun n => m * n)
  have hS1_sum : recSumQ S1 = (a : ℚ) / (Qtilde : ℚ) - (1 : ℚ) / (m : ℚ) := by
    have hinj : Set.InjOn (fun n => m * n) (B1 : Set ℕ) := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h
    unfold recSumQ
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    have hrew : ∑ x ∈ B1, (1 : ℚ) / ((m * x : ℕ) : ℚ) =
        ((1 : ℚ) / (m : ℚ)) * recSumQ B1 := by
      unfold recSumQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hrew, hB1_sum]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQt0 : (Qtilde : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQtilde_pos.ne'
    have hs1_cast : (s1 : ℚ) = (a : ℚ) * (m : ℚ) - (Qtilde : ℚ) := by
      have : Qtilde ≤ a * m := by omega
      dsimp only [s1]
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hs1_cast]
    field_simp
  have hS1_bounds : ∀ k ∈ S1, m < k ∧ k ≤ N / 100 := by
    intro k hk
    obtain ⟨n, hnB1, rfl⟩ := mem_image.mp hk
    have hnIcc := mem_Icc.mp (mem_filter.mp (hB1_sub hnB1)).1
    have hn_ge2 : 2 ≤ n := by
      have : 2 ≤ MParam Ntilde := by unfold MParam; omega
      omega
    have hmn_le : m * n ≤ N / 100 := by
      have h1 : m * n ≤ m * (N / (100 * m)) :=
        Nat.mul_le_mul_left m (le_trans hnIcc.2 hNtilde_le)
      have h2 : 100 * (m * (N / (100 * m))) ≤ N := by
        have := Nat.div_mul_le_self N (100 * m)
        nlinarith
      omega
    exact ⟨by nlinarith, hmn_le⟩
  have ha_le : 3 * a ≤ Qtilde := by nlinarith
  set x2 : ℕ := (Qtilde - a) * (Q / Qtilde)
  have hx2_eq : (x2 : ℚ) / (Q : ℚ) = 1 - (a : ℚ) / (Qtilde : ℚ) := by
    have hQ_eq : Qtilde * (Q / Qtilde) = Q := Nat.mul_div_cancel' hQtilde_dvd
    have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hQt0 : (Qtilde : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQtilde_pos.ne'
    have ha_le' : a ≤ Qtilde := by omega
    have hx2_c : (x2 : ℚ) = ((Qtilde : ℚ) - (a : ℚ)) * ((Q / Qtilde : ℕ) : ℚ) := by
      dsimp only [x2]; rw [Nat.cast_mul, Nat.cast_sub ha_le']
    have hQ_c : (Qtilde : ℚ) * ((Q / Qtilde : ℕ) : ℚ) = (Q : ℚ) := by exact_mod_cast hQ_eq
    rw [hx2_c, eq_sub_iff_add_eq]
    field_simp
    linear_combination (Qtilde : ℚ) * hQ_c - (a : ℚ) * hQ_c
  have hx2_lo : (Q : ℝ) / 3 ≤ (x2 : ℝ) := by
    have hQ_eq : Qtilde * (Q / Qtilde) = Q := Nat.mul_div_cancel' hQtilde_dvd
    have h1 : Q ≤ 3 * x2 := by
      have : Qtilde ≤ 3 * (Qtilde - a) := by omega
      calc Q = Qtilde * (Q / Qtilde) := hQ_eq.symm
        _ ≤ (3 * (Qtilde - a)) * (Q / Qtilde) := Nat.mul_le_mul_right _ this
        _ = 3 * x2 := by dsimp only [x2]; ring
    have : (Q : ℝ) ≤ 3 * (x2 : ℝ) := by exact_mod_cast h1
    linarith
  have hx2_hi : (x2 : ℝ) ≤ (Q : ℝ) := by
    have hQ_eq : Qtilde * (Q / Qtilde) = Q := Nat.mul_div_cancel' hQtilde_dvd
    have h1 : x2 ≤ Q := by
      calc x2 = (Qtilde - a) * (Q / Qtilde) := rfl
        _ ≤ Qtilde * (Q / Qtilde) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = Q := hQ_eq
    exact_mod_cast h1
  obtain ⟨B2, hB2_sub, hB2_sum⟩ := hL2 x2 hx2_lo hx2_hi
  have hB2_bounds : ∀ k ∈ B2, N / 16 ≤ k ∧ k ≤ N := fun k hk =>
    mem_Icc.mp (mem_filter.mp (hB2_sub hk)).1
  have hm_lt_N16 : m < N / 16 := by omega
  have hN100_lt_N16 : N / 100 < N / 16 := by omega
  have hdisj : Disjoint S1 B2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have a1 := (hS1_bounds k hk1).2
    have a2 := (hB2_bounds k hk2).1
    omega
  have hm_not : m ∉ S1 ∪ B2 := by
    rw [mem_union]
    rintro (h1 | h2)
    · exact absurd (hS1_bounds m h1).1 (lt_irrefl m)
    · have := (hB2_bounds m h2).1; omega
  refine ⟨insert m (S1 ∪ B2), mem_insert_self m _, ?_, ?_⟩
  · intro k hk
    simp only [mem_insert, mem_union] at hk
    rcases hk with rfl | h1 | h2
    · exact ⟨le_refl k, by omega⟩
    · have := hS1_bounds k h1; exact ⟨by omega, by omega⟩
    · have := hB2_bounds k h2; exact ⟨by omega, this.2⟩
  · change recSumQ (insert m (S1 ∪ B2)) = 1
    unfold recSumQ
    rw [Finset.sum_insert hm_not, Finset.sum_union hdisj]
    change (1 : ℚ) / (m : ℚ) + (recSumQ S1 + recSumQ B2) = 1
    rw [hS1_sum, hB2_sum, hx2_eq]
    ring

theorem erdos_294_lower :
    (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ^ 3 *
      Real.log (Real.log (Real.log (N : ℝ))) ^ (6 : ℝ))) ≪
    (fun N : ℕ => (t N : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp eventually_exists_subset_recSumQ_eq
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp eventually_exp_half_le_primorial
  refine Asymptotics.IsBigO.of_bound (2 * 10 ^ 46 : ℝ) ?_
  filter_upwards [eventually_minor_params, eventually_ll9_small, eventually_log2_le_S,
    eventually_den_small,
    hlog.eventually (eventually_ge_atTop (max (N0 : ℝ) (max (N1 : ℝ) 100))),
    hll.eventually (eventually_ge_atTop 10),
    hlll.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (max N0 10000)] with
      N hpar hll9 hlog2S hden hlog_big hll10 hlll2 hN_big
  have hN10000 : 10000 ≤ N := le_trans (le_max_right _ _) hN_big
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left _ _) hN_big
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_ge_N0 : (N0 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlog_ge_N1 : (N1 : ℝ) ≤ Real.log (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_big
  have hlog100 : (100 : ℝ) ≤ Real.log (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hlll_pos : 0 < Real.log (Real.log (Real.log (N : ℝ))) := by linarith
  set D : ℝ := Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
    (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6
  have hD_pos : 0 < D := by positivity
  have hD_ge_log : Real.log (N : ℝ) ≤ D := by
    have h1 : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 := one_le_pow₀ (by linarith)
    calc Real.log (N : ℝ) = Real.log (N : ℝ) * 1 * 1 := by ring
      _ ≤ Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 := by gcongr
  have hD_ge1 : (1 : ℝ) ≤ D := by linarith
  set T : ℕ := ⌊(N : ℝ) / (10 ^ 46 * D)⌋₊
  have hT_ge_half : (N : ℝ) / (2 * 10 ^ 46 * D) ≤ (T : ℝ) := by
    have hgt : (N : ℝ) / (10 ^ 46 * D) - 1 < (T : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : (2 : ℝ) ≤ (N : ℝ) / (10 ^ 46 * D) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp only [D]
      linarith
    have hhalf : (N : ℝ) / (2 * 10 ^ 46 * D) = (1 / 2 : ℝ) * ((N : ℝ) / (10 ^ 46 * D)) := by ring
    linarith
  have hT_le_t : T ≤ t N := by
    apply le_t_of_forall_hasUnitFractionSolution
    intro m hm1 hmT
    by_cases hm5 : m ≤ 5
    · exact hasUnitFractionSolution_small (by omega) hm1 hm5
    · push Not at hm5
      have hm6 : 6 ≤ m := by omega
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_lt_r : (m : ℝ) < (N : ℝ) / (10 ^ 46 * D) :=
        lt_of_lt_of_le (Nat.cast_lt.mpr hmT) (Nat.floor_le (by positivity))
      have h100m_N : 100 * m ≤ N := by
        have hm1 : (m : ℝ) * (10 ^ 46 * D) ≤ (N : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hm_lt_r.le
        have h100 : (100 : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
          calc (100 : ℝ) * (m : ℝ) = (m : ℝ) * 100 := by ring
            _ ≤ (m : ℝ) * (10 ^ 46 * D) := mul_le_mul_of_nonneg_left (by linarith) hm_pos_r.le
            _ ≤ (N : ℝ) := hm1
        exact_mod_cast h100
      set Ntilde : ℕ := min (N / (100 * m)) ⌊(Real.log (N : ℝ)) ^ 2⌋₊
      have hNtilde_le_log2 : (Ntilde : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 :=
        le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (by positivity))
      have hNtilde_le_div : Ntilde ≤ N / (100 * m) := min_le_left _ _
      have hNtilde_ge_D : 10 ^ 43 * D ≤ (Ntilde : ℝ) := by
        have h1 : 10 ^ 43 * D ≤ ((N / (100 * m) : ℕ) : ℝ) := by
          have hdiv_gt : (N : ℝ) / (100 * (m : ℝ)) - 1 < ((N / (100 * m) : ℕ) : ℝ) := by
            have h100m_pos : 0 < 100 * m := by omega
            have hlt : N < 100 * m * (N / (100 * m) + 1) := by
              have := Nat.lt_div_mul_add (a := N) h100m_pos
              nlinarith
            have hltr : (N : ℝ) < (100 * (m : ℝ)) * (((N / (100 * m) : ℕ) : ℝ) + 1) := by
              exact_mod_cast hlt
            have hdiv_lt : (N : ℝ) / (100 * (m : ℝ)) < ((N / (100 * m) : ℕ) : ℝ) + 1 := by
              rwa [div_lt_iff₀ (by positivity), mul_comm]
            linarith
          have h100_le : 10 ^ 44 * D ≤ (N : ℝ) / (100 * (m : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have hm1 : (m : ℝ) * (10 ^ 46 * D) ≤ (N : ℝ) :=
              (le_div_iff₀ (by positivity)).mp hm_lt_r.le
            linarith
          linarith
        have h2 : 10 ^ 43 * D ≤ (⌊(Real.log (N : ℝ)) ^ 2⌋₊ : ℝ) := by
          have hfl : (Real.log (N : ℝ)) ^ 2 - 1 < (⌊(Real.log (N : ℝ)) ^ 2⌋₊ : ℝ) :=
            Nat.sub_one_lt_floor _
          have hD_le : 2 * 10 ^ 44 * D ≤ (Real.log (N : ℝ)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hll9 hlog_pos.le
            dsimp only [D]
            linarith
          linarith
        have : (Ntilde : ℝ) = min ((N / (100 * m) : ℕ) : ℝ) (⌊(Real.log (N : ℝ)) ^ 2⌋₊ : ℝ) := by
          simp [Ntilde]
        rw [this]
        exact le_min h1 h2
      have hNtilde_ge_log : Real.log (N : ℝ) ≤ (Ntilde : ℝ) := by linarith
      have hNtilde_ge_N0 : N0 ≤ Ntilde := by exact_mod_cast le_trans hlog_ge_N0 hNtilde_ge_log
      have hNtilde_ge_100 : 100 ≤ Ntilde := by exact_mod_cast le_trans hlog100 hNtilde_ge_log
      have hNtilde_pos_r : (0 : ℝ) < (Ntilde : ℝ) := by exact_mod_cast (by omega : 0 < Ntilde)
      have hlogNt_ge4 : (4 : ℝ) ≤ Real.log (Ntilde : ℝ) := log_ge_four_of_ge_100 hNtilde_ge_100
      have hllNt_ge1 : (1 : ℝ) ≤ Real.log (Real.log (Ntilde : ℝ)) := log_log_ge_one_of_ge_100 hNtilde_ge_100
      have hlogNt_pos : 0 < Real.log (Ntilde : ℝ) := by linarith
      have hllNt_pos : 0 < Real.log (Real.log (Ntilde : ℝ)) := by linarith
      -- `SParam Ntilde ≥ 20 * log N`.
      have hS_tilde_ge : 20 * Real.log (N : ℝ) ≤ (SParam Ntilde : ℝ) := by
        have hlogNt_le : Real.log (Ntilde : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
          calc Real.log (Ntilde : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ 2) :=
                Real.log_le_log hNtilde_pos_r hNtilde_le_log2
            _ = 2 * Real.log (Real.log (N : ℝ)) := by rw [Real.log_pow]; push_cast; ring
        have hllNt_le : Real.log (Real.log (Ntilde : ℝ)) ≤ 2 * Real.log (Real.log (Real.log (N : ℝ))) := by
          calc Real.log (Real.log (Ntilde : ℝ))
              ≤ Real.log (2 * Real.log (Real.log (N : ℝ))) := Real.log_le_log hlogNt_pos hlogNt_le
            _ = Real.log 2 + Real.log (Real.log (Real.log (N : ℝ))) :=
                Real.log_mul (by norm_num) hll_pos.ne'
            _ ≤ 2 * Real.log (Real.log (Real.log (N : ℝ))) := by
                linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdenNt : 10 ^ 39 * (Real.log (Ntilde : ℝ)) ^ 3 * (Real.log (Real.log (Ntilde : ℝ))) ^ 5 ≤
            256 * 10 ^ 39 * (Real.log (Real.log (N : ℝ))) ^ 3 *
              (Real.log (Real.log (Real.log (N : ℝ)))) ^ 5 := by
          calc 10 ^ 39 * (Real.log (Ntilde : ℝ)) ^ 3 * (Real.log (Real.log (Ntilde : ℝ))) ^ 5
              ≤ 10 ^ 39 * (2 * Real.log (Real.log (N : ℝ))) ^ 3 *
                (2 * Real.log (Real.log (Real.log (N : ℝ)))) ^ 5 := by gcongr
            _ = 256 * 10 ^ 39 * (Real.log (Real.log (N : ℝ))) ^ 3 *
                (Real.log (Real.log (Real.log (N : ℝ)))) ^ 5 := by ring
        have hratio : 30 * Real.log (N : ℝ) ≤
            (Ntilde : ℝ) / (10 ^ 39 * (Real.log (Ntilde : ℝ)) ^ 3 * (Real.log (Real.log (Ntilde : ℝ))) ^ 5) := by
          rw [le_div_iff₀ (by positivity)]
          calc 30 * Real.log (N : ℝ) *
                (10 ^ 39 * (Real.log (Ntilde : ℝ)) ^ 3 * (Real.log (Real.log (Ntilde : ℝ))) ^ 5)
              ≤ 30 * Real.log (N : ℝ) *
                (256 * 10 ^ 39 * (Real.log (Real.log (N : ℝ))) ^ 3 *
                  (Real.log (Real.log (Real.log (N : ℝ)))) ^ 5) := by gcongr
            _ = 7680 * 10 ^ 39 * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
                (Real.log (Real.log (Real.log (N : ℝ)))) ^ 5 := by ring
            _ ≤ 7680 * 10 ^ 39 * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
                (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 := by
                have h56 : (Real.log (Real.log (Real.log (N : ℝ)))) ^ 5 ≤
                    (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 :=
                  pow_le_pow_right₀ (by linarith) (by omega)
                gcongr
            _ ≤ 10 ^ 43 * D := by
                dsimp only [D]
                have hDnn : 0 ≤ Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 3 *
                    (Real.log (Real.log (Real.log (N : ℝ)))) ^ 6 := by positivity
                linarith
            _ ≤ (Ntilde : ℝ) := hNtilde_ge_D
        have hfl : (Ntilde : ℝ) / (10 ^ 39 * (Real.log (Ntilde : ℝ)) ^ 3 *
            (Real.log (Real.log (Ntilde : ℝ))) ^ 5) - 1 < (SParam Ntilde : ℝ) :=
          Nat.sub_one_lt_floor _
        linarith
      -- `QParam Ntilde ∣ QParam N`.
      have hQtilde_dvd_Q : QParam Ntilde ∣ QParam N := by
        have hS_le : SParam Ntilde ≤ SParam N := by
          have hden1 : (1 : ℝ) ≤ 10 ^ 39 * (Real.log (Ntilde : ℝ)) ^ 3 *
              (Real.log (Real.log (Ntilde : ℝ))) ^ 5 := by
            have ha : (1 : ℝ) ≤ (Real.log (Ntilde : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
            have hb : (1 : ℝ) ≤ (Real.log (Real.log (Ntilde : ℝ))) ^ 5 := one_le_pow₀ hllNt_ge1
            have hc : (1 : ℝ) ≤ 10 ^ 39 := by norm_num
            have := mul_le_mul hc ha (by norm_num) (by norm_num)
            have := mul_le_mul this hb (by norm_num) (by positivity)
            linarith
          have h1 : (SParam Ntilde : ℝ) ≤ (Ntilde : ℝ) := by
            calc (SParam Ntilde : ℝ)
                ≤ (Ntilde : ℝ) / (10 ^ 39 * (Real.log (Ntilde : ℝ)) ^ 3 *
                    (Real.log (Real.log (Ntilde : ℝ))) ^ 5) := Nat.floor_le (by positivity)
              _ ≤ (Ntilde : ℝ) / 1 := div_le_div_of_nonneg_left hNtilde_pos_r.le (by norm_num) hden1
              _ = (Ntilde : ℝ) := div_one _
          exact_mod_cast le_trans (le_trans h1 hNtilde_le_log2) hlog2S
        have hB_le : BParam Ntilde ≤ BParam N := by
          unfold BParam
          apply Nat.floor_mono
          have hNtilde_le_N : Ntilde ≤ N := le_trans hNtilde_le_div (Nat.div_le_self N _)
          have hlog_le : Real.log (Ntilde : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log hNtilde_pos_r (Nat.cast_le.mpr hNtilde_le_N)
          have hll_le : Real.log (Real.log (Ntilde : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
            Real.log_le_log hlogNt_pos hlog_le
          linarith
        dsimp only [QParam, QVal]
        refine Finset.lcm_dvd fun q hq => ?_
        apply Finset.dvd_lcm
        simp only [QSet, mem_filter, mem_Icc] at hq ⊢
        exact ⟨⟨hq.1.1, le_trans hq.1.2 hS_le⟩, hq.2.1, le_trans hq.2.2 hB_le⟩
      -- `100 * m ≤ QParam Ntilde`.
      have h100m_Qtilde : 100 * m ≤ QParam Ntilde := by
        have hB_ge1 : 1 ≤ BParam Ntilde := by
          have hge : (1 : ℝ) ≤ (BParam Ntilde : ℝ) := by
            dsimp only [BParam]
            linarith [Nat.sub_one_lt_floor (1000 * Real.log (Real.log (Ntilde : ℝ)))]
          exact_mod_cast hge
        have hS_ge_N1 : N1 ≤ SParam Ntilde := by exact_mod_cast (by linarith : (N1 : ℝ) ≤ (SParam Ntilde : ℝ))
        have hQtilde_pos : 0 < QParam Ntilde := QVal_pos _ _
        have hprim_le : Real.exp ((SParam Ntilde : ℝ) / 2) ≤ (QParam Ntilde : ℝ) :=
          le_trans (hN1 (SParam Ntilde) hS_ge_N1)
            (Nat.cast_le.mpr (Nat.le_of_dvd hQtilde_pos (primorial_dvd_QVal hB_ge1)))
        have hN10_le : (N : ℝ) ^ 10 ≤ (QParam Ntilde : ℝ) := by
          calc (N : ℝ) ^ 10 = Real.exp (((10 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
                rw [Real.exp_nat_mul, Real.exp_log hNpos]
            _ = Real.exp (10 * Real.log (N : ℝ)) := by norm_num
            _ ≤ Real.exp ((SParam Ntilde : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ (QParam Ntilde : ℝ) := hprim_le
        have h100N_le : 100 * (N : ℝ) ≤ (N : ℝ) ^ 10 := by
          have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          have h9 : (100 : ℝ) ≤ (N : ℝ) ^ 9 := by
            calc (100 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
              _ ≤ (N : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hN2 9
          calc 100 * (N : ℝ) ≤ (N : ℝ) ^ 9 * (N : ℝ) := mul_le_mul_of_nonneg_right h9 hNpos.le
            _ = (N : ℝ) ^ 10 := by ring
        have : ((100 * m : ℕ) : ℝ) ≤ (QParam Ntilde : ℝ) := by
          have h1 : ((100 * m : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h100m_N
          linarith
        exact_mod_cast this
      exact hasUnitFractionSolution_two_scale hN10000 hNtilde_ge_100 hm6 h100m_N hNtilde_le_div
        hQtilde_dvd_Q h100m_Qtilde (hN0 Ntilde hNtilde_ge_N0) (hN0 N hN_ge_N0)
  -- Conclude the `IsBigO` bound: `‖N / D‖ ≤ 2 * 10^46 * ‖t N‖`.
  have h6 : Real.log (Real.log (Real.log (N : ℝ))) ^ (6 : ℝ) =
      Real.log (Real.log (Real.log (N : ℝ))) ^ (6 : ℕ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h6]
  have hD_eq : Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ^ 3 *
      Real.log (Real.log (Real.log (N : ℝ))) ^ 6 = D := rfl
  rw [hD_eq]
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / D),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t N))]
  have ht_ge : (N : ℝ) / (2 * 10 ^ 46 * D) ≤ (t N : ℝ) :=
    le_trans hT_ge_half (Nat.cast_le.mpr hT_le_t)
  have hmul : (N : ℝ) / D = 2 * 10 ^ 46 * ((N : ℝ) / (2 * 10 ^ 46 * D)) := by field_simp
  rw [hmul]
  exact mul_le_mul_of_nonneg_left ht_ge (by norm_num)

/-! ### Step 3: Final Theorem (`Erdos294.erdos_294`) -/

/--
Let $N\geq 1$ and let $t(N)$ be the least integer $t$ such that there is no solution to
$$1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$$
with $t=n_1<\cdots <n_k\leq N$. Estimate $t(N)$.

Solved by Liu and Sawhney [LiSa24, Theorem 1.6] (up to $(\log\log N)^{O(1)}$), who proved that
$$\frac{N}{(\log N)(\log\log N)^3(\log\log\log N)^{O(1)}}\ll t(N) \ll \frac{N}{\log N}.$$
The unspecified $O(1)$ exponent is the real number `K`.
-/
theorem erdos_294 :
    (∃ K : ℝ, (fun N : ℕ => (N : ℝ) / (Real.log N * Real.log (Real.log N) ^ 3 *
        Real.log (Real.log (Real.log N)) ^ K)) ≪ (fun N : ℕ => (t N : ℝ))) ∧
    ((fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N)) :=
  ⟨⟨6, erdos_294_lower⟩, erdos_294.variants.erdos_graham_upper⟩

end Erdos294
