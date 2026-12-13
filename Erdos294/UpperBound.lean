module

public import Erdos294.Defs
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Upper Bound for Erdős Problem #294 (`t(N) ≪ N / log N`)

Proves `Erdos294.erdos_294.variants.erdos_graham_upper`: for sufficiently large `N`,
taking a prime `p` in `(20 N / log N, 40 N / log N]` (by Bertrand's postulate),
there is no unit-fraction representation of `1` with least denominator `p` and all
denominators `≤ N`.
-/

@[expose] public section

open Filter Finset Real

local notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

namespace Erdos294

/-- If `p` is prime and `(k + 1) * Nat.lcmUpto k < p` where `N < p * (k + 1)`, then
there is no unit-fraction solution with least denominator `p` and upper bound `N`. -/
theorem not_hasUnitFractionSolution_of_prime_lcm {p k N : ℕ} (hp : p.Prime)
    (hNk : ∀ m : ℕ, p * m ≤ N → m ≤ k)
    (hlcm : (k + 1) * Nat.lcmUpto k < p) :
    ¬ HasUnitFractionSolution p N := by
  rintro ⟨s, hps, hall, hsum⟩
  let s1 : Finset ℕ := s.filter (fun n => p ∣ n ∧ n ≠ p)
  let s2 : Finset ℕ := s.filter (fun n => ¬ (p ∣ n))
  let L1 : ℕ := Nat.lcmUpto k
  let L2 : ℕ := ∏ n ∈ s2, n
  have hL1_pos : 0 < L1 := Nat.lcmUpto_pos k
  have hL2_not_dvd : ¬ (p ∣ L2) := by
    intro hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    obtain ⟨n, hn, hpn⟩ := hdvd
    exact (mem_filter.mp hn).2 hpn
  have hL2_pos : 0 < L2 := Finset.prod_pos fun n hn => by
    have := (hall n (mem_filter.mp hn).1).1
    exact lt_of_lt_of_le hp.pos this
  -- Every `n ∈ s1` has `n / p ∈ Icc 1 k`, hence `(n / p) ∣ L1`.
  have hs1_dvd : ∀ n ∈ s1, (n / p) ∣ L1 := by
    intro n hn
    have hmem : n ∈ s := (mem_filter.mp hn).1
    have hpdvd : p ∣ n := (mem_filter.mp hn).2.1
    have hne : n ≠ p := (mem_filter.mp hn).2.2
    have hge : p ≤ n := (hall n hmem).1
    have hle : n ≤ N := (hall n hmem).2
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
    have hq_pos : 1 ≤ n / p := by
      rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
      · rw [h0, mul_zero] at hmul; linarith [hp.pos]
      · exact hpos
    have hq_le : n / p ≤ k := hNk (n / p) (by rw [hmul]; exact hle)
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩)
  -- Partition `s` into `{p} ∪ s1 ∪ s2`.
  have hpart : s = insert p (s1 ∪ s2) := by
    ext n
    simp only [s1, s2, mem_insert, mem_union, mem_filter]
    constructor
    · intro hn
      by_cases hnp : n = p
      · left; exact hnp
      · right
        by_cases hpd : p ∣ n
        · left; exact ⟨hn, hpd, hnp⟩
        · right; exact ⟨hn, hpd⟩
    · rintro (rfl | ⟨hn, _⟩ | ⟨hn, _⟩)
      · exact hps
      · exact hn
      · exact hn
  have hp_not_mem : p ∉ s1 ∪ s2 := by
    simp [s1, s2]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    exact (mem_filter.mp hn2).2 (mem_filter.mp hn1).2.1
  -- Clear denominators in `ℚ` by multiplying `hsum` by `p * L1 * L2`.
  have hmul_sum :
      ((p * L1 * L2 : ℕ) : ℚ) * (∑ n ∈ s, (1 : ℚ) / n) = (p * L1 * L2 : ℕ) := by
    rw [hsum, mul_one]
  rw [hpart, Finset.sum_insert hp_not_mem, Finset.sum_union hdisj] at hmul_sum
  -- Compute each piece as a natural number cast to `ℚ`.
  have hterm_p : ((p * L1 * L2 : ℕ) : ℚ) * ((1 : ℚ) / p) = ((L1 * L2 : ℕ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp
  have hterm_s1 :
      ((p * L1 * L2 : ℕ) : ℚ) * (∑ n ∈ s1, (1 : ℚ) / n) =
        (((∑ n ∈ s1, L1 / (n / p)) * L2 : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hpdvd : p ∣ n := (mem_filter.mp hn).2.1
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
    have hq_pos : 0 < n / p := by
      have hge := (hall n (mem_filter.mp hn).1).1
      rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
      · rw [h0, mul_zero] at hmul; linarith [hp.pos]
      · exact hpos
    have hdvd : (n / p) ∣ L1 := hs1_dvd n hn
    have hcast_div : ((L1 / (n / p) : ℕ) : ℚ) * ((n / p : ℕ) : ℚ) = (L1 : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hcast_n : (n : ℚ) = (p : ℚ) * ((n / p : ℕ) : ℚ) := by exact_mod_cast hmul.symm
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq0 : ((n / p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [hcast_n]
    field_simp
    rw [← hcast_div]
    ring
  have hterm_s2 :
      ((p * L1 * L2 : ℕ) : ℚ) * (∑ n ∈ s2, (1 : ℚ) / n) =
        ((p * L1 * (∑ n ∈ s2, L2 / n) : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hndvd : n ∣ L2 := Finset.dvd_prod_of_mem _ hn
    have hn_pos : 0 < n := lt_of_lt_of_le hp.pos (hall n (mem_filter.mp hn).1).1
    have hcast_div : ((L2 / n : ℕ) : ℚ) * (n : ℚ) = (L2 : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hndvd
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp
    rw [← hcast_div]
    ring
  rw [mul_add, mul_add, hterm_p, hterm_s1, hterm_s2] at hmul_sum
  have hnat :
      (L1 + ∑ n ∈ s1, L1 / (n / p)) * L2 + p * L1 * (∑ n ∈ s2, L2 / n) = p * L1 * L2 := by
    have hq : (((L1 + ∑ n ∈ s1, L1 / (n / p)) * L2 + p * L1 * (∑ n ∈ s2, L2 / n) : ℕ) : ℚ) =
        ((p * L1 * L2 : ℕ) : ℚ) := by
      push_cast at hmul_sum ⊢
      linarith
    exact_mod_cast hq
  -- Hence `p ∣ (L1 + ∑ n ∈ s1, L1 / (n / p)) * L2`, so `p ∣ L1 + ∑ ...`.
  set M : ℕ := L1 + ∑ n ∈ s1, L1 / (n / p)
  have hp_dvd_ML2 : p ∣ M * L2 := by
    have hnat' : M * L2 + p * (L1 * ∑ n ∈ s2, L2 / n) = p * (L1 * L2) := by
      linarith [mul_assoc p L1 (∑ n ∈ s2, L2 / n), mul_assoc p L1 L2]
    have hle : L1 * (∑ n ∈ s2, L2 / n) ≤ L1 * L2 := by
      have : p * (L1 * (∑ n ∈ s2, L2 / n)) ≤ p * (L1 * L2) := by omega
      exact Nat.le_of_mul_le_mul_left this hp.pos
    refine ⟨L1 * L2 - L1 * (∑ n ∈ s2, L2 / n), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hp_dvd_M : p ∣ M := (hp.dvd_mul.mp hp_dvd_ML2).resolve_right hL2_not_dvd
  have hM_pos : 0 < M := lt_of_lt_of_le hL1_pos (Nat.le_add_right _ _)
  -- Bound `M ≤ (k + 1) * L1 < p`.
  have hs1_card : s1.card ≤ k := by
    have hsub : s1.image (fun n => n / p) ⊆ Finset.Icc 1 k := by
      intro q hq
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
      have hpdvd : p ∣ n := (mem_filter.mp hn).2.1
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      have hge := (hall n (mem_filter.mp hn).1).1
      have hle := (hall n (mem_filter.mp hn).1).2
      have hq_pos : 1 ≤ n / p := by
        rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
        · rw [h0, mul_zero] at hmul; linarith [hp.pos]
        · exact hpos
      exact mem_Icc.mpr ⟨hq_pos, hNk (n / p) (by rw [hmul]; exact hle)⟩
    have hinj : Set.InjOn (fun n => n / p) (s1 : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (mem_filter.mp ha).2.1
      have hb' := (mem_filter.mp hb).2.1
      calc a = p * (a / p) := (Nat.mul_div_cancel' ha').symm
        _ = p * (b / p) := congrArg (p * ·) hab
        _ = b := Nat.mul_div_cancel' hb'
    calc s1.card = (s1.image (fun n => n / p)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
      _ = k := by simp
  have hM_le : M ≤ (k + 1) * L1 := by
    have hsum_le : ∑ n ∈ s1, L1 / (n / p) ≤ s1.card * L1 := by
      calc ∑ n ∈ s1, L1 / (n / p) ≤ ∑ _n ∈ s1, L1 := Finset.sum_le_sum fun _ _ => Nat.div_le_self _ _
        _ = s1.card * L1 := by simp
    have h1 : s1.card * L1 ≤ k * L1 := Nat.mul_le_mul_right L1 hs1_card
    calc M = L1 + ∑ n ∈ s1, L1 / (n / p) := rfl
      _ ≤ L1 + k * L1 := by omega
      _ = (k + 1) * L1 := by ring
  have hM_lt_p : M < p := lt_of_le_of_lt hM_le hlcm
  exact absurd (Nat.le_of_dvd hM_pos hp_dvd_M) (not_le_of_gt hM_lt_p)

/-- Upper bound: `lcmUpto k ≤ exp (6 * k)` for all `k : ℕ`. -/
theorem lcmUpto_le_exp_six_mul (k : ℕ) : (Nat.lcmUpto k : ℝ) ≤ Real.exp (6 * (k : ℝ)) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto k : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos k)
  rw [← Real.log_le_iff_le_exp hpos, ← Chebyshev.psi_eq_log_lcmUpto]
  have hpsi : Chebyshev.psi (k : ℝ) ≤ (Real.log 4 + 4) * (k : ℝ) :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      exact hsq
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/--
Erdős and Graham [ErGr80, p. 35] could show that $t(N)\ll\frac{N}{\log N}$. They gave no proof;
one is in [LiSa24, Section 4].
-/
theorem erdos_294.variants.erdos_graham_upper :
    (fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨42, ?_⟩
  -- For sufficiently large `N`, `log N > 20` and `(log N)^2 * N^{3/10} < 20 * N`.
  have hlittle : (fun N : ℕ => (Real.log N) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 10)) =o[atTop]
      (fun N : ℕ => (N : ℝ)) := by
    have h1 : (fun x : ℝ => (Real.log x) ^ (2 : ℝ)) =o[atTop]
        (fun x : ℝ => x ^ ((7 : ℝ) / 10)) :=
      isLittleO_log_rpow_rpow_atTop 2 (by norm_num)
    have h2 := h1.comp_tendsto tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff] at h2 ⊢
    intro c hc
    filter_upwards [h2 hc, eventually_ge_atTop 2] with N hN hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    simp only [Function.comp_apply, Real.norm_eq_abs] at hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (Real.rpow_nonneg hlog_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hN
    have hrpow2 : (Real.log (N : ℝ)) ^ (2 : ℝ) = (Real.log (N : ℝ)) ^ (2 : ℕ) :=
      Real.rpow_natCast _ 2
    rw [hrpow2] at hN
    calc (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 10)
        ≤ (c * (N : ℝ) ^ ((7 : ℝ) / 10)) * (N : ℝ) ^ ((3 : ℝ) / 10) := by gcongr
      _ = c * ((N : ℝ) ^ ((7 : ℝ) / 10) * (N : ℝ) ^ ((3 : ℝ) / 10)) := by ring
      _ = c * (N : ℝ) ^ (((7 : ℝ) / 10) + ((3 : ℝ) / 10)) := by rw [← Real.rpow_add hNpos]
      _ = c * (N : ℝ) := by norm_num
  have hev_small : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 10) < 20 * (N : ℝ) := by
    rw [Asymptotics.isLittleO_iff] at hlittle
    filter_upwards [hlittle (show (0 : ℝ) < 10 by norm_num), eventually_ge_atTop 2] with N hN hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hN
    linarith
  have hev_log : ∀ᶠ N : ℕ in atTop, (20 : ℝ) < Real.log (N : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 20)
  have hev_Ndiv : ∀ᶠ N : ℕ in atTop, (20 : ℝ) < (N : ℝ) / Real.log (N : ℝ) := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x) := by
      simpa using isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)
    have h2 := h1.comp_tendsto tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff] at h2
    filter_upwards [h2 (show (0 : ℝ) < 1 / 40 by norm_num), hev_log, eventually_ge_atTop 2] with
        N hN hlog hN2
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs] at hN
    rw [abs_of_nonneg hlog_pos.le, abs_of_nonneg hNpos.le] at hN
    rw [lt_div_iff₀ hlog_pos]
    linarith
  filter_upwards [hev_small, hev_log, hev_Ndiv, eventually_ge_atTop 2] with N hsmall hlog hNdiv hN2
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set u : ℕ := ⌈20 * (N : ℝ) / Real.log (N : ℝ)⌉₊
  have hu_ge : 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (u : ℝ) := Nat.le_ceil _
  have hu_lt : (u : ℝ) < 20 * (N : ℝ) / Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu_pos : u ≠ 0 := by
    intro h0
    have : (u : ℝ) = 0 := by simp [h0]
    have : (0 : ℝ) < 20 * (N : ℝ) / Real.log (N : ℝ) := by positivity
    linarith
  obtain ⟨p, hp, hup, hp2u⟩ := Nat.exists_prime_lt_and_le_two_mul u hu_pos
  set k : ℕ := ⌊Real.log (N : ℝ) / 20⌋₊
  have hk_le : (k : ℝ) ≤ Real.log (N : ℝ) / 20 := Nat.floor_le (by positivity)
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    push_cast
    linarith
  have hNk : ∀ m : ℕ, p * m ≤ N → m ≤ k := by
    intro m hm
    apply Nat.le_floor
    have hp_real : 20 * (N : ℝ) / Real.log (N : ℝ) < (p : ℝ) := by
      have : (u : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hup
      linarith
    have hm_real : (p : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
    have hmul : (20 * (N : ℝ) / Real.log (N : ℝ)) * (m : ℝ) ≤ (N : ℝ) := by
      calc (20 * (N : ℝ) / Real.log (N : ℝ)) * (m : ℝ)
          ≤ (p : ℝ) * (m : ℝ) := by gcongr
        _ ≤ (N : ℝ) := hm_real
    have h20m : 20 * (m : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : 20 * (N : ℝ) * (m : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlog_pos] at hmul
        exact hmul
      nlinarith
    linarith
  have hlcm : (k + 1) * Nat.lcmUpto k < p := by
    have hreal : (((k + 1) * Nat.lcmUpto k : ℕ) : ℝ) < (p : ℝ) := by
      push_cast
      have hexp : (Nat.lcmUpto k : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 10) := by
        calc (Nat.lcmUpto k : ℝ) ≤ Real.exp (6 * (k : ℝ)) := lcmUpto_le_exp_six_mul k
          _ ≤ Real.exp (6 * (Real.log (N : ℝ) / 20)) := by gcongr
          _ = Real.exp (Real.log (N : ℝ) * ((3 : ℝ) / 10)) := by ring_nf
          _ = (N : ℝ) ^ ((3 : ℝ) / 10) := (Real.rpow_def_of_pos hNpos _).symm
      have hp_gt : 20 * (N : ℝ) / Real.log (N : ℝ) < (p : ℝ) := by
        have : (u : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hup
        linarith
      have hprod : ((k : ℝ) + 1) * (Nat.lcmUpto k : ℝ) ≤
          Real.log (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 10) := by
        have h1 : (k : ℝ) + 1 ≤ Real.log (N : ℝ) := by exact_mod_cast hk1_le
        have h2 : 0 ≤ (Nat.lcmUpto k : ℝ) := Nat.cast_nonneg _
        have h3 : 0 ≤ (k : ℝ) + 1 := by positivity
        nlinarith
      have hlt_div : Real.log (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 10) <
          20 * (N : ℝ) / Real.log (N : ℝ) := by
        rw [lt_div_iff₀ hlog_pos]
        nlinarith
      linarith
    exact_mod_cast hreal
  have ht_le : t N ≤ p :=
    t_le_of_not_hasUnitFractionSolution hp.pos (not_hasUnitFractionSolution_of_prime_lcm hp hNk hlcm)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  have ht_real : (t N : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr ht_le
  have hp_le : (p : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hp2u
  have hu_lt' : (u : ℝ) < 20 * ((N : ℝ) / Real.log (N : ℝ)) + 1 := by
    simpa [mul_div_assoc] using hu_lt
  linarith

end Erdos294
