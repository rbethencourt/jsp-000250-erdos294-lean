module

public import Erdos294.Defs
public import Erdos294.PrimeBounds
public import Erdos294.Fourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Minor Arc Estimates for Erdős Problem #294 (Liu–Sawhney Proposition 3.2)

For scale `N` and explicit parameters `(M, B, K, S, t, P₁)`:
1. `fourier_minor_decay`: `∏_{n ∈ A} ‖(1 - p) + p e(h/n)‖ ≤ (N ^ (10 * |Q_A \ D_h|))⁻¹`.
2. `exists_div_in_Ih`: eventually in `N`, for every `h : ℤ`, there exists `x : ℤ` with
   `2 * |x - h| < K` and `lcm(D_h) ∣ x`.
3. `minor_arc_upper_bound`: eventually in `N`, for every `p ∈ [1/10, 1/2]`, the sum of
   `‖∏_{n ∈ A} ((1 - p) + p e(h/n))‖` over minor arcs `h ∈ hRange Q` with `M < 2 * |h|`
   is at most `1 / 4`.
-/

@[expose] public section

open Filter Finset Real Complex

namespace Erdos294

/-! ### Centered residue modulo `n` -/

/-- Centered residue `h_n ∈ (-n/2, n/2]` with `n ∣ (h - h_n)`. -/
def centeredMod (h : ℤ) (n : ℕ) : ℤ :=
  let r := h % (n : ℤ)
  if 2 * r ≤ (n : ℤ) then r else r - (n : ℤ)

theorem centeredMod_dvd (h : ℤ) {n : ℕ} : (n : ℤ) ∣ h - centeredMod h n := by
  unfold centeredMod
  dsimp only
  split_ifs
  · exact ⟨h / (n : ℤ), by linarith [Int.mul_ediv_add_emod h (n : ℤ)]⟩
  · exact ⟨h / (n : ℤ) + 1, by linarith [Int.mul_ediv_add_emod h (n : ℤ)]⟩

theorem two_mul_abs_centeredMod_le (h : ℤ) {n : ℕ} (hn : 0 < n) :
    2 * |centeredMod h n| ≤ (n : ℤ) := by
  unfold centeredMod
  dsimp only
  have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hmod0 : 0 ≤ h % (n : ℤ) := Int.emod_nonneg h hn0.ne'
  have hmod_lt : h % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos h hn0
  split_ifs with hle
  · rw [abs_of_nonneg hmod0]; exact hle
  · rw [abs_of_neg (by omega)]; omega

theorem eChar_div_eq_centeredMod (h : ℤ) {n : ℕ} (hn : 0 < n) :
    eChar ((h : ℝ) / (n : ℝ)) = eChar ((centeredMod h n : ℝ) / (n : ℝ)) := by
  obtain ⟨k, hk⟩ := centeredMod_dvd h (n := n)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : (h : ℝ) / (n : ℝ) = (centeredMod h n : ℝ) / (n : ℝ) + (k : ℝ) := by
    have hk_r : (h : ℝ) - (centeredMod h n : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp
    linarith
  rw [heq, eChar_add, eChar_int, mul_one]

/-! ### Explicit scale parameters -/

/-- Lower endpoint `M(N) = ⌊N / 16⌋`. -/
def MParam (N : ℕ) : ℕ := N / 16

/-- Exponent cap `B(N) = ⌊1000 * log (log N)⌋` (so `Ω(n) ≤ 2 B(N)` on `A`). -/
noncomputable def BParam (N : ℕ) : ℕ := ⌊1000 * Real.log (Real.log (N : ℝ))⌋₊

/-- Frequency window parameter `K(N) = ⌊N / (10^8 * log N)⌋`. -/
noncomputable def KParam (N : ℕ) : ℕ := ⌊(N : ℝ) / (10 ^ 8 * Real.log (N : ℝ))⌋₊

/-- Smoothness threshold `S(N) = ⌊N / (10^39 * (log N)^3 * (log log N)^5)⌋`. -/
noncomputable def SParam (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / (10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5)⌋₊

/-- Bad-count threshold `t(N)` in the definition of `D_h`. -/
noncomputable def tParam (N : ℕ) : ℕ :=
  ⌈120 * ((N : ℝ) ^ 2 / (KParam N : ℝ) ^ 2) * (BParam N : ℝ) * Real.log (N : ℝ)⌉₊

/-- Averaging prime cutoff `P₁(N)` for selecting `p'`. -/
noncomputable def P1Param (N : ℕ) : ℕ :=
  ⌈160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) /
    Real.log (N : ℝ)⌉₊

/-- Good set `A(N) ⊆ [M(N), N]`. -/
noncomputable def AParam (N : ℕ) : Finset ℕ :=
  goodSet (MParam N) N (SParam N) (BParam N)

/-- Prime-power set `Q_A(N)`. -/
noncomputable def QSetParam (N : ℕ) : Finset ℕ :=
  QSet (SParam N) (BParam N)

/-- Common multiple `Q(N) = [Q_A(N)]`. -/
noncomputable def QParam (N : ℕ) : ℕ :=
  QVal (SParam N) (BParam N)

/-- Subset of `A(N)` divisible by `d`. -/
noncomputable def AMult (N d : ℕ) : Finset ℕ :=
  (AParam N).filter (fun n => d ∣ n)

/-- Elements of `A(N)` with small centered residue modulo `n`: `2 * |h_n| < K(N)`. -/
noncomputable def TSet (N : ℕ) (h : ℤ) : Finset ℕ :=
  (AParam N).filter (fun n => 2 * |centeredMod h n| < (KParam N : ℤ))

/-- Good prime powers `D_h ⊆ Q_A(N)` with fewer than `t(N)` multiples outside `TSet`. -/
noncomputable def DGood (N : ℕ) (h : ℤ) : Finset ℕ :=
  (QSetParam N).filter (fun q => (AMult N q \ TSet N h).card < tParam N)

/-! ### Step 1: Fourier decay bound in terms of `|Q_A \ D_h|` -/

theorem fourier_minor_decay {N : ℕ} {h : ℤ} {p : ℝ}
    (hN2 : 2 ≤ N) (hMpos : 1 ≤ MParam N) (hBpos : 1 ≤ BParam N) (hKpos : 1 ≤ KParam N)
    (hp_lo : (1 / 10 : ℝ) ≤ p) (hp_hi : p ≤ (1 / 2 : ℝ)) :
    ∏ n ∈ AParam N, ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ))‖ ≤
      ((N : ℝ) ^ (10 * (QSetParam N \ DGood N h).card))⁻¹ := by
  set A := AParam N
  set QA := QSetParam N
  set Dh := DGood N h
  set B := BParam N
  set K := KParam N
  set s := (QA \ Dh).card
  let f : ℕ → ℝ := fun n => ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ))‖
  have hf_nonneg : ∀ n, 0 ≤ f n := fun _ => norm_nonneg _
  have hf_le_one : ∀ n, f n ≤ 1 := by
    intro n
    dsimp only [f]
    calc ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ))‖
        ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * eChar ((h : ℝ) / (n : ℝ))‖ := norm_add_le _ _
      _ = |1 - p| + |p| * 1 := by
          rw [norm_mul, norm_eChar, Complex.norm_real, Complex.norm_real]
          simp [Real.norm_eq_abs]
      _ = (1 - p) + p := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), mul_one]
      _ = 1 := by ring
  -- For every `n ∈ A`, `|{q ∈ QA : q ∣ n}| ≤ 2 * B`, so `f n ^ (2 * B) ≤ ∏_{q ∈ QA, q ∣ n} f n`.
  have hpow_le_prod : (∏ n ∈ A, f n) ^ (2 * B) ≤ ∏ q ∈ QA, ∏ n ∈ AMult N q, f n := by
    rw [← Finset.prod_pow]
    have hswap : ∏ q ∈ QA, ∏ n ∈ AMult N q, f n =
        ∏ n ∈ A, ∏ _q ∈ QA.filter (fun q => q ∣ n), f n := by
      -- Both equal `∏ x ∈ (QA ×ˢ A).filter (fun x => x.1 ∣ x.2), f x.2`.
      have h1 : ∏ q ∈ QA, ∏ n ∈ AMult N q, f n =
          ∏ q ∈ QA, ∏ n ∈ A, if q ∣ n then f n else 1 := by
        refine Finset.prod_congr rfl fun q _ => ?_
        simp only [AMult, A, Finset.prod_filter]
      have h2 : ∏ n ∈ A, ∏ _q ∈ QA.filter (fun q => q ∣ n), f n =
          ∏ n ∈ A, ∏ q ∈ QA, if q ∣ n then f n else 1 := by
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [Finset.prod_filter]
      rw [h1, h2, Finset.prod_comm]
    rw [hswap]
    gcongr with n hn
    rw [Finset.prod_const]
    have hcard : (QA.filter (fun q => q ∣ n)).card ≤ 2 * B := by
      have hn' := (mem_filter.mp hn)
      have hn_ne : n ≠ 0 := by have := (mem_Icc.mp hn'.1).1; omega
      exact le_trans (card_QSet_dvd_le_bigOmega hn_ne) hn'.2.2.2
    exact pow_le_pow_of_le_one (hf_nonneg n) (hf_le_one n) hcard
  -- Restrict outer product to `QA \ Dh` and inner product to `AMult N q \ TSet N h`.
  have hdrop : ∏ q ∈ QA, ∏ n ∈ AMult N q, f n ≤
      ∏ q ∈ QA \ Dh, ∏ n ∈ AMult N q \ TSet N h, f n := by
    have hinner : ∀ q, ∏ n ∈ AMult N q, f n ≤ ∏ n ∈ AMult N q \ TSet N h, f n := by
      intro q
      have hsub : AMult N q \ TSet N h ⊆ AMult N q := Finset.sdiff_subset
      rw [← Finset.prod_sdiff hsub]
      have hle1 : ∏ n ∈ AMult N q \ (AMult N q \ TSet N h), f n ≤ 1 := by
        calc ∏ n ∈ AMult N q \ (AMult N q \ TSet N h), f n
            ≤ ∏ _n ∈ AMult N q \ (AMult N q \ TSet N h), (1 : ℝ) := by
              gcongr with n _; exact hf_le_one n
          _ = 1 := by simp
      have hnn : 0 ≤ ∏ n ∈ AMult N q \ TSet N h, f n :=
        Finset.prod_nonneg fun n _ => hf_nonneg n
      nlinarith
    have houter : ∏ q ∈ QA, ∏ n ∈ AMult N q, f n ≤ ∏ q ∈ QA \ Dh, ∏ n ∈ AMult N q, f n := by
      have hsub : QA \ Dh ⊆ QA := Finset.sdiff_subset
      rw [← Finset.prod_sdiff hsub]
      have hle1 : ∏ q ∈ QA \ (QA \ Dh), ∏ n ∈ AMult N q, f n ≤ 1 := by
        calc ∏ q ∈ QA \ (QA \ Dh), ∏ n ∈ AMult N q, f n
            ≤ ∏ _q ∈ QA \ (QA \ Dh), (1 : ℝ) := by
              gcongr with q _
              calc ∏ n ∈ AMult N q, f n ≤ ∏ _n ∈ AMult N q, (1 : ℝ) := by
                    gcongr with n _; exact hf_le_one n
                _ = 1 := by simp
          _ = 1 := by simp
      have hnn : 0 ≤ ∏ q ∈ QA \ Dh, ∏ n ∈ AMult N q, f n :=
        Finset.prod_nonneg fun q _ => Finset.prod_nonneg fun n _ => hf_nonneg n
      nlinarith
    let g1 : ℕ → ℝ := fun q => ∏ n ∈ AMult N q, f n
    let g2 : ℕ → ℝ := fun q => ∏ n ∈ AMult N q \ TSet N h, f n
    refine le_trans houter ?_
    change ∏ q ∈ QA \ Dh, g1 q ≤ ∏ q ∈ QA \ Dh, g2 q
    gcongr with q _
    exact hinner q
  -- On each `n ∈ AMult N q \ TSet N h`, `f n ≤ exp (- (1 / 6) * (K / N)^2)`.
  have hf_bad : ∀ q, ∀ n ∈ AMult N q \ TSet N h,
      f n ≤ Real.exp (-((1 / 6 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2)) := by
    intro q n hn
    have hmemA : n ∈ A := (mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
    have hnotT : n ∉ TSet N h := (Finset.mem_sdiff.mp hn).2
    have hIcc := mem_Icc.mp (mem_filter.mp hmemA).1
    have hn_pos : 0 < n := by omega
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hIcc.2
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hgeK : (K : ℤ) ≤ 2 * |centeredMod h n| := by
      by_contra hlt
      exact hnotT (mem_filter.mpr ⟨hmemA, by omega⟩)
    dsimp only [f]
    rw [eChar_div_eq_centeredMod h hn_pos]
    have hz_le : |(centeredMod h n : ℝ) / (n : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hn_pos_r, div_le_iff₀ hn_pos_r]
      have h2 := two_mul_abs_centeredMod_le h hn_pos
      have h2r : 2 * |(centeredMod h n : ℝ)| ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hbound := norm_bernFactor_le_exp (p := p) (z := (centeredMod h n : ℝ) / (n : ℝ))
      (by linarith) (by linarith) hz_le
    refine le_trans hbound (Real.exp_le_exp.mpr ?_)
    have hz_ge : (K : ℝ) / (2 * (N : ℝ)) ≤ |(centeredMod h n : ℝ) / (n : ℝ)| := by
      rw [abs_div, abs_of_pos hn_pos_r]
      have hgeK_r : (K : ℝ) ≤ 2 * |(centeredMod h n : ℝ)| := by exact_mod_cast hgeK
      have h1 : (K : ℝ) / (2 * (N : ℝ)) ≤ (K : ℝ) / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by positivity) (by linarith)
      have h2 : (K : ℝ) / (2 * (n : ℝ)) ≤ |(centeredMod h n : ℝ)| / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos_r]
        nlinarith
      linarith
    have hsq : ((K : ℝ) / (2 * (N : ℝ))) ^ 2 ≤ ((centeredMod h n : ℝ) / (n : ℝ)) ^ 2 := by
      rw [← sq_abs ((centeredMod h n : ℝ) / (n : ℝ))]
      exact pow_le_pow_left₀ (by positivity) hz_ge 2
    have hp1p : (9 / 100 : ℝ) ≤ p * (1 - p) := by nlinarith
    have hsq_eq : ((K : ℝ) / (2 * (N : ℝ))) ^ 2 = (1 / 4 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg ((K : ℝ) / (N : ℝ))]
  -- Combine for each `q ∈ QA \ Dh`: `|AMult N q \ TSet N h| ≥ tParam N`.
  have hprod_bad : ∏ q ∈ QA \ Dh, ∏ n ∈ AMult N q \ TSet N h, f n ≤
      (((N : ℝ) ^ (10 * s))⁻¹) ^ (2 * B) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hKpos_r : (0 : ℝ) < (K : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hinner : ∀ q ∈ QA \ Dh,
        ∏ n ∈ AMult N q \ TSet N h, f n ≤ Real.exp (-(20 * (B : ℝ) * Real.log (N : ℝ))) := by
      intro q hq
      have hqQA : q ∈ QA := (Finset.mem_sdiff.mp hq).1
      have hqnot : q ∉ Dh := (Finset.mem_sdiff.mp hq).2
      have hge_t : tParam N ≤ (AMult N q \ TSet N h).card := by
        by_contra hlt
        exact hqnot (mem_filter.mpr ⟨hqQA, by omega⟩)
      calc ∏ n ∈ AMult N q \ TSet N h, f n
          ≤ ∏ _n ∈ AMult N q \ TSet N h, Real.exp (-((1 / 6 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2)) := by
            gcongr with n hn
            exact hf_bad q n hn
        _ = Real.exp (-(((AMult N q \ TSet N h).card : ℝ) * ((1 / 6 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2))) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
            congr 1; ring
        _ ≤ Real.exp (-(20 * (B : ℝ) * Real.log (N : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have ht_ge : 120 * ((N : ℝ) ^ 2 / (K : ℝ) ^ 2) * (B : ℝ) * Real.log (N : ℝ) ≤
                ((AMult N q \ TSet N h).card : ℝ) :=
              le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hge_t)
            have hmul : (120 * ((N : ℝ) ^ 2 / (K : ℝ) ^ 2) * (B : ℝ) * Real.log (N : ℝ)) *
                ((1 / 6 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2) = 20 * (B : ℝ) * Real.log (N : ℝ) := by
              field_simp
              ring
            nlinarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2 by positivity]
    calc ∏ q ∈ QA \ Dh, ∏ n ∈ AMult N q \ TSet N h, f n
        ≤ ∏ _q ∈ QA \ Dh, Real.exp (-(20 * (B : ℝ) * Real.log (N : ℝ))) := by
          gcongr with q hq
          exact hinner q hq
      _ = Real.exp (-((s : ℝ) * (20 * (B : ℝ) * Real.log (N : ℝ)))) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
          congr 1; ring
      _ = (((N : ℝ) ^ (10 * s))⁻¹) ^ (2 * B) := by
          rw [inv_pow, ← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hNpos, ← Real.exp_neg]
          congr 1
          push_cast
          ring
  have hmain : (∏ n ∈ A, f n) ^ (2 * B) ≤ (((N : ℝ) ^ (10 * s))⁻¹) ^ (2 * B) :=
    le_trans (le_trans hpow_le_prod hdrop) hprod_bad
  have h2B_ne : 2 * B ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun n _ => hf_nonneg n) (by positivity) h2B_ne).mp hmain

/-! ### Step 2: Parameter asymptotic inequalities -/

private theorem eventually_log_pow_small (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ d ≤ c * (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop
  rw [Asymptotics.isLittleO_iff] at h1
  filter_upwards [h1 hc, eventually_ge_atTop 2] with N hN hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlog_nn _),
    abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hN
  rwa [Real.rpow_natCast] at hN

private theorem eventually_ll_pow_small (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (Real.log (Real.log (N : ℝ))) ^ d ≤ c * Real.log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hlog
  rw [Asymptotics.isLittleO_iff] at h1
  filter_upwards [h1 hc, hlog.eventually (eventually_ge_atTop 2)] with N hN hlog2
  have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
  simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hll_nn _),
    abs_of_nonneg (by linarith : 0 ≤ Real.log (N : ℝ))] at hN
  rwa [Real.rpow_natCast] at hN

private theorem eventually_K_bounds :
    ∀ᶠ N : ℕ in atTop,
      1000 ≤ KParam N ∧
      (N : ℝ) / (2 * 10 ^ 8 * Real.log (N : ℝ)) ≤ (KParam N : ℝ) ∧
      (KParam N : ℝ) ≤ (N : ℝ) / (10 ^ 8 * Real.log (N : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_pow_small 1 (1 / (4 * 10 ^ 11 : ℝ)) (by norm_num),
    hlog.eventually (eventually_ge_atTop 10), eventually_ge_atTop 10000] with N h1 hlog10 hN10
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hbig : (2000 : ℝ) ≤ (N : ℝ) / (10 ^ 8 * Real.log (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    rw [pow_one] at h1
    nlinarith
  have hK_le : (KParam N : ℝ) ≤ (N : ℝ) / (10 ^ 8 * Real.log (N : ℝ)) :=
    Nat.floor_le (by positivity)
  have hK_gt : (N : ℝ) / (10 ^ 8 * Real.log (N : ℝ)) - 1 < (KParam N : ℝ) :=
    Nat.sub_one_lt_floor _
  have hK_ge : (N : ℝ) / (2 * 10 ^ 8 * Real.log (N : ℝ)) ≤ (KParam N : ℝ) := by
    have hhalf : (N : ℝ) / (2 * 10 ^ 8 * Real.log (N : ℝ)) =
        (1 / 2 : ℝ) * ((N : ℝ) / (10 ^ 8 * Real.log (N : ℝ))) := by ring
    linarith
  have hK1000 : 1000 ≤ KParam N := by
    have : (1000 : ℝ) ≤ (KParam N : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hK1000, hK_ge, hK_le⟩

private theorem eventually_P1_bounds :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ 2 ≤ (P1Param N : ℝ) ∧
      (P1Param N : ℝ) ≤ 10 ^ 30 * (Real.log (N : ℝ)) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 5 ∧
      (P1Param N : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  filter_upwards [eventually_K_bounds, eventually_ll_pow_small 5 (1 / 10 ^ 30 : ℝ) (by norm_num),
    hlog.eventually (eventually_ge_atTop 1000), hll.eventually (eventually_ge_atTop 10)] with
      N ⟨hK1000, hKlo, hKhi⟩ hll5 hlog1 hll10
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hB_le : (BParam N : ℝ) ≤ 1000 * Real.log (Real.log (N : ℝ)) := Nat.floor_le (by positivity)
  have hB_ge : 999 * Real.log (Real.log (N : ℝ)) ≤ (BParam N : ℝ) := by
    dsimp only [BParam]
    linarith [Nat.sub_one_lt_floor (1000 * Real.log (Real.log (N : ℝ)))]
  have hKpos : (0 : ℝ) < (KParam N : ℝ) := by exact_mod_cast (by omega : 0 < KParam N)
  have hNK_le : (N : ℝ) / (KParam N : ℝ) ≤ 2 * 10 ^ 8 * Real.log (N : ℝ) := by
    rw [div_le_iff₀ hKpos]
    have := (div_le_iff₀ (by positivity : 0 < 2 * (10 : ℝ) ^ 8 * Real.log (N : ℝ))).mp hKlo
    linarith
  have hNK_ge : 10 ^ 8 * Real.log (N : ℝ) ≤ (N : ℝ) / (KParam N : ℝ) := by
    rw [le_div_iff₀ hKpos]
    have := (le_div_iff₀ (by positivity : 0 < (10 : ℝ) ^ 8 * Real.log (N : ℝ))).mp hKhi
    linarith
  have ht_le : (tParam N : ℝ) ≤ 5 * 10 ^ 21 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) := by
    have hceil : (tParam N : ℝ) < 120 * ((N : ℝ) ^ 2 / (KParam N : ℝ) ^ 2) * (BParam N : ℝ) *
        Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsq : (N : ℝ) ^ 2 / (KParam N : ℝ) ^ 2 ≤ (2 * 10 ^ 8 * Real.log (N : ℝ)) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hNK_le 2
    have hprod : 120 * ((N : ℝ) ^ 2 / (KParam N : ℝ) ^ 2) * (BParam N : ℝ) * Real.log (N : ℝ) ≤
        120 * (2 * 10 ^ 8 * Real.log (N : ℝ)) ^ 2 * (1000 * Real.log (Real.log (N : ℝ))) *
        Real.log (N : ℝ) := by gcongr
    have h1 : (1 : ℝ) ≤ 10 ^ 20 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) := by
      have h3 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
      have h10 : (1 : ℝ) ≤ 10 ^ 20 := by norm_num
      have h11 : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by linarith
      have := mul_le_mul h10 h3 (by norm_num) (by norm_num)
      have := mul_le_mul this h11 (by norm_num) (by positivity)
      linarith
    have hsimp : 120 * (2 * (10 : ℝ) ^ 8 * Real.log (N : ℝ)) ^ 2 *
        (1000 * Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) =
        48 * 10 ^ 20 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) := by ring
    have h50 : 48 * (10 : ℝ) ^ 20 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) +
        10 ^ 20 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) ≤
        5 * 10 ^ 21 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) := by
      have : 0 ≤ (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) := by positivity
      linarith
    linarith
  have ht_ge : 10 ^ 18 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) ≤ (tParam N : ℝ) := by
    have hceil : 120 * ((N : ℝ) ^ 2 / (KParam N : ℝ) ^ 2) * (BParam N : ℝ) * Real.log (N : ℝ) ≤
        (tParam N : ℝ) := Nat.le_ceil _
    have hsq : (10 ^ 8 * Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 / (KParam N : ℝ) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hNK_ge 2
    have hprod : 120 * (10 ^ 8 * Real.log (N : ℝ)) ^ 2 * (999 * Real.log (Real.log (N : ℝ))) *
        Real.log (N : ℝ) ≤
        120 * ((N : ℝ) ^ 2 / (KParam N : ℝ) ^ 2) * (BParam N : ℝ) * Real.log (N : ℝ) := by gcongr
    have hsimp : 120 * ((10 : ℝ) ^ 8 * Real.log (N : ℝ)) ^ 2 *
        (999 * Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) =
        119880 * 10 ^ 16 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) := by ring
    have hpos : 0 ≤ (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) := by positivity
    linarith
  have hP1_ge : (Real.log (N : ℝ)) ^ 2 ≤ (P1Param N : ℝ) := by
    have hceil : 160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) /
        Real.log (N : ℝ) ≤ (P1Param N : ℝ) := Nat.le_ceil _
    have hB1 : (1 : ℝ) ≤ (BParam N : ℝ) := by linarith
    have hll1 : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by linarith
    have hnum : (Real.log (N : ℝ)) ^ 3 ≤
        160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) := by
      have ht1 : (Real.log (N : ℝ)) ^ 3 ≤ (tParam N : ℝ) := by
        have : (Real.log (N : ℝ)) ^ 3 * 1 ≤ (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hll1 (by positivity)
        nlinarith
      have hB2 : (1 : ℝ) ≤ (BParam N : ℝ) ^ 2 := one_le_pow₀ hB1
      have hll2 : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := one_le_pow₀ hll1
      have h1 : (tParam N : ℝ) ≤ (BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
        calc (tParam N : ℝ) = 1 * (tParam N : ℝ) * 1 := by ring
          _ ≤ (BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 := by gcongr
      linarith
    have hdiv : (Real.log (N : ℝ)) ^ 2 ≤
        160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlog_pos]; nlinarith
    linarith
  have hP1_le : (P1Param N : ℝ) ≤ 10 ^ 30 * (Real.log (N : ℝ)) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 5 := by
    have hceil : (P1Param N : ℝ) <
        160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) /
        Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hB2 : (BParam N : ℝ) ^ 2 ≤ (1000 * Real.log (Real.log (N : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2
    have hnum : 160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) /
        Real.log (N : ℝ) ≤
        160 * ((1000 * Real.log (Real.log (N : ℝ))) ^ 2 *
          (5 * 10 ^ 21 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ))) *
          (Real.log (Real.log (N : ℝ))) ^ 2) / Real.log (N : ℝ) := by gcongr
    have hsimp : 160 * ((1000 * Real.log (Real.log (N : ℝ))) ^ 2 *
        (5 * 10 ^ 21 * (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ))) *
        (Real.log (Real.log (N : ℝ))) ^ 2) / Real.log (N : ℝ) =
        8 * 10 ^ 29 * (Real.log (N : ℝ)) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 5 := by
      field_simp; ring
    have h1 : (1 : ℝ) ≤ 10 ^ 29 * (Real.log (N : ℝ)) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 5 := by
      have ha : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
      have hb : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 5 := one_le_pow₀ (by linarith)
      have hc : (1 : ℝ) ≤ 10 ^ 29 := by norm_num
      have := mul_le_mul hc ha (by norm_num) (by norm_num)
      have := mul_le_mul this hb (by norm_num) (by positivity)
      linarith
    have hpos : 0 ≤ (Real.log (N : ℝ)) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 5 := by positivity
    linarith
  have hP1_le4 : (P1Param N : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
    have h1 : 10 ^ 30 * (Real.log (Real.log (N : ℝ))) ^ 5 ≤ Real.log (N : ℝ) := by linarith
    have h2 : (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
      nlinarith [pow_nonneg hlog_pos.le 3]
    calc (P1Param N : ℝ)
        ≤ (10 ^ 30 * (Real.log (Real.log (N : ℝ))) ^ 5) * (Real.log (N : ℝ)) ^ 2 := by linarith
      _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by gcongr
      _ = (Real.log (N : ℝ)) ^ 3 := by ring
      _ ≤ (Real.log (N : ℝ)) ^ 4 := h2
  exact ⟨hP1_ge, hP1_le, hP1_le4⟩

private theorem eventually_prod_gt_N :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) < (20 * Real.log (N : ℝ)) ^ (⌊10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))⌋₊) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  filter_upwards [hlog.eventually (eventually_ge_atTop 100), hll.eventually (eventually_ge_atTop 4),
    eventually_ll_pow_small 1 (1 : ℝ) (by norm_num), eventually_ge_atTop 2] with N hlog100 hll4 hll1 hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  set m : ℕ := ⌊10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))⌋₊
  have hm_ge : 5 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤ (m : ℝ) := by
    have h1 : 10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) - 1 < (m : ℝ) :=
      Nat.sub_one_lt_floor _
    have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
      rw [one_le_div hll_pos]; rw [pow_one] at hll1; linarith
    have h3 : 10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) -
        5 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) =
        5 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
    linarith
  have hlog20 : Real.log (Real.log (N : ℝ)) ≤ Real.log (20 * Real.log (N : ℝ)) :=
    Real.log_le_log hlog_pos (by linarith)
  have hlog_lt : Real.log (N : ℝ) < Real.log ((20 * Real.log (N : ℝ)) ^ m) := by
    rw [Real.log_pow]
    have h1 : 5 * Real.log (N : ℝ) ≤ (m : ℝ) * Real.log (Real.log (N : ℝ)) := by
      have := (div_le_iff₀ hll_pos).mp hm_ge
      linarith
    have h2 : (m : ℝ) * Real.log (Real.log (N : ℝ)) ≤ (m : ℝ) * Real.log (20 * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog20 (Nat.cast_nonneg m)
    linarith
  exact (Real.log_lt_log_iff hNpos (pow_pos (by positivity) m)).mp hlog_lt

private theorem eventually_avg_bound :
    ∀ᶠ N : ℕ in atTop,
      (2 * BParam N * tParam N : ℝ) ≤
        ((Nat.primeCounting (P1Param N) - 1 : ℕ) : ℝ) *
          (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  have hP1_tendsto : Tendsto P1Param atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hlog2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
    have hev : ∀ᶠ N : ℕ in atTop, b ≤ P1Param N := by
      filter_upwards [eventually_P1_bounds, hlog2.eventually (eventually_ge_atTop (b : ℝ))] with N hP1 hge
      have : (b : ℝ) ≤ (P1Param N : ℝ) := le_trans hge hP1.1
      exact_mod_cast this
    exact Filter.eventually_atTop.mp hev
  have hpi_P1 := hP1_tendsto.eventually eventually_primeCounting_ge
  filter_upwards [eventually_P1_bounds, hpi_P1, hlog.eventually (eventually_ge_atTop 1000),
    hll.eventually (eventually_ge_atTop 10)] with N ⟨hP1lo, _, hP1_4⟩ hpiP1 hlog1 hll10
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hP1pos : (0 : ℝ) < (P1Param N : ℝ) := lt_of_lt_of_le (by positivity) hP1lo
  have hlogP1_le : Real.log (P1Param N : ℝ) ≤ 4 * Real.log (Real.log (N : ℝ)) := by
    calc Real.log (P1Param N : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ 4) := Real.log_le_log hP1pos hP1_4
      _ = 4 * Real.log (Real.log (N : ℝ)) := by rw [Real.log_pow]; push_cast; ring
  have hlogP1_pos : 0 < Real.log (P1Param N : ℝ) := by
    have : (1 : ℝ) < (P1Param N : ℝ) := by
      have : (1 : ℝ) < (Real.log (N : ℝ)) ^ 2 := by nlinarith
      linarith
    exact Real.log_pos this
  have hpi_ge : (P1Param N : ℝ) / (8 * Real.log (Real.log (N : ℝ))) ≤ (Nat.primeCounting (P1Param N) : ℝ) := by
    calc (P1Param N : ℝ) / (8 * Real.log (Real.log (N : ℝ)))
        = (P1Param N : ℝ) / (2 * (4 * Real.log (Real.log (N : ℝ)))) := by ring
      _ ≤ (P1Param N : ℝ) / (2 * Real.log (P1Param N : ℝ)) :=
          div_le_div_of_nonneg_left hP1pos.le (by positivity) (by linarith)
      _ ≤ (Nat.primeCounting (P1Param N) : ℝ) := hpiP1
  have hpi_ge1 : 1 ≤ Nat.primeCounting (P1Param N) := by
    have h1 : (1 : ℝ) ≤ (P1Param N : ℝ) / (8 * Real.log (Real.log (N : ℝ))) := by
      rw [one_le_div (by positivity)]
      have : 8 * Real.log (Real.log (N : ℝ)) ≤ 8 * Real.log (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hlog_pos]
      nlinarith
    have : (1 : ℝ) ≤ (Nat.primeCounting (P1Param N) : ℝ) := by linarith
    exact_mod_cast this
  have hpi_sub : (P1Param N : ℝ) / (16 * Real.log (Real.log (N : ℝ))) ≤
      ((Nat.primeCounting (P1Param N) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpi_ge1, Nat.cast_one]
    have hbig : (2 : ℝ) ≤ (P1Param N : ℝ) / (16 * Real.log (Real.log (N : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      have : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hlog_pos]
      nlinarith
    have hhalf : (P1Param N : ℝ) / (8 * Real.log (Real.log (N : ℝ))) =
        2 * ((P1Param N : ℝ) / (16 * Real.log (Real.log (N : ℝ)))) := by ring
    linarith
  have hP1_def : 160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) /
      Real.log (N : ℝ) ≤ (P1Param N : ℝ) := Nat.le_ceil _
  have hBpos_r : (0 : ℝ) < (BParam N : ℝ) := by
    have : 999 * Real.log (Real.log (N : ℝ)) ≤ (BParam N : ℝ) := by
      dsimp only [BParam]
      linarith [Nat.sub_one_lt_floor (1000 * Real.log (Real.log (N : ℝ)))]
    linarith
  have hmul : ((P1Param N : ℝ) / (16 * Real.log (Real.log (N : ℝ)))) *
      (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ)))) ≥
      5 * (BParam N : ℝ) * (tParam N : ℝ) := by
    have hstep : (160 * ((BParam N : ℝ) ^ 2 * (tParam N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) /
        Real.log (N : ℝ)) / (16 * Real.log (Real.log (N : ℝ))) *
        (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ)))) =
        5 * (BParam N : ℝ) * (tParam N : ℝ) := by
      field_simp
      ring
    rw [← hstep]
    gcongr
  have h2le5 : (2 * BParam N * tParam N : ℝ) ≤ 5 * (BParam N : ℝ) * (tParam N : ℝ) := by
    have : 0 ≤ (BParam N : ℝ) * (tParam N : ℝ) := by positivity
    linarith
  have hstep2 : (P1Param N : ℝ) / (16 * Real.log (Real.log (N : ℝ))) *
      (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
      ((Nat.primeCounting (P1Param N) - 1 : ℕ) : ℝ) *
        (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
    gcongr
  linarith

/-- Bundles all asymptotic inequalities among `(M, B, K, S, t, P₁, primeBand)` needed for
the minor-arc divisibility argument. -/
theorem eventually_minor_params :
    ∀ᶠ N : ℕ in atTop,
      10000 ≤ N ∧
      1 ≤ MParam N ∧
      100 ≤ BParam N ∧
      1000 ≤ KParam N ∧
      10 ^ 17 ≤ SParam N ∧
      SParam N ≤ N ∧
      (N : ℝ) / (Real.log (N : ℝ)) ^ 5 ≤ (SParam N : ℝ) ∧
      200 * Real.log (N : ℝ) ≤ (SParam N : ℝ) ∧
      P1Param N ≤ SParam N ∧
      SParam N * P1Param N ≤ KParam N ∧
      1000 * KParam N ≤ SParam N * (SParam N / 8) ∧
      20000 * (KParam N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 2000 ∧
      (N : ℝ) ≤ 10 ^ 9 * (KParam N : ℝ) * Real.log (N : ℝ) ∧
      (2 * BParam N * tParam N : ℝ) ≤
        ((Nat.primeCounting (P1Param N) - 1 : ℕ) : ℝ) *
          (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      20 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤ ((primeBand N).card : ℝ) ∧
      (N : ℝ) < (20 * Real.log (N : ℝ)) ^ (⌊10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))⌋₊) ∧
      Real.log (Real.log (N : ℝ)) ≥ 10 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  filter_upwards [eventually_K_bounds, eventually_P1_bounds, eventually_avg_bound,
    eventually_card_primeBand_ge, eventually_prod_gt_N,
    eventually_log_pow_small 5 (1 / 10 ^ 20 : ℝ) (by norm_num),
    eventually_ll_pow_small 5 (1 / 10 ^ 40 : ℝ) (by norm_num),
    hlog.eventually (eventually_ge_atTop 1000),
    hll.eventually (eventually_ge_atTop 10),
    eventually_ge_atTop 10000] with
      N ⟨hK1000, hKlo, hKhi⟩ ⟨hP1lo, hP1hi, hP1_4⟩ havg hband hprodN hlog5 hll5 hlog1 hll10 hN10
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hS_le : (SParam N : ℝ) ≤
      (N : ℝ) / (10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5) :=
    Nat.floor_le (by positivity)
  have hS_gt : (N : ℝ) / (10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5) - 1 <
      (SParam N : ℝ) := Nat.sub_one_lt_floor _
  have hS_lo5 : (N : ℝ) / (Real.log (N : ℝ)) ^ 5 ≤ (SParam N : ℝ) := by
    have hdenom : 2 * 10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5 ≤
        (Real.log (N : ℝ)) ^ 5 := by
      have h1 : 10 ^ 40 * (Real.log (Real.log (N : ℝ))) ^ 5 ≤ Real.log (N : ℝ) := by linarith
      have h2 : (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (N : ℝ)) ^ 5 := by
        nlinarith [pow_nonneg hlog_pos.le 4]
      calc 2 * 10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5
          ≤ (10 ^ 40 * (Real.log (Real.log (N : ℝ))) ^ 5) * (Real.log (N : ℝ)) ^ 3 := by
            have : 0 ≤ (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5 := by positivity
            linarith
        _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by gcongr
        _ = (Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ (Real.log (N : ℝ)) ^ 5 := h2
    have hhalf : 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 5) ≤
        (N : ℝ) / (10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5) := by
      have heq : 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 5) = (N : ℝ) / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 5) := by
        ring
      rw [heq]
      exact div_le_div_of_nonneg_left hNpos.le (by positivity) (by linarith)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
      rw [one_le_div (pow_pos hlog_pos 5)]
      have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      linarith
    linarith
  have hS15 : 10 ^ 17 ≤ SParam N := by
    have h1 : (10 ^ 17 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
      rw [le_div_iff₀ (pow_pos hlog_pos 5)]
      have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      linarith
    have : ((10 ^ 17 : ℕ) : ℝ) ≤ (SParam N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hS_le_N : SParam N ≤ N := by
    have h1 : (SParam N : ℝ) ≤ (N : ℝ) := by
      calc (SParam N : ℝ)
          ≤ (N : ℝ) / (10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5) := hS_le
        _ ≤ (N : ℝ) / 1 := div_le_div_of_nonneg_left hNpos.le (by norm_num) (by
            have ha : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
            have hb : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 5 := one_le_pow₀ (by linarith)
            have hc : (1 : ℝ) ≤ 10 ^ 39 := by norm_num
            have := mul_le_mul hc ha (by norm_num) (by norm_num)
            have := mul_le_mul this hb (by norm_num) (by positivity)
            linarith)
        _ = (N : ℝ) := div_one _
    exact_mod_cast h1
  have hSP1_le_K : SParam N * P1Param N ≤ KParam N := by
    have hr : ((SParam N * P1Param N : ℕ) : ℝ) ≤ (KParam N : ℝ) := by
      push_cast
      calc (SParam N : ℝ) * (P1Param N : ℝ)
          ≤ ((N : ℝ) / (10 ^ 39 * (Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 5)) *
            (10 ^ 30 * (Real.log (N : ℝ)) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 5) := by gcongr
        _ = (N : ℝ) / (10 ^ 9 * Real.log (N : ℝ)) := by field_simp
        _ ≤ (N : ℝ) / (2 * 10 ^ 8 * Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_left hNpos.le (by positivity) (by linarith)
        _ ≤ (KParam N : ℝ) := hKlo
    exact_mod_cast hr
  have h1000K_le : 1000 * KParam N ≤ SParam N * (SParam N / 8) := by
    have hS_sq : 10000 * (N : ℝ) ≤ (SParam N : ℝ) ^ 2 := by
      have hN34 : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hS_ge : 10 ^ 20 * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (SParam N : ℝ) := by
        have h1 : 10 ^ 20 * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
          rw [le_div_iff₀ (pow_pos hlog_pos 5)]
          calc 10 ^ 20 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ)) ^ 5
              ≤ 10 ^ 20 * (N : ℝ) ^ ((3 : ℝ) / 4) * ((1 / 10 ^ 20 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
            _ = (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by ring
            _ = (N : ℝ) := hN34
        linarith
      have hN32 : (N : ℝ) ≤ ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
        calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (N : ℝ) ^ (((3 : ℝ) / 4) * (2 : ℕ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      calc 10000 * (N : ℝ)
          ≤ ((10 : ℝ) ^ 20) ^ 2 * ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 :=
            mul_le_mul (by norm_num) hN32 hNpos.le (by positivity)
        _ = (10 ^ 20 * (N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by ring
        _ ≤ (SParam N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hS_ge 2
    have hK_le_N : (KParam N : ℝ) ≤ (N : ℝ) := by
      calc (KParam N : ℝ) ≤ (N : ℝ) / (10 ^ 8 * Real.log (N : ℝ)) := hKhi
        _ ≤ (N : ℝ) / 1 := div_le_div_of_nonneg_left hNpos.le (by norm_num) (by linarith)
        _ = (N : ℝ) := div_one _
    have hSdiv : (SParam N : ℝ) / 9 ≤ ((SParam N / 8 : ℕ) : ℝ) := by
      have : SParam N ≤ 9 * (SParam N / 8) := by omega
      have : (SParam N : ℝ) ≤ 9 * ((SParam N / 8 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hr : ((1000 * KParam N : ℕ) : ℝ) ≤ ((SParam N * (SParam N / 8) : ℕ) : ℝ) := by
      push_cast
      calc (1000 : ℝ) * (KParam N : ℝ)
          ≤ 1000 * (N : ℝ) := by gcongr
        _ ≤ (SParam N : ℝ) ^ 2 / 9 := by linarith
        _ = (SParam N : ℝ) * ((SParam N : ℝ) / 9) := by ring
        _ ≤ (SParam N : ℝ) * ((SParam N / 8 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hSdiv (Nat.cast_nonneg _)
    exact_mod_cast hr
  have hB100 : 100 ≤ BParam N := by
    have : (100 : ℝ) ≤ (BParam N : ℝ) := by
      dsimp only [BParam]
      linarith [Nat.sub_one_lt_floor (1000 * Real.log (Real.log (N : ℝ)))]
    exact_mod_cast this
  have h20000 : 20000 * (KParam N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 2000 := by
    have h1 : (KParam N : ℝ) * (10 ^ 8 * Real.log (N : ℝ)) ≤ (N : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hKhi
    linarith
  have hN_le_K : (N : ℝ) ≤ 10 ^ 9 * (KParam N : ℝ) * Real.log (N : ℝ) := by
    have h1 : (N : ℝ) ≤ (KParam N : ℝ) * (2 * 10 ^ 8 * Real.log (N : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hKlo
    have : 0 ≤ (KParam N : ℝ) * Real.log (N : ℝ) := by positivity
    linarith
  have hlog4_le : (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 5)]
    have h45 : (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (N : ℝ)) ^ 5 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hN12 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
      calc (N : ℝ) ^ (((1 : ℝ) / 4) * (2 : ℕ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    calc (Real.log (N : ℝ)) ^ 4 * (Real.log (N : ℝ)) ^ 5
        ≤ (Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ 5 := by gcongr
      _ = ((Real.log (N : ℝ)) ^ 5) ^ 2 := by ring
      _ ≤ ((1 / 10 ^ 20 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) hlog5 2
      _ = (1 / 10 ^ 40 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      _ ≤ 1 * (N : ℝ) := mul_le_mul (by norm_num) hN12 (by positivity) (by norm_num)
      _ = (N : ℝ) := one_mul _
  have h200log_le_S : 200 * Real.log (N : ℝ) ≤ (SParam N : ℝ) := by
    have h1 : 200 * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h24 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hP1_le_S : P1Param N ≤ SParam N := by
    have : (P1Param N : ℝ) ≤ (SParam N : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hN10, by unfold MParam; omega, hB100, hK1000, hS15, hS_le_N, hS_lo5, h200log_le_S,
    hP1_le_S, hSP1_le_K, h1000K_le, h20000, hN_le_K, havg, hband, hprodN, hll10⟩

/-! ### Step 3: Divisibility lemma (`lcm(D_h) ∣ x` for some `x ∈ I_h`) -/

/-- Averaging argument: for `q ∈ D_h`, there exists a prime `p' ≤ P₁(N)` coprime to `q` with
`|A_{q p'} \ T_h| ≤ log N / (2 B(N) log log N)`. -/
theorem exists_good_pPrime {N : ℕ} {h : ℤ} {q : ℕ}
    (hq : q ∈ DGood N h)
    (hN2 : 2 ≤ N) (hMpos : 1 ≤ MParam N)
    (havg : (2 * BParam N * tParam N : ℝ) ≤
      ((Nat.primeCounting (P1Param N) - 1 : ℕ) : ℝ) *
        (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ))))) :
    ∃ p' : ℕ, p'.Prime ∧ p' ≤ P1Param N ∧ Nat.Coprime p' q ∧
      ((AMult N (q * p') \ TSet N h).card : ℝ) ≤
        Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ))) := by
  set B := BParam N
  set P1 := P1Param N
  set S_bad := AMult N q \ TSet N h
  have hqQA : q ∈ QSetParam N := (mem_filter.mp hq).1
  have hSbad_lt : S_bad.card < tParam N := (mem_filter.mp hq).2
  have hq_pp : IsPrimePow q := (mem_filter.mp hqQA).2.1
  rcases (isPrimePow_nat_iff q).mp hq_pp with ⟨p0, a0, hp0, ha0, hq_eq⟩
  let primesP1 := (Finset.Icc 1 P1).filter (fun p' => p'.Prime ∧ p' ≠ p0)
  have hprimes_card : Nat.primeCounting P1 - 1 ≤ primesP1.card := by
    have hsub : (Finset.range (P1 + 1)).filter Nat.Prime ⊆ insert p0 primesP1 := by
      intro p hp
      simp only [mem_filter, mem_range, mem_insert, primesP1, mem_Icc] at hp ⊢
      by_cases hpeq : p = p0
      · left; exact hpeq
      · right; exact ⟨⟨hp.2.one_le, by omega⟩, hp.2, hpeq⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le p0 primesP1
    have hcnt : Nat.primeCounting P1 = ((Finset.range (P1 + 1)).filter Nat.Prime).card := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    omega
  have hprimes_ne : primesP1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard0 : primesP1.card = 0 := by simp [hemp]
    have hpi1 : Nat.primeCounting P1 - 1 = 0 := by omega
    rw [hpi1, Nat.cast_zero, zero_mul] at havg
    have hmax : maxExp q ≤ B := (mem_filter.mp hqQA).2.2
    have ha_eq : maxExp q = a0 := by rw [← hq_eq, maxExp_prime_pow hp0 ha0.ne']
    have hBpos : 1 ≤ B := by omega
    have htpos : 1 ≤ tParam N := by omega
    have hpos : (0 : ℝ) < (2 * B * tParam N : ℝ) := by positivity
    linarith
  -- Double counting: `∑_{p' ∈ primesP1} |AMult N (q * p') \ TSet N h| ≤ 2 * B * |S_bad|`.
  have hdouble : ∑ p' ∈ primesP1, (AMult N (q * p') \ TSet N h).card ≤ 2 * B * S_bad.card := by
    have hrew : ∀ p' ∈ primesP1,
        (AMult N (q * p') \ TSet N h).card = ∑ n ∈ S_bad, if p' ∣ n then 1 else 0 := by
      intro p' hp'
      have hp'_pr : p'.Prime := (mem_filter.mp hp').2.1
      have hp'_ne : p' ≠ p0 := (mem_filter.mp hp').2.2
      have hcop : Nat.Coprime q p' := by
        rw [← hq_eq]
        exact ((Nat.coprime_primes hp0 hp'_pr).mpr hp'_ne.symm).pow_left a0
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext n
      simp only [S_bad, AMult, Finset.mem_sdiff, mem_filter]
      constructor
      · rintro ⟨⟨hnA, hqpdvd⟩, hnT⟩
        exact ⟨⟨⟨hnA, dvd_trans (dvd_mul_right q p') hqpdvd⟩, hnT⟩,
               dvd_trans (dvd_mul_left p' q) hqpdvd⟩
      · rintro ⟨⟨⟨hnA, hqdvd⟩, hnT⟩, hp'dvd⟩
        exact ⟨⟨hnA, hcop.mul_dvd_of_dvd_of_dvd hqdvd hp'dvd⟩, hnT⟩
    calc ∑ p' ∈ primesP1, (AMult N (q * p') \ TSet N h).card
        = ∑ p' ∈ primesP1, ∑ n ∈ S_bad, if p' ∣ n then 1 else 0 := Finset.sum_congr rfl hrew
      _ = ∑ n ∈ S_bad, ∑ p' ∈ primesP1, if p' ∣ n then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _n ∈ S_bad, (2 * B) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          have hnA : n ∈ AParam N := (mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
          have hn_ne : n ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hnA).1).1; omega
          have hsub : primesP1.filter (fun p' => p' ∣ n) ⊆ n.primeFactors := by
            intro p' hp'
            have h1 := mem_filter.mp hp'
            exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h1.1).2.1, h1.2, hn_ne⟩
          calc (primesP1.filter (fun p' => p' ∣ n)).card
              ≤ n.primeFactors.card := Finset.card_le_card hsub
            _ ≤ bigOmega n := card_primeFactors_le_bigOmega n
            _ ≤ 2 * B := (mem_filter.mp hnA).2.2.2
      _ = S_bad.card * (2 * B) := by simp
      _ = 2 * B * S_bad.card := by ring
  -- Pick `p' ∈ primesP1` minimizing `(AMult N (q * p') \ TSet N h).card`.
  obtain ⟨p', hp'_mem, hp'_min⟩ := Finset.exists_min_image primesP1
    (fun p' => (AMult N (q * p') \ TSet N h).card) hprimes_ne
  have hp'_pr : p'.Prime := (mem_filter.mp hp'_mem).2.1
  have hp'_le : p' ≤ P1 := (mem_Icc.mp (mem_filter.mp hp'_mem).1).2
  have hp'_ne : p' ≠ p0 := (mem_filter.mp hp'_mem).2.2
  have hcop : Nat.Coprime p' q := by
    rw [← hq_eq]
    exact ((Nat.coprime_primes hp'_pr hp0).mpr hp'_ne).pow_right a0
  refine ⟨p', hp'_pr, hp'_le, hcop, ?_⟩
  have hmin_sum : primesP1.card * (AMult N (q * p') \ TSet N h).card ≤ 2 * B * S_bad.card := by
    calc primesP1.card * (AMult N (q * p') \ TSet N h).card
        = ∑ _x ∈ primesP1, (AMult N (q * p') \ TSet N h).card := by simp
      _ ≤ ∑ x ∈ primesP1, (AMult N (q * x) \ TSet N h).card := Finset.sum_le_sum hp'_min
      _ ≤ 2 * B * S_bad.card := hdouble
  have hmin_r : (primesP1.card : ℝ) * ((AMult N (q * p') \ TSet N h).card : ℝ) ≤
      (2 * B * tParam N : ℝ) := by
    have h1 : primesP1.card * (AMult N (q * p') \ TSet N h).card ≤ 2 * B * tParam N :=
      le_trans hmin_sum (Nat.mul_le_mul_left (2 * B) hSbad_lt.le)
    exact_mod_cast h1
  have hcard_pos : (0 : ℝ) < (primesP1.card : ℝ) := Nat.cast_pos.mpr hprimes_ne.card_pos
  have hcard_ge : ((Nat.primeCounting P1 - 1 : ℕ) : ℝ) ≤ (primesP1.card : ℝ) :=
    Nat.cast_le.mpr hprimes_card
  have hrhs_nn : 0 ≤ Real.log (N : ℝ) / (2 * (B : ℝ) * Real.log (Real.log (N : ℝ))) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    by_cases hll0 : Real.log (Real.log (N : ℝ)) ≤ 0
    · -- Actually `havg` forces `rhs ≥ 0` if `pi - 1 > 0`! Even simpler: take `hll ≥ 10` as hypothesis?
      -- Wait: if `N ≥ 2` and `havg` holds with `pi - 1 ≥ 1` and `2*B*t > 0`, `rhs ≥ 0` automatically!
      have hmax : maxExp q ≤ B := (mem_filter.mp hqQA).2.2
      have ha_eq : maxExp q = a0 := by rw [← hq_eq, maxExp_prime_pow hp0 ha0.ne']
      have hBpos : 1 ≤ B := by omega
      have htpos : 1 ≤ tParam N := by omega
      have hpos : (0 : ℝ) < (2 * B * tParam N : ℝ) := by positivity
      have hpi_pos : (0 : ℝ) < ((Nat.primeCounting P1 - 1 : ℕ) : ℝ) := by
        by_contra h0
        push Not at h0
        have heq0 : ((Nat.primeCounting P1 - 1 : ℕ) : ℝ) = 0 :=
          le_antisymm h0 (Nat.cast_nonneg _)
        rw [heq0, zero_mul] at havg
        linarith
      nlinarith
    · push Not at hll0; positivity
  nlinarith

/-- Finding `r` (product of 1 or 2 distinct primes `≤ S`, coprime to `q * p'`) with
`2 * K ≤ q * p' * r ≤ 100 * K`. -/
theorem exists_r_multiplier {K S q p' : ℕ}
    (hK : 1000 ≤ K) (hS : 100 ≤ S) (hq : IsPrimePow q) (hp' : p'.Prime)
    (hqp'_le : q * p' ≤ K) (h1000K : 1000 * K ≤ S * (S / 8)) :
    ∃ r : ℕ, 2 * K ≤ q * p' * r ∧ q * p' * r ≤ 100 * K ∧
      Nat.Coprime r (q * p') ∧ IsSmooth S r ∧ maxExp r ≤ 1 ∧ bigOmega r ≤ 2 ∧
      r.primeFactors.card ≤ 2 ∧ 0 < r := by
  have hq_pos : 0 < q := hq.pos
  have hqp'_pos : 0 < q * p' := Nat.mul_pos hq_pos hp'.pos
  have hbad_card : (q * p').primeFactors.card ≤ 2 := by
    rcases (isPrimePow_nat_iff q).mp hq with ⟨p0, a0, hp0, ha0, rfl⟩
    have hsub : (p0 ^ a0 * p').primeFactors ⊆ {p0, p'} := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rw [mem_insert, mem_singleton]
      rcases hp_pr.dvd_mul.mp hdvd with h1 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hp_pr hp0).mp (hp_pr.dvd_of_dvd_pow h1)
      · right; exact (Nat.prime_dvd_prime_iff_eq hp_pr hp').mp h2
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  by_cases hcase : 24 * K ≤ S * (q * p')
  · -- Subcase 1: single prime `r` in `(L, 8 * L]` where `L = 2 * K / (q * p') + 1`.
    set L : ℕ := 2 * K / (q * p') + 1
    have hL_ge : 2 ≤ L := by
      have : 2 ≤ 2 * K / (q * p') := (Nat.le_div_iff_mul_le hqp'_pos).mpr (by omega)
      omega
    obtain ⟨r, hr_pr, hr_gt, hr_le, hr_not⟩ :=
      exists_prime_in_interval_not_mem (L := L) (k := 2) (by omega) (q * p').primeFactors hbad_card
    have hcop : Nat.Coprime r (q * p') := by
      rw [hr_pr.coprime_iff_not_dvd]
      intro hdvd
      exact hr_not (Nat.mem_primeFactors.mpr ⟨hr_pr, hdvd, hqp'_pos.ne'⟩)
    have hlo : 2 * K ≤ q * p' * r := by
      have h1 : 2 * K < q * p' * L := by
        have := Nat.lt_div_mul_add (a := 2 * K) hqp'_pos
        dsimp only [L]
        nlinarith
      exact le_of_lt (lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hr_gt.le))
    have hhi : q * p' * r ≤ 24 * K := by
      have h8 : r ≤ 8 * L := by simpa using hr_le
      have hdiv : q * p' * (2 * K / (q * p')) ≤ 2 * K := by
        rw [mul_comm]; exact Nat.div_mul_le_self (2 * K) (q * p')
      have : q * p' * L ≤ 3 * K := by dsimp only [L]; nlinarith
      nlinarith
    have hr_le_S : r ≤ S := by
      have : r * (q * p') ≤ S * (q * p') := by linarith [mul_comm r (q * p')]
      exact Nat.le_of_mul_le_mul_right this hqp'_pos
    refine ⟨r, hlo, by omega, hcop, ?_, by rw [maxExp_prime hr_pr], by rw [bigOmega_prime hr_pr]; omega,
      by rw [hr_pr.primeFactors]; simp, hr_pr.pos⟩
    intro p hp
    rw [hr_pr.primeFactors, mem_singleton] at hp
    rw [hp, hr_pr.factorization_self, pow_one]
    exact hr_le_S
  · -- Subcase 2: pick `r1 ∈ (S / 8, S]`, then if needed `r2 ∈ (L2, 16 * L2]`.
    push Not at hcase
    set L1 : ℕ := S / 8
    have hL1_pos : 1 ≤ L1 := by omega
    obtain ⟨r1, hr1_pr, hr1_gt, hr1_le, hr1_not⟩ :=
      exists_prime_in_interval_not_mem (L := L1) (k := 2) hL1_pos (q * p').primeFactors hbad_card
    have h1 : r1 ≤ 8 * L1 := by simpa using hr1_le
    have h2 : 8 * (S / 8) ≤ S := Nat.mul_div_le S 8
    have hr1_le_S : r1 ≤ S := by omega
    have hcop1 : Nat.Coprime r1 (q * p') := by
      rw [hr1_pr.coprime_iff_not_dvd]
      intro hdvd
      exact hr1_not (Nat.mem_primeFactors.mpr ⟨hr1_pr, hdvd, hqp'_pos.ne'⟩)
    by_cases h1ge : 2 * K ≤ q * p' * r1
    · have hhi1 : q * p' * r1 ≤ 100 * K := by
        have : q * p' * r1 ≤ q * p' * S := Nat.mul_le_mul_left _ hr1_le_S
        linarith [mul_comm S (q * p')]
      refine ⟨r1, h1ge, hhi1, hcop1, ?_, by rw [maxExp_prime hr1_pr], by rw [bigOmega_prime hr1_pr]; omega,
        by rw [hr1_pr.primeFactors]; simp, hr1_pr.pos⟩
      intro p hp
      rw [hr1_pr.primeFactors, mem_singleton] at hp
      rw [hp, hr1_pr.factorization_self, pow_one]
      exact hr1_le_S
    · push Not at h1ge
      set D1 : ℕ := q * p' * r1
      have hD1_pos : 0 < D1 := Nat.mul_pos hqp'_pos hr1_pr.pos
      have hbad2_card : D1.primeFactors.card ≤ 3 := by
        have hsub : D1.primeFactors ⊆ insert r1 (q * p').primeFactors := by
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          rw [mem_insert]
          rcases hp_pr.dvd_mul.mp hdvd with h1 | h2
          · right; exact Nat.mem_primeFactors.mpr ⟨hp_pr, h1, hqp'_pos.ne'⟩
          · left; exact (Nat.prime_dvd_prime_iff_eq hp_pr hr1_pr).mp h2
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by omega))
      set L2 : ℕ := 2 * K / D1 + 1
      obtain ⟨r2, hr2_pr, hr2_gt, hr2_le, hr2_not⟩ :=
        exists_prime_in_interval_not_mem (L := L2) (k := 3) (Nat.succ_pos _) D1.primeFactors hbad2_card
      have hcop2_D1 : Nat.Coprime r2 D1 := by
        rw [hr2_pr.coprime_iff_not_dvd]
        intro hdvd
        exact hr2_not (Nat.mem_primeFactors.mpr ⟨hr2_pr, hdvd, hD1_pos.ne'⟩)
      have hcop2_qp' : Nat.Coprime r2 (q * p') := hcop2_D1.coprime_dvd_right (dvd_mul_right _ _)
      have hr2_ne_r1 : r2 ≠ r1 := by
        intro heq
        have hdvd : r2 ∣ D1 := by rw [heq]; exact dvd_mul_left r1 (q * p')
        exact hr2_not (Nat.mem_primeFactors.mpr ⟨hr2_pr, hdvd, hD1_pos.ne'⟩)
      have hlo2 : 2 * K ≤ q * p' * (r1 * r2) := by
        have h1 : 2 * K < D1 * L2 := by
          have := Nat.lt_div_mul_add (a := 2 * K) hD1_pos
          dsimp only [L2]; nlinarith
        have h2 : D1 * L2 ≤ D1 * r2 := Nat.mul_le_mul_left D1 hr2_gt.le
        have hassoc : q * p' * (r1 * r2) = D1 * r2 := by dsimp only [D1]; ring
        omega
      have hhi2 : q * p' * (r1 * r2) ≤ 100 * K := by
        have h16 : r2 ≤ 16 * L2 := by simpa using hr2_le
        have hdiv : D1 * (2 * K / D1) ≤ 2 * K := by
          rw [mul_comm]; exact Nat.div_mul_le_self (2 * K) D1
        have hDL2 : D1 * L2 ≤ 4 * K := by dsimp only [L2]; nlinarith
        have hDr2 : D1 * r2 ≤ 64 * K := by nlinarith
        have hassoc : q * p' * (r1 * r2) = D1 * r2 := by dsimp only [D1]; ring
        omega
      have hr2_le_S : r2 ≤ S := by
        have hD1_ge : S / 8 ≤ D1 := by
          have hqp1 : 1 ≤ q * p' := hqp'_pos
          have : S / 8 ≤ r1 := hr1_gt.le
          dsimp only [D1]; nlinarith
        have h1 : r2 * (S / 8) ≤ 100 * K := by
          have h2 : r2 * (S / 8) ≤ r2 * D1 := Nat.mul_le_mul_left r2 hD1_ge
          have hassoc : r2 * D1 = q * p' * (r1 * r2) := by dsimp only [D1]; ring
          omega
        have h3 : r2 * (S / 8) ≤ S * (S / 8) :=
          le_trans h1 (le_trans (by omega : 100 * K ≤ 1000 * K) h1000K)
        exact Nat.le_of_mul_le_mul_right h3 hL1_pos
      have hr1r2_smooth : IsSmooth S (r1 * r2) := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        rcases hp_pr.dvd_mul.mp hdvd with h1 | h2
        · have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hr1_pr).mp h1
          rw [heq, Nat.factorization_mul hr1_pr.ne_zero hr2_pr.ne_zero, Finsupp.add_apply,
              hr1_pr.factorization_self, hr2_pr.factorization, Finsupp.single_eq_of_ne hr2_ne_r1.symm]
          simpa using hr1_le_S
        · have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hr2_pr).mp h2
          rw [heq, Nat.factorization_mul hr1_pr.ne_zero hr2_pr.ne_zero, Finsupp.add_apply,
              hr2_pr.factorization_self, hr1_pr.factorization, Finsupp.single_eq_of_ne hr2_ne_r1]
          simpa using hr2_le_S
      have hr1r2_max : maxExp (r1 * r2) ≤ 1 := by
        unfold maxExp
        rw [Finset.sup_le_iff]
        intro p hp
        have hpf : p ∈ (r1 * r2).primeFactors := by rwa [← Nat.support_factorization]
        have hp_pr := Nat.prime_of_mem_primeFactors hpf
        rcases hp_pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hpf) with h1 | h2
        · have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hr1_pr).mp h1
          simp [heq, Nat.factorization_mul hr1_pr.ne_zero hr2_pr.ne_zero,
            hr1_pr.factorization_self, hr2_pr.factorization, hr2_ne_r1.symm]
        · have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hr2_pr).mp h2
          simp [heq, Nat.factorization_mul hr1_pr.ne_zero hr2_pr.ne_zero,
            hr2_pr.factorization_self, hr1_pr.factorization, hr2_ne_r1]
      have hr1r2_omega : bigOmega (r1 * r2) ≤ 2 := by
        rw [bigOmega_mul hr1_pr.ne_zero hr2_pr.ne_zero, bigOmega_prime hr1_pr, bigOmega_prime hr2_pr]
      refine ⟨r1 * r2, hlo2, hhi2, hcop1.mul_left hcop2_qp', hr1r2_smooth, hr1r2_max, hr1r2_omega,
        le_trans (card_primeFactors_le_bigOmega _) hr1r2_omega, Nat.mul_pos hr1_pr.pos hr2_pr.pos⟩

/-- Given `q ∈ QSetParam N`, prime `p'`, multiplier `r`, and `p ∈ primeBand N` with
`D = q * p' * r * p` satisfying `2000 * D ≤ N` and `N ≤ 10^8 * D`, there exists `n ∈ AParam N`
divisible by `D`. -/
theorem exists_multiple_in_AParam {N q p' r p : ℕ}
    (hB : 100 ≤ BParam N) (hS17 : 10 ^ 17 ≤ SParam N)
    (hq : q ∈ QSetParam N) (hp' : p'.Prime) (hp'_le : p' ≤ SParam N)
    (hcop_p'q : Nat.Coprime p' q)
    (hr_pos : 0 < r) (hcop_r : Nat.Coprime r (q * p'))
    (hr_smooth : IsSmooth (SParam N) r) (hr_max : maxExp r ≤ 1) (hr_omega : bigOmega r ≤ 2)
    (hp : p.Prime) (hp_le : p ≤ SParam N) (hcop_p : Nat.Coprime p (q * p' * r))
    (hD_hi : 2000 * (q * p' * r * p) ≤ N)
    (hD_lo : N ≤ 10 ^ 8 * (q * p' * r * p)) :
    ∃ n ∈ AParam N, q * p' * r * p ∣ n := by
  set D := q * p' * r * p
  have hq_pp : IsPrimePow q := (mem_filter.mp hq).2.1
  have hq_le_S : q ≤ SParam N := (mem_Icc.mp (mem_filter.mp hq).1).2
  have hq_max : maxExp q ≤ BParam N := (mem_filter.mp hq).2.2
  rcases (isPrimePow_nat_iff q).mp hq_pp with ⟨p0, a0, hp0, ha0, hq_eq⟩
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq_pp.pos hp'.pos) hr_pos) hp.pos
  set Lm : ℕ := N / (4 * D)
  have hLm_ge : 500 ≤ Lm := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * D)).mpr (by omega)
  obtain ⟨m0, hm0_pr, hm0_gt, hm0_le, hm0_not⟩ :=
    exists_prime_in_interval_not_mem (L := Lm) (k := 1) (by omega) ({p0} : Finset ℕ) (by simp)
  have hm0_ne_p0 : m0 ≠ p0 := by simpa using hm0_not
  have hcop_m0q : Nat.Coprime m0 q := by
    rw [← hq_eq]
    exact ((Nat.coprime_primes hm0_pr hp0).mpr hm0_ne_p0).pow_right a0
  have hm0_le4 : m0 ≤ 4 * Lm := by simpa using hm0_le
  set n := D * m0
  have hn_le_N : n ≤ N := by
    calc D * m0 ≤ D * (4 * (N / (4 * D))) := Nat.mul_le_mul_left D hm0_le4
      _ = (4 * D) * (N / (4 * D)) := by ring
      _ ≤ N := Nat.mul_div_le N (4 * D)
  have hn_ge_M : MParam N ≤ n := by
    have h4 : N < 4 * (D * m0) := by
      have hlt : N < (N / (4 * D)) * (4 * D) + 4 * D := Nat.lt_div_mul_add (by omega)
      have : (N / (4 * D) + 1) ≤ m0 := hm0_gt
      nlinarith
    unfold MParam
    omega
  have hm0_le_1e8 : m0 ≤ 10 ^ 8 := by
    have h1 : D * m0 ≤ 10 ^ 8 * D := le_trans hn_le_N hD_lo
    exact Nat.le_of_mul_le_mul_left (by linarith [mul_comm (10 ^ 8) D]) hD_pos
  have hm0_sq_le_S : m0 ^ 2 ≤ SParam N := by
    have : m0 ^ 2 ≤ (10 ^ 8) ^ 2 := by nlinarith
    omega
  -- Compute `n.factorization` at every prime `ℓ ∈ n.primeFactors`:
  -- `n = q * (p' * r * p) * m0`, where `q, p', r, p` are pairwise coprime and `m0` is coprime to `q`.
  have hcop_r_q : Nat.Coprime r q := hcop_r.coprime_dvd_right (dvd_mul_right q p')
  have hcop_r_p' : Nat.Coprime r p' := hcop_r.coprime_dvd_right (dvd_mul_left p' q)
  have hcop_p_q : Nat.Coprime p q := hcop_p.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right q p') r)
  have hcop_p_p' : Nat.Coprime p p' := hcop_p.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p' q) r)
  have hcop_p_r : Nat.Coprime p r := hcop_p.coprime_dvd_right (dvd_mul_left r (q * p'))
  have hfac_n : ∀ ℓ : ℕ, n.factorization ℓ =
      q.factorization ℓ + p'.factorization ℓ + r.factorization ℓ + p.factorization ℓ + m0.factorization ℓ := by
    intro ℓ
    have hq0 : q ≠ 0 := hq_pp.pos.ne'
    have hqp'0 : q * p' ≠ 0 := mul_ne_zero hq0 hp'.ne_zero
    have hqp'r0 : q * p' * r ≠ 0 := mul_ne_zero hqp'0 hr_pos.ne'
    have hD0 : q * p' * r * p ≠ 0 := mul_ne_zero hqp'r0 hp.ne_zero
    dsimp only [n, D]
    rw [Nat.factorization_mul hD0 hm0_pr.ne_zero,
        Nat.factorization_mul hqp'r0 hp.ne_zero,
        Nat.factorization_mul hqp'0 hr_pos.ne',
        Nat.factorization_mul hq0 hp'.ne_zero]
    simp [Finsupp.add_apply]
  -- Smoothness and `maxExp` of `n`.
  have hsmooth_n : IsSmooth (SParam N) n := by
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    rw [hfac_n ℓ]
    by_cases hℓ0 : ℓ = p0
    · rw [hℓ0]
      have hp0_dvd_q : p0 ∣ q := by rw [← hq_eq]; exact dvd_pow_self p0 ha0.ne'
      have hp'0 : p'.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_p'q.gcd_eq_one]))
      have hr0 : r.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_r_q.gcd_eq_one]))
      have hp_0 : p.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_p_q.gcd_eq_one]))
      have hm0_0 : m0.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_m0q.gcd_eq_one]))
      rw [hp'0, hr0, hp_0, hm0_0, add_zero, add_zero, add_zero, add_zero]
      have hqf : q.factorization p0 = a0 := by rw [← hq_eq, hp0.factorization_pow]; simp
      rw [hqf, hq_eq]
      exact hq_le_S
    · have hq0 : q.factorization ℓ = 0 := by
        rw [← hq_eq, hp0.factorization_pow, Finsupp.single_eq_of_ne hℓ0]
      rw [hq0, zero_add]
      -- Among `p', r, p`, they are pairwise coprime, so at most one has nonzero factorization at `ℓ` (and it's ≤ 1).
      have hp'_le1 : p'.factorization ℓ ≤ 1 := by
        rw [hp'.factorization]; by_cases h : ℓ = p' <;> simp [h]
      have hp_le1 : p.factorization ℓ ≤ 1 := by
        rw [hp.factorization]; by_cases h : ℓ = p <;> simp [h]
      have hr_le1 : r.factorization ℓ ≤ 1 := le_trans (factorization_le_maxExp r ℓ) hr_max
      have hm0_le1 : m0.factorization ℓ ≤ 1 := by
        rw [hm0_pr.factorization]; by_cases h : ℓ = m0 <;> simp [h]
      have hsum_drp : p'.factorization ℓ + r.factorization ℓ + p.factorization ℓ ≤ 1 := by
        by_cases h1 : p'.factorization ℓ = 0
        · by_cases h2 : r.factorization ℓ = 0
          · omega
          · have hℓr : ℓ ∣ r := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h2)
            have hp0' : p.factorization ℓ = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                hℓ_pr.not_dvd_one ((Nat.dvd_gcd hd hℓr).trans (by rw [hcop_p_r.gcd_eq_one]))
            omega
        · have hℓp' : ℓ ∣ p' := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h1)
          have hr0' : r.factorization ℓ = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hℓ_pr.not_dvd_one ((Nat.dvd_gcd hd hℓp').trans (by rw [hcop_r_p'.gcd_eq_one]))
          have hp0' : p.factorization ℓ = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hℓ_pr.not_dvd_one ((Nat.dvd_gcd hd hℓp').trans (by rw [hcop_p_p'.gcd_eq_one]))
          omega
      by_cases hm0eq : ℓ = m0
      · rw [hm0eq]
        have hexp_le2 : p'.factorization m0 + r.factorization m0 + p.factorization m0 + m0.factorization m0 ≤ 2 := by
          rw [hm0_pr.factorization_self, ← hm0eq]; omega
        calc m0 ^ (p'.factorization m0 + r.factorization m0 + p.factorization m0 + m0.factorization m0)
            ≤ m0 ^ 2 := Nat.pow_le_pow_right hm0_pr.pos hexp_le2
          _ ≤ SParam N := hm0_sq_le_S
      · have hm0_0 : m0.factorization ℓ = 0 := by
          rw [hm0_pr.factorization, Finsupp.single_eq_of_ne hm0eq]
        rw [hm0_0, add_zero]
        have hℓ_le_S : ℓ ≤ SParam N := by
          have hpos_sum : 0 < p'.factorization ℓ + r.factorization ℓ + p.factorization ℓ := by
            have hmem : n.factorization ℓ ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
            rw [hfac_n ℓ, hq0, hm0_0] at hmem
            omega
          by_cases h1 : 0 < p'.factorization ℓ
          · have hℓp' : ℓ ∣ p' := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by omega))
            have heq := (Nat.prime_dvd_prime_iff_eq hℓ_pr hp').mp hℓp'
            rw [heq]; exact hp'_le
          · by_cases h2 : 0 < r.factorization ℓ
            · have hpf : ℓ ∈ r.primeFactors := by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by omega)
              have hle := hr_smooth ℓ hpf
              calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
                _ ≤ ℓ ^ r.factorization ℓ := Nat.pow_le_pow_right hℓ_pr.pos h2
                _ ≤ SParam N := hle
            · have h3 : 0 < p.factorization ℓ := by omega
              have hℓp : ℓ ∣ p := Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by omega))
              have heq := (Nat.prime_dvd_prime_iff_eq hℓ_pr hp).mp hℓp
              rw [heq]; exact hp_le
        calc ℓ ^ (p'.factorization ℓ + r.factorization ℓ + p.factorization ℓ)
            ≤ ℓ ^ 1 := Nat.pow_le_pow_right hℓ_pr.pos hsum_drp
          _ = ℓ := pow_one ℓ
          _ ≤ SParam N := hℓ_le_S
  have hmax_n : maxExp n ≤ BParam N := by
    unfold maxExp
    rw [Finset.sup_le_iff]
    intro ℓ hℓ
    have hpf : ℓ ∈ n.primeFactors := by rwa [← Nat.support_factorization]
    have hℓ_pr := Nat.prime_of_mem_primeFactors hpf
    rw [hfac_n ℓ]
    by_cases hℓ0 : ℓ = p0
    · rw [hℓ0]
      have hp0_dvd_q : p0 ∣ q := by rw [← hq_eq]; exact dvd_pow_self p0 ha0.ne'
      have hp'0 : p'.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_p'q.gcd_eq_one]))
      have hr0 : r.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_r_q.gcd_eq_one]))
      have hp_0 : p.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_p_q.gcd_eq_one]))
      have hm0_0 : m0.factorization p0 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp0.not_dvd_one ((Nat.dvd_gcd hd hp0_dvd_q).trans (by rw [hcop_m0q.gcd_eq_one]))
      rw [hp'0, hr0, hp_0, hm0_0, add_zero, add_zero, add_zero, add_zero]
      exact le_trans (factorization_le_maxExp q p0) hq_max
    · have hq0 : q.factorization ℓ = 0 := by
        rw [← hq_eq, hp0.factorization_pow, Finsupp.single_eq_of_ne hℓ0]
      have hp'_le1 : p'.factorization ℓ ≤ 1 := by rw [hp'.factorization]; by_cases h : ℓ = p' <;> simp [h]
      have hp_le1 : p.factorization ℓ ≤ 1 := by rw [hp.factorization]; by_cases h : ℓ = p <;> simp [h]
      have hr_le1 : r.factorization ℓ ≤ 1 := le_trans (factorization_le_maxExp r ℓ) hr_max
      have hm0_le1 : m0.factorization ℓ ≤ 1 := by rw [hm0_pr.factorization]; by_cases h : ℓ = m0 <;> simp [h]
      omega
  have homega_n : bigOmega n ≤ 2 * BParam N := by
    have hq_om : bigOmega q ≤ BParam N := by
      rw [← hq_eq, bigOmega_prime_pow hp0]
      have : maxExp q = a0 := by rw [← hq_eq, maxExp_prime_pow hp0 ha0.ne']
      omega
    have hq0 : q ≠ 0 := hq_pp.pos.ne'
    have hqp'0 : q * p' ≠ 0 := mul_ne_zero hq0 hp'.ne_zero
    have hqp'r0 : q * p' * r ≠ 0 := mul_ne_zero hqp'0 hr_pos.ne'
    have hD0 : q * p' * r * p ≠ 0 := mul_ne_zero hqp'r0 hp.ne_zero
    dsimp only [n, D]
    rw [bigOmega_mul hD0 hm0_pr.ne_zero,
        bigOmega_mul hqp'r0 hp.ne_zero,
        bigOmega_mul hqp'0 hr_pos.ne',
        bigOmega_mul hq0 hp'.ne_zero,
        bigOmega_prime hp', bigOmega_prime hp, bigOmega_prime hm0_pr]
    omega
  refine ⟨n, ?_, dvd_mul_right D m0⟩
  simp only [AParam, goodSet, mem_filter, mem_Icc]
  exact ⟨⟨hn_ge_M, hn_le_N⟩, hsmooth_n, hmax_n, homega_n⟩

/-- Crucial divisibility lemma (Liu–Sawhney Proposition 3.2): eventually in `N`, for every `h : ℤ`,
there exists `x : ℤ` with `2 * |x - h| < K(N)` and `lcm(D_h) ∣ x`. -/
theorem eventually_exists_div_in_Ih :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℤ,
      ∃ x : ℤ, 2 * |x - h| < (KParam N : ℤ) ∧ (((DGood N h).lcm id : ℕ) : ℤ) ∣ x := by
  filter_upwards [eventually_minor_params] with N hpar
  obtain ⟨hN10, hMpos, hB100, hK1000, hS17, hS_le_N, hS_lo5, h200log_le_S, hP1_le_S,
          hSP1_le_K, h1000K_le, h20000, hN_le_K, havg, hband, hprodN, hll10⟩ := hpar
  intro h
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  by_cases hemp : (DGood N h).Nonempty
  · -- For each `q ∈ DGood N h`, construct `x_q` with `2 * |x_q - h| < KParam N`, `q ∣ x_q`,
    -- and a prime subset `Pq ⊆ primeBand N` with `|Pq| ≥ (4/5) * |primeBand N|` dividing `x_q`.
    have hfor_q : ∀ q ∈ DGood N h,
        ∃ (xq : ℤ) (Pq : Finset ℕ),
          2 * |xq - h| < (KParam N : ℤ) ∧ (q : ℤ) ∣ xq ∧
          Pq ⊆ primeBand N ∧
          (9 / 10 : ℝ) * ((primeBand N).card : ℝ) ≤ (Pq.card : ℝ) ∧
          ∀ p ∈ Pq, (p : ℤ) ∣ xq := by
      intro q hq
      have hqQA : q ∈ QSetParam N := (mem_filter.mp hq).1
      have hq_le_S : q ≤ SParam N := (mem_Icc.mp (mem_filter.mp hqQA).1).2
      have hq_pp : IsPrimePow q := (mem_filter.mp hqQA).2.1
      obtain ⟨p', hp'_pr, hp'_le, hcop_p'q, hbad_p'⟩ :=
        exists_good_pPrime hq (by omega) hMpos havg
      have hqp'_le_K : q * p' ≤ KParam N :=
        le_trans (Nat.mul_le_mul hq_le_S hp'_le) hSP1_le_K
      obtain ⟨r, hr_lo, hr_hi, hcop_r, hr_smooth, hr_max, hr_omega, hr_pf, hr_pos⟩ :=
        exists_r_multiplier hK1000 (by omega) hq_pp hp'_pr hqp'_le_K h1000K_le
      set Mq := q * p' * r
      -- Define `Pq = {p ∈ primeBand N : Coprime p Mq ∧ AMult N (Mq * p) ⊆ TSet N h}`.
      let Pq : Finset ℕ := (primeBand N).filter (fun p =>
        Nat.Coprime p Mq ∧ AMult N (Mq * p) ⊆ TSet N h)
      -- Count excluded primes in `primeBand N \ Pq`: at most `4 + 2 * B * |AMult N (q * p') \ TSet N h|`.
      have hPq_card : (9 / 10 : ℝ) * ((primeBand N).card : ℝ) ≤ (Pq.card : ℝ) := by
        let excl1 := (primeBand N).filter (fun p => ¬ Nat.Coprime p Mq)
        let excl2 := (primeBand N).filter (fun p => ¬ AMult N (Mq * p) ⊆ TSet N h)
        have hsub_ex : primeBand N \ Pq ⊆ excl1 ∪ excl2 := by
          intro p hp
          simp only [Pq, excl1, excl2, Finset.mem_sdiff, mem_filter, mem_union] at hp ⊢
          by_cases hc : Nat.Coprime p Mq
          · right; exact ⟨hp.1, fun hsub => hp.2 ⟨hp.1, hc, hsub⟩⟩
          · left; exact ⟨hp.1, hc⟩
        have hexcl1_le : excl1.card ≤ 4 := by
          have hsub1 : excl1 ⊆ Mq.primeFactors := by
            intro p hp
            have hp1 := mem_filter.mp hp
            have hp_pr : p.Prime := (mem_filter.mp hp1.1).2
            have hdvd : p ∣ Mq := by
              by_contra hnd
              exact hp1.2 (hp_pr.coprime_iff_not_dvd.mpr hnd)
            have hMq_ne : Mq ≠ 0 := by
              have : 0 < q * p' * r := Nat.mul_pos (Nat.mul_pos hq_pp.pos hp'_pr.pos) hr_pos
              omega
            exact Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hMq_ne⟩
          have hMq_pf : Mq.primeFactors.card ≤ 4 := by
            rcases (isPrimePow_nat_iff q).mp hq_pp with ⟨p0, a0, hp0, ha0, hq_eq⟩
            have hsub2 : Mq.primeFactors ⊆ {p0, p'} ∪ r.primeFactors := by
              intro p hp
              have hp_pr := Nat.prime_of_mem_primeFactors hp
              have hdvd := Nat.dvd_of_mem_primeFactors hp
              rw [mem_union, mem_insert, mem_singleton]
              rcases hp_pr.dvd_mul.mp hdvd with h1 | h2
              · rcases hp_pr.dvd_mul.mp h1 with hq1 | hp1
                · left; left
                  rw [← hq_eq] at hq1
                  exact (Nat.prime_dvd_prime_iff_eq hp_pr hp0).mp (hp_pr.dvd_of_dvd_pow hq1)
                · left; right; exact (Nat.prime_dvd_prime_iff_eq hp_pr hp'_pr).mp hp1
              · right; exact Nat.mem_primeFactors.mpr ⟨hp_pr, h2, hr_pos.ne'⟩
            calc Mq.primeFactors.card ≤ ({p0, p'} ∪ r.primeFactors).card := Finset.card_le_card hsub2
              _ ≤ ({p0, p'} : Finset ℕ).card + r.primeFactors.card := Finset.card_union_le _ _
              _ ≤ 2 + 2 := Nat.add_le_add Finset.card_le_two hr_pf
              _ = 4 := by norm_num
          exact le_trans (Finset.card_le_card hsub1) hMq_pf
        have hexcl2_le : excl2.card ≤ (2 * BParam N) * (AMult N (q * p') \ TSet N h).card := by
          have hcov : excl2 ⊆ (AMult N (q * p') \ TSet N h).biUnion (fun n => n.primeFactors) := by
            intro p hp
            have hp1 := mem_filter.mp hp
            have hp_pr : p.Prime := (mem_filter.mp hp1.1).2
            obtain ⟨n, hn_mem, hn_notT⟩ := Finset.not_subset.mp hp1.2
            have hnA : n ∈ AParam N := (mem_filter.mp hn_mem).1
            have hn_dvd : Mq * p ∣ n := (mem_filter.mp hn_mem).2
            have hn_ne : n ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hnA).1).1; omega
            rw [mem_biUnion]
            refine ⟨n, Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨hnA, ?_⟩, hn_notT⟩,
              Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_mul_left p Mq) hn_dvd, hn_ne⟩⟩
            exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right (q * p') r) p) hn_dvd
          calc excl2.card
              ≤ ((AMult N (q * p') \ TSet N h).biUnion (fun n => n.primeFactors)).card :=
                Finset.card_le_card hcov
            _ ≤ ∑ n ∈ AMult N (q * p') \ TSet N h, n.primeFactors.card := Finset.card_biUnion_le
            _ ≤ ∑ _n ∈ AMult N (q * p') \ TSet N h, (2 * BParam N) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnA : n ∈ AParam N := (mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
                exact le_trans (card_primeFactors_le_bigOmega n) (mem_filter.mp hnA).2.2.2
            _ = (AMult N (q * p') \ TSet N h).card * (2 * BParam N) := by simp
            _ = (2 * BParam N) * (AMult N (q * p') \ TSet N h).card := by ring
        have hdiff_r : ((primeBand N \ Pq).card : ℝ) ≤
            4 + (2 * (BParam N : ℝ)) * ((AMult N (q * p') \ TSet N h).card : ℝ) := by
          have h1 : (primeBand N \ Pq).card ≤ excl1.card + excl2.card :=
            le_trans (Finset.card_le_card hsub_ex) (Finset.card_union_le _ _)
          have h2 : (primeBand N \ Pq).card ≤ 4 + (2 * BParam N) * (AMult N (q * p') \ TSet N h).card := by
            omega
          exact_mod_cast h2
        have hterm2 : (2 * (BParam N : ℝ)) * ((AMult N (q * p') \ TSet N h).card : ℝ) ≤
            Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
          have hBpos : (0 : ℝ) < (BParam N : ℝ) := by exact_mod_cast (by omega : 0 < BParam N)
          calc (2 * (BParam N : ℝ)) * ((AMult N (q * p') \ TSet N h).card : ℝ)
              ≤ (2 * (BParam N : ℝ)) *
                (Real.log (N : ℝ) / (2 * (BParam N : ℝ) * Real.log (Real.log (N : ℝ)))) := by gcongr
            _ = Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by field_simp
        have hcard_eq : (Pq.card : ℝ) + ((primeBand N \ Pq).card : ℝ) = ((primeBand N).card : ℝ) := by
          have := Finset.card_sdiff_add_card_eq_card (show Pq ⊆ primeBand N from Finset.filter_subset _ _)
          have h1 : Pq.card + (primeBand N \ Pq).card = (primeBand N).card := by omega
          exact_mod_cast h1
        have hband' : 20 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ≤ ((primeBand N).card : ℝ) := by
          rw [← mul_div_assoc]; exact hband
        have h4_le : (4 : ℝ) ≤ (1 / 20 : ℝ) * ((primeBand N).card : ℝ) := by
          have h80 : (80 : ℝ) ≤ ((primeBand N).card : ℝ) := by
            have h4_le' : (4 : ℝ) ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
              rw [le_div_iff₀ hll_pos]
              have hcube : (Real.log (Real.log (N : ℝ))) ^ 3 / (Nat.factorial 3 : ℝ) ≤
                  Real.exp (Real.log (Real.log (N : ℝ))) :=
                Real.pow_div_factorial_le_exp _ hll_pos.le 3
              rw [Real.exp_log hlog_pos] at hcube
              have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
              rw [hfac3] at hcube
              nlinarith [sq_nonneg (Real.log (Real.log (N : ℝ)))]
            linarith
          linarith
        have hband20 : Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤
            (1 / 20 : ℝ) * ((primeBand N).card : ℝ) := by linarith
        linarith
      -- For every `p ∈ Pq`, there exists `n ∈ AMult N (Mq * p) ⊆ TSet N h`, giving `x = h - centeredMod h n`.
      have hfor_p : ∀ p ∈ Pq, ∃ x : ℤ, 2 * |x - h| < (KParam N : ℤ) ∧ (Mq : ℤ) ∣ x ∧ (p : ℤ) ∣ x := by
        intro p hp
        have hp_mem := mem_filter.mp hp
        have hp_band := mem_filter.mp hp_mem.1
        have hp_pr : p.Prime := hp_band.2
        have hp_Icc := mem_Icc.mp hp_band.1
        have hp_ge : 20 * Real.log (N : ℝ) ≤ (p : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hp_Icc.1)
        have hp_le : (p : ℝ) ≤ 200 * Real.log (N : ℝ) :=
          le_trans (Nat.cast_le.mpr hp_Icc.2) (Nat.floor_le (by positivity))
        have hp_le_S : p ≤ SParam N := by
          have hr : (p : ℝ) ≤ (SParam N : ℝ) := le_trans hp_le h200log_le_S
          exact_mod_cast hr
        have hp'_le_S : p' ≤ SParam N := le_trans hp'_le hP1_le_S
        have hD_hi : 2000 * (q * p' * r * p) ≤ N := by
          have hr : ((2000 * (q * p' * r * p) : ℕ) : ℝ) ≤ (N : ℝ) := by
            push_cast
            have hMq_le : ((q * p' * r : ℕ) : ℝ) ≤ 100 * (KParam N : ℝ) := by exact_mod_cast hr_hi
            calc 2000 * ((q : ℝ) * (p' : ℝ) * (r : ℝ) * (p : ℝ))
                = 2000 * (((q * p' * r : ℕ) : ℝ) * (p : ℝ)) := by push_cast; ring
              _ ≤ 2000 * ((100 * (KParam N : ℝ)) * (200 * Real.log (N : ℝ))) := by gcongr
              _ = 2000 * (20000 * (KParam N : ℝ) * Real.log (N : ℝ)) := by ring
              _ ≤ 2000 * ((N : ℝ) / 2000) := by gcongr
              _ = (N : ℝ) := by ring
          exact_mod_cast hr
        have hD_lo : N ≤ 10 ^ 8 * (q * p' * r * p) := by
          have hr : (N : ℝ) ≤ ((10 ^ 8 * (q * p' * r * p) : ℕ) : ℝ) := by
            have hMq_ge : 2 * (KParam N : ℝ) ≤ ((q * p' * r : ℕ) : ℝ) := by exact_mod_cast hr_lo
            calc (N : ℝ) ≤ 10 ^ 9 * (KParam N : ℝ) * Real.log (N : ℝ) := hN_le_K
              _ ≤ 10 ^ 8 * (2 * (KParam N : ℝ)) * (20 * Real.log (N : ℝ)) := by
                  have : 0 ≤ (KParam N : ℝ) * Real.log (N : ℝ) := by positivity
                  linarith
              _ ≤ 10 ^ 8 * ((q * p' * r : ℕ) : ℝ) * (p : ℝ) := by gcongr
              _ = ((10 ^ 8 * (q * p' * r * p) : ℕ) : ℝ) := by push_cast; ring
          exact_mod_cast hr
        obtain ⟨n, hnA, hDn⟩ := exists_multiple_in_AParam hB100 hS17 hqQA hp'_pr hp'_le_S hcop_p'q
          hr_pos hcop_r hr_smooth hr_max hr_omega hp_pr hp_le_S hp_mem.2.1 hD_hi hD_lo
        have hnT : n ∈ TSet N h := hp_mem.2.2 (mem_filter.mpr ⟨hnA, hDn⟩)
        have hsmall : 2 * |centeredMod h n| < (KParam N : ℤ) := (mem_filter.mp hnT).2
        refine ⟨h - centeredMod h n, ?_, ?_, ?_⟩
        · simpa [abs_neg] using hsmall
        · exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (dvd_mul_right Mq p) hDn))
            (centeredMod_dvd h)
        · exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (dvd_mul_left p Mq) hDn))
            (centeredMod_dvd h)
      -- `Pq` is nonempty because `|Pq| ≥ (9/10) * |primeBand N| > 0`.
      have hPq_ne : Pq.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp_Pq
        have h0 : (Pq.card : ℝ) = 0 := by simp [hemp_Pq]
        have hpos : (0 : ℝ) < ((primeBand N).card : ℝ) := lt_of_lt_of_le (by positivity) hband
        linarith
      obtain ⟨p1, hp1⟩ := hPq_ne
      obtain ⟨xq, hxq_I, hxq_Mq, _⟩ := hfor_p p1 hp1
      refine ⟨xq, Pq, hxq_I, dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_mul_right q p') r)) hxq_Mq,
        Finset.filter_subset _ _, hPq_card, ?_⟩
      intro p hp
      obtain ⟨xp, hxp_I, hxp_Mq, hxp_p⟩ := hfor_p p hp
      -- Uniqueness: `Mq ≥ 2 * KParam N > |xp - xq|` and `Mq ∣ (xp - xq)`, so `xp = xq`!
      have hdiff_lt : |xp - xq| < (Mq : ℤ) := by
        have h1 : 2 * |xp - xq| < 2 * (KParam N : ℤ) := by
          have htri : |xp - xq| ≤ |xp - h| + |xq - h| := by
            have : xp - xq = (xp - h) - (xq - h) := by ring
            rw [this]
            exact abs_sub _ _
          omega
        have h2 : 2 * (KParam N : ℤ) ≤ (Mq : ℤ) := by exact_mod_cast hr_lo
        omega
      have hdvd_diff : (Mq : ℤ) ∣ xp - xq := dvd_sub hxp_Mq hxq_Mq
      have heq : xp = xq := by
        by_contra hne
        have hpos : 0 < |xp - xq| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hdvd_abs : (Mq : ℤ) ∣ |xp - xq| := by
          rcases le_or_gt 0 (xp - xq) with h | h
          · rwa [abs_of_nonneg h]
          · rwa [abs_of_neg h, dvd_neg]
        have hle : (Mq : ℤ) ≤ |xp - xq| := Int.le_of_dvd hpos hdvd_abs
        omega
      rwa [← heq]
    -- Pick a base element `q0 ∈ DGood N h` and show `xq = xq0` for every `q ∈ DGood N h`!
    obtain ⟨q0, hq0⟩ := hemp
    obtain ⟨x0, P0, hx0_I, _, hP0_sub, hP0_card, hP0_dvd⟩ := hfor_q q0 hq0
    refine ⟨x0, hx0_I, ?_⟩
    -- To show `((DGood N h).lcm id : ℤ) ∣ x0`, show `∀ q ∈ DGood N h, (q : ℤ) ∣ x0`.
    have hall_dvd : ∀ q ∈ DGood N h, (q : ℤ) ∣ x0 := by
      intro q hq
      obtain ⟨xq, Pq, hxq_I, hxq_q, hPq_sub, hPq_card, hPq_dvd⟩ := hfor_q q hq
      -- `|P0 ∩ Pq| ≥ (8/10) * |primeBand N| ≥ 16 * log N / log log N ≥ ⌊10 * log N / log log N⌋`.
      have hinter_card : ⌊10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))⌋₊ ≤ (P0 ∩ Pq).card := by
        have h1 : (P0 ∪ Pq).card ≤ (primeBand N).card :=
          Finset.card_le_card (Finset.union_subset hP0_sub hPq_sub)
        have h2 := Finset.card_union_add_card_inter P0 Pq
        have h1r : ((P0 ∪ Pq).card : ℝ) ≤ ((primeBand N).card : ℝ) := Nat.cast_le.mpr h1
        have h2r : ((P0 ∪ Pq).card : ℝ) + ((P0 ∩ Pq).card : ℝ) = (P0.card : ℝ) + (Pq.card : ℝ) := by
          exact_mod_cast h2
        have hr : (16 : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤ ((P0 ∩ Pq).card : ℝ) := by
          have h8 : (8 / 10 : ℝ) * ((primeBand N).card : ℝ) ≤ ((P0 ∩ Pq).card : ℝ) := by linarith
          have h16 : (16 : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) =
              (8 / 10 : ℝ) * (20 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
          linarith
        have hfl : (⌊10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))⌋₊ : ℝ) ≤
            10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := Nat.floor_le (by positivity)
        have hr2 : (⌊10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))⌋₊ : ℝ) ≤ ((P0 ∩ Pq).card : ℝ) := by
          have hdiff : (16 : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) -
              10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) =
              6 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
          have hnn : (0 : ℝ) ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by positivity
          linarith
        exact_mod_cast hr2
      -- Every `p ∈ P0 ∩ Pq` divides `xq - x0`, so `∏_{p ∈ P0 ∩ Pq} p ∣ (xq - x0)`.
      have hprod_dvd : ((∏ p ∈ P0 ∩ Pq, p : ℕ) : ℤ) ∣ xq - x0 := by
        have hcop_prod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, (p : ℤ) ∣ xq - x0) →
            ((∏ p ∈ s, p : ℕ) : ℤ) ∣ xq - x0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intros; simp
          | insert a s ha ih =>
            intro hpr hdvd
            rw [Finset.prod_insert ha, Nat.cast_mul]
            have ha_pr := hpr a (mem_insert_self a s)
            have ha_dvd := hdvd a (mem_insert_self a s)
            have hs_dvd := ih (fun p hp => hpr p (mem_insert_of_mem hp))
              (fun p hp => hdvd p (mem_insert_of_mem hp))
            have hcop_nat : Nat.Coprime a (∏ p ∈ s, p) := by
              refine Nat.Coprime.prod_right fun p hp => ?_
              exact (Nat.coprime_primes ha_pr (hpr p (mem_insert_of_mem hp))).mpr (fun h => ha (h ▸ hp))
            have hcop_int : IsCoprime (a : ℤ) ((∏ p ∈ s, p : ℕ) : ℤ) :=
              Nat.isCoprime_iff_coprime.mpr hcop_nat
            exact hcop_int.mul_dvd ha_dvd hs_dvd
        refine hcop_prod (P0 ∩ Pq) ?_ ?_
        · intro p hp
          exact (mem_filter.mp (hP0_sub (Finset.mem_inter.mp hp).1)).2
        · intro p hp
          exact dvd_sub (hPq_dvd p (Finset.mem_inter.mp hp).2) (hP0_dvd p (Finset.mem_inter.mp hp).1)
      -- Lower bound: `∏_{p ∈ P0 ∩ Pq} p ≥ (20 * log N)^|P0 ∩ Pq| > N ≥ KParam N > |xq - x0|`.
      have hprod_gt : (N : ℝ) < ((∏ p ∈ P0 ∩ Pq, p : ℕ) : ℝ) := by
        have hge : (20 * Real.log (N : ℝ)) ^ (P0 ∩ Pq).card ≤ ((∏ p ∈ P0 ∩ Pq, p : ℕ) : ℝ) := by
          rw [Nat.cast_prod, ← Finset.prod_const]
          gcongr with p hp
          have hp_Icc := mem_Icc.mp (mem_filter.mp (hP0_sub (Finset.mem_inter.mp hp).1)).1
          exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hp_Icc.1)
        have hpow_ge : (20 * Real.log (N : ℝ)) ^ ⌊10 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))⌋₊ ≤
            (20 * Real.log (N : ℝ)) ^ (P0 ∩ Pq).card := by
          have hlog1 : 1 ≤ Real.log (N : ℝ) := by
            have := (Real.le_log_iff_exp_le hlog_pos).mp hll10
            linarith [Real.add_one_le_exp (10 : ℝ)]
          exact pow_le_pow_right₀ (by linarith) hinter_card
        linarith
      have hK_le_N : KParam N ≤ N := by
        have h1 : (KParam N : ℝ) ≤ (N : ℝ) := by
          have : 20000 * (KParam N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 2000 := h20000
          have hlog1 : 1 ≤ Real.log (N : ℝ) := by
            have := (Real.le_log_iff_exp_le hlog_pos).mp hll10
            linarith [Real.add_one_le_exp (10 : ℝ)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (KParam N)]
        exact_mod_cast h1
      have hdiff_lt : |xq - x0| < ((∏ p ∈ P0 ∩ Pq, p : ℕ) : ℤ) := by
        have h1 : |xq - x0| < (KParam N : ℤ) := by
          have htri : |xq - x0| ≤ |xq - h| + |x0 - h| := by
            calc |xq - x0| = |(xq - h) - (x0 - h)| := by congr 1; ring
              _ ≤ |xq - h| + |x0 - h| := abs_sub _ _
          omega
        have hN_lt : (N : ℤ) < ((∏ p ∈ P0 ∩ Pq, p : ℕ) : ℤ) := by
          exact_mod_cast hprod_gt
        omega
      have heq : xq = x0 := by
        by_contra hne
        have hpos : 0 < |xq - x0| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hdvd_abs : ((∏ p ∈ P0 ∩ Pq, p : ℕ) : ℤ) ∣ |xq - x0| := by
          rcases le_or_gt 0 (xq - x0) with h | h
          · rwa [abs_of_nonneg h]
          · rwa [abs_of_neg h, dvd_neg]
        have hle := Int.le_of_dvd hpos hdvd_abs
        omega
      rwa [← heq]
    -- Lift `∀ q ∈ DGood N h, (q : ℤ) ∣ x0` to `((DGood N h).lcm id : ℤ) ∣ x0`.
    have hlcm_nat : (DGood N h).lcm id ∣ x0.natAbs := by
      refine Finset.lcm_dvd fun q hq => ?_
      exact Int.natCast_dvd.mp (hall_dvd q hq)
    exact Int.natCast_dvd.mpr hlcm_nat
  · -- Empty `DGood N h`: `lcm ∅ = 1 ∣ h`!
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨h, ?_, ?_⟩
    · simp only [sub_self, abs_zero, mul_zero]; omega
    · simp [hemp]

/-! ### Step 4: Minor arc counting and total upper bound `≤ 1 / 4` -/

/-- Total minor-arc Fourier norm sum is eventually at most `1 / 4` for all `p ∈ [1/10, 1/2]`. -/
theorem eventually_minor_arc_upper_bound :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, (1 / 10 : ℝ) ≤ p → p ≤ (1 / 2 : ℝ) →
      ∑ h ∈ (hRange (QParam N)).filter (fun h => (MParam N : ℤ) < 2 * |h|),
        ‖∏ n ∈ AParam N, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))‖ ≤ (1 / 4 : ℝ) := by
  filter_upwards [eventually_minor_params, eventually_exists_div_in_Ih] with N hpar hdiv
  obtain ⟨hN10, hMpos, hB100, hK1000, hS17, hS_le_N, hS_lo5, h200log_le_S, hP1_le_S,
          hSP1_le_K, h1000K_le, h20000, hN_le_K, havg, hband, hprodN, hll10⟩ := hpar
  intro p hp_lo hp_hi
  set QA := QSetParam N
  set Q := QParam N
  set K := KParam N
  set M := MParam N
  have hQ_pos : 0 < Q := QVal_pos _ _
  have hK_lt_M : K < M := by
    have hK_r : (K : ℝ) ≤ (N : ℝ) / 40000000 := by
      have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have := (Real.le_log_iff_exp_le hlog_pos).mp hll10
        linarith [Real.add_one_le_exp (10 : ℝ)]
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have hM_r : (N : ℝ) / 17 ≤ (M : ℝ) := by
      have : N ≤ 17 * M := by unfold M MParam; omega
      have : (N : ℝ) ≤ 17 * (M : ℝ) := by exact_mod_cast this
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have : (K : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  set Hminor := (hRange Q).filter (fun h => (M : ℤ) < 2 * |h|)
  -- First show `DGood N h ≠ QA` (i.e., `1 ≤ (QA \ DGood N h).card`) for every `h ∈ Hminor`.
  have hD_ne_QA : ∀ h ∈ Hminor, 1 ≤ (QA \ DGood N h).card := by
    intro h hh
    have hh_range : h ∈ hRange Q := (mem_filter.mp hh).1
    have hh_gt : (M : ℤ) < 2 * |h| := (mem_filter.mp hh).2
    have hh_le : 2 * |h| ≤ (Q : ℤ) := two_mul_abs_le_of_mem_hRange hh_range
    by_contra h0
    have hcard0 : (QA \ DGood N h).card = 0 := by omega
    have hsub_eq : DGood N h = QA := by
      have hemp := Finset.card_eq_zero.mp hcard0
      have h1 : QA ⊆ DGood N h := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact Finset.Subset.antisymm (Finset.filter_subset _ _) h1
    obtain ⟨x, hx_I, hx_dvd⟩ := hdiv h
    rw [hsub_eq] at hx_dvd
    have hx_Q : (Q : ℤ) ∣ x := hx_dvd
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [zero_sub, abs_neg] at hx_I
      omega
    · have hdvd_abs : (Q : ℤ) ∣ |x| := by
        rcases le_or_gt 0 x with h | h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_neg h, dvd_neg]
      have hQ_le_x : (Q : ℤ) ≤ |x| := Int.le_of_dvd (abs_pos.mpr hx0) hdvd_abs
      have htri : |x| ≤ |x - h| + |h| := by
        calc |x| = |(x - h) + h| := by congr 1; ring
          _ ≤ |x - h| + |h| := abs_add_le _ _
      omega
  -- Count `{h ∈ Hminor : DGood N h = D}` for any `D ⊆ QA`:
  -- Every such `h` has `∃ x ∈ (-Q, Q)` with `D.lcm id ∣ x` and `2 * |h - x| < K`.
  have hfiber_card : ∀ D : Finset ℕ, D ⊆ QA →
      (Hminor.filter (fun h => DGood N h = D)).card ≤ 3 * N * N ^ (QA \ D).card := by
    intro D hD
    set d : ℕ := D.lcm id
    have hd_dvd_Q : d ∣ Q := Finset.lcm_dvd fun q hq => Finset.dvd_lcm (hD hq)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_Q hQ_pos
    -- `Q / d ≤ ∏_{q ∈ QA \ D} q ≤ N ^ |QA \ D|`.
    have hQdiv_le : Q / d ≤ N ^ (QA \ D).card := by
      have hQ_dvd : Q ∣ d * ∏ q ∈ QA \ D, q := by
        dsimp only [Q, QParam, QVal]
        refine Finset.lcm_dvd fun q hq => ?_
        by_cases hqD : q ∈ D
        · exact dvd_mul_of_dvd_left (Finset.dvd_lcm hqD) _
        · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hq, hqD⟩)) _
      have hprod_pos : 0 < ∏ q ∈ QA \ D, q := Finset.prod_pos fun q hq => by
        have := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).1; omega
      have hQ_le : Q ≤ d * ∏ q ∈ QA \ D, q := Nat.le_of_dvd (Nat.mul_pos hd_pos hprod_pos) hQ_dvd
      have hdiv_le' : Q / d ≤ ∏ q ∈ QA \ D, q := by
        have hmul : d * (Q / d) = Q := Nat.mul_div_cancel' hd_dvd_Q
        exact Nat.le_of_mul_le_mul_left (by omega) hd_pos
      calc Q / d ≤ ∏ q ∈ QA \ D, q := hdiv_le'
        _ ≤ ∏ _q ∈ QA \ D, N := by
            gcongr with q hq
            have := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).2; omega
        _ = N ^ (QA \ D).card := by simp
    -- Every `h` in the fiber lies in `⋃_{m ∈ Icc (-(Q/d)) (Q/d)} Icc (m * d - K) (m * d + K)`.
    let Mset := Finset.Icc (-((Q / d : ℕ) : ℤ)) ((Q / d : ℕ) : ℤ)
    have hcov : Hminor.filter (fun h => DGood N h = D) ⊆
        Mset.biUnion (fun m => Finset.Icc (m * (d : ℤ) - (K : ℤ)) (m * (d : ℤ) + (K : ℤ))) := by
      intro h hh
      have hh_m := (mem_filter.mp hh).1
      have hh_D := (mem_filter.mp hh).2
      have hh_le : 2 * |h| ≤ (Q : ℤ) := two_mul_abs_le_of_mem_hRange (mem_filter.mp hh_m).1
      obtain ⟨x, hx_I, hx_dvd⟩ := hdiv h
      rw [hh_D] at hx_dvd
      obtain ⟨m, hm_eq⟩ := hx_dvd
      rw [mem_biUnion]
      refine ⟨m, ?_, ?_⟩
      · simp only [Mset, mem_Icc]
        -- `|m * d| = |x| ≤ |h| + |x - h| < Q/2 + K/2 ≤ Q = (Q/d) * d`, so `|m| ≤ Q/d`.
        have hxd : |x| ≤ (Q : ℤ) := by
          have htri : |x| ≤ |x - h| + |h| := by
            calc |x| = |(x - h) + h| := by congr 1; ring
              _ ≤ |x - h| + |h| := abs_add_le _ _
          have hM_le_Q : (M : ℤ) < (Q : ℤ) := by
            have h1 : (M : ℤ) < 2 * |h| := (mem_filter.mp hh_m).2
            omega
          omega
        have hm_abs : |m| * (d : ℤ) ≤ ((Q / d : ℕ) : ℤ) * (d : ℤ) := by
          have h1 : |m| * (d : ℤ) = |x| := by
            rw [hm_eq, abs_mul, abs_of_pos (Int.natCast_pos.mpr hd_pos), mul_comm]
          have h2 : ((Q / d : ℕ) : ℤ) * (d : ℤ) = (Q : ℤ) := by
            exact_mod_cast Nat.div_mul_cancel hd_dvd_Q
          linarith
        have hm_le : |m| ≤ ((Q / d : ℕ) : ℤ) :=
          le_of_mul_le_mul_right hm_abs (Int.natCast_pos.mpr hd_pos)
        exact abs_le.mp hm_le
      · rw [mem_Icc]
        have h1 : |h - m * (d : ℤ)| ≤ (K : ℤ) := by
          have : h - m * (d : ℤ) = -(x - h) := by rw [hm_eq]; ring
          rw [this, abs_neg]; omega
        have h2 := abs_le.mp h1
        omega
    have hcard_Icc : ∀ m : ℤ, (Finset.Icc (m * (d : ℤ) - (K : ℤ)) (m * (d : ℤ) + (K : ℤ))).card ≤ N := by
      intro m
      rw [Int.card_Icc]
      have hK_le : 2 * K + 1 ≤ N := by
        have : K < M := hK_lt_M
        unfold M MParam at this
        omega
      omega
    have hMset_card : Mset.card ≤ 3 * (Q / d) := by
      simp only [Mset, Int.card_Icc]
      have hQd_pos : 1 ≤ Q / d := Nat.div_pos (Nat.le_of_dvd hQ_pos hd_dvd_Q) hd_pos
      omega
    calc (Hminor.filter (fun h => DGood N h = D)).card
        ≤ (Mset.biUnion (fun m => Finset.Icc (m * (d : ℤ) - (K : ℤ)) (m * (d : ℤ) + (K : ℤ)))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ m ∈ Mset, (Finset.Icc (m * (d : ℤ) - (K : ℤ)) (m * (d : ℤ) + (K : ℤ))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Mset, N := Finset.sum_le_sum fun m _ => hcard_Icc m
      _ = Mset.card * N := by simp
      _ ≤ (3 * (Q / d)) * N := Nat.mul_le_mul_right N hMset_card
      _ ≤ (3 * N ^ (QA \ D).card) * N := by
          have := Nat.mul_le_mul_left 3 hQdiv_le
          exact Nat.mul_le_mul_right N this
      _ = 3 * N * N ^ (QA \ D).card := by ring
  -- Group minor-arc sum by `D = DGood N h ⊆ QA` (using `Finset.sum_fiberwise_of_maps_to`),
  -- and then by `s = |QA \ D| ∈ Icc 1 QA.card`.
  have hmaps : ∀ h ∈ Hminor, DGood N h ∈ QA.powerset := fun h _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- Bound each `D ∈ QA.powerset` contribution.
  have hQA_card : QA.card ≤ N := by
    have hsub : QA ⊆ Finset.Icc 1 N := fun q hq => by
      have h1 := mem_Icc.mp (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨by omega, le_trans h1.2 hS_le_N⟩
    have := Finset.card_le_card hsub
    simp at this
    exact this
  calc ∑ D ∈ QA.powerset, ∑ h ∈ Hminor.filter (fun h => DGood N h = D),
        ‖∏ n ∈ AParam N, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))‖
      ≤ ∑ D ∈ QA.powerset.filter (fun D => 1 ≤ (QA \ D).card),
          (3 * (N : ℝ) * (N : ℝ) ^ (QA \ D).card) * ((N : ℝ) ^ (10 * (QA \ D).card))⁻¹ := by
        have hzero : ∀ D ∈ QA.powerset, ¬ (1 ≤ (QA \ D).card) →
            ∑ h ∈ Hminor.filter (fun h => DGood N h = D),
              ‖∏ n ∈ AParam N, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))‖ = 0 := by
          intro D _ hnot
          refine Finset.sum_eq_zero fun h hh => ?_
          have hh_m := (mem_filter.mp hh).1
          have hh_D := (mem_filter.mp hh).2
          have := hD_ne_QA h hh_m
          rw [hh_D] at this
          omega
        rw [← Finset.sum_subset (Finset.filter_subset (fun D => 1 ≤ (QA \ D).card) QA.powerset)
          (fun D hD hnot => hzero D hD (fun h1 => hnot (mem_filter.mpr ⟨hD, h1⟩)))]
        refine Finset.sum_le_sum fun D hD => ?_
        have hDsub : D ⊆ QA := Finset.mem_powerset.mp (mem_filter.mp hD).1
        calc ∑ h ∈ Hminor.filter (fun h => DGood N h = D),
              ‖∏ n ∈ AParam N, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))‖
            ≤ ∑ _h ∈ Hminor.filter (fun h => DGood N h = D), ((N : ℝ) ^ (10 * (QA \ D).card))⁻¹ := by
              refine Finset.sum_le_sum fun h hh => ?_
              rw [norm_prod]
              have hh_D := (mem_filter.mp hh).2
              rw [← hh_D]
              exact fourier_minor_decay (by omega) hMpos (by omega) (by omega) hp_lo hp_hi
          _ = ((Hminor.filter (fun h => DGood N h = D)).card : ℝ) * ((N : ℝ) ^ (10 * (QA \ D).card))⁻¹ := by
              simp
          _ ≤ (3 * (N : ℝ) * (N : ℝ) ^ (QA \ D).card) * ((N : ℝ) ^ (10 * (QA \ D).card))⁻¹ := by
              gcongr
              exact_mod_cast hfiber_card D hDsub
    _ ≤ ∑ s ∈ Finset.Icc 1 QA.card,
          ((N : ℝ) ^ s) * ((3 * (N : ℝ) * (N : ℝ) ^ s) * ((N : ℝ) ^ (10 * s))⁻¹) := by
        -- Group by `s = (QA \ D).card ∈ Icc 1 QA.card`: number of `D ⊆ QA` with `|QA \ D| = s` is `C(|QA|, s) ≤ N^s`.
        have hmaps_s : ∀ D ∈ QA.powerset.filter (fun D => 1 ≤ (QA \ D).card),
            (QA \ D).card ∈ Finset.Icc 1 QA.card := by
          intro D hD
          rw [mem_Icc]
          exact ⟨(mem_filter.mp hD).2, Finset.card_le_card Finset.sdiff_subset⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_s]
        refine Finset.sum_le_sum fun s hs => ?_
        have hcard_fib : ((QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter
            (fun D => (QA \ D).card = s)).card ≤ N ^ s := by
          -- Map `D ↦ QA \ D` injects into `QA.powersetCard s`, whose card is `QA.card.choose s ≤ QA.card^s ≤ N^s`!
          have hinj : Set.InjOn (fun D => QA \ D)
              (((QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter (fun D => (QA \ D).card = s) : Finset _) : Set _) := by
            intro D1 hD1 D2 hD2 heq
            have h1 : D1 ⊆ QA := Finset.mem_powerset.mp (mem_filter.mp (mem_filter.mp hD1).1).1
            have h2 : D2 ⊆ QA := Finset.mem_powerset.mp (mem_filter.mp (mem_filter.mp hD2).1).1
            calc D1 = QA \ (QA \ D1) := (Finset.sdiff_sdiff_eq_self h1).symm
              _ = QA \ (QA \ D2) := congrArg (fun E => QA \ E) heq
              _ = D2 := Finset.sdiff_sdiff_eq_self h2
          have hsub_pc : ((QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter
              (fun D => (QA \ D).card = s)).image (fun D => QA \ D) ⊆ QA.powersetCard s := by
            intro E hE
            obtain ⟨D, hD, rfl⟩ := mem_image.mp hE
            exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, (mem_filter.mp hD).2⟩
          have hchoose_le : QA.card.choose s ≤ QA.card ^ s := by
            have h1 : QA.card.choose s * s.factorial = QA.card.descFactorial s :=
              Nat.descFactorial_eq_factorial_mul_choose QA.card s |>.symm |> fun h => by linarith [mul_comm s.factorial (QA.card.choose s)]
            have h2 : QA.card.descFactorial s ≤ QA.card ^ s := Nat.descFactorial_le_pow QA.card s
            have h3 : 1 ≤ s.factorial := Nat.factorial_pos s
            nlinarith
          calc ((QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter (fun D => (QA \ D).card = s)).card
              = (((QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter (fun D => (QA \ D).card = s)).image
                  (fun D => QA \ D)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (QA.powersetCard s).card := Finset.card_le_card hsub_pc
            _ = QA.card.choose s := Finset.card_powersetCard s QA
            _ ≤ QA.card ^ s := hchoose_le
            _ ≤ N ^ s := Nat.pow_le_pow_left hQA_card s
        have hconst : ∑ D ∈ (QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter (fun D => (QA \ D).card = s),
            (3 * (N : ℝ) * (N : ℝ) ^ (QA \ D).card) * ((N : ℝ) ^ (10 * (QA \ D).card))⁻¹ =
            (((QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter (fun D => (QA \ D).card = s)).card : ℝ) *
              ((3 * (N : ℝ) * (N : ℝ) ^ s) * ((N : ℝ) ^ (10 * s))⁻¹) := by
          have h1 : ∀ D ∈ (QA.powerset.filter (fun D => 1 ≤ (QA \ D).card)).filter (fun D => (QA \ D).card = s),
              (3 * (N : ℝ) * (N : ℝ) ^ (QA \ D).card) * ((N : ℝ) ^ (10 * (QA \ D).card))⁻¹ =
              (3 * (N : ℝ) * (N : ℝ) ^ s) * ((N : ℝ) ^ (10 * s))⁻¹ := fun D hD => by
            rw [(mem_filter.mp hD).2]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        gcongr
        exact_mod_cast hcard_fib
    _ ≤ 1 / 4 := by
        -- Each term for `s ≥ 1` is `3 * N / N^(8*s) ≤ 3 / N^7`, and there are `QA.card ≤ N` terms, so total `≤ 3 / N^6 ≤ 1/4`!
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hN10_r : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
        have hterm : ∀ s ∈ Finset.Icc 1 QA.card,
            ((N : ℝ) ^ s) * ((3 * (N : ℝ) * (N : ℝ) ^ s) * ((N : ℝ) ^ (10 * s))⁻¹) ≤
              3 / (N : ℝ) ^ 7 := by
          intro s hs
          have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
          have hpow : (N : ℝ) ^ (10 * s) = (N : ℝ) ^ s * (N : ℝ) ^ s * (N : ℝ) ^ (8 * s) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow]
          have hsimp : ((N : ℝ) ^ s) * ((3 * (N : ℝ) * (N : ℝ) ^ s) *
              ((N : ℝ) ^ s * (N : ℝ) ^ s * (N : ℝ) ^ (8 * s))⁻¹) =
              3 * (N : ℝ) / (N : ℝ) ^ (8 * s) := by
            have h1 : (N : ℝ) ^ s ≠ 0 := pow_ne_zero s hNpos.ne'
            have h2 : (N : ℝ) ^ (8 * s) ≠ 0 := pow_ne_zero (8 * s) hNpos.ne'
            field_simp
          rw [hsimp]
          have h8 : (N : ℝ) ^ 8 ≤ (N : ℝ) ^ (8 * s) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          calc 3 * (N : ℝ) / (N : ℝ) ^ (8 * s)
              ≤ 3 * (N : ℝ) / (N : ℝ) ^ 8 := div_le_div_of_nonneg_left (by positivity) (by positivity) h8
            _ = 3 / (N : ℝ) ^ 7 := by field_simp
        calc ∑ s ∈ Finset.Icc 1 QA.card,
              ((N : ℝ) ^ s) * ((3 * (N : ℝ) * (N : ℝ) ^ s) * ((N : ℝ) ^ (10 * s))⁻¹)
            ≤ ∑ _s ∈ Finset.Icc 1 QA.card, 3 / (N : ℝ) ^ 7 := Finset.sum_le_sum hterm
          _ = (QA.card : ℝ) * (3 / (N : ℝ) ^ 7) := by simp
          _ ≤ (N : ℝ) * (3 / (N : ℝ) ^ 7) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hQA_card
          _ = 3 / (N : ℝ) ^ 6 := by field_simp
          _ ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (12 : ℝ) ≤ (N : ℝ) ^ 6 := by
                calc (12 : ℝ) ≤ 10000 ^ 6 := by norm_num
                  _ ≤ (N : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hN10_r 6
              linarith

end Erdos294

