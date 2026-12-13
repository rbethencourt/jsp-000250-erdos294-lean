module

public import Erdos294.Defs
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# Fourier Analytic Machinery, Chernoff Bound, and Major Arc Estimate for Erdős Problem #294

Provides:
- Complex additive character `e x = exp (2π i x)` and orthogonality on the centered range `hRange Q`
- Finite Bernoulli product distribution on `A.powerset` and elementary Chernoff bound (no measure theory)
- Phase bounds (`cos (2π z) ≤ 1 - 8 z^2`, cubic imaginary error, and argument-sum positivity)
- Major arc lower bound (Lemma 3.1 of Liu–Sawhney)
-/

@[expose] public section

open Filter Finset Real Complex

namespace Erdos294

/-- Additive character `e(x) = exp(2π i x)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

theorem eChar_zero : eChar 0 = 1 := by simp [eChar]

theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eChar_neg (x : ℝ) : eChar (-x) = (eChar x)⁻¹ := by
  unfold eChar
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * eChar (-y) := by
  rw [sub_eq_add_neg, eChar_add]

theorem eChar_int (m : ℤ) : eChar (m : ℝ) = 1 := by
  unfold eChar
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(m : ℝ) = ↑m * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem eChar_re (x : ℝ) : (eChar x).re = Real.cos (2 * Real.pi * x) := by
  unfold eChar
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

theorem eChar_im (x : ℝ) : (eChar x).im = Real.sin (2 * Real.pi * x) := by
  unfold eChar
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]

theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem eChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eChar (∑ i ∈ s, f i) = ∏ i ∈ s, eChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]

/-! ### Centered frequency range `hRange Q` and discrete orthogonality -/

/-- Centered interval of `Q` consecutive integers in `(-Q/2, Q/2]`. -/
def hRange (Q : ℕ) : Finset ℤ :=
  Finset.Ioc (((Q : ℤ) - 1) / 2 - (Q : ℤ)) (((Q : ℤ) - 1) / 2)

theorem card_hRange (Q : ℕ) : (hRange Q).card = Q := by
  unfold hRange
  rw [Int.card_Ioc]
  omega

theorem zero_mem_hRange {Q : ℕ} (hQ : 0 < Q) : (0 : ℤ) ∈ hRange Q := by
  unfold hRange
  rw [mem_Ioc]
  omega

theorem two_mul_abs_le_of_mem_hRange {Q : ℕ} {h : ℤ} (hh : h ∈ hRange Q) :
    2 * |h| ≤ (Q : ℤ) := by
  unfold hRange at hh
  rw [mem_Ioc] at hh
  have h1 : |h| ≤ max h (-h) := le_max_iff.mpr (le_abs.mp le_rfl)
  rcases le_or_gt 0 h with h0 | h0
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_neg h0]; omega

theorem eChar_div_eq_one_iff {Q : ℕ} (hQ : 0 < Q) (a : ℤ) :
    eChar ((a : ℝ) / (Q : ℝ)) = 1 ↔ (Q : ℤ) ∣ a := by
  unfold eChar
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 : ℂ) * ↑Real.pi * Complex.I * ↑((a : ℝ) / (Q : ℝ)) =
        (2 : ℂ) * ↑Real.pi * Complex.I * (k : ℂ) := by
      rw [hk]; ring
    have heq : (↑((a : ℝ) / (Q : ℝ)) : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi hmul
    have hreal : (a : ℝ) / (Q : ℝ) = (k : ℝ) := by exact_mod_cast heq
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hmul_r : (a : ℝ) = (k : ℝ) * (Q : ℝ) := (div_eq_iff hQ0).mp hreal
    have hint : a = (Q : ℤ) * k := by
      have : (a : ℝ) = ((Q : ℤ) * k : ℤ) := by push_cast; linarith
      exact_mod_cast this
    exact ⟨k, hint⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hreal : (((Q : ℤ) * k : ℤ) : ℝ) / (Q : ℝ) = (k : ℝ) := by
      push_cast; field_simp
    rw [hreal]
    push_cast
    ring

/-- Discrete orthogonality of `eChar` on `hRange Q`. -/
theorem sum_eChar_hRange {Q : ℕ} (hQ : 0 < Q) (a : ℤ) :
    ∑ h ∈ hRange Q, eChar ((h : ℝ) * (a : ℝ) / (Q : ℝ)) =
      if (Q : ℤ) ∣ a then (Q : ℂ) else 0 := by
  by_cases hdvd : (Q : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hdvd
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hterm : ∀ h ∈ hRange Q, eChar ((h : ℝ) * (((Q : ℤ) * k : ℤ) : ℝ) / (Q : ℝ)) = 1 := by
      intro h _
      have heq : (h : ℝ) * (((Q : ℤ) * k : ℤ) : ℝ) / (Q : ℝ) = ((h * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [heq, eChar_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_hRange, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    set ζ : ℂ := eChar ((a : ℝ) / (Q : ℝ))
    have hζ_ne : ζ ≠ 1 := fun h => hdvd ((eChar_div_eq_one_iff hQ a).mp h)
    set S : ℂ := ∑ h ∈ hRange Q, eChar ((h : ℝ) * (a : ℝ) / (Q : ℝ))
    -- Multiply `S` by `ζ`: shifts `h ↦ h + 1`, and boundary terms match by periodicity!
    have hshift : ζ * S = S := by
      rw [Finset.mul_sum]
      have hmul_term : ∀ h : ℤ,
          ζ * eChar ((h : ℝ) * (a : ℝ) / (Q : ℝ)) =
            eChar (((h + 1 : ℤ) : ℝ) * (a : ℝ) / (Q : ℝ)) := by
        intro h
        rw [← eChar_add]
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun h _ => hmul_term h)]
      set hi : ℤ := ((Q : ℤ) - 1) / 2
      set lo : ℤ := hi - (Q : ℤ)
      have hQpos : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr hQ
      have hreidx : ∑ h ∈ hRange Q, eChar (((h + 1 : ℤ) : ℝ) * (a : ℝ) / (Q : ℝ)) =
          ∑ h ∈ Finset.Ioc (lo + 1) (hi + 1), eChar ((h : ℝ) * (a : ℝ) / (Q : ℝ)) := by
        refine Finset.sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
        · intro h hh
          simp only [hRange, mem_Ioc] at hh ⊢
          omega
        · intro h1 _ h2 _ heq; omega
        · intro b hb
          refine ⟨b - 1, ?_, by ring⟩
          simp only [hRange, mem_Ioc] at hb ⊢
          omega
        · intro h _; rfl
      rw [hreidx]
      -- Split `Ioc (lo + 1) (hi + 1) = insert (hi + 1) (Ioc (lo + 1) hi)` and
      -- `Ioc lo hi = insert (lo + 1) (Ioc (lo + 1) hi)`.
      have h1 : Finset.Ioc (lo + 1) (hi + 1) = insert (hi + 1) (Finset.Ioc (lo + 1) hi) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have h2 : hRange Q = insert (lo + 1) (Finset.Ioc (lo + 1) hi) := by
        ext x; simp only [hRange, mem_Ioc, mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      have h2' : S = eChar (((lo + 1 : ℤ) : ℝ) * (a : ℝ) / (Q : ℝ)) +
          ∑ h ∈ Finset.Ioc (lo + 1) hi, eChar ((h : ℝ) * (a : ℝ) / (Q : ℝ)) := by
        dsimp only [S]
        rw [h2, Finset.sum_insert (by simp)]
      rw [h2']
      congr 1
      have hper : ((hi + 1 : ℤ) : ℝ) * (a : ℝ) / (Q : ℝ) =
          ((lo + 1 : ℤ) : ℝ) * (a : ℝ) / (Q : ℝ) + (a : ℝ) := by
        have hdiff : (hi : ℝ) = (lo : ℝ) + (Q : ℝ) := by
          have : hi = lo + (Q : ℤ) := by omega
          exact_mod_cast this
        have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
        push_cast
        rw [hdiff]
        field_simp
        ring
      rw [hper, eChar_add, eChar_int, mul_one]
    have hzero : (ζ - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ_ne)

/-! ### Finite Bernoulli product distribution and elementary Chernoff bound -/

/-- Bernoulli product weight `p^|B| * (1 - p)^(|A| - |B|)` on subsets `B ⊆ A`. -/
def bernWeight (A : Finset ℕ) (p : ℝ) (B : Finset ℕ) : ℝ :=
  p ^ B.card * (1 - p) ^ (A.card - B.card)

theorem bernWeight_nonneg {A : Finset ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Finset ℕ) :
    0 ≤ bernWeight A p B := by
  unfold bernWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- Product expansion over `A.powerset` in `ℝ`. -/
theorem sum_bernWeight_mul_prod_real (A : Finset ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ B ∈ A.powerset, bernWeight A p B * (∏ n ∈ B, f n) =
      ∏ n ∈ A, ((1 - p) + p * f n) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [bernWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
    · have h1 : ∑ B ∈ s.powerset, bernWeight (insert a s) p B * ∏ n ∈ B, f n =
          (1 - p) * ∑ B ∈ s.powerset, bernWeight s p B * ∏ n ∈ B, f n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hle : B.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        unfold bernWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ B ∈ s.powerset.image (insert a), bernWeight (insert a s) p B * ∏ n ∈ B, f n =
          (p * f a) * ∑ B ∈ s.powerset, bernWeight s p B * ∏ n ∈ B, f n := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB => ?_
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          unfold bernWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
              Nat.succ_sub_succ_eq_sub, pow_succ, Finset.prod_insert haB]
          ring
        · intro B1 hB1 B2 hB2 heq
          have ha1 : a ∉ B1 := fun h => ha (Finset.mem_powerset.mp hB1 h)
          have ha2 : a ∉ B2 := fun h => ha (Finset.mem_powerset.mp hB2 h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro B hBs hBim
      obtain ⟨C, _, rfl⟩ := mem_image.mp hBim
      exact ha (Finset.mem_powerset.mp hBs (mem_insert_self a C))

/-- Product expansion over `A.powerset` in `ℂ`. -/
theorem sum_bernWeight_mul_prod_complex (A : Finset ℕ) (p : ℝ) (f : ℕ → ℂ) :
    ∑ B ∈ A.powerset, (bernWeight A p B : ℂ) * (∏ n ∈ B, f n) =
      ∏ n ∈ A, (((1 - p : ℝ) : ℂ) + (p : ℂ) * f n) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [bernWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
    · have h1 : ∑ B ∈ s.powerset, (bernWeight (insert a s) p B : ℂ) * ∏ n ∈ B, f n =
          ((1 - p : ℝ) : ℂ) * ∑ B ∈ s.powerset, (bernWeight s p B : ℂ) * ∏ n ∈ B, f n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hle : B.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        unfold bernWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
        push_cast
        ring
      have h2 : ∑ B ∈ s.powerset.image (insert a), (bernWeight (insert a s) p B : ℂ) * ∏ n ∈ B, f n =
          ((p : ℂ) * f a) * ∑ B ∈ s.powerset, (bernWeight s p B : ℂ) * ∏ n ∈ B, f n := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB => ?_
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          unfold bernWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
              Nat.succ_sub_succ_eq_sub, pow_succ, Finset.prod_insert haB]
          push_cast
          ring
        · intro B1 hB1 B2 hB2 heq
          have ha1 : a ∉ B1 := fun h => ha (Finset.mem_powerset.mp hB1 h)
          have ha2 : a ∉ B2 := fun h => ha (Finset.mem_powerset.mp hB2 h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro B hBs hBim
      obtain ⟨C, _, rfl⟩ := mem_image.mp hBim
      exact ha (Finset.mem_powerset.mp hBs (mem_insert_self a C))

/-- Elementary quadratic upper bound for `exp` on `[-1, 1]`. -/
theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_bound hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add] at h
  rw [abs_le] at h
  have h1 : |u| ^ 2 = u ^ 2 := sq_abs u
  rw [h1] at h
  norm_num at h
  nlinarith [sq_nonneg u]

/-- Elementary MGF bound for a centered Bernoulli variable with step `|t| ≤ 1`. -/
theorem bernoulli_mgf_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    (1 - p) * Real.exp (-p * t) + p * Real.exp ((1 - p) * t) ≤ Real.exp (t ^ 2) := by
  have h1 : |-p * t| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp0]
    nlinarith [abs_nonneg t]
  have h2 : |(1 - p) * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    nlinarith [abs_nonneg t]
  have he1 := exp_le_one_add_add_sq h1
  have he2 := exp_le_one_add_add_sq h2
  have hcomb : (1 - p) * Real.exp (-p * t) + p * Real.exp ((1 - p) * t) ≤ 1 + p * (1 - p) * t ^ 2 := by
    nlinarith
  have hp1p : p * (1 - p) ≤ 1 := by nlinarith
  have hle : 1 + p * (1 - p) * t ^ 2 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  exact le_trans (le_trans hcomb hle) (by linarith [Real.add_one_le_exp (t ^ 2)])

/-- Elementary Chernoff bound for `|recSumR B - p * recSumR A| ≥ 1` when `A ⊆ Icc M N`. -/
theorem sum_bernWeight_abs_sub_ge_one_le {A : Finset ℕ} {M N : ℕ} {p : ℝ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (hA : A ⊆ Finset.Icc M N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ B ∈ A.powerset.filter (fun B => 1 ≤ |recSumR B - p * recSumR A|), bernWeight A p B ≤
      2 * Real.exp (-((M : ℝ) ^ 2) / (4 * (N : ℝ))) := by
  set μ : ℝ := p * recSumR A
  set lam : ℝ := (M : ℝ) ^ 2 / (2 * (N : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_M : lam ≤ (M : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hMN_r : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    nlinarith
  have hAcard : (A.card : ℝ) ≤ (N : ℝ) := by
    have h1 : A.card ≤ (Finset.Icc 1 N).card :=
      Finset.card_le_card (hA.trans (Finset.Icc_subset_Icc_left hM))
    simp only [Nat.card_Icc] at h1
    have : A.card ≤ N := by omega
    exact_mod_cast this
  -- One-sided Chernoff bound for `s ∈ {-1, 1}`.
  have honeside : ∀ s : ℝ, |s| = 1 →
      ∑ B ∈ A.powerset.filter (fun B => 1 ≤ s * (recSumR B - μ)), bernWeight A p B ≤
        Real.exp (-((M : ℝ) ^ 2) / (4 * (N : ℝ))) := by
    intro s hs
    have hmgf : ∑ B ∈ A.powerset, bernWeight A p B * Real.exp (s * lam * (recSumR B - μ)) ≤
        Real.exp (lam ^ 2 * (N : ℝ) / (M : ℝ) ^ 2) := by
      have hexp_split : ∀ B ∈ A.powerset,
          bernWeight A p B * Real.exp (s * lam * (recSumR B - μ)) =
            Real.exp (-(s * lam * μ)) * (bernWeight A p B * ∏ n ∈ B, Real.exp (s * lam / (n : ℝ))) := by
        intro B _
        rw [← Real.exp_sum]
        have hsum : ∑ n ∈ B, s * lam / (n : ℝ) = s * lam * recSumR B := by
          unfold recSumR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        rw [hsum]
        have he : Real.exp (-(s * lam * μ)) * Real.exp (s * lam * recSumR B) =
            Real.exp (s * lam * (recSumR B - μ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← he]; ring
      rw [Finset.sum_congr rfl hexp_split, ← Finset.mul_sum, sum_bernWeight_mul_prod_real]
      have hmu_eq : -(s * lam * μ) = ∑ n ∈ A, (-(p * (s * lam / (n : ℝ)))) := by
        simp only [μ, recSumR, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hmu_eq, Real.exp_sum, ← Finset.prod_mul_distrib]
      have hprod_le : ∏ n ∈ A, (Real.exp (-(p * (s * lam / (n : ℝ)))) *
            ((1 - p) + p * Real.exp (s * lam / (n : ℝ)))) ≤
          ∏ n ∈ A, Real.exp ((s * lam / (n : ℝ)) ^ 2) := by
        have h1p : 0 ≤ 1 - p := by linarith
        gcongr with n hn
        have hnM : M ≤ n := (mem_Icc.mp (hA hn)).1
        have hnM_r : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
        have ht : |s * lam / (n : ℝ)| ≤ 1 := by
          rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hlam_pos,
              abs_of_pos (lt_of_lt_of_le hMpos hnM_r), div_le_one (lt_of_lt_of_le hMpos hnM_r)]
          linarith
        have hrew : Real.exp (-(p * (s * lam / (n : ℝ)))) *
            ((1 - p) + p * Real.exp (s * lam / (n : ℝ))) =
            (1 - p) * Real.exp (-p * (s * lam / (n : ℝ))) +
            p * Real.exp ((1 - p) * (s * lam / (n : ℝ))) := by
          rw [mul_add, mul_comm (Real.exp _) (1 - p), ← mul_assoc, mul_comm (Real.exp _) p,
              mul_assoc, ← Real.exp_add]
          have h1 : -(p * (s * lam / (n : ℝ))) = -p * (s * lam / (n : ℝ)) := by ring
          have h2 : -p * (s * lam / (n : ℝ)) + s * lam / (n : ℝ) = (1 - p) * (s * lam / (n : ℝ)) := by ring
          rw [h1, h2]
        rw [hrew]
        exact bernoulli_mgf_le hp0 hp1 ht
      calc ∏ n ∈ A, (Real.exp (-(p * (s * lam / (n : ℝ)))) *
              ((1 - p) + p * Real.exp (s * lam / (n : ℝ))))
          ≤ ∏ n ∈ A, Real.exp ((s * lam / (n : ℝ)) ^ 2) := hprod_le
        _ = Real.exp (∑ n ∈ A, (s * lam / (n : ℝ)) ^ 2) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (lam ^ 2 * (N : ℝ) / (M : ℝ) ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
            calc ∑ n ∈ A, (s * lam / (n : ℝ)) ^ 2
                ≤ ∑ _n ∈ A, (lam / (M : ℝ)) ^ 2 := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  have hnM : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (mem_Icc.mp (hA hn)).1
                  have h1 : (s * lam / (n : ℝ)) ^ 2 = (lam / (n : ℝ)) ^ 2 := by
                    rw [mul_div_assoc, mul_pow, hs2, one_mul]
                  rw [h1]
                  gcongr
              _ = (A.card : ℝ) * (lam / (M : ℝ)) ^ 2 := by simp
              _ ≤ (N : ℝ) * (lam / (M : ℝ)) ^ 2 := by gcongr
              _ = lam ^ 2 * (N : ℝ) / (M : ℝ) ^ 2 := by ring
    -- Markov with `exp(lam)`.
    have hmarkov : Real.exp lam *
        (∑ B ∈ A.powerset.filter (fun B => 1 ≤ s * (recSumR B - μ)), bernWeight A p B) ≤
        ∑ B ∈ A.powerset, bernWeight A p B * Real.exp (s * lam * (recSumR B - μ)) := by
      rw [Finset.mul_sum]
      calc ∑ B ∈ A.powerset.filter (fun B => 1 ≤ s * (recSumR B - μ)), Real.exp lam * bernWeight A p B
          ≤ ∑ B ∈ A.powerset.filter (fun B => 1 ≤ s * (recSumR B - μ)),
              bernWeight A p B * Real.exp (s * lam * (recSumR B - μ)) := by
            refine Finset.sum_le_sum fun B hB => ?_
            have hge1 := (mem_filter.mp hB).2
            rw [mul_comm (Real.exp lam)]
            refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp0 hp1 B)
            apply Real.exp_le_exp.mpr
            have : s * lam * (recSumR B - μ) = lam * (s * (recSumR B - μ)) := by ring
            rw [this]
            nlinarith
        _ ≤ ∑ B ∈ A.powerset, bernWeight A p B * Real.exp (s * lam * (recSumR B - μ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun B _ _ => mul_nonneg (bernWeight_nonneg hp0 hp1 B) (Real.exp_pos _).le)
    have hcomb := le_trans hmarkov hmgf
    have hdiv : ∑ B ∈ A.powerset.filter (fun B => 1 ≤ s * (recSumR B - μ)), bernWeight A p B ≤
        Real.exp (-lam) * Real.exp (lam ^ 2 * (N : ℝ) / (M : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-lam)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
      exact this
    rw [← Real.exp_add] at hdiv
    have hexp_eq : -lam + lam ^ 2 * (N : ℝ) / (M : ℝ) ^ 2 = -((M : ℝ) ^ 2) / (4 * (N : ℝ)) := by
      simp only [lam]
      field_simp
      ring
    rwa [hexp_eq] at hdiv
  -- Union bound over `s = 1` and `s = -1`.
  have hsub : A.powerset.filter (fun B => 1 ≤ |recSumR B - μ|) ⊆
      A.powerset.filter (fun B => 1 ≤ (1 : ℝ) * (recSumR B - μ)) ∪
      A.powerset.filter (fun B => 1 ≤ (-1 : ℝ) * (recSumR B - μ)) := by
    intro B hB
    simp only [mem_filter, mem_union] at hB ⊢
    rcases le_abs.mp hB.2 with h1 | h2
    · left; exact ⟨hB.1, by linarith⟩
    · right; exact ⟨hB.1, by linarith⟩
  calc ∑ B ∈ A.powerset.filter (fun B => 1 ≤ |recSumR B - μ|), bernWeight A p B
      ≤ ∑ B ∈ A.powerset.filter (fun B => 1 ≤ (1 : ℝ) * (recSumR B - μ)) ∪
          A.powerset.filter (fun B => 1 ≤ (-1 : ℝ) * (recSumR B - μ)), bernWeight A p B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => bernWeight_nonneg hp0 hp1 B)
    _ ≤ (∑ B ∈ A.powerset.filter (fun B => 1 ≤ (1 : ℝ) * (recSumR B - μ)), bernWeight A p B) +
        (∑ B ∈ A.powerset.filter (fun B => 1 ≤ (-1 : ℝ) * (recSumR B - μ)), bernWeight A p B) := by
        have h := Finset.sum_union_inter
          (s₁ := A.powerset.filter (fun B => 1 ≤ (1 : ℝ) * (recSumR B - μ)))
          (s₂ := A.powerset.filter (fun B => 1 ≤ (-1 : ℝ) * (recSumR B - μ)))
          (f := bernWeight A p)
        have hnn : 0 ≤ ∑ B ∈ A.powerset.filter (fun B => 1 ≤ (1 : ℝ) * (recSumR B - μ)) ∩
            A.powerset.filter (fun B => 1 ≤ (-1 : ℝ) * (recSumR B - μ)), bernWeight A p B :=
          Finset.sum_nonneg fun B _ => bernWeight_nonneg hp0 hp1 B
        linarith
    _ ≤ Real.exp (-((M : ℝ) ^ 2) / (4 * (N : ℝ))) + Real.exp (-((M : ℝ) ^ 2) / (4 * (N : ℝ))) :=
        add_le_add (honeside 1 (by norm_num)) (honeside (-1) (by norm_num))
    _ = 2 * Real.exp (-((M : ℝ) ^ 2) / (4 * (N : ℝ))) := by ring

/-! ### Phase bounds (Fact 2.5) and Major Arc Lemma (Lemma 3.1) -/

/-- `cos (2π z) ≤ 1 - 8 z^2` for `|z| ≤ 1/2`. -/
theorem cos_two_pi_le {z : ℝ} (hz : |z| ≤ 1 / 2) :
    Real.cos (2 * Real.pi * z) ≤ 1 - 8 * z ^ 2 := by
  have h1 : Real.cos (2 * Real.pi * z) = 1 - 2 * (Real.sin (Real.pi * |z|)) ^ 2 := by
    have hcos_abs : Real.cos (2 * Real.pi * z) = Real.cos (2 * (Real.pi * |z|)) := by
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0]; ring_nf
      · rw [abs_of_neg h0, show 2 * (Real.pi * -z) = -(2 * Real.pi * z) by ring, Real.cos_neg]
    rw [hcos_abs, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * |z|)]
  rw [h1]
  have hsin : 2 * |z| ≤ Real.sin (Real.pi * |z|) := by
    have h0 : 0 ≤ Real.pi * |z| := by positivity
    have hpi2 : Real.pi * |z| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hml := Real.mul_le_sin h0 hpi2
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi * |z|) = 2 * |z| := by field_simp
    rwa [heq] at hml
  have hsq : 4 * z ^ 2 ≤ (Real.sin (Real.pi * |z|)) ^ 2 := by
    have h2 : (2 * |z|) ^ 2 ≤ (Real.sin (Real.pi * |z|)) ^ 2 := by
      nlinarith [abs_nonneg z]
    have h3 : (2 * |z|) ^ 2 = 4 * z ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    linarith
  linarith

/-- Modulus bound: `‖(1 - p) + p e(z)‖ ≤ exp (-8 p (1 - p) z^2)` for `|z| ≤ 1/2`. -/
theorem norm_bernFactor_le_exp {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz : |z| ≤ 1 / 2) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar z‖ ≤ Real.exp (-8 * p * (1 - p) * z ^ 2) := by
  have hnorm_sq : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar z‖ ^ 2 =
      1 - 2 * p * (1 - p) * (1 - Real.cos (2 * Real.pi * z)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, eChar_re, Complex.add_im, Complex.mul_im, zero_add, eChar_im]
    have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * z)
    ring_nf at htrig ⊢
    linear_combination p ^ 2 * htrig
  have hcos := cos_two_pi_le hz
  have hsq_le : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar z‖ ^ 2 ≤
      (Real.exp (-8 * p * (1 - p) * z ^ 2)) ^ 2 := by
    rw [hnorm_sq, ← Real.exp_nat_mul]
    have h1 : 1 - 2 * p * (1 - p) * (1 - Real.cos (2 * Real.pi * z)) ≤
        1 - 16 * p * (1 - p) * z ^ 2 := by
      have : 0 ≤ p * (1 - p) := by nlinarith
      nlinarith
    have h2 : 1 - 16 * p * (1 - p) * z ^ 2 ≤ Real.exp (-(16 * p * (1 - p) * z ^ 2)) := by
      linarith [Real.add_one_le_exp (-(16 * p * (1 - p) * z ^ 2))]
    have h3 : ((2 : ℕ) : ℝ) * (-8 * p * (1 - p) * z ^ 2) = -(16 * p * (1 - p) * z ^ 2) := by
      push_cast; ring
    rw [h3]
    exact le_trans h1 h2
  nlinarith [norm_nonneg (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar z),
             Real.exp_pos (-8 * p * (1 - p) * z ^ 2)]

/-- `|sin x - x| ≤ |x|^3 / 6` for all `x : ℝ`. -/
theorem abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hpos : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y ∧ Real.sin y ≤ y := by
    intro y hy
    refine ⟨?_, Real.sin_le hy⟩
    -- Prove `0 ≤ sin y - y + y^3 / 6` via `Real.sin_gt_sub_cube`? Let's prove directly by `monotoneOn`!
    have hf : MonotoneOn (fun t : ℝ => Real.sin t - t + t ^ 3 / 6) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : deriv (fun t : ℝ => Real.sin t - t + t ^ 3 / 6) t =
            Real.cos t - 1 + t ^ 2 / 2 := by
          have h1 : HasDerivAt (fun t : ℝ => Real.sin t - t + t ^ 3 / 6)
              (Real.cos t - 1 + (3 * t ^ (3 - 1)) / 6) t := by
            have hpow : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ (3 - 1)) t := by
              simpa using hasDerivAt_pow 3 t
            exact ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add (hpow.div_const 6)
          rw [h1.deriv]; ring
        rw [hd]
        linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 by simp) hy hy
    simp only [Real.sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero] at h0
    linarith
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le]
    have ⟨h1, h2⟩ := hpos x hx
    constructor <;> linarith [pow_nonneg hx 3]
  · have hnx : 0 ≤ -x := by linarith
    have ⟨h1, h2⟩ := hpos (-x) hnx
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg hx, abs_le]
    constructor <;> linarith [pow_nonneg hnx 3]

/-- Phase bounds for centered Bernoulli factor `w = (1 - p) e(-p z) + p e((1 - p) z)` with `|z| ≤ 1/100`. -/
theorem bernFactor_centered_bounds {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz : |z| ≤ 1 / 100) :
    let w : ℂ := ((1 - p : ℝ) : ℂ) * eChar (-p * z) + (p : ℂ) * eChar ((1 - p) * z)
    (1 / 2 : ℝ) ≤ w.re ∧ |Complex.arg w| ≤ 100 * |z| ^ 3 := by
  intro w
  have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_four]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hre : (1 / 2 : ℝ) ≤ w.re := by
    have hwre : w.re = (1 - p) * Real.cos (2 * Real.pi * (-p * z)) +
        p * Real.cos (2 * Real.pi * ((1 - p) * z)) := by
      simp [w, eChar_re]
    rw [hwre]
    have hc1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (-p * z))
    have hc2 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ((1 - p) * z))
    have hsq1 : (2 * Real.pi * (-p * z)) ^ 2 ≤ 64 * z ^ 2 := by
      have h1 : |p * z| ≤ |z| := by rw [abs_mul, abs_of_nonneg hp0]; nlinarith [abs_nonneg z]
      have h2 : (p * z) ^ 2 ≤ z ^ 2 := by
        rw [← sq_abs (p * z), ← sq_abs z]; nlinarith [abs_nonneg (p * z)]
      have h3 : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith
      calc (2 * Real.pi * (-p * z)) ^ 2 = (2 * Real.pi) ^ 2 * (p * z) ^ 2 := by ring
        _ ≤ 64 * z ^ 2 := by nlinarith [sq_nonneg (p * z)]
    have hsq2 : (2 * Real.pi * ((1 - p) * z)) ^ 2 ≤ 64 * z ^ 2 := by
      have h1 : |(1 - p) * z| ≤ |z| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]; nlinarith [abs_nonneg z]
      have h2 : ((1 - p) * z) ^ 2 ≤ z ^ 2 := by
        rw [← sq_abs ((1 - p) * z), ← sq_abs z]; nlinarith [abs_nonneg ((1 - p) * z)]
      have h3 : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith
      calc (2 * Real.pi * ((1 - p) * z)) ^ 2 = (2 * Real.pi) ^ 2 * ((1 - p) * z) ^ 2 := by ring
        _ ≤ 64 * z ^ 2 := by nlinarith [sq_nonneg ((1 - p) * z)]
    have hz2 : z ^ 2 ≤ 1 / 10000 := by
      rw [← sq_abs z]; nlinarith [abs_nonneg z]
    have h1 : 1 - 32 * z ^ 2 ≤ Real.cos (2 * Real.pi * (-p * z)) := by linarith
    have h2 : 1 - 32 * z ^ 2 ≤ Real.cos (2 * Real.pi * ((1 - p) * z)) := by linarith
    have h1p : 0 ≤ 1 - p := by linarith
    nlinarith
  have him : |w.im| ≤ 50 * |z| ^ 3 := by
    have hwim : w.im = (1 - p) * Real.sin (2 * Real.pi * (-p * z)) +
        p * Real.sin (2 * Real.pi * ((1 - p) * z)) := by
      simp [w, eChar_im]
    rw [hwim]
    set a := 2 * Real.pi * (-p * z)
    set b := 2 * Real.pi * ((1 - p) * z)
    have hlin : (1 - p) * a + p * b = 0 := by simp only [a, b]; ring
    have heq : (1 - p) * Real.sin a + p * Real.sin b =
        (1 - p) * (Real.sin a - a) + p * (Real.sin b - b) := by linarith
    rw [heq]
    have ha_le : |a| ≤ 2 * Real.pi * |z| := by
      have h1 : |a| = 2 * Real.pi * p * |z| := by
        dsimp only [a]
        rw [abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi0, abs_of_nonneg hp0]
        ring
      rw [h1]
      have : 0 ≤ 2 * Real.pi * |z| := by positivity
      nlinarith
    have hb_le : |b| ≤ 2 * Real.pi * |z| := by
      have h1 : |b| = 2 * Real.pi * (1 - p) * |z| := by
        dsimp only [b]
        rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi0,
            abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
        ring
      rw [h1]
      have : 0 ≤ 2 * Real.pi * |z| := by positivity
      nlinarith
    have ha3 : |a| ^ 3 ≤ (2 * Real.pi * |z|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg a) ha_le 3
    have hb3 : |b| ^ 3 ≤ (2 * Real.pi * |z|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg b) hb_le 3
    have hpi3 : (2 * Real.pi) ^ 3 / 6 ≤ 50 := by
      have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [sq_nonneg Real.pi]
    have h1p : 0 ≤ 1 - p := by linarith
    calc |(1 - p) * (Real.sin a - a) + p * (Real.sin b - b)|
        ≤ |(1 - p) * (Real.sin a - a)| + |p * (Real.sin b - b)| := abs_add_le _ _
      _ = (1 - p) * |Real.sin a - a| + p * |Real.sin b - b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1p, abs_of_nonneg hp0]
      _ ≤ (1 - p) * (|a| ^ 3 / 6) + p * (|b| ^ 3 / 6) := by
          gcongr
          · exact abs_sin_sub_le a
          · exact abs_sin_sub_le b
      _ ≤ (1 - p) * ((2 * Real.pi * |z|) ^ 3 / 6) + p * ((2 * Real.pi * |z|) ^ 3 / 6) := by
          gcongr
      _ = ((2 * Real.pi) ^ 3 / 6) * |z| ^ 3 := by ring
      _ ≤ 50 * |z| ^ 3 := by gcongr
  refine ⟨hre, ?_⟩
  have hre_pos : 0 < w.re := by linarith
  have harg : Complex.arg w = Real.arctan (w.im / w.re) := by
    have htan : Real.tan (Complex.arg w) = w.im / w.re := Complex.tan_arg w
    have hlt1 : -(Real.pi / 2) < Complex.arg w := by
      have h := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
      have hneg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre_pos)
      exact hneg
    have hlt2 : Complex.arg w < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    rw [← htan, Real.arctan_tan hlt1 hlt2]
  rw [harg]
  have harctan_le : ∀ u : ℝ, |Real.arctan u| ≤ |u| := by
    intro u
    have hmono : ∀ v : ℝ, 0 ≤ v → Real.arctan v ≤ v := by
      intro v hv
      have hdiff : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - Real.arctan t) (1 - 1 / (1 + t ^ 2)) t :=
        fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
      have hf : MonotoneOn (fun t : ℝ => t - Real.arctan t) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_id.sub Real.continuous_arctan).continuousOn
        · exact fun t _ => (hdiff t).differentiableAt.differentiableWithinAt
        · intro t _
          rw [(hdiff t).deriv]
          have h1 : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity)
          linarith
      have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show v ∈ Set.Ici 0 from hv) hv
      simp at h0
      linarith
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hu), abs_of_nonneg hu]
      exact hmono u hu
    · have hnu : 0 ≤ -u := by linarith
      rw [abs_of_neg (Real.arctan_lt_zero.mpr hu), abs_of_neg hu, ← Real.arctan_neg]
      exact hmono (-u) hnu
  calc |Real.arctan (w.im / w.re)| ≤ |w.im / w.re| := harctan_le _
    _ = |w.im| / w.re := by rw [abs_div, abs_of_pos hre_pos]
    _ ≤ (50 * |z| ^ 3) / (1 / 2) := div_le_div₀ (by positivity) him (by norm_num) hre
    _ = 100 * |z| ^ 3 := by ring

/-- If every factor has positive real part and the sum of `|arg|` is at most `π / 4`, then the
product has nonnegative real part. -/
theorem re_prod_nonneg_of_sum_arg_le {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (hsum : ∑ i ∈ s, |Complex.arg (w i)| ≤ Real.pi / 4) :
    0 ≤ (∏ i ∈ s, w i).re := by
  have hprod : ∏ i ∈ s, w i =
      ((∏ i ∈ s, ‖w i‖ : ℝ) : ℂ) * Complex.exp ((∑ i ∈ s, Complex.arg (w i) : ℝ) * Complex.I) := by
    have hfactor : ∀ i ∈ s, w i = (‖w i‖ : ℂ) * Complex.exp ((Complex.arg (w i) : ℝ) * Complex.I) :=
      fun i _ => (Complex.norm_mul_exp_arg_mul_I (w i)).symm
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    · push_cast; rfl
    · rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_mul]
  rw [hprod]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  refine mul_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _) ?_
  apply Real.cos_nonneg_of_mem_Icc
  have habs : |∑ i ∈ s, Complex.arg (w i)| ≤ Real.pi / 4 :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) hsum
  rw [abs_le] at habs
  constructor <;> linarith [Real.pi_pos]

/-- Major arc lower bound (Lemma 3.1 of Liu–Sawhney): for `N` sufficiently large, any `A ⊆ Icc M N`
with `N / 17 ≤ M ≤ N` and `|A| ≥ (9/10) N`, any `p ∈ [1/10, 1/2]`, and `x / Q = p * recSumR A`
with `M ≤ Q`, the major arc real-part sum over `2 * |h| ≤ M` is at least `3 / 4`. -/
theorem major_arc_lower_bound :
    ∀ᶠ N : ℕ in atTop,
      ∀ (M Q : ℕ) (x : ℤ) (A : Finset ℕ) (p : ℝ),
        (N : ℝ) / 17 ≤ (M : ℝ) → M ≤ N → M ≤ Q →
        A ⊆ Finset.Icc M N → (9 / 10 : ℝ) * (N : ℝ) ≤ (A.card : ℝ) →
        (1 / 10 : ℝ) ≤ p → p ≤ (1 / 2 : ℝ) →
        (x : ℝ) / (Q : ℝ) = p * recSumR A →
        (3 / 4 : ℝ) ≤ ∑ h ∈ (hRange Q).filter (fun h => 2 * |h| ≤ (M : ℤ)),
          (eChar (-((h : ℝ) * (x : ℝ) / (Q : ℝ))) *
            ∏ n ∈ A, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))).re := by
  -- We need `N` large enough that:
  -- 1) `17 * N^(-2/5) ≤ 1/100`
  -- 2) `100 * 17^3 * N^(-1/5) ≤ π / 4`
  -- 3) `(N + 1) * exp (- (1/2) * N^(1/5)) ≤ 1/4`
  have h1 : ∀ᶠ N : ℕ in atTop, (100 * 17 ^ 3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 5) ≤ Real.pi / 4 := by
    have ht0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 5 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun N : ℕ => (100 * 17 ^ 3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0) := by
      have := ht0.const_mul (100 * 17 ^ 3 : ℝ)
      simp only [mul_zero, show -(1 / 5 : ℝ) = -(1 : ℝ) / 5 by ring] at this
      exact this
    exact ht.eventually (ge_mem_nhds (by positivity))
  have h2 : ∀ᶠ N : ℕ in atTop, (17 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 5) ≤ 1 / 100 := by
    have ht0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 / 5 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun N : ℕ => (17 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 5)) atTop (nhds 0) := by
      have := ht0.const_mul (17 : ℝ)
      simp only [mul_zero, show -(2 / 5 : ℝ) = -(2 : ℝ) / 5 by ring] at this
      exact this
    exact ht.eventually (ge_mem_nhds (by norm_num))
  have h3 : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) * Real.exp (-((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5))) ≤ 1 / 4 := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (1000000 : ℝ)), eventually_ge_atTop 2] with N hN hN2
    set y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 5)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hy5 : y ^ 5 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hexp_ge : ((y / 2) ^ 6 / (Nat.factorial 6 : ℝ)) ≤ Real.exp (y / 2) :=
      Real.pow_div_factorial_le_exp (y / 2) (by linarith) 6
    have hexp_pos : 0 < Real.exp (y / 2) := Real.exp_pos _
    rw [show -((1 / 2 : ℝ) * y) = -(y / 2) by ring, Real.exp_neg, mul_inv_le_iff₀ hexp_pos]
    have hpoly : (N : ℝ) + 1 ≤ (1 / 4 : ℝ) * ((y / 2) ^ 6 / (Nat.factorial 6 : ℝ)) := by
      rw [← hy5]
      have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac]
      have hy_pos : 0 ≤ y := by linarith
      have hy5_pos : 0 ≤ y ^ 5 := pow_nonneg hy_pos 5
      have h1 : 1 ≤ y ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ y) 5]
      have h6 : y ^ 6 = y * y ^ 5 := by ring
      nlinarith
    linarith
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1000] with N h1N h2N h3N hN1000
  intro M Q x A p hM_lo hMN hMQ hA hAcard hp_lo hp_hi hxQ
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lo
  have hMnat_pos : 0 < M := by exact_mod_cast hMpos
  have hQpos : 0 < Q := lt_of_lt_of_le hMnat_pos hMQ
  -- Split `S_maj = {h ∈ hRange Q : 2 * |h| ≤ M}` into `S_small = {|h| ≤ N^(3/5)}` and `S_tail = S_maj \ S_small`.
  set H : ℤ := (⌊(N : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℤ)
  set Smaj : Finset ℤ := (hRange Q).filter (fun h => 2 * |h| ≤ (M : ℤ))
  set Ssmall : Finset ℤ := Smaj.filter (fun h => |h| ≤ H)
  set Stail : Finset ℤ := Smaj.filter (fun h => H < |h|)
  have hpart : Smaj = Ssmall ∪ Stail := by
    ext h; simp only [Ssmall, Stail, mem_union, mem_filter]; constructor
    · intro hh
      by_cases hle : |h| ≤ H
      · left; exact ⟨hh, hle⟩
      · right; exact ⟨hh, by omega⟩
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
  have hdisj : Disjoint Ssmall Stail := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    omega
  -- Define the summand `F h`.
  let F : ℤ → ℂ := fun h =>
    eChar (-((h : ℝ) * (x : ℝ) / (Q : ℝ))) *
      ∏ n ∈ A, (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ)))
  -- Rewrite `F h` as centered product.
  have hF_eq : ∀ h : ℤ, F h = ∏ n ∈ A,
      (((1 - p : ℝ) : ℂ) * eChar (-p * ((h : ℝ) / (n : ℝ))) +
        (p : ℂ) * eChar ((1 - p) * ((h : ℝ) / (n : ℝ)))) := by
    intro h
    dsimp only [F]
    have hphase : -((h : ℝ) * (x : ℝ) / (Q : ℝ)) = ∑ n ∈ A, (-p * ((h : ℝ) / (n : ℝ))) := by
      have h1 : (h : ℝ) * (x : ℝ) / (Q : ℝ) = (h : ℝ) * ((x : ℝ) / (Q : ℝ)) := by ring
      rw [h1, hxQ]
      unfold recSumR
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hphase, eChar_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [mul_add, mul_comm (eChar _) ((1 - p : ℝ) : ℂ), ← mul_assoc,
        mul_comm (eChar _) (p : ℂ), mul_assoc, ← eChar_add]
    have h2 : -p * ((h : ℝ) / (n : ℝ)) + (h : ℝ) / (n : ℝ) = (1 - p) * ((h : ℝ) / (n : ℝ)) := by ring
    rw [h2]
  -- 1) On `Ssmall`: every term has `(F h).re ≥ 0`, and `0 ∈ Ssmall` with `(F 0).re = 1`.
  have h0_mem : (0 : ℤ) ∈ Ssmall := by
    simp only [Ssmall, Smaj, mem_filter, abs_zero, mul_zero]
    refine ⟨⟨zero_mem_hRange hQpos, Nat.cast_nonneg M⟩, Nat.cast_nonneg _⟩
  have hF0 : (F 0).re = 1 := by
    simp [F, eChar_zero]
  have hsmall_nonneg : ∀ h ∈ Ssmall, 0 ≤ (F h).re := by
    intro h hh
    rw [hF_eq h]
    have hh_le : (|h| : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
      have h1 : |h| ≤ H := (mem_filter.mp hh).2
      have h2 : ((|h| : ℤ) : ℝ) ≤ (H : ℝ) := Int.cast_le.mpr h1
      have h3 : (H : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
        simp only [H, Int.cast_natCast]
        exact Nat.floor_le (by positivity)
      simpa using le_trans h2 h3
    have hfactor : ∀ n ∈ A,
        (1 / 2 : ℝ) ≤ (((1 - p : ℝ) : ℂ) * eChar (-p * ((h : ℝ) / (n : ℝ))) +
          (p : ℂ) * eChar ((1 - p) * ((h : ℝ) / (n : ℝ)))).re ∧
        |Complex.arg (((1 - p : ℝ) : ℂ) * eChar (-p * ((h : ℝ) / (n : ℝ))) +
          (p : ℂ) * eChar ((1 - p) * ((h : ℝ) / (n : ℝ))))| ≤
          100 * |(h : ℝ) / (n : ℝ)| ^ 3 := by
      intro n hn
      have hnM : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (mem_Icc.mp (hA hn)).1
      have hnN : (N : ℝ) / 17 ≤ (n : ℝ) := le_trans hM_lo hnM
      have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hnN
      have hz_le : |(h : ℝ) / (n : ℝ)| ≤ 17 * (N : ℝ) ^ (-(2 : ℝ) / 5) := by
        rw [abs_div, abs_of_pos hnpos]
        calc |(h : ℝ)| / (n : ℝ)
            ≤ (N : ℝ) ^ ((3 : ℝ) / 5) / ((N : ℝ) / 17) := by
              have habs : |(h : ℝ)| ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by exact_mod_cast hh_le
              exact div_le_div₀ (by positivity) habs (by positivity) hnN
          _ = 17 * ((N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ (-(1 : ℝ))) := by
              rw [Real.rpow_neg_one]; ring
          _ = 17 * (N : ℝ) ^ (((3 : ℝ) / 5) + (-(1 : ℝ))) := by rw [← Real.rpow_add hNpos]
          _ = 17 * (N : ℝ) ^ (-(2 : ℝ) / 5) := by norm_num
      exact bernFactor_centered_bounds (by linarith) (by linarith) (le_trans hz_le h2N)
    refine re_prod_nonneg_of_sum_arg_le A _ ?_
    have hAcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have h1 : A.card ≤ (Finset.Icc 1 N).card :=
        Finset.card_le_card (hA.trans (Finset.Icc_subset_Icc_left hMnat_pos))
      simp only [Nat.card_Icc] at h1
      have : A.card ≤ N := by omega
      exact_mod_cast this
    calc ∑ n ∈ A, |Complex.arg (((1 - p : ℝ) : ℂ) * eChar (-p * ((h : ℝ) / (n : ℝ))) +
            (p : ℂ) * eChar ((1 - p) * ((h : ℝ) / (n : ℝ))))|
        ≤ ∑ n ∈ A, 100 * |(h : ℝ) / (n : ℝ)| ^ 3 := Finset.sum_le_sum fun n hn => (hfactor n hn).2
      _ ≤ ∑ _n ∈ A, 100 * (17 * (N : ℝ) ^ (-(2 : ℝ) / 5)) ^ 3 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnM : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (mem_Icc.mp (hA hn)).1
          have hnN : (N : ℝ) / 17 ≤ (n : ℝ) := le_trans hM_lo hnM
          have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hnN
          have hz_le : |(h : ℝ) / (n : ℝ)| ≤ 17 * (N : ℝ) ^ (-(2 : ℝ) / 5) := by
            rw [abs_div, abs_of_pos hnpos]
            calc |(h : ℝ)| / (n : ℝ)
                ≤ (N : ℝ) ^ ((3 : ℝ) / 5) / ((N : ℝ) / 17) := by
                  have habs : |(h : ℝ)| ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by exact_mod_cast hh_le
                  exact div_le_div₀ (by positivity) habs (by positivity) hnN
              _ = 17 * ((N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ (-(1 : ℝ))) := by
                  rw [Real.rpow_neg_one]; ring
              _ = 17 * (N : ℝ) ^ (((3 : ℝ) / 5) + (-(1 : ℝ))) := by rw [← Real.rpow_add hNpos]
              _ = 17 * (N : ℝ) ^ (-(2 : ℝ) / 5) := by norm_num
          gcongr
      _ = (A.card : ℝ) * (100 * (17 * (N : ℝ) ^ (-(2 : ℝ) / 5)) ^ 3) := by simp
      _ ≤ (N : ℝ) * (100 * (17 * (N : ℝ) ^ (-(2 : ℝ) / 5)) ^ 3) := by gcongr
      _ = (100 * 17 ^ 3 : ℝ) * ((N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (-(2 : ℝ) / 5)) ^ (3 : ℕ)) := by
          rw [Real.rpow_one]; ring
      _ = (100 * 17 ^ 3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
          norm_num
      _ ≤ Real.pi / 4 := h1N
  have hsmall_ge : (1 : ℝ) ≤ ∑ h ∈ Ssmall, (F h).re := by
    calc (1 : ℝ) = (F 0).re := hF0.symm
      _ ≤ ∑ h ∈ Ssmall, (F h).re := Finset.single_le_sum hsmall_nonneg h0_mem
  -- 2) On `Stail`: `|∑ h ∈ Stail, (F h).re| ≤ ∑ h ∈ Stail, ‖F h‖ ≤ 1 / 4`.
  have htail_le : ∑ h ∈ Stail, ‖F h‖ ≤ 1 / 4 := by
    have hcard_tail : (Stail.card : ℝ) ≤ (N : ℝ) + 1 := by
      have hsub2 : Stail ⊆ Finset.Icc (-((M : ℤ) / 2)) ((M : ℤ) / 2) := by
        intro h hh
        have hm := (mem_filter.mp (mem_filter.mp hh).1).2
        rw [mem_Icc]
        have hle : |h| ≤ (M : ℤ) / 2 := by omega
        exact abs_le.mp hle
      have h2 : Stail.card ≤ (Finset.Icc (-((M : ℤ) / 2)) ((M : ℤ) / 2)).card := Finset.card_le_card hsub2
      rw [Int.card_Icc] at h2
      have h3 : Stail.card ≤ M + 1 := by omega
      have h4 : Stail.card ≤ N + 1 := by omega
      exact_mod_cast h4
    have hterm_le : ∀ h ∈ Stail, ‖F h‖ ≤ Real.exp (-((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5))) := by
      intro h hh
      have hmaj := (mem_filter.mp (mem_filter.mp hh).1).2
      have hgt : H < |h| := (mem_filter.mp hh).2
      have habs_gt : (N : ℝ) ^ ((3 : ℝ) / 5) < |(h : ℝ)| := by
        have h1 : (H : ℝ) + 1 ≤ (|h| : ℝ) := by
          have : H + 1 ≤ |h| := by omega
          exact_mod_cast this
        have h2 : (N : ℝ) ^ ((3 : ℝ) / 5) < (H : ℝ) + 1 := by
          simp only [H, Int.cast_natCast]
          exact Nat.lt_floor_add_one _
        have h3 : (|h| : ℝ) = |(h : ℝ)| := by exact_mod_cast rfl
        linarith
      dsimp only [F]
      rw [norm_mul, norm_eChar, one_mul, norm_prod]
      have hprod_le : ∏ n ∈ A, ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ))‖ ≤
          ∏ n ∈ A, Real.exp (-8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2) := by
        gcongr with n hn
        have hnM : M ≤ n := (mem_Icc.mp (hA hn)).1
        have hz : |(h : ℝ) / (n : ℝ)| ≤ 1 / 2 := by
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hMnat_pos hnM)
          rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
          have h2 : 2 * |(h : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hmaj
          have hnM_r : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
          linarith
        exact norm_bernFactor_le_exp (by linarith) (by linarith) hz
      calc ∏ n ∈ A, ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar ((h : ℝ) / (n : ℝ))‖
          ≤ ∏ n ∈ A, Real.exp (-8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2) := hprod_le
        _ = Real.exp (∑ n ∈ A, -8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (-((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5))) := by
            apply Real.exp_le_exp.mpr
            have hp1p : (9 / 100 : ℝ) ≤ p * (1 - p) := by nlinarith
            have hsum_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5) ≤
                ∑ n ∈ A, 8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2 := by
              have hterm : ∀ n ∈ A,
                  8 * (9 / 100 : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2 ≤
                    8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2 := by
                intro n hn
                have hnN : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (mem_Icc.mp (hA hn)).2
                have hnpos : (0 : ℝ) < (n : ℝ) := by
                  have := (mem_Icc.mp (hA hn)).1; exact_mod_cast (lt_of_lt_of_le hMnat_pos this)
                have hdiv : (N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ) ≤ |(h : ℝ)| / (n : ℝ) := by
                  exact div_le_div₀ (by positivity) habs_gt.le hnpos hnN
                have hsq : ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2 ≤ ((h : ℝ) / (n : ℝ)) ^ 2 := by
                  have h1 : (|(h : ℝ)| / (n : ℝ)) ^ 2 = ((h : ℝ) / (n : ℝ)) ^ 2 := by
                    rw [div_pow, div_pow, sq_abs]
                  rw [← h1]
                  exact pow_le_pow_left₀ (by positivity) hdiv 2
                nlinarith [show (0 : ℝ) ≤ ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2 by positivity]
              calc (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5)
                  ≤ ((9 / 10 : ℝ) * (N : ℝ)) * (8 * (9 / 100 : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2) := by
                    have hr : (N : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2 =
                        (N : ℝ) ^ ((1 : ℝ) / 5) := by
                      rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
                      norm_num
                      rw [mul_div_assoc', ← Real.rpow_one_add' hNpos.le (by norm_num)]
                      have h2 : (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
                      rw [h2, ← Real.rpow_sub hNpos]
                      norm_num
                    have hmul : ((9 / 10 : ℝ) * (N : ℝ)) * (8 * (9 / 100 : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2) =
                        (648 / 1000 : ℝ) * ((N : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2) := by ring
                    rw [hmul, hr]
                    have : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by positivity
                    linarith
                _ ≤ (A.card : ℝ) * (8 * (9 / 100 : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2) := by
                    gcongr
                _ = ∑ _n ∈ A, 8 * (9 / 100 : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 5) / (N : ℝ)) ^ 2 := by simp
                _ ≤ ∑ n ∈ A, 8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm
            have hneg : ∑ n ∈ A, -8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2 =
                -(∑ n ∈ A, 8 * p * (1 - p) * ((h : ℝ) / (n : ℝ)) ^ 2) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun _ _ => by ring
            linarith
    calc ∑ h ∈ Stail, ‖F h‖
        ≤ ∑ _h ∈ Stail, Real.exp (-((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5))) :=
          Finset.sum_le_sum hterm_le
      _ = (Stail.card : ℝ) * Real.exp (-((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5))) := by simp
      _ ≤ ((N : ℝ) + 1) * Real.exp (-((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5))) := by gcongr
      _ ≤ 1 / 4 := h3N
  have htail_ge : -(1 / 4 : ℝ) ≤ ∑ h ∈ Stail, (F h).re := by
    have h1 : -(∑ h ∈ Stail, ‖F h‖) ≤ ∑ h ∈ Stail, (F h).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun h _ => ?_
      have := Complex.abs_re_le_norm (F h)
      linarith [(abs_le.mp this).1]
    linarith
  rw [hpart, Finset.sum_union hdisj]
  linarith

end Erdos294
