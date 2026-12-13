module

public import Erdos294.Defs
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-!
# Elementary Prime, Smoothness, and Multiplicity Bounds for Erdős Problem #294

All prime-counting estimates are derived directly from Mathlib's `Chebyshev` and `Bertrand`
modules without assuming the Prime Number Theorem or Mertens's theorem.
-/

@[expose] public section

open Filter Finset Real

namespace Erdos294

/-- Total number of prime factors of `n` counted with multiplicity (`Ω(n)`). -/
def bigOmega (n : ℕ) : ℕ :=
  n.factorization.sum fun _ a => a

/-- Maximum prime-power exponent in the factorization of `n` (`Ω̃(n)`). -/
def maxExp (n : ℕ) : ℕ :=
  n.factorization.support.sup n.factorization

/-- `n` is `S`-smooth if every prime power dividing `n` is at most `S`. -/
def IsSmooth (S n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ^ (n.factorization p) ≤ S

instance decidableIsSmooth (S n : ℕ) : Decidable (IsSmooth S n) := by
  unfold IsSmooth
  infer_instance

/-- The set of prime powers `q = p^a ≤ S` with `1 ≤ a ≤ B`. -/
def QSet (S B : ℕ) : Finset ℕ :=
  (Finset.Icc 2 S).filter (fun q => IsPrimePow q ∧ maxExp q ≤ B)

/-- The least common multiple `Q = [QSet S B]`. -/
def QVal (S B : ℕ) : ℕ :=
  (QSet S B).lcm id

/-- The good smooth set `A ⊆ [M, N]` with bounded exponents and total multiplicity. -/
def goodSet (M N S B : ℕ) : Finset ℕ :=
  (Finset.Icc M N).filter (fun n => IsSmooth S n ∧ maxExp n ≤ B ∧ bigOmega n ≤ 2 * B)

/-! ### Basic properties of `bigOmega`, `maxExp`, `IsSmooth`, `QSet`, `QVal` -/

theorem bigOmega_zero : bigOmega 0 = 0 := by simp [bigOmega]

theorem bigOmega_one : bigOmega 1 = 0 := by simp [bigOmega]

theorem bigOmega_prime {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  simp [bigOmega, hp.factorization]

theorem bigOmega_prime_pow {p a : ℕ} (hp : p.Prime) : bigOmega (p ^ a) = a := by
  by_cases ha : a = 0
  · simp [ha, bigOmega_one]
  · simp [bigOmega, hp.factorization_pow, Finsupp.sum_single_index]

theorem bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem maxExp_le_bigOmega (n : ℕ) : maxExp n ≤ bigOmega n := by
  unfold maxExp bigOmega
  rw [Finset.sup_le_iff]
  intro p hp
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp

theorem card_primeFactors_le_bigOmega (n : ℕ) : n.primeFactors.card ≤ bigOmega n := by
  unfold bigOmega
  rw [Finsupp.sum, ← Nat.support_factorization]
  calc n.factorization.support.card
      = ∑ _p ∈ n.factorization.support, 1 := by simp
    _ ≤ ∑ p ∈ n.factorization.support, n.factorization p := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)

theorem maxExp_prime {p : ℕ} (hp : p.Prime) : maxExp p = 1 := by
  unfold maxExp
  simp [hp.factorization]

theorem maxExp_prime_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : maxExp (p ^ a) = a := by
  unfold maxExp
  simp [hp.factorization_pow, ha]

theorem le_maxExp_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.factorization p ≤ maxExp n := by
  unfold maxExp
  rw [← Nat.support_factorization] at hp
  exact Finset.le_sup (f := n.factorization) hp

theorem factorization_le_maxExp (n p : ℕ) : n.factorization p ≤ maxExp n := by
  by_cases hp : p ∈ n.factorization.support
  · exact Finset.le_sup (f := n.factorization) hp
  · simp [Finsupp.notMem_support_iff.mp hp]

theorem QVal_pos (S B : ℕ) : 0 < QVal S B := by
  unfold QVal
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨q, hq, hq0⟩ := h0
  simp only [QSet, mem_filter, mem_Icc, id_eq] at hq hq0
  omega

theorem QVal_dvd_lcmUpto (S B : ℕ) : QVal S B ∣ Nat.lcmUpto S := by
  unfold QVal Nat.lcmUpto
  refine Finset.lcm_dvd fun q hq => ?_
  simp only [QSet, mem_filter, mem_Icc] at hq
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hq.1.2⟩)

theorem primorial_dvd_QVal {S B : ℕ} (hB : 1 ≤ B) : primorial S ∣ QVal S B := by
  unfold primorial QVal
  -- Product of distinct primes divides lcm if every prime is in `QSet S B`.
  have hcop : ∀ p ∈ (Finset.range (S + 1)).filter Nat.Prime, p ∣ (QSet S B).lcm id := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    refine Finset.dvd_lcm ?_
    simp only [QSet, mem_filter, mem_Icc]
    exact ⟨⟨hp.2.two_le, by omega⟩, hp.2.isPrimePow, by rw [maxExp_prime hp.2]; exact hB⟩
  -- Use `Finset.prod_primes_dvd` or induction on finset of primes.
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ (QSet S B).lcm id) →
      (∏ p ∈ s, p) ∣ (QSet S B).lcm id := by
    intro s
    induction s using Finset.induction_on with
    | empty => intros; simp
    | insert a s ha ih =>
      intro hpr hdvd
      rw [Finset.prod_insert ha]
      have ha_p : a.Prime := hpr a (mem_insert_self a s)
      have ha_dvd : a ∣ (QSet S B).lcm id := hdvd a (mem_insert_self a s)
      have hs_dvd : (∏ p ∈ s, p) ∣ (QSet S B).lcm id :=
        ih (fun p hp => hpr p (mem_insert_of_mem hp)) (fun p hp => hdvd p (mem_insert_of_mem hp))
      have hcop_a : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_p : p.Prime := hpr p (mem_insert_of_mem hp)
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes ha_p hp_p).mpr hne
      exact hcop_a.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  exact hprod _ (fun p hp => (mem_filter.mp hp).2) hcop

theorem dvd_QVal_of_smooth {n S B : ℕ} (hn : n ≠ 0) (hs : IsSmooth S n) (hmax : maxExp n ≤ B) :
    n ∣ QVal S B := by
  rw [← Nat.prod_factorization_pow_eq_self hn]
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ n.factorization.support) →
      (∏ p ∈ s, p ^ n.factorization p) ∣ QVal S B := by
    intro s
    induction s using Finset.induction_on with
    | empty => intros; simp
    | insert a s ha ih =>
      intro hmem
      rw [Finset.prod_insert ha]
      have ha_supp : a ∈ n.factorization.support := hmem a (mem_insert_self a s)
      have ha_pf : a ∈ n.primeFactors := by rwa [← Nat.support_factorization]
      have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_pf
      have ha_pos : n.factorization a ≠ 0 := Finsupp.mem_support_iff.mp ha_supp
      have ha_dvd : a ^ n.factorization a ∣ QVal S B := by
        refine Finset.dvd_lcm ?_
        simp only [QSet, mem_filter, mem_Icc]
        refine ⟨⟨?_, hs a ha_pf⟩, ha_prime.isPrimePow.pow ha_pos, ?_⟩
        · calc 2 ≤ a := ha_prime.two_le
            _ = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ n.factorization a := Nat.pow_le_pow_right ha_prime.pos (Nat.pos_of_ne_zero ha_pos)
        · rw [maxExp_prime_pow ha_prime ha_pos]
          exact le_trans (le_maxExp_of_mem_primeFactors ha_pf) hmax
      have hs_dvd := ih (fun p hp => hmem p (mem_insert_of_mem hp))
      have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_pf : p ∈ n.primeFactors := by
          rw [← Nat.support_factorization]; exact hmem p (mem_insert_of_mem hp)
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact ((Nat.coprime_primes ha_prime hp_prime).mpr hne).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  exact hprod _ (fun _ h => h)

/-- Number of prime powers `q ∈ QSet S B` dividing `n` is at most `bigOmega n`. -/
theorem card_QSet_dvd_le_bigOmega {n S B : ℕ} (hn : n ≠ 0) :
    ((QSet S B).filter (fun q => q ∣ n)).card ≤ bigOmega n := by
  -- Map each `q = p^a ∣ n` to `(p, a)` in `n.primeFactors.sigma (fun p => Icc 1 (n.factorization p))`.
  let T : Finset ((_ : ℕ) × ℕ) :=
    n.primeFactors.sigma fun p => Finset.Icc 1 (n.factorization p)
  have hT_card : T.card = bigOmega n := by
    rw [Finset.card_sigma]
    unfold bigOmega
    rw [Finsupp.sum, ← Nat.support_factorization]
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun q => ⟨q.minFac, q.factorization q.minFac⟩) ?_ ?_
  · intro q hq
    simp only [mem_coe, mem_filter, QSet, mem_Icc] at hq
    obtain ⟨⟨⟨hq2, _⟩, hpp, _⟩, hqdvd⟩ := hq
    rcases (isPrimePow_nat_iff q).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hmf : (p ^ k).minFac = p := by
      have : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
      have hminp : (p ^ k).minFac.Prime := Nat.minFac_prime (by
        have := hp.two_le; have : 2 ≤ p ^ k := le_trans this (Nat.le_self_pow hk.ne' p); omega)
      have hdvdp : (p ^ k).minFac ∣ p := hminp.dvd_of_dvd_pow this
      exact (Nat.prime_dvd_prime_iff_eq hminp hp).mp hdvdp
    have hfac : (p ^ k).factorization p = k := by simp [hp.factorization_pow]
    simp only [T, mem_coe, mem_sigma, mem_Icc, hmf, hfac]
    have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p hk.ne') hqdvd
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_n, hn⟩
    refine ⟨hp_mem, hk, ?_⟩
    exact (hp.pow_dvd_iff_le_factorization hn).mp hqdvd
  · intro q1 hq1 q2 hq2 heq
    simp only [mem_coe, mem_filter, QSet, mem_Icc] at hq1 hq2
    rcases (isPrimePow_nat_iff q1).mp hq1.1.2.1 with ⟨p1, k1, hp1, hk1, rfl⟩
    rcases (isPrimePow_nat_iff q2).mp hq2.1.2.1 with ⟨p2, k2, hp2, hk2, rfl⟩
    have hmf1 : (p1 ^ k1).minFac = p1 := by
      have hminp : (p1 ^ k1).minFac.Prime := Nat.minFac_prime (by
        have := hp1.two_le; have : 2 ≤ p1 ^ k1 := le_trans this (Nat.le_self_pow hk1.ne' p1); omega)
      exact (Nat.prime_dvd_prime_iff_eq hminp hp1).mp (hminp.dvd_of_dvd_pow (Nat.minFac_dvd _))
    have hmf2 : (p2 ^ k2).minFac = p2 := by
      have hminp : (p2 ^ k2).minFac.Prime := Nat.minFac_prime (by
        have := hp2.two_le; have : 2 ≤ p2 ^ k2 := le_trans this (Nat.le_self_pow hk2.ne' p2); omega)
      exact (Nat.prime_dvd_prime_iff_eq hminp hp2).mp (hminp.dvd_of_dvd_pow (Nat.minFac_dvd _))
    have hfac1 : (p1 ^ k1).factorization p1 = k1 := by simp [hp1.factorization_pow]
    have hfac2 : (p2 ^ k2).factorization p2 = k2 := by simp [hp2.factorization_pow]
    simp only [hmf1, hmf2, hfac1, hfac2, Sigma.mk.inj_iff, heq_eq_eq] at heq
    rw [heq.1, heq.2]

/-! ### Multi-prime existence via Bertrand's postulate -/

/-- By iterating Bertrand's postulate `k + 1` times, any interval `(L, 2^(k+1) * L]` with `L ≥ 1`
contains a prime not belonging to a forbidden set `bad` of size at most `k`. -/
theorem exists_prime_in_interval_not_mem {L k : ℕ} (hL : 1 ≤ L) (bad : Finset ℕ)
    (hbad : bad.card ≤ k) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ p ≤ 2 ^ (k + 1) * L ∧ p ∉ bad := by
  -- Build a function `f : Fin (k + 1) → ℕ` picking a prime in `(2^i * L, 2^(i+1) * L]`.
  have hex : ∀ i : Fin (k + 1), ∃ p : ℕ, p.Prime ∧ 2 ^ (i : ℕ) * L < p ∧
      p ≤ 2 ^ ((i : ℕ) + 1) * L := by
    intro i
    have hpos : 2 ^ (i : ℕ) * L ≠ 0 := by positivity
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (i : ℕ) * L) hpos
    refine ⟨p, hp, hlt, ?_⟩
    calc p ≤ 2 * (2 ^ (i : ℕ) * L) := hle
      _ = 2 ^ ((i : ℕ) + 1) * L := by ring
  choose f hf_prime hf_gt hf_le using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : f i ≤ 2 ^ (j : ℕ) * L := by
        calc f i ≤ 2 ^ ((i : ℕ) + 1) * L := hf_le i
          _ ≤ 2 ^ (j : ℕ) * L := Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by norm_num) hlt)
      have h2 := hf_gt j
      omega
    · have h1 : f j ≤ 2 ^ (i : ℕ) * L := by
        calc f j ≤ 2 ^ ((j : ℕ) + 1) * L := hf_le j
          _ ≤ 2 ^ (i : ℕ) * L := Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by norm_num) hgt)
      have h2 := hf_gt i
      omega
  have hcard : (Finset.univ.image f).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hnot_sub : ¬ Finset.univ.image f ⊆ bad := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨p, hp_im, hp_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp_im
  refine ⟨f i, hf_prime i, ?_, ?_, hp_not⟩
  · have h1 : L ≤ 2 ^ (i : ℕ) * L := Nat.le_mul_of_pos_left L (by positivity)
    exact lt_of_le_of_lt h1 (hf_gt i)
  · calc f i ≤ 2 ^ ((i : ℕ) + 1) * L := hf_le i
      _ ≤ 2 ^ (k + 1) * L := Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by norm_num) i.isLt)

/-! ### Chebyshev prime-counting and primorial wrappers -/

theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 : ℝ) < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h

theorem log_four_lt_three_halves : Real.log 4 < (3 / 2 : ℝ) := by
  have h : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h3 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h16 : (16 : ℝ) < (Real.exp (3 / 2 : ℝ)) ^ 2 := by linarith [show (16 : ℝ) < (2.7182818283 : ℝ) ^ 3 by norm_num]
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

/-- Eventually `exp (n / 2) ≤ primorial n`. -/
theorem eventually_exp_half_le_primorial :
    ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) / 2) ≤ (primorial n : ℝ) := by
  have h1 : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x) := by
    have hadd : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x + 1) := by
      have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hadd
      simpa [Function.comp_def, Real.rpow_one] using h0
    refine h.trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + 1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
    linarith
  have h2 : (fun x : ℝ => 2 * Real.sqrt x * Real.log x) =o[atTop] (fun x : ℝ => x) := by
    have h := isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Asymptotics.isLittleO_iff] at h ⊢
    intro c hc
    filter_upwards [h (show (0 : ℝ) < c / 2 by positivity), eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg hlog, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
    calc 2 * Real.sqrt x * Real.log x
        ≤ 2 * Real.sqrt x * (c / 2 * x ^ (1 / 2 : ℝ)) := by gcongr
      _ = c * (Real.sqrt x * x ^ (1 / 2 : ℝ)) := by ring
      _ = c * (Real.sqrt x * Real.sqrt x) := by rw [← Real.sqrt_eq_rpow]
      _ = c * x := by rw [Real.mul_self_sqrt (by linarith)]
  have hsum : (fun n : ℕ => Real.log ((n : ℝ) + 1) + 2 * Real.sqrt n * Real.log n) =o[atTop]
      (fun n : ℕ => (n : ℝ)) :=
    (h1.add h2).comp_tendsto tendsto_natCast_atTop_atTop
  have hgap : (0 : ℝ) < Real.log 2 - 1 / 2 := by linarith [log_two_gt_half]
  rw [Asymptotics.isLittleO_iff] at hsum
  filter_upwards [hsum hgap, eventually_ge_atTop 2] with n hn hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog1_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ Real.log ((n : ℝ) + 1) + 2 * Real.sqrt n * Real.log n),
    abs_of_nonneg hnpos.le] at hn
  have htheta : (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) - 2 * Real.sqrt n * Real.log n ≤
      Chebyshev.theta (n : ℝ) := Chebyshev.theta_ge n
  have hprim : Chebyshev.theta (n : ℝ) = Real.log (primorial n : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [hprim] at htheta
  have hle : (n : ℝ) / 2 ≤ Real.log (primorial n : ℝ) := by linarith
  exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (primorial_pos n))).mp hle

/-- Eventually `n / (2 * log n) ≤ π(n)`. -/
theorem eventually_primeCounting_ge :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
  have h1 : (fun n : ℕ => Real.log ((n : ℝ) + 1)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    have hadd : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x + 1) := by
      have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hadd
      simpa [Function.comp_def, Real.rpow_one] using h0
    have h2 : (fun x : ℝ => x + 1) =O[atTop] (fun x : ℝ => x) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + 1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
      linarith
    exact (h.trans_isBigO h2).comp_tendsto tendsto_natCast_atTop_atTop
  have hgap : (0 : ℝ) < Real.log 2 - 1 / 2 := by linarith [log_two_gt_half]
  rw [Asymptotics.isLittleO_iff] at h1
  filter_upwards [h1 hgap, eventually_ge_atTop 2] with n hn hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog1_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs,
    abs_of_nonneg hlog1_nonneg, abs_of_nonneg hnpos.le] at hn
  have hpi := Chebyshev.pi_ge n
  have hnum : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by linarith
  calc (n : ℝ) / (2 * Real.log (n : ℝ))
      = ((n : ℝ) / 2) / Real.log (n : ℝ) := by ring
    _ ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) := by gcongr
    _ ≤ (Nat.primeCounting n : ℝ) := hpi

/-- Eventually `π(⌊x⌋) ≤ 2 * x / log x`. -/
theorem eventually_primeCounting_le_two :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x := by
  have heps : (0 : ℝ) < 2 - Real.log 4 := by linarith [log_four_lt_three_halves]
  filter_upwards [Chebyshev.eventually_primeCounting_le heps, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ)
      ≤ (Real.log 4 + (2 - Real.log 4)) * x / Real.log x := hx
    _ = 2 * x / Real.log x := by ring

/-- Explicit universal upper bound on `π(n)` for all `n ≥ 2`: `π(n) ≤ 5 * n / log n`. -/
theorem primeCounting_le_five_div_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 5 * (n : ℝ) / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hpi := Chebyshev.pi_le_log4_mul_div hn1
  rw [Nat.floor_natCast, Real.log_sqrt (by positivity)] at hpi
  have hlog4 : Real.log 4 < 3 / 2 := log_four_lt_three_halves
  have hsqrt : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) := by
    have hle : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
      rw [Real.log_sqrt (by positivity)] at h1
      linarith
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have h1 : Real.log 4 * (n : ℝ) / (Real.log (n : ℝ) / 2) ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]) hlog_pos.le
  have h2 : Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    exact hsqrt
  have hadd : 3 * (n : ℝ) / Real.log (n : ℝ) + 2 * (n : ℝ) / Real.log (n : ℝ) =
      5 * (n : ℝ) / Real.log (n : ℝ) := by ring
  linarith

/-! ### Telescoping harmonic bounds without integrals -/

/-- Upper bound on harmonic sum over `Icc a b` (for `2 ≤ a`): `∑_{k=a}^b 1/k ≤ log (b / (a - 1))`. -/
theorem recSumR_Icc_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    recSumR (Finset.Icc a b) ≤ Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hcast] at hlog
    have hdiv : ((k : ℝ) - 1) / (k : ℝ) - 1 = -((1 : ℝ) / (k : ℝ)) := by field_simp; ring
    have hlog' : Real.log ((k : ℝ) - 1) - Real.log (k : ℝ) ≤ -((1 : ℝ) / (k : ℝ)) := by linarith
    rw [← hcast] at hlog'
    linarith
  -- Induction on `b ≥ a`.
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [recSumR, Finset.Icc_self, Finset.sum_singleton]
    exact hstep a ha
  | succ m hm ih =>
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc a m := by simp
    unfold recSumR at ih ⊢
    rw [hIcc, Finset.sum_insert hnot]
    have hs := hstep (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hs
    linarith

/-- Lower bound on harmonic sum over `Icc a b` (for `1 ≤ a`): `log (b + 1) - log a ≤ ∑_{k=a}^b 1/k`. -/
theorem log_le_recSumR_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ recSumR (Finset.Icc a b) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
      push_cast; field_simp; ring
    linarith
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [recSumR, Finset.Icc_self, Finset.sum_singleton]
    exact hstep a ha
  | succ m hm ih =>
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc a m := by simp
    unfold recSumR at ih ⊢
    rw [hIcc, Finset.sum_insert hnot]
    have hs := hstep (m + 1) (by omega)
    linarith

/-- Simple upper bound on `∑_{k=1}^m 1/k ≤ 1 + log m` for `m ≥ 1`. -/
theorem recSumR_Icc_one_le {m : ℕ} (hm : 1 ≤ m) :
    recSumR (Finset.Icc 1 m) ≤ 1 + Real.log (m : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [recSumR]
  · have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : 1 ∉ Finset.Icc 2 m := by simp
    unfold recSumR
    rw [hsplit, Finset.sum_insert hnot]
    have hle := recSumR_Icc_le_log (a := 2) (b := m) (le_refl 2) (by omega)
    unfold recSumR at hle
    norm_num at hle ⊢
    linarith

/-! ### Sum of `1/p` over primes and `∑ Ω(n)` via dyadic Chebyshev -/

/-- Dyadic upper bound: `∑_{p ≤ N, p prime} 1/p ≤ 21 * log (log N) + 25` for `N ≥ 16`. -/
theorem sum_prime_inv_le {N : ℕ} (hN : 16 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      21 * Real.log (Real.log (N : ℝ)) + 25 := by
  -- Split into `p < 4` (just `{2, 3}`, sum `5/6 ≤ 1`) and dyadic blocks `[2^k, 2^(k+1))` for `k ≥ 2`.
  let K : ℕ := Nat.log 2 N
  have hK_ge : 4 ≤ K := by
    have : 2 ^ 4 ≤ N := by norm_num; exact hN
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hN_lt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2K_le : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  -- Cover `Icc 1 N` by `{2, 3}` and `⋃_{k=2}^K Icc (2^k) (2^(k+1))`.
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆
      ({2, 3} : Finset ℕ) ∪ (Finset.Icc 2 K).biUnion (fun k =>
        (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp
    by_cases hp4 : p < 4
    · refine mem_union_left _ ?_
      have := hp.2.two_le
      simp only [mem_insert, mem_singleton]; omega
    · refine mem_union_right _ ?_
      rw [mem_biUnion]
      refine ⟨Nat.log 2 p, ?_, ?_⟩
      · rw [mem_Icc]
        exact ⟨Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ p),
               Nat.log_mono_right hp.1.2⟩
      · rw [mem_filter, mem_Icc]
        exact ⟨⟨Nat.pow_log_le_self 2 hp.2.ne_zero,
                (Nat.lt_pow_succ_log_self (by norm_num) p).le⟩, hp.2⟩
  have hsum_union_le : ∀ (s t : Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
    intro s t f hf
    have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith
  have hsum_biUnion_le : ∀ (s : Finset ℕ) (g : ℕ → Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s.biUnion g, f x ≤ ∑ k ∈ s, ∑ x ∈ g k, f x := by
    intro s g f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (hsum_union_le _ _ f hf) (by linarith)
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ ({2, 3} : Finset ℕ) ∪ (Finset.Icc 2 K).biUnion (fun k =>
          (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
        ∑ k ∈ Finset.Icc 2 K,
          ∑ p ∈ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        calc _ ≤ (∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
              ∑ p ∈ (Finset.Icc 2 K).biUnion (fun k =>
                (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
              hsum_union_le _ _ _ (fun _ => by positivity)
          _ ≤ _ := by
              gcongr
              exact hsum_biUnion_le _ _ _ (fun _ => by positivity)
    _ ≤ 1 + ∑ k ∈ Finset.Icc 2 K, (20 : ℝ) / (k : ℝ) := by
        have h23 : ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ) ≤ 1 := by norm_num
        gcongr with k hk
        rw [mem_Icc] at hk
        have hblock_card : ((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card ≤
            Nat.primeCounting (2 ^ (k + 1)) := by
          rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
          refine Finset.card_le_card fun p hp => ?_
          simp only [mem_filter, mem_Icc, mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
        have hpi : (Nat.primeCounting (2 ^ (k + 1)) : ℝ) ≤
            5 * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
          primeCounting_le_five_div_log (by
            have : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)
        have hlog2k : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) ≥ ((k : ℝ) + 1) / 2 := by
          have h1 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
          rw [h1, Real.log_pow]
          push_cast
          have := log_two_gt_half
          nlinarith
        have hcard_le : (((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) ≤
            20 * (2 ^ k : ℝ) / (k : ℝ) := by
          have h1 : (((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) ≤
              5 * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
            le_trans (Nat.cast_le.mpr hblock_card) hpi
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hlog_pos : 0 < Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by linarith
          have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 ^ k : ℝ) := by push_cast; ring
          have h2 : 5 * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) ≤
              5 * (2 * (2 ^ k : ℝ)) / (((k : ℝ) + 1) / 2) := by
            have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 5 * ((2 ^ (k + 1) : ℕ) : ℝ) by positivity)
              (by positivity) hlog2k
            rwa [← hpow]
          have h3 : 5 * (2 * (2 ^ k : ℝ)) / (((k : ℝ) + 1) / 2) = 20 * (2 ^ k : ℝ) / ((k : ℝ) + 1) := by
            rw [div_div_eq_mul_div]; ring
          have h4 : 20 * (2 ^ k : ℝ) / ((k : ℝ) + 1) ≤ 20 * (2 ^ k : ℝ) / (k : ℝ) := by
            exact div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith)
          linarith
        calc ∑ p ∈ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
                (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [mem_filter, mem_Icc] at hp
              exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hp.1.1)
          _ = (((Finset.Icc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) / (2 ^ k : ℝ) := by
              simp [div_eq_mul_inv]
          _ ≤ (20 * (2 ^ k : ℝ) / (k : ℝ)) / (2 ^ k : ℝ) := by gcongr
          _ = 20 / (k : ℝ) := by
              have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
              field_simp
    _ ≤ 21 * Real.log (Real.log (N : ℝ)) + 25 := by
        have hharm : ∑ k ∈ Finset.Icc 2 K, (20 : ℝ) / (k : ℝ) ≤ 20 * Real.log (K : ℝ) := by
          have h1 : ∑ k ∈ Finset.Icc 2 K, (20 : ℝ) / (k : ℝ) =
              20 * recSumR (Finset.Icc 2 K) := by
            unfold recSumR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1]
          have hle := recSumR_Icc_le_log (a := 2) (b := K) (le_refl 2) (by omega)
          norm_num at hle
          linarith
        have hK_le_log : (K : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          have h1 : (K : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
            have hpow : ((2 ^ K : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2K_le
            have := Real.log_le_log (by positivity) hpow
            push_cast at this
            rwa [Real.log_pow] at this
          nlinarith [log_two_gt_half]
        have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.log (N : ℝ)) + 1 := by
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          have hlogN_pos : 0 < Real.log (N : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < N))
          calc Real.log (K : ℝ)
              ≤ Real.log (2 * Real.log (N : ℝ)) := Real.log_le_log hKpos hK_le_log
            _ = Real.log 2 + Real.log (Real.log (N : ℝ)) :=
                Real.log_mul (by norm_num) hlogN_pos.ne'
            _ ≤ Real.log (Real.log (N : ℝ)) + 1 := by
                have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
                linarith
        have hloglog_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := by
          have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hlog16 : 1 ≤ Real.log (N : ℝ) := by
            have h1 : Real.exp 1 ≤ (16 : ℝ) := by linarith [Real.exp_one_lt_d9]
            exact (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans h1 hN16)
          exact Real.log_nonneg hlog16
        linarith

/-- Sum of `bigOmega` over `Icc 1 N`: `∑_{n=1}^N Ω(n) ≤ N * (21 * log(log N) + 27)` for `N ≥ 16`. -/
theorem sum_bigOmega_le {N : ℕ} (hN : 16 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (bigOmega n : ℝ)) ≤
      (N : ℝ) * (21 * Real.log (Real.log (N : ℝ)) + 27) := by
  -- Express `∑_{n=1}^N Ω(n) = ∑_{p ≤ N prime} ∑_{a=1}^{log_p N} |{n ≤ N : p^a ∣ n}|`.
  have hexact : (∑ n ∈ Finset.Icc 1 N, bigOmega n) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ∑ a ∈ Finset.Icc 1 (Nat.log p N), N / (p ^ a) := by
    -- Each `bigOmega n = ∑_{p ≤ N prime} n.factorization p`, and `n.factorization p` counts `a ∈ [1, log_p N]` with `p^a ∣ n`.
    have h1 : ∀ n ∈ Finset.Icc 1 N, bigOmega n =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          ∑ a ∈ Finset.Icc 1 (Nat.log p N), if p ^ a ∣ n then 1 else 0 := by
      intro n hn
      rw [mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      unfold bigOmega
      rw [Finsupp.sum]
      have hsupp : n.factorization.support ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
        intro p hp
        have hpf : p ∈ n.primeFactors := by rwa [← Nat.support_factorization]
        have hp_pr := Nat.prime_of_mem_primeFactors hpf
        have hp_dvd := Nat.dvd_of_mem_primeFactors hpf
        rw [mem_filter, mem_Icc]
        exact ⟨⟨hp_pr.one_le, le_trans (Nat.le_of_dvd (by omega) hp_dvd) hn.2⟩, hp_pr⟩
      rw [Finset.sum_subset hsupp (fun p _ hp => Finsupp.notMem_support_iff.mp hp)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pr : p.Prime := (mem_filter.mp hp).2
      have hle : n.factorization p ≤ Nat.log p N := by
        apply Nat.le_log_of_pow_le hp_pr.one_lt
        exact le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)) hn.2
      have hfilter : (Finset.Icc 1 (Nat.log p N)).filter (fun a => p ^ a ∣ n) =
          Finset.Icc 1 (n.factorization p) := by
        ext a
        simp only [mem_filter, mem_Icc, hp_pr.pow_dvd_iff_le_factorization hn0]
        omega
      rw [Finset.sum_boole, Nat.cast_id, hfilter]
      simp
    calc ∑ n ∈ Finset.Icc 1 N, bigOmega n
        = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ∑ a ∈ Finset.Icc 1 (Nat.log p N), if p ^ a ∣ n then 1 else 0 :=
          Finset.sum_congr rfl h1
      _ = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ∑ n ∈ Finset.Icc 1 N,
              ∑ a ∈ Finset.Icc 1 (Nat.log p N), if p ^ a ∣ n then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ∑ a ∈ Finset.Icc 1 (Nat.log p N),
              ∑ n ∈ Finset.Icc 1 N, if p ^ a ∣ n then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ∑ a ∈ Finset.Icc 1 (Nat.log p N), N / (p ^ a) := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun a ha => ?_
          have hp_pos : 0 < p ^ a := pow_pos (mem_filter.mp hp).2.pos a
          rw [Finset.sum_boole, Nat.cast_id]
          -- `|{n ∈ Icc 1 N : d ∣ n}| = N / d`.
          let d := p ^ a
          have hbij : ((Finset.Icc 1 N).filter (fun n => d ∣ n)) =
              (Finset.Icc 1 (N / d)).image (fun m => d * m) := by
            ext n
            simp only [mem_filter, mem_Icc, mem_image]
            constructor
            · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
              refine ⟨m, ⟨?_, ?_⟩, rfl⟩
              · rcases Nat.eq_zero_or_pos m with rfl | hpos
                · simp at hn1
                · exact hpos
              · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hnN)
            · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
              refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
              · exact Nat.mul_pos hp_pos hm1
              · have h1 := (Nat.le_div_iff_mul_le hp_pos).mp hmN
                simpa [mul_comm] using h1
          rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne')]
          simp [d]
  have hcast : (∑ n ∈ Finset.Icc 1 N, (bigOmega n : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ∑ a ∈ Finset.Icc 1 (Nat.log p N), ((N / p ^ a : ℕ) : ℝ) := by
    exact_mod_cast hexact
  rw [hcast]
  -- Bound `∑_{a=1}^{log_p N} (N / p^a) ≤ N * (1/p + 1/(p*(p-1)))`.
  have hgeo : ∀ p : ℕ, p.Prime →
      ∑ a ∈ Finset.Icc 1 (Nat.log p N), ((N / p ^ a : ℕ) : ℝ) ≤
        (N : ℝ) * ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hdiv_le : ∀ a : ℕ, ((N / p ^ a : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ a := by
      intro a
      rw [le_div_iff₀ (pow_pos hp_pos a)]
      exact_mod_cast Nat.div_mul_le_self N (p ^ a)
    calc ∑ a ∈ Finset.Icc 1 (Nat.log p N), ((N / p ^ a : ℕ) : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 (Nat.log p N), (N : ℝ) / (p : ℝ) ^ a :=
          Finset.sum_le_sum fun a _ => hdiv_le a
      _ = (N : ℝ) * ∑ a ∈ Finset.Icc 1 (Nat.log p N), ((1 : ℝ) / (p : ℝ)) ^ a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (N : ℝ) * ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          gcongr
          -- Split `a = 1` and `a ≥ 2`; geometric sum `∑_{a=2}^m r^a ≤ r^2 / (1 - r)`.
          rcases Nat.eq_zero_or_pos (Nat.log p N) with h0 | hpos
          · simp only [h0, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
            have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
            positivity
          · have hsplit : Finset.Icc 1 (Nat.log p N) =
                insert 1 (Finset.Icc 2 (Nat.log p N)) := by
              ext a; simp only [mem_Icc, mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            simp only [pow_one]
            refine add_le_add_right ?_ _
            -- Telescoping bound: `∑_{a=2}^m (1/p)^a ≤ 1 / (p * (p - 1))`.
            have hr : ∀ m : ℕ, ∑ a ∈ Finset.Icc 2 m, ((1 : ℝ) / (p : ℝ)) ^ a ≤
                (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              intro m
              have htel : ∀ a : ℕ, 1 ≤ a → ((1 : ℝ) / (p : ℝ)) ^ a =
                  ((1 : ℝ) / (p : ℝ)) ^ (a - 1) / ((p : ℝ) - 1) -
                  ((1 : ℝ) / (p : ℝ)) ^ a / ((p : ℝ) - 1) := by
                intro a ha
                rcases a with _ | a
                · omega
                · simp only [Nat.add_sub_cancel, pow_succ]
                  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
                  field_simp
              suffices hstrong : ∀ m : ℕ, 1 ≤ m →
                  ∑ a ∈ Finset.Icc 2 m, ((1 : ℝ) / (p : ℝ)) ^ a =
                    (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) -
                    ((1 : ℝ) / (p : ℝ)) ^ m / ((p : ℝ) - 1) by
                rcases Nat.eq_zero_or_pos m with rfl | hm
                · simp only [show Finset.Icc 2 0 = ∅ by decide, Finset.sum_empty]
                  have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
                  positivity
                · rw [hstrong m hm]
                  have : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ m / ((p : ℝ) - 1) := by
                    apply div_nonneg (by positivity) (by linarith)
                  linarith
              intro m hm
              induction m, hm using Nat.le_induction with
              | base =>
                simp only [show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty, pow_one]
                have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
                field_simp
                ring
              | succ k hk ih =>
                have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                  ext x; simp only [mem_Icc, mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp), ih]
                have hstep := htel (k + 1) (by omega)
                simp only [Nat.add_sub_cancel] at hstep
                linarith
            exact hr (Nat.log p N)
  -- Bound `∑_{p ≤ N} 1/(p*(p-1)) ≤ ∑_{k=2}^N (1/(k-1) - 1/k) ≤ 1`.
  have htail : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 2 N := by
      intro p hp
      rw [mem_filter, mem_Icc] at hp
      exact mem_Icc.mpr ⟨hp.2.two_le, hp.1.2⟩
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
          rw [mem_Icc] at hk
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          apply div_nonneg (by norm_num) (by nlinarith)
      _ ≤ 1 := by
          have htel : ∀ m : ℕ, 1 ≤ m →
              ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (m : ℝ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                ext x; simp only [mem_Icc, mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), ih]
              have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              push_cast
              have hstep : (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
                have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
                rw [hsub]
                field_simp
                ring
              linarith
          rw [htel N (by omega)]
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ∑ a ∈ Finset.Icc 1 (Nat.log p N), ((N / p ^ a : ℕ) : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (N : ℝ) * ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.sum_le_sum fun p hp => hgeo p (mem_filter.mp hp).2
    _ = (N : ℝ) * ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (N : ℝ) * ((21 * Real.log (Real.log (N : ℝ)) + 25) + 1) := by
        gcongr
        exact sum_prime_inv_le hN
    _ ≤ (N : ℝ) * (21 * Real.log (Real.log (N : ℝ)) + 27) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        linarith

/-! ### Non-smooth count bound (elementary, no Mertens) -/

/-- The number of integers `n ∈ Icc 1 N` that are NOT `S`-smooth (for `2 ≤ S ≤ N`) is bounded by
`5 * N * (1 + log (N / S)) / log S + 2 * N / √S + N^(1/3) * (log_2 N + 1) * (N / S)`. -/
theorem card_not_smooth_le {N S : ℕ} (hS2 : 2 ≤ S) (hSN : S ≤ N) :
    (((Finset.Icc 1 N).filter (fun n => ¬ IsSmooth S n)).card : ℝ) ≤
      5 * (N : ℝ) * (1 + Real.log ((N / S : ℕ) : ℝ)) / Real.log (S : ℝ) +
      2 * (N : ℝ) / Real.sqrt (S : ℝ) +
      ((Nat.sqrt (Nat.sqrt S) + 1 : ℕ) : ℝ) * 0 +
      ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((N : ℝ) / (S : ℝ)) := by
  -- Every `n ∈ Icc 1 N` with `¬ IsSmooth S n` is divisible by some `p^a > S` (`p` prime, `a ≥ 1`),
  -- falling into one of three cases: `a = 1`, `a = 2`, or `a ≥ 3`.
  classical
  let bad1 := (Finset.Icc 1 N).filter (fun n => ∃ p, p.Prime ∧ S < p ∧ p ∣ n)
  let bad2 := (Finset.Icc 1 N).filter (fun n => ∃ p, p.Prime ∧ S < p ^ 2 ∧ p ^ 2 ∣ n)
  let bad3 := (Finset.Icc 1 N).filter (fun n => ∃ p a, p.Prime ∧ 3 ≤ a ∧ S < p ^ a ∧ p ^ a ∣ n)
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ IsSmooth S n) ⊆ bad1 ∪ (bad2 ∪ bad3) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hI := Finset.mem_Icc.mp hn'.1
    have hnot := hn'.2
    unfold IsSmooth at hnot
    push Not at hnot
    obtain ⟨p, hp_pf, hgt⟩ := hnot
    obtain ⟨hn1, hnN⟩ := hI
    have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
    have ha_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    by_cases ha1 : n.factorization p = 1
    · refine mem_union_left _ ?_
      rw [ha1, pow_one] at hgt hdvd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnN⟩, p, hp_pr, hgt, hdvd⟩
    · by_cases ha2 : n.factorization p = 2
      · refine mem_union_right _ (mem_union_left _ ?_)
        rw [ha2] at hgt hdvd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnN⟩, p, hp_pr, hgt, hdvd⟩
      · refine mem_union_right _ (mem_union_right _ ?_)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnN⟩, p, n.factorization p, hp_pr, by omega, hgt, hdvd⟩
  -- Bound `bad1`: write `n = p * m` with `1 ≤ m ≤ N / S` and `p ≤ N / m`.
  have hbad1 : (bad1.card : ℝ) ≤
      5 * (N : ℝ) * (1 + Real.log ((N / S : ℕ) : ℝ)) / Real.log (S : ℝ) := by
    have hcov : bad1 ⊆ (Finset.Icc 1 (N / S)).biUnion (fun m =>
        ((Finset.Icc 1 (N / m)).filter Nat.Prime).image (fun p => p * m)) := by
      intro n hn
      simp only [bad1, mem_filter, mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, p, hp_pr, hSp, ⟨m, rfl⟩⟩ := hn
      rw [mem_biUnion]
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn1
        · exact hpos
      have hm_le : m ≤ N / S := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < S)).mpr ?_
        calc m * S ≤ m * p := Nat.mul_le_mul_left m hSp.le
          _ = p * m := mul_comm _ _
          _ ≤ N := hnN
      refine ⟨m, mem_Icc.mpr ⟨hm_pos, hm_le⟩, mem_image.mpr ⟨p, ?_, rfl⟩⟩
      rw [mem_filter, mem_Icc]
      exact ⟨⟨hp_pr.one_le, (Nat.le_div_iff_mul_le hm_pos).mpr hnN⟩, hp_pr⟩
    have hcard : (bad1.card : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 (N / S), (Nat.primeCounting (N / m) : ℝ) := by
      have hnat : bad1.card ≤ ∑ m ∈ Finset.Icc 1 (N / S), Nat.primeCounting (N / m) := by
        calc bad1.card
            ≤ ((Finset.Icc 1 (N / S)).biUnion (fun m =>
                ((Finset.Icc 1 (N / m)).filter Nat.Prime).image (fun p => p * m))).card :=
              Finset.card_le_card hcov
          _ ≤ ∑ m ∈ Finset.Icc 1 (N / S),
                (((Finset.Icc 1 (N / m)).filter Nat.Prime).image (fun p => p * m)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ m ∈ Finset.Icc 1 (N / S), Nat.primeCounting (N / m) := by
              refine Finset.sum_le_sum fun m _ => ?_
              calc (((Finset.Icc 1 (N / m)).filter Nat.Prime).image (fun p => p * m)).card
                  ≤ ((Finset.Icc 1 (N / m)).filter Nat.Prime).card := Finset.card_image_le
                _ ≤ Nat.primeCounting (N / m) := by
                    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
                    refine Finset.card_le_card fun p hp => ?_
                    simp only [mem_filter, mem_Icc, mem_range] at hp ⊢
                    exact ⟨by omega, hp.2⟩
      exact_mod_cast hnat
    have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
    have hNS_pos : 1 ≤ N / S := Nat.div_pos hSN (by omega)
    calc (bad1.card : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (N / S), (Nat.primeCounting (N / m) : ℝ) := hcard
      _ ≤ ∑ m ∈ Finset.Icc 1 (N / S), 5 * (N : ℝ) / ((m : ℝ) * Real.log (S : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          have hNm_ge_S : S ≤ N / m := by
            have h1 : S * m ≤ N := by
              have := (Nat.le_div_iff_mul_le (by omega : 0 < S)).mp hm.2
              linarith [mul_comm S m]
            exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr h1
          have hpi := primeCounting_le_five_div_log (le_trans hS2 hNm_ge_S)
          have hNm_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]
            exact_mod_cast Nat.div_mul_le_self N m
          have hlog_ge : Real.log (S : ℝ) ≤ Real.log ((N / m : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (Nat.cast_le.mpr hNm_ge_S)
          calc (Nat.primeCounting (N / m) : ℝ)
              ≤ 5 * ((N / m : ℕ) : ℝ) / Real.log ((N / m : ℕ) : ℝ) := hpi
            _ ≤ 5 * ((N : ℝ) / (m : ℝ)) / Real.log (S : ℝ) := by
                exact div_le_div₀ (by positivity) (by gcongr) hlogS_pos hlog_ge
            _ = 5 * (N : ℝ) / ((m : ℝ) * Real.log (S : ℝ)) := by ring
      _ = (5 * (N : ℝ) / Real.log (S : ℝ)) * recSumR (Finset.Icc 1 (N / S)) := by
          unfold recSumR; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (5 * (N : ℝ) / Real.log (S : ℝ)) * (1 + Real.log ((N / S : ℕ) : ℝ)) := by
          gcongr
          exact recSumR_Icc_one_le hNS_pos
      _ = 5 * (N : ℝ) * (1 + Real.log ((N / S : ℕ) : ℝ)) / Real.log (S : ℝ) := by ring
  -- Bound `bad2`: any `p^2 > S` has `p ≥ Nat.sqrt S + 1`, so `|bad2| ≤ ∑_{k=√S+1}^N N / k^2 ≤ 2 N / √S`.
  have hbad2 : (bad2.card : ℝ) ≤ 2 * (N : ℝ) / Real.sqrt (S : ℝ) := by
    let r : ℕ := Nat.sqrt S
    have hr_pos : 1 ≤ r := Nat.sqrt_pos.mpr (by omega)
    have hcov : bad2 ⊆ (Finset.Icc (r + 1) N).biUnion (fun k =>
        (Finset.Icc 1 N).filter (fun n => k ^ 2 ∣ n)) := by
      intro n hn
      simp only [bad2, mem_filter, mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, p, hp_pr, hSp2, hp2dvd⟩ := hn
      rw [mem_biUnion]
      have hp_gt_r : r + 1 ≤ p := by
        by_contra hlt
        have hp_le : p ≤ r := by omega
        have hsq1 : p ^ 2 ≤ r * r := by nlinarith
        have hsq2 : r * r ≤ S := Nat.sqrt_le S
        omega
      have hp_le_N : p ≤ N := by
        have h1 : p ^ 2 ≤ n := Nat.le_of_dvd (by omega) hp2dvd
        have h2 : p ≤ p ^ 2 := by nlinarith
        omega
      exact ⟨p, mem_Icc.mpr ⟨hp_gt_r, hp_le_N⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnN⟩, hp2dvd⟩⟩
    have hnat : bad2.card ≤ ∑ k ∈ Finset.Icc (r + 1) N, N / (k ^ 2) := by
      calc bad2.card
          ≤ ((Finset.Icc (r + 1) N).biUnion (fun k =>
              (Finset.Icc 1 N).filter (fun n => k ^ 2 ∣ n))).card := Finset.card_le_card hcov
        _ ≤ ∑ k ∈ Finset.Icc (r + 1) N, ((Finset.Icc 1 N).filter (fun n => k ^ 2 ∣ n)).card :=
            Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.Icc (r + 1) N, N / (k ^ 2) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_pos : 0 < k ^ 2 := pow_pos (by rw [mem_Icc] at hk; omega) 2
            let d := k ^ 2
            have hbij : ((Finset.Icc 1 N).filter (fun n => d ∣ n)) =
                (Finset.Icc 1 (N / d)).image (fun m => d * m) := by
              ext n; simp only [mem_filter, mem_Icc, mem_image]
              constructor
              · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
                refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm]; exact hnN)⟩, rfl⟩
                rcases Nat.eq_zero_or_pos m with rfl | hpos
                · simp at hn1
                · exact hpos
              · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
                refine ⟨⟨Nat.mul_pos hk_pos hm1, ?_⟩, dvd_mul_right d m⟩
                have h1 := (Nat.le_div_iff_mul_le hk_pos).mp hmN
                simpa [mul_comm] using h1
            rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hk_pos.ne')]
            simp [d]
    have hreal : (bad2.card : ℝ) ≤ (N : ℝ) * ∑ k ∈ Finset.Icc (r + 1) N,
        (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      calc (bad2.card : ℝ)
          ≤ ∑ k ∈ Finset.Icc (r + 1) N, ((N / (k ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ k ∈ Finset.Icc (r + 1) N, (N : ℝ) / ((k : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_pos : (0 : ℝ) < (k : ℝ) := by rw [mem_Icc] at hk; exact_mod_cast (by omega : 0 < k)
            rw [le_div_iff₀ (pow_pos hk_pos 2)]
            exact_mod_cast Nat.div_mul_le_self N (k ^ 2)
        _ ≤ ∑ k ∈ Finset.Icc (r + 1) N, (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [mem_Icc] at hk
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by nlinarith) (by nlinarith)
        _ = (N : ℝ) * ∑ k ∈ Finset.Icc (r + 1) N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    -- Telescoping sum `∑_{k=r+1}^N 1/(k*(k-1)) ≤ 1/r`.
    have htel : ∑ k ∈ Finset.Icc (r + 1) N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (r : ℝ) := by
      by_cases hrN : r + 1 ≤ N
      · have hsum_eq : ∀ m : ℕ, r ≤ m →
            ∑ k ∈ Finset.Icc (r + 1) m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
              1 / (r : ℝ) - 1 / (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hI : Finset.Icc (r + 1) (k + 1) = insert (k + 1) (Finset.Icc (r + 1) k) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ih]
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            have hstep : (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
              have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
              rw [hsub]
              field_simp
              ring
            linarith
        rw [hsum_eq N (by omega)]
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
      · have : Finset.Icc (r + 1) N = ∅ := Finset.Icc_eq_empty hrN
        rw [this, Finset.sum_empty]
        positivity
    -- Since `√S < r + 1 ≤ 2 * r`, we have `1 / r ≤ 2 / √S`.
    have hr_ge : Real.sqrt (S : ℝ) ≤ 2 * (r : ℝ) := by
      have h1 : S < (r + 1) * (r + 1) := Nat.lt_succ_sqrt S
      have h2 : (S : ℝ) < ((r : ℝ) + 1) ^ 2 := by exact_mod_cast (by simpa [sq] using h1)
      have h3 : Real.sqrt (S : ℝ) ≤ (r : ℝ) + 1 := by
        calc Real.sqrt (S : ℝ) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h2.le
          _ = (r : ℝ) + 1 := Real.sqrt_sq (by positivity)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      linarith
    calc (bad2.card : ℝ)
        ≤ (N : ℝ) * (1 / (r : ℝ)) := le_trans hreal (mul_le_mul_of_nonneg_left htel (Nat.cast_nonneg N))
      _ ≤ (N : ℝ) * (2 / Real.sqrt (S : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
          linarith
      _ = 2 * (N : ℝ) / Real.sqrt (S : ℝ) := by ring
  -- Bound `bad3`: each `(p, a)` with `a ≥ 3` and `S < p^a ≤ N` has `p ≤ ⌊N^(1/3)⌋` and `a ≤ log_2 N`,
  -- and at most `N / S` multiples in `Icc 1 N`.
  have hbad3 : (bad3.card : ℝ) ≤
      ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((N : ℝ) / (S : ℝ)) := by
    let P3 : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 3)⌋₊
    let pairs := (Finset.Icc 2 P3) ×ˢ (Finset.Icc 3 (Nat.log 2 N))
    have hcov : bad3 ⊆ pairs.biUnion (fun pa =>
        (Finset.Icc 1 N).filter (fun n => S < pa.1 ^ pa.2 ∧ pa.1 ^ pa.2 ∣ n)) := by
      intro n hn
      simp only [bad3, mem_filter, mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, p, a, hp_pr, ha3, hSpa, hpadvd⟩ := hn
      rw [mem_biUnion]
      have hpa_le_N : p ^ a ≤ N := le_trans (Nat.le_of_dvd (by omega) hpadvd) hnN
      have hp_le_P3 : p ≤ P3 := by
        apply Nat.le_floor
        have h1 : (p : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (Nat.pow_le_pow_right hp_pr.pos ha3) hpa_le_N
        have h2 : ((p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2
        exact h2
      have ha_le : a ≤ Nat.log 2 N := by
        apply Nat.le_log_of_pow_le (by norm_num)
        exact le_trans (Nat.pow_le_pow_left hp_pr.two_le a) hpa_le_N
      refine ⟨(p, a), mem_product.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le, hp_le_P3⟩,
        mem_Icc.mpr ⟨ha3, ha_le⟩⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnN⟩, hSpa, hpadvd⟩⟩
    have hnat : bad3.card ≤ pairs.card * (N / S) := by
      calc bad3.card
          ≤ (pairs.biUnion (fun pa =>
              (Finset.Icc 1 N).filter (fun n => S < pa.1 ^ pa.2 ∧ pa.1 ^ pa.2 ∣ n))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ pa ∈ pairs, ((Finset.Icc 1 N).filter (fun n => S < pa.1 ^ pa.2 ∧ pa.1 ^ pa.2 ∣ n)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _pa ∈ pairs, (N / S) := by
            refine Finset.sum_le_sum fun pa _ => ?_
            by_cases hgt : S < pa.1 ^ pa.2
            · let d := pa.1 ^ pa.2
              have hd_pos : 0 < d := lt_trans (by omega) hgt
              have hsub_d : (Finset.Icc 1 N).filter (fun n => S < d ∧ d ∣ n) ⊆
                  (Finset.Icc 1 (N / d)).image (fun m => d * m) := by
                intro n hn
                simp only [mem_filter, mem_Icc, mem_image] at hn ⊢
                obtain ⟨⟨hn1, hnN⟩, _, ⟨m, rfl⟩⟩ := hn
                refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnN)⟩, rfl⟩
                rcases Nat.eq_zero_or_pos m with rfl | hpos
                · simp at hn1
                · exact hpos
              calc ((Finset.Icc 1 N).filter (fun n => S < d ∧ d ∣ n)).card
                  ≤ ((Finset.Icc 1 (N / d)).image (fun m => d * m)).card := Finset.card_le_card hsub_d
                _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_image_le
                _ = N / d := by simp
                _ ≤ N / S := Nat.div_le_div_left hgt.le (by omega)
            · have : (Finset.Icc 1 N).filter (fun n => S < pa.1 ^ pa.2 ∧ pa.1 ^ pa.2 ∣ n) = ∅ := by
                ext n; simp [hgt]
              rw [this]; simp
        _ = pairs.card * (N / S) := by simp
    have hpairs : (pairs.card : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
      have h1 : pairs.card ≤ P3 * (Nat.log 2 N + 1) := by
        rw [Finset.card_product]
        refine Nat.mul_le_mul ?_ ?_
        · simp only [Nat.card_Icc]; omega
        · simp only [Nat.card_Icc]; omega
      have h2 : (P3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
      calc (pairs.card : ℝ) ≤ (P3 : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by gcongr; linarith
    have hdiv : ((N / S : ℕ) : ℝ) ≤ (N : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N S
    calc (bad3.card : ℝ) ≤ (pairs.card : ℝ) * ((N / S : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((N : ℝ) / (S : ℝ)) := by
          gcongr
  have htotal : ((Finset.Icc 1 N).filter (fun n => ¬ IsSmooth S n)).card ≤
      bad1.card + bad2.card + bad3.card := by
    calc ((Finset.Icc 1 N).filter (fun n => ¬ IsSmooth S n)).card
        ≤ (bad1 ∪ (bad2 ∪ bad3)).card := Finset.card_le_card hsub
      _ ≤ bad1.card + (bad2 ∪ bad3).card := Finset.card_union_le _ _
      _ ≤ bad1.card + (bad2.card + bad3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = bad1.card + bad2.card + bad3.card := by ring
  have htotal_r : (((Finset.Icc 1 N).filter (fun n => ¬ IsSmooth S n)).card : ℝ) ≤
      (bad1.card : ℝ) + (bad2.card : ℝ) + (bad3.card : ℝ) := by exact_mod_cast htotal
  linarith

/-! ### Prime density in `[20 log N, 200 log N]` -/

/-- The set of primes in `[⌈20 log N⌉, ⌊200 log N⌋]`. -/
noncomputable def primeBand (N : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈20 * Real.log (N : ℝ)⌉₊ ⌊200 * Real.log (N : ℝ)⌋₊).filter Nat.Prime

/-- Eventually `|primeBand N| ≥ 20 * log N / log (log N)`. -/
theorem eventually_card_primeBand_ge :
    ∀ᶠ N : ℕ in atTop,
      20 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤ ((primeBand N).card : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h200 : Tendsto (fun N : ℕ => ⌊200 * Real.log (N : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hlog.const_mul_atTop (by norm_num))
  have h20 : Tendsto (fun N : ℕ => 20 * Real.log (N : ℝ)) atTop atTop :=
    hlog.const_mul_atTop (by norm_num)
  have hpi_hi := h200.eventually eventually_primeCounting_ge
  have hpi_lo := h20.eventually eventually_primeCounting_le_two
  have hlog_big : ∀ᶠ N : ℕ in atTop, (1000 : ℝ) ≤ Real.log (N : ℝ) :=
    hlog.eventually (eventually_ge_atTop 1000)
  have hlog200_le : ∀ᶠ N : ℕ in atTop,
      Real.log (200 * Real.log (N : ℝ)) ≤ (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := by
    filter_upwards [(tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (2 * Real.log 200)),
      hlog_big] with N h1 h2
    simp only [Function.comp_apply] at h1
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  filter_upwards [hpi_hi, hpi_lo, hlog_big, hlog200_le] with N hhi hlo hbig h200le
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  set a : ℕ := ⌈20 * Real.log (N : ℝ)⌉₊
  set b : ℕ := ⌊200 * Real.log (N : ℝ)⌋₊
  have ha_ge : 20 * Real.log (N : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < 20 * Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb_le : (b : ℝ) ≤ 200 * Real.log (N : ℝ) := Nat.floor_le (by positivity)
  have hb_gt : 200 * Real.log (N : ℝ) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
  have hab : a ≤ b := by
    have : (a : ℝ) < (b : ℝ) := by linarith
    exact_mod_cast this.le
  -- `π(b) ≤ |primeBand N| + π(a - 1)` and `a - 1 ≤ ⌊20 * log N⌋`.
  have hcard_rel : Nat.primeCounting b ≤ (primeBand N).card + Nat.primeCounting ⌊20 * Real.log (N : ℝ)⌋₊ + 1 := by
    have h1 : (a : ℝ) < (⌊20 * Real.log (N : ℝ)⌋₊ : ℝ) + 2 := by
      linarith [Nat.sub_one_lt_floor (20 * Real.log (N : ℝ))]
    have ha_le_fl : a ≤ ⌊20 * Real.log (N : ℝ)⌋₊ + 1 := by
      have h2 : a < ⌊20 * Real.log (N : ℝ)⌋₊ + 2 := by exact_mod_cast h1
      omega
    have hsub : (Finset.range (b + 1)).filter Nat.Prime ⊆
        primeBand N ∪ (Finset.range (⌊20 * Real.log (N : ℝ)⌋₊ + 1)).filter Nat.Prime ∪ {⌊20 * Real.log (N : ℝ)⌋₊ + 1} := by
      intro p hp
      simp only [mem_filter, mem_range, mem_union, mem_singleton, primeBand, mem_Icc] at hp ⊢
      by_cases hpa : a ≤ p
      · left; left; exact ⟨⟨hpa, by omega⟩, hp.2⟩
      · by_cases hpeq : p = ⌊20 * Real.log (N : ℝ)⌋₊ + 1
        · right; exact hpeq
        · left; right; exact ⟨by omega, hp.2⟩
    have h1' := Finset.card_le_card hsub
    have h2 : (primeBand N ∪ (Finset.range (⌊20 * Real.log (N : ℝ)⌋₊ + 1)).filter Nat.Prime ∪
        {⌊20 * Real.log (N : ℝ)⌋₊ + 1}).card ≤
        (primeBand N).card + ((Finset.range (⌊20 * Real.log (N : ℝ)⌋₊ + 1)).filter Nat.Prime).card + 1 := by
      calc _ ≤ (primeBand N ∪ (Finset.range (⌊20 * Real.log (N : ℝ)⌋₊ + 1)).filter Nat.Prime).card + 1 :=
            Finset.card_union_le _ _
        _ ≤ (primeBand N).card + ((Finset.range (⌊20 * Real.log (N : ℝ)⌋₊ + 1)).filter Nat.Prime).card + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    exact le_trans h1' h2
  have hcard_r : (Nat.primeCounting b : ℝ) ≤
      ((primeBand N).card : ℝ) + (Nat.primeCounting ⌊20 * Real.log (N : ℝ)⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard_rel
  have hb_ge199 : 199 * Real.log (N : ℝ) ≤ (b : ℝ) := by linarith
  have hlogb_le : Real.log (b : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := by
    calc Real.log (b : ℝ) ≤ Real.log (200 * Real.log (N : ℝ)) :=
          Real.log_le_log (by linarith) hb_le
      _ ≤ (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := h200le
  have hhi' : 66 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤ (Nat.primeCounting b : ℝ) := by
    have h1 : (b : ℝ) / (2 * Real.log (b : ℝ)) ≤ (Nat.primeCounting b : ℝ) := hhi
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
    have h2 : (199 * Real.log (N : ℝ)) / (2 * ((3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
        (b : ℝ) / (2 * Real.log (b : ℝ)) :=
      div_le_div₀ (by positivity) hb_ge199 (by positivity) (by linarith)
    have h3 : 66 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤
        (199 * Real.log (N : ℝ)) / (2 * ((3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)))) := by
      have ha' : (199 * Real.log (N : ℝ)) / (2 * ((3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)))) =
          (199 / 3 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
      have hb' : 66 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) =
          66 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
      rw [ha', hb']
      gcongr; norm_num
    linarith
  have hlo' : (Nat.primeCounting ⌊20 * Real.log (N : ℝ)⌋₊ : ℝ) ≤
      40 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    have hlog20 : Real.log (Real.log (N : ℝ)) ≤ Real.log (20 * Real.log (N : ℝ)) :=
      Real.log_le_log hlog_pos (by linarith)
    calc (Nat.primeCounting ⌊20 * Real.log (N : ℝ)⌋₊ : ℝ)
        ≤ 2 * (20 * Real.log (N : ℝ)) / Real.log (20 * Real.log (N : ℝ)) := hlo
      _ ≤ 2 * (20 * Real.log (N : ℝ)) / Real.log (Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hll_pos hlog20
      _ = 40 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by ring
  have h1_le : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    rw [one_le_div hll_pos]
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hcomb : 20 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) +
      40 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) +
      Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) =
      61 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by ring
  have h61 : 61 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ≤
      66 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    exact div_le_div_of_nonneg_right (by linarith) hll_pos.le
  linarith

/-! ### Good set density and reciprocal sum bounds (`Lemma 3.3`) -/

/-- For `M = N / 16`, `B = ⌊1000 * log (log N)⌋`, and any `S(N)` with
`N / (log N)^5 ≤ S(N) ≤ N`, eventually `goodSet M N (S N) B` has cardinality at least
`0.90 * N` and reciprocal sum in `[2, 3]`. -/
theorem eventually_goodSet_density_and_recSum (S : ℕ → ℕ)
    (hS_lo : ∀ᶠ N : ℕ in atTop, (N : ℝ) / (Real.log (N : ℝ)) ^ 5 ≤ (S N : ℝ))
    (hS_hi : ∀ᶠ N : ℕ in atTop, S N ≤ N) :
    ∀ᶠ N : ℕ in atTop,
      let M := N / 16
      let B := ⌊1000 * Real.log (Real.log (N : ℝ))⌋₊
      let A := goodSet M N (S N) B
      (9 / 10 : ℝ) * (N : ℝ) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ≤ recSumR A ∧ recSumR A ≤ (3 : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  -- `log (log N) / log N → 0` and `(log N)^6 / N^(1/6) → 0`.
  have hll_div_log : ∀ᶠ N : ℕ in atTop,
      5 * (1 + 5 * Real.log (Real.log (N : ℝ))) / ((1 / 2 : ℝ) * Real.log (N : ℝ)) ≤ 1 / 500 := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hlog
    rw [Asymptotics.isLittleO_iff] at h1
    filter_upwards [h1 (show (0 : ℝ) < 1 / 100000 by norm_num),
      hlog.eventually (eventually_ge_atTop 10000),
      hll.eventually (eventually_ge_atTop 1)] with N hN hlog1 hll1
    simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ Real.log (Real.log (N : ℝ))),
      abs_of_nonneg (by linarith : 0 ≤ Real.log (N : ℝ))] at hN
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsqrtS : ∀ᶠ N : ℕ in atTop, 2 / Real.sqrt ((S N : ℝ)) ≤ (1 / 500 : ℝ) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff] at h1
    filter_upwards [hS_lo, h1 (show (0 : ℝ) < 1 / 1000000 by norm_num),
      hlog.eventually (eventually_ge_atTop 10), eventually_ge_atTop 1000] with N hS hN hlog1 hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    simp only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hN
    have hN' : (Real.log (N : ℝ)) ^ (5 : ℕ) ≤ (1 / 1000000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h5 : (Real.log (N : ℝ)) ^ (5 : ℝ) = (Real.log (N : ℝ)) ^ (5 : ℕ) :=
        Real.rpow_natCast _ 5
      rw [← h5]
      exact hN
    have hS_ge : 1000000 ≤ (S N : ℝ) := by
      have hsq : (1000000 : ℝ) * (Real.log (N : ℝ)) ^ (5 : ℕ) ≤ (N : ℝ) := by
        have hsqrt_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        calc (1000000 : ℝ) * (Real.log (N : ℝ)) ^ (5 : ℕ)
            ≤ (1000000 : ℝ) * ((1 / 1000000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hN' (by norm_num)
          _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
          _ ≤ (N : ℝ) := hsqrt_le
      have : (1000000 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
        rw [le_div_iff₀ (pow_pos hlog_pos 5)]; exact hsq
      linarith
    have hsqS : (1000 : ℝ) ≤ Real.sqrt (S N : ℝ) := by
      calc (1000 : ℝ) = Real.sqrt (1000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (S N : ℝ) := Real.sqrt_le_sqrt (by linarith [show (1000 : ℝ) ^ 2 = 1000000 by norm_num])
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbad3_small : ∀ᶠ N : ℕ in atTop,
      ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((N : ℝ) / (S N : ℝ)) ≤
        (1 / 500 : ℝ) * (N : ℝ) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff] at h1
    filter_upwards [hS_lo, h1 (show (0 : ℝ) < 1 / 10000 by norm_num),
      hlog.eventually (eventually_ge_atTop 10), eventually_ge_atTop 1000] with N hS hN hlog1 hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    simp only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hN
    have hN' : (Real.log (N : ℝ)) ^ (6 : ℕ) ≤ (1 / 10000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      simpa [Real.rpow_natCast] using hN
    have hSpos : (0 : ℝ) < (S N : ℝ) := lt_of_lt_of_le (by positivity) hS
    have hN_div_S : (N : ℝ) / (S N : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
      rw [div_le_iff₀ hSpos]
      have := (div_le_iff₀ (pow_pos hlog_pos 5)).mp hS
      linarith
    have hlog2N : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      have h1' : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have hpow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
        have := Real.log_le_log (by positivity) hpow
        push_cast at this; rwa [Real.log_pow] at this
      push_cast
      nlinarith [log_two_gt_half]
    have hN13 : (N : ℝ) ^ ((1 : ℝ) / 3) + 1 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1' : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have h2' : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      linarith
    calc ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((N : ℝ) / (S N : ℝ))
        ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (3 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 5 := by
          gcongr
      _ = 6 * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ 6 := by ring
      _ ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 2) * ((1 / 10000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
          gcongr
      _ = (6 / 10000 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = (6 / 10000 : ℝ) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ (1 / 500 : ℝ) * (N : ℝ) := by linarith
  have hlogS_half : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (S N : ℝ) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hlog
    rw [Asymptotics.isLittleO_iff] at h1
    filter_upwards [hS_lo, h1 (show (0 : ℝ) < 1 / 10 by norm_num),
      hlog.eventually (eventually_ge_atTop 10), eventually_ge_atTop 2] with N hS hN hlog1 hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hll_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
    simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg hll_nonneg, abs_of_nonneg hlog_pos.le] at hN
    have hle : Real.log ((N : ℝ) / (Real.log (N : ℝ)) ^ 5) ≤ Real.log (S N : ℝ) :=
      Real.log_le_log (by positivity) hS
    rw [Real.log_div hNpos.ne' (pow_ne_zero 5 hlog_pos.ne'), Real.log_pow] at hle
    push_cast at hle
    linarith
  filter_upwards [hS_lo, hS_hi, hll_div_log, hsqrtS, hbad3_small, hlogS_half,
    hll.eventually (eventually_ge_atTop 10), eventually_ge_atTop 10000] with
      N hSlo hShi hlldiv hsqS hb3 hlogS hll10 hN10000
  dsimp only
  set M : ℕ := N / 16
  set B : ℕ := ⌊1000 * Real.log (Real.log (N : ℝ))⌋₊
  set A : Finset ℕ := goodSet M N (S N) B
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hSpos : (0 : ℝ) < (S N : ℝ) := lt_of_lt_of_le (by positivity) hSlo
  have hS2 : 2 ≤ S N := by
    have : Real.log (2 : ℝ) < Real.log (S N : ℝ) := by
      have hlogN : 10 ≤ Real.log (N : ℝ) := by
        have : Real.exp 1 ≤ Real.log (N : ℝ) := by
          have := (Real.le_log_iff_exp_le hlog_pos).mp (show (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) by linarith)
          exact this
        have h10 : Real.exp 10 ≤ (N : ℝ) := by
          have : Real.log (Real.log (N : ℝ)) ≥ 10 := hll10
          have h1 : Real.exp 10 ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hlog_pos).mp this
          have h2 : Real.exp (Real.exp 10) ≤ (N : ℝ) := (Real.le_log_iff_exp_le (by positivity)).mp h1
          have h3 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
          exact le_trans (Real.exp_le_exp.mpr h3) h2
        exact (Real.le_log_iff_exp_le (by positivity)).mpr h10
      have hlog2 : Real.log (2 : ℝ) < 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2e
      linarith
    have hlt : (2 : ℝ) < (S N : ℝ) := (Real.log_lt_log_iff (by norm_num) hSpos).mp this
    exact_mod_cast hlt.le
  -- Bound the 3 bad sets in `Icc 1 N`:
  -- 1) Not `S N`-smooth: ≤ 0.006 * N.
  have hbad_smooth : (((Finset.Icc 1 N).filter (fun n => ¬ IsSmooth (S N) n)).card : ℝ) ≤
      (3 / 500 : ℝ) * (N : ℝ) := by
    have hmain := card_not_smooth_le hS2 hShi
    have hlogNS : Real.log ((N / S N : ℕ) : ℝ) ≤ 5 * Real.log (Real.log (N : ℝ)) := by
      have h1 : ((N / S N : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
        have hdiv : ((N / S N : ℕ) : ℝ) ≤ (N : ℝ) / (S N : ℝ) := by
          rw [le_div_iff₀ hSpos]; exact_mod_cast Nat.div_mul_le_self N (S N)
        have h2 : (N : ℝ) / (S N : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
          rw [div_le_iff₀ hSpos]
          have := (div_le_iff₀ (pow_pos hlog_pos 5)).mp hSlo
          linarith
        linarith
      have hNS_pos : (0 : ℝ) < ((N / S N : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos hShi (by omega))
      calc Real.log ((N / S N : ℕ) : ℝ)
          ≤ Real.log ((Real.log (N : ℝ)) ^ 5) := Real.log_le_log hNS_pos h1
        _ = 5 * Real.log (Real.log (N : ℝ)) := by rw [Real.log_pow]; push_cast; ring
    have hterm1 : 5 * (N : ℝ) * (1 + Real.log ((N / S N : ℕ) : ℝ)) / Real.log (S N : ℝ) ≤
        (1 / 500 : ℝ) * (N : ℝ) := by
      have h1 : 5 * (N : ℝ) * (1 + Real.log ((N / S N : ℕ) : ℝ)) / Real.log (S N : ℝ) ≤
          5 * (N : ℝ) * (1 + 5 * Real.log (Real.log (N : ℝ))) / ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hlogS
        gcongr
      calc _ ≤ (N : ℝ) * (5 * (1 + 5 * Real.log (Real.log (N : ℝ))) / ((1 / 2 : ℝ) * Real.log (N : ℝ))) := by
            linarith [show 5 * (N : ℝ) * (1 + 5 * Real.log (Real.log (N : ℝ))) / ((1 / 2 : ℝ) * Real.log (N : ℝ)) =
              (N : ℝ) * (5 * (1 + 5 * Real.log (Real.log (N : ℝ))) / ((1 / 2 : ℝ) * Real.log (N : ℝ))) by ring]
        _ ≤ (N : ℝ) * (1 / 500 : ℝ) := by gcongr
        _ = (1 / 500 : ℝ) * (N : ℝ) := by ring
    have hterm2 : 2 * (N : ℝ) / Real.sqrt (S N : ℝ) ≤ (1 / 500 : ℝ) * (N : ℝ) := by
      calc 2 * (N : ℝ) / Real.sqrt (S N : ℝ) = (2 / Real.sqrt (S N : ℝ)) * (N : ℝ) := by ring
        _ ≤ (1 / 500 : ℝ) * (N : ℝ) := by gcongr
    linarith
  -- 2) `maxExp n > B` or `bigOmega n > 2 * B` both imply `bigOmega n > B`, bounded by Markov!
  have hbad_omega : (((Finset.Icc 1 N).filter (fun n => ¬ (maxExp n ≤ B ∧ bigOmega n ≤ 2 * B))).card : ℝ) ≤
      (1 / 40 : ℝ) * (N : ℝ) := by
    have hsub : (Finset.Icc 1 N).filter (fun n => ¬ (maxExp n ≤ B ∧ bigOmega n ≤ 2 * B)) ⊆
        (Finset.Icc 1 N).filter (fun n => B < bigOmega n) := by
      intro n hn
      simp only [mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      have := maxExp_le_bigOmega n
      omega
    have hB_ge : 999 * Real.log (Real.log (N : ℝ)) ≤ (B : ℝ) := by
      have := Nat.sub_one_lt_floor (1000 * Real.log (Real.log (N : ℝ)))
      linarith
    have hmarkov : (((Finset.Icc 1 N).filter (fun n => B < bigOmega n)).card : ℝ) * (B : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (bigOmega n : ℝ) := by
      calc (((Finset.Icc 1 N).filter (fun n => B < bigOmega n)).card : ℝ) * (B : ℝ)
          = ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => B < bigOmega n), (B : ℝ) := by simp
        _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => B < bigOmega n), (bigOmega n : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact Nat.cast_le.mpr (mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (bigOmega n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
    have hsum := sum_bigOmega_le (by omega : 16 ≤ N)
    have hcard_le : (((Finset.Icc 1 N).filter (fun n => ¬ (maxExp n ≤ B ∧ bigOmega n ≤ 2 * B))).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => B < bigOmega n)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
    have hle : (((Finset.Icc 1 N).filter (fun n => B < bigOmega n)).card : ℝ) ≤
        (1 / 40 : ℝ) * (N : ℝ) := by
      have h1 : (((Finset.Icc 1 N).filter (fun n => B < bigOmega n)).card : ℝ) *
          (999 * Real.log (Real.log (N : ℝ))) ≤
          (N : ℝ) * (21 * Real.log (Real.log (N : ℝ)) + 27) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 N).filter (fun n => B < bigOmega n)).card]
      have h2 : (21 * Real.log (Real.log (N : ℝ)) + 27) ≤
          (1 / 40 : ℝ) * (999 * Real.log (Real.log (N : ℝ))) := by linarith
      nlinarith
    linarith
  -- Combine: `|(Icc M N) \ A| ≤ 0.031 * N`.
  have hdiff_card : (((Finset.Icc M N \ A).card) : ℝ) ≤ (31 / 1000 : ℝ) * (N : ℝ) := by
    have hsub : Finset.Icc M N \ A ⊆
        (Finset.Icc 1 N).filter (fun n => ¬ IsSmooth (S N) n) ∪
        (Finset.Icc 1 N).filter (fun n => ¬ (maxExp n ≤ B ∧ bigOmega n ≤ 2 * B)) := by
      intro n hn
      simp only [A, goodSet, Finset.mem_sdiff, mem_filter, mem_Icc, mem_union] at hn ⊢
      have hn1 : 1 ≤ n := by omega
      by_cases hs : IsSmooth (S N) n
      · right; exact ⟨⟨hn1, hn.1.2⟩, fun h => hn.2 ⟨hn.1, hs, h.1, h.2⟩⟩
      · left; exact ⟨⟨hn1, hn.1.2⟩, hs⟩
    have hnat : (Finset.Icc M N \ A).card ≤
        ((Finset.Icc 1 N).filter (fun n => ¬ IsSmooth (S N) n)).card +
        ((Finset.Icc 1 N).filter (fun n => ¬ (maxExp n ≤ B ∧ bigOmega n ≤ 2 * B))).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hr : ((Finset.Icc M N \ A).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => ¬ IsSmooth (S N) n)).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => ¬ (maxExp n ≤ B ∧ bigOmega n ≤ 2 * B))).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hA_sub : A ⊆ Finset.Icc M N := Finset.filter_subset _ _
  have hcard_eq : A.card + (Finset.Icc M N \ A).card = (Finset.Icc M N).card := by
    linarith [Finset.card_sdiff_add_card_eq_card hA_sub]
  have hIcc_card : (Finset.Icc M N).card = N + 1 - M := by simp
  have hcard_ge : (9 / 10 : ℝ) * (N : ℝ) ≤ (A.card : ℝ) := by
    have h1 : (A.card : ℝ) + ((Finset.Icc M N \ A).card : ℝ) = ((N + 1 - M : ℕ) : ℝ) := by
      rw [← hIcc_card]; exact_mod_cast hcard_eq
    have hM_le : (M : ℝ) ≤ (N : ℝ) / 16 := by
      have : M * 16 ≤ N := Nat.div_mul_le_self N 16
      have : (M : ℝ) * 16 ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hcast_sub : ((N + 1 - M : ℕ) : ℝ) = (N : ℝ) + 1 - (M : ℝ) := by
      have hMN : M ≤ N + 1 := by omega
      rw [Nat.cast_sub hMN]; push_cast; ring
    linarith
  -- Reciprocal sum bounds: `2 ≤ recSumR A ≤ 3`.
  have hM_ge2 : 2 ≤ M := by omega
  have hM_le_N : M ≤ N := Nat.div_le_self N 16
  have hrec_le : recSumR A ≤ 3 := by
    have h1 : recSumR A ≤ recSumR (Finset.Icc M N) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => by positivity)
    have h2 := recSumR_Icc_le_log hM_ge2 hM_le_N
    have hdiv : (N : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 17 := by
      have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
      rw [div_le_iff₀ hM1_pos]
      have : N ≤ 17 * (M - 1) := by omega
      exact_mod_cast this
    have hlog17 : Real.log (N : ℝ) - Real.log ((M - 1 : ℕ) : ℝ) ≤ 3 := by
      have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
      rw [← Real.log_div (by positivity) hM1_pos.ne']
      calc Real.log ((N : ℝ) / ((M - 1 : ℕ) : ℝ))
          ≤ Real.log 17 := Real.log_le_log (by positivity) hdiv
        _ ≤ 3 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
            have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h3]
            have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
              pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
            linarith [show (17 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 by norm_num]
    linarith
  have hrec_ge : 2 ≤ recSumR A := by
    have hsplit : recSumR (Finset.Icc M N) = recSumR A + recSumR (Finset.Icc M N \ A) := by
      unfold recSumR
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
    have hIcc_ge : (27 / 10 : ℝ) ≤ recSumR (Finset.Icc M N) := by
      have h1 := log_le_recSumR_Icc (by omega : 1 ≤ M) hM_le_N
      have hlog16 : (27 / 10 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (M : ℝ) := by
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← Real.log_div (by positivity) hM_ne]
        have h16 : (16 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < M))]
          have : 16 * M ≤ N + 1 := by omega
          exact_mod_cast this
        have hlog16' : (27 / 10 : ℝ) ≤ Real.log 16 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have h1' : Real.exp (1 : ℝ) < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have h42 : Real.exp (27 / 10 : ℝ) < 16 := by
            have hpow : (Real.exp (27 / 10 : ℝ)) ^ 10 = (Real.exp 1) ^ 27 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
            have hlt : (Real.exp 1) ^ 27 < (16 : ℝ) ^ 10 := by
              calc (Real.exp 1) ^ 27 < (2.72 : ℝ) ^ 27 := pow_lt_pow_left₀ h1' (Real.exp_pos 1).le (by norm_num)
                _ < (16 : ℝ) ^ 10 := by norm_num
            rw [← hpow] at hlt
            by_contra hge
            push Not at hge
            have : (16 : ℝ) ^ 10 ≤ (Real.exp (27 / 10 : ℝ)) ^ 10 :=
              pow_le_pow_left₀ (by norm_num) hge 10
            linarith
          linarith
        exact le_trans hlog16' (Real.log_le_log (by norm_num) h16)
      linarith
    have hdiff_rec : recSumR (Finset.Icc M N \ A) ≤ (3 / 5 : ℝ) := by
      have hsum_le : recSumR (Finset.Icc M N \ A) ≤
          ((Finset.Icc M N \ A).card : ℝ) / (M : ℝ) := by
        unfold recSumR
        calc ∑ n ∈ Finset.Icc M N \ A, (1 : ℝ) / (n : ℝ)
            ≤ ∑ _n ∈ Finset.Icc M N \ A, (1 : ℝ) / (M : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnM : M ≤ n := (mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
              exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < M))
                (Nat.cast_le.mpr hnM)
          _ = ((Finset.Icc M N \ A).card : ℝ) / (M : ℝ) := by simp [div_eq_mul_inv]
      have hM_ge : (N : ℝ) / 17 ≤ (M : ℝ) := by
        have : N ≤ 17 * M := by omega
        have : (N : ℝ) ≤ 17 * (M : ℝ) := by exact_mod_cast this
        linarith
      calc recSumR (Finset.Icc M N \ A)
          ≤ ((Finset.Icc M N \ A).card : ℝ) / (M : ℝ) := hsum_le
        _ ≤ ((31 / 1000 : ℝ) * (N : ℝ)) / ((N : ℝ) / 17) :=
            div_le_div₀ (by positivity) hdiff_card (by positivity) hM_ge
        _ = (527 / 1000 : ℝ) := by field_simp; ring
        _ ≤ 3 / 5 := by norm_num
    linarith
  exact ⟨hcard_ge, hrec_ge, hrec_le⟩

end Erdos294
