import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundThetaSound
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `harmonicsHi18` and `harmonicsHi22` (`SwAuditChunks/SwQrSoundHarmonics.lean`)

Proves universal GRH upper bounds on reciprocal prime sums `∑_{exp a ≤ p ≤ exp b} 1/p`
and `∑_{exp a < p ≤ exp b} 1/p` matching `SwitchedCertCheck.harmonicsHi18` and
`SwitchedCertCheck.harmonicsHi22` for all `3.2 ≤ a ≤ b` (`b < a * 2^200`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open MeasureTheory Set
open scoped BigOperators ArithmeticFunction.vonMangoldt

noncomputable section

/-! ## Section 1: Prime Reciprocal Sum Definitions & Set Identities -/

/-- Closed-left prime reciprocal sum `∑_{exp a ≤ p ≤ exp b} 1/p` matching `SwitchedAnalyticCore`. -/
def sumInvPrimesIcc (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp b))).filter
    (fun p : ℕ => p.Prime ∧ Real.exp a ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)

/-- Open-left prime reciprocal sum `∑_{exp a < p ≤ exp b} 1/p` matching `QrTab` prime intervals. -/
def sumInvPrimesIoc (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp b))).filter
    (fun p : ℕ => p.Prime ∧ Real.exp a < (p : ℝ)), (1 : ℝ) / (p : ℝ)

theorem sumInvPrimesIcc_nonneg (a b : ℝ) : 0 ≤ sumInvPrimesIcc a b :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem sumInvPrimesIoc_nonneg (a b : ℝ) : 0 ≤ sumInvPrimesIoc a b :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem sumInvPrimesIoc_le_Icc (a b : ℝ) : sumInvPrimesIoc a b ≤ sumInvPrimesIcc a b := by
  unfold sumInvPrimesIoc sumInvPrimesIcc
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.le⟩

private lemma exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 :=
  le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)

private lemma nat_le_ceil_sub_one_iff {x : ℝ} (hx : 1 ≤ x) {p : ℕ} :
    p ≤ Nat.ceil x - 1 ↔ (p : ℝ) < x := by
  have hc1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : x ≤ 0 := by simpa [h0] using Nat.le_ceil x
    linarith)
  rw [show (p ≤ Nat.ceil x - 1) ↔ p < Nat.ceil x by lia, Nat.lt_ceil]

theorem sumInvPrimesIcc_eq_sub {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    sumInvPrimesIcc a b = primeRecipSum (Real.exp b) - primeRecipSumLeft (Real.exp a) := by
  have hexpa_ge2 : (2 : ℝ) ≤ Real.exp a := exp_one_ge_two.trans (Real.exp_le_exp.mpr ha)
  have hexp_le : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hsub : (Finset.Iio (Nat.ceil (Real.exp a))).filter Nat.Prime ⊆
      (Finset.Iic (Nat.floor (Real.exp b))).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Iic] at hp ⊢
    refine ⟨?_, hp.2⟩
    have hlt : (p : ℝ) < Real.exp a := Nat.lt_ceil.mp hp.1
    exact Nat.le_floor (lt_of_lt_of_le hlt hexp_le).le
  unfold sumInvPrimesIcc primeRecipSum primeRecipSumLeft
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iio]
  constructor
  · rintro ⟨⟨_, hp_fl⟩, hp_pr, hpa⟩
    refine ⟨⟨hp_fl, hp_pr⟩, fun h => ?_⟩
    have hlt : (p : ℝ) < Real.exp a := Nat.lt_ceil.mp h.1
    linarith
  · rintro ⟨⟨hp_fl, hp_pr⟩, hnot⟩
    have hge : Real.exp a ≤ (p : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact hnot ⟨Nat.lt_ceil.mpr hlt, hp_pr⟩
    exact ⟨⟨hp_pr.two_le, hp_fl⟩, hp_pr, hge⟩

theorem sumInvPrimesIcc_split {a c b : ℝ} (_hac : a ≤ c) (_hcb : c ≤ b) :
    sumInvPrimesIcc a b ≤ sumInvPrimesIcc a c + sumInvPrimesIcc c b := by
  unfold sumInvPrimesIcc
  set S1 := (Finset.Icc 2 (Nat.floor (Real.exp c))).filter (fun p : ℕ => p.Prime ∧ Real.exp a ≤ (p : ℝ))
  set S2 := (Finset.Icc 2 (Nat.floor (Real.exp b))).filter (fun p : ℕ => p.Prime ∧ Real.exp c ≤ (p : ℝ))
  set S := (Finset.Icc 2 (Nat.floor (Real.exp b))).filter (fun p : ℕ => p.Prime ∧ Real.exp a ≤ (p : ℝ))
  have hsub : S ⊆ S1 ∪ S2 := by
    intro p hp
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    by_cases hpc : Real.exp c ≤ (p : ℝ)
    · exact Or.inr ⟨hp.1, hp.2.1, hpc⟩
    · push Not at hpc
      have hfl : p ≤ Nat.floor (Real.exp c) := Nat.le_floor hpc.le
      exact Or.inl ⟨⟨hp.1.1, hfl⟩, hp.2.1, hp.2.2⟩
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ S2, (1 : ℝ) / (p : ℝ)) := by
        have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have hinter : 0 ≤ ∑ p ∈ S1 ∩ S2, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        linarith

theorem sumInvPrimesIcc_split_nonprime {a b : ℝ} {M : ℕ} (ha : 1 ≤ a)
    (hM2 : 2 ≤ M) (hMnp : ¬ M.Prime)
    (h1 : a ≤ Real.log (M : ℝ)) (h2 : Real.log (M : ℝ) ≤ b) :
    sumInvPrimesIcc a b =
      (primeRecipSum (M : ℝ) - primeRecipSumLeft (Real.exp a)) +
        sumInvPrimesIcc (Real.log (M : ℝ)) b := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by lia)
  have hu1 : 1 ≤ Real.log (M : ℝ) := le_trans ha h1
  rw [sumInvPrimesIcc_eq_sub ha (h1.trans h2), sumInvPrimesIcc_eq_sub hu1 h2, Real.exp_log hMpos]
  have heq : primeRecipSumLeft (M : ℝ) = primeRecipSum (M : ℝ) := by
    unfold primeRecipSumLeft primeRecipSum
    rw [Nat.ceil_natCast, Nat.floor_natCast]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Iio]
    constructor
    · rintro ⟨hle, hp⟩; exact ⟨by lia, hp⟩
    · rintro ⟨hle, hp⟩
      refine ⟨?_, hp⟩
      have hne : p ≠ M := fun heq => hMnp (heq ▸ hp)
      lia
  rw [heq]; ring

/-! ## Section 2: Elementary Exponential Anchors -/

private lemma exp_3p2_ge_24p5 : (49 / 2 : ℝ) ≤ Real.exp (32 / 10 : ℝ) := by
  have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h16 : (2718281828 / 1000000000 : ℝ) ^ (16 : ℕ) ≤ (Real.exp 1) ^ (16 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1.le 16
  have he16 : (Real.exp 1) ^ (16 : ℕ) = (Real.exp (32 / 10 : ℝ)) ^ (5 : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hnum : (49 / 2 : ℝ) ^ (5 : ℕ) ≤ (2718281828 / 1000000000 : ℝ) ^ (16 : ℕ) := by norm_num
  have hpow : (49 / 2 : ℝ) ^ (5 : ℕ) ≤ (Real.exp (32 / 10 : ℝ)) ^ (5 : ℕ) := by
    linarith [hnum, h16, he16]
  by_contra hlt
  push Not at hlt
  have hlt5 : (Real.exp (32 / 10 : ℝ)) ^ (5 : ℕ) < (49 / 2 : ℝ) ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
  linarith

private lemma exp_8_ge_2980 : (2980 : ℝ) ≤ Real.exp 8 := by
  have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h8 : (2718281828 / 1000000000 : ℝ) ^ (8 : ℕ) ≤ (Real.exp 1) ^ (8 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1.le 8
  rw [← Real.exp_nat_mul] at h8
  have hnum : (2980 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) ^ (8 : ℕ) := by norm_num
  have heq : (8 : ℕ) * (1 : ℝ) = 8 := by norm_num
  rw [heq] at h8; linarith

private lemma exp_12_lt_163844 : Real.exp 12 < (163844 : ℝ) := by
  have h1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h12 : (Real.exp 1) ^ (12 : ℕ) < (27182818286 / 10000000000 : ℝ) ^ (12 : ℕ) :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [← Real.exp_nat_mul] at h12
  have hnum : (27182818286 / 10000000000 : ℝ) ^ (12 : ℕ) < (163844 : ℝ) := by norm_num
  have heq : (12 : ℕ) * (1 : ℝ) = 12 := by norm_num
  rw [heq] at h12; linarith

private lemma exp_13_gt_163844 : (163844 : ℝ) < Real.exp 13 := by
  have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h13 : (2718281828 / 1000000000 : ℝ) ^ (13 : ℕ) ≤ (Real.exp 1) ^ (13 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1.le 13
  rw [← Real.exp_nat_mul] at h13
  have hnum : (163844 : ℝ) < (2718281828 / 1000000000 : ℝ) ^ (13 : ℕ) := by norm_num
  have heq : (13 : ℕ) * (1 : ℝ) = 13 := by norm_num
  rw [heq] at h13; linarith

private lemma exp_19_lt_178683908 : Real.exp 19 < (178683908 : ℝ) := by
  have h1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h19 : (Real.exp 1) ^ (19 : ℕ) < (27182818286 / 10000000000 : ℝ) ^ (19 : ℕ) :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [← Real.exp_nat_mul] at h19
  have hnum : (27182818286 / 10000000000 : ℝ) ^ (19 : ℕ) < (178683908 : ℝ) := by norm_num
  have heq : (19 : ℕ) * (1 : ℝ) = 19 := by norm_num
  rw [heq] at h19; linarith

private lemma exp_19_gt_13359_sq : (13359 : ℝ) ^ (2 : ℕ) < Real.exp 19 := by
  have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h19 : (2718281828 / 1000000000 : ℝ) ^ (19 : ℕ) ≤ (Real.exp 1) ^ (19 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1.le 19
  rw [← Real.exp_nat_mul] at h19
  have hnum : (13359 : ℝ) ^ (2 : ℕ) < (2718281828 / 1000000000 : ℝ) ^ (19 : ℕ) := by norm_num
  have heq : (19 : ℕ) * (1 : ℝ) = 19 := by norm_num
  rw [heq] at h19; linarith

private lemma sqrt_ge_13359_of_exp19 {x : ℝ} (hx : Real.exp 19 ≤ x) :
    (13359 : ℝ) ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num) (lt_of_lt_of_le (Real.exp_pos 19) hx).le]
  exact le_trans exp_19_gt_13359_sq.le hx

private lemma exp_neg_9p5_lt : Real.exp (-(19 / 2 : ℝ)) < 1 / (13359 : ℝ) := by
  have hpos : (0 : ℝ) < Real.exp (19 / 2 : ℝ) := Real.exp_pos _
  have hsq : (13359 : ℝ) ^ (2 : ℕ) < (Real.exp (19 / 2 : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (19 / 2 : ℝ) = 19 by norm_num]
    exact exp_19_gt_13359_sq
  have hgt : (13359 : ℝ) < Real.exp (19 / 2 : ℝ) := by
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ hpos.le hle 2; linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hgt

private lemma log_163844_bounds :
    (12 : ℝ) < Real.log (163844 : ℝ) ∧ Real.log (163844 : ℝ) < (13 : ℝ) := by
  constructor
  · rw [← Real.log_exp 12]; exact Real.log_lt_log (Real.exp_pos 12) exp_12_lt_163844
  · rw [← Real.log_exp 13]; exact Real.log_lt_log (by norm_num) exp_13_gt_163844

private lemma exp_neg_half_eq_inv_sqrt (u : ℝ) :
    Real.exp (-u / 2) = 1 / Real.sqrt (Real.exp u) := by
  rw [← Real.exp_half, one_div, ← Real.exp_neg, neg_div]

/-! ## Section 3: Exact Zero-Discretization-Error Continuous Abel Summation -/

private def abelF (t : ℝ) : ℝ := 1 / (t * Real.log t)
private def abelDF (t : ℝ) : ℝ := (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
private def abelDDF (t : ℝ) : ℝ := (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)

private lemma abelDF_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ abelDF t := by
  unfold abelDF
  have hlog : 0 < Real.log t := Real.log_pos ht
  positivity

private lemma abelDDF_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ abelDDF t := by
  unfold abelDDF
  have hlog : 0 < Real.log t := Real.log_pos ht
  positivity

private lemma hasDerivAt_abelAntideriv (c : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => -c / (u * Real.log u) - (Real.log (Real.log u) - 1 / Real.log u))
      ((c - t) * abelDF t) t := by
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  have hd_prod : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul hd_log
  have hprod_ne : t * Real.log t ≠ 0 := mul_ne_zero ht_pos.ne' hlog_pos.ne'
  have hd1 : HasDerivAt (fun u : ℝ => (-c) * (u * Real.log u)⁻¹)
      ((-c) * (-(1 * Real.log t + t * t⁻¹) / (t * Real.log t) ^ 2)) t :=
    (hd_prod.inv hprod_ne).const_mul (-c)
  have hd_ll : HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (t⁻¹ / Real.log t) t := by
    have h := (Real.hasDerivAt_log hlog_pos.ne').comp t hd_log
    exact h.congr_deriv (by rw [div_eq_mul_inv, mul_comm])
  have hd_invlog : HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
    hd_log.inv hlog_pos.ne'
  have hd_all := hd1.sub (hd_ll.sub hd_invlog)
  convert hd_all using 1
  · ext u; dsimp only [Pi.sub_apply]; simp only [div_eq_mul_inv, one_mul]
  · unfold abelDF
    field_simp [ht_pos.ne', hlog_pos.ne']
    ring

private lemma hasDerivAt_abelDF {t : ℝ} (ht : 1 < t) :
    HasDerivAt abelDF (-abelDDF t) t := by
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  have hd_num : HasDerivAt (fun u : ℝ => Real.log u + 1) t⁻¹ t := by
    simpa using hd_log.add_const (1 : ℝ)
  have hd_t2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hd_l2 : HasDerivAt (fun u : ℝ => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t :=
    (hd_log.pow 2).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun u : ℝ => u ^ 2 * (Real.log u) ^ 2)
      (2 * t * (Real.log t) ^ 2 + t ^ 2 * (2 * Real.log t * t⁻¹)) t :=
    hd_t2.mul hd_l2
  have hden_ne : t ^ 2 * (Real.log t) ^ 2 ≠ 0 := by positivity
  have hd := hd_num.div hd_den hden_ne
  convert hd using 1
  · ext u; rfl
  · unfold abelDDF
    field_simp [ht_pos.ne', hlog_pos.ne']
    ring

private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : IntervalIntegrable g volume u v) (heq : EqOn f g (Ioo u v)) :
    IntervalIntegrable f volume u v ∧ ∫ t in u..v, f t = ∫ t in u..v, g t := by
  have hgi : IntegrableOn g (Ioc u v) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hg
  have hgi_oo : IntegrableOn g (Ioo u v) volume := hgi.congr_set_ae Ioo_ae_eq_Ioc
  have hfi_oo : IntegrableOn f (Ioo u v) volume := hgi_oo.congr_fun (fun t ht => (heq ht).symm) measurableSet_Ioo
  have hfi : IntegrableOn f (Ioc u v) volume := hfi_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hfi, ?_⟩
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo heq

private lemma abel_piece {S : ℝ → ℝ} {k : ℕ} {u v : ℝ}
    (hS : ∀ t, 0 ≤ t → S t = S (Nat.floor t : ℝ))
    (hu1 : 1 < u) (huv : u ≤ v) (hku : (k : ℝ) ≤ u) (hvk : v ≤ ((k + 1 : ℕ) : ℝ)) :
    IntervalIntegrable (fun t => (S t - t) * abelDF t) volume u v ∧
    ∫ t in u..v, (S t - t) * abelDF t =
      (S (k : ℝ) - u) * abelF u - (S (k : ℝ) - v) * abelF v -
        Real.log (Real.log v / Real.log u) := by
  have hlog_u : 0 < Real.log u := Real.log_pos hu1
  have hlog_v : 0 < Real.log v := Real.log_pos (lt_of_lt_of_le hu1 huv)
  have hcont_c : ContinuousOn (fun t : ℝ => (S (k : ℝ) - t) * abelDF t) (uIcc u v) := by
    rw [uIcc_of_le huv]
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hu1 ht.1
    exact ((continuousAt_const.sub continuousAt_id).mul (hasDerivAt_abelDF ht1).continuousAt).continuousWithinAt
  have hint_c : IntervalIntegrable (fun t : ℝ => (S (k : ℝ) - t) * abelDF t) volume u v :=
    hcont_c.intervalIntegrable
  have hae : EqOn (fun t => (S t - t) * abelDF t) (fun t => (S (k : ℝ) - t) * abelDF t) (Ioo u v) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hfl : Nat.floor t = k := (Nat.floor_eq_iff ht0).mpr ⟨by linarith [ht.1], by
      have : t < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le ht.2 hvk
      simpa [Nat.cast_add, Nat.cast_one] using this⟩
    dsimp only; rw [hS t ht0, hfl]
  obtain ⟨hint, heq⟩ := intervalIntegrable_congr_Ioo huv hint_c hae
  refine ⟨hint, heq.trans ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -S (k : ℝ) / (t * Real.log t) - (Real.log (Real.log t) - 1 / Real.log t))
    (f' := fun t : ℝ => (S (k : ℝ) - t) * abelDF t)
    (fun t ht => by
      rw [uIcc_of_le huv] at ht
      exact hasDerivAt_abelAntideriv (S (k : ℝ)) (lt_of_lt_of_le hu1 ht.1))
    hint_c
  rw [hftc, Real.log_div hlog_v.ne' hlog_u.ne']
  unfold abelF
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  field_simp [hu_pos.ne', hv_pos.ne', hlog_u.ne', hlog_v.ne']
  ring

private lemma abel_int_steps {S : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → S t = S (Nat.floor t : ℝ))
    (M : ℕ) (hM : 2 ≤ M) :
    ∀ n : ℕ,
      IntervalIntegrable (fun t => (S t - t) * abelDF t) volume (M : ℝ) ((M + n : ℕ) : ℝ) ∧
      (∑ m ∈ Finset.Ioc M (M + n), (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ)) -
        Real.log (Real.log ((M + n : ℕ) : ℝ) / Real.log (M : ℝ)) =
      (S ((M + n : ℕ) : ℝ) - ((M + n : ℕ) : ℝ)) * abelF ((M + n : ℕ) : ℝ) -
        (S (M : ℝ) - (M : ℝ)) * abelF (M : ℝ) +
        ∫ t in (M : ℝ)..((M + n : ℕ) : ℝ), (S t - t) * abelDF t
  | 0 => by
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by lia))
    simp [div_self hlogM.ne']
  | n + 1 => by
    obtain ⟨ih_int, ih_eq⟩ := abel_int_steps hS M hM n
    have hstep := abel_piece (k := M + n) (u := ((M + n : ℕ) : ℝ)) (v := ((M + (n + 1) : ℕ) : ℝ))
      hS (by exact_mod_cast (show 1 < M + n by lia))
      (by exact_mod_cast (show M + n ≤ M + (n + 1) by lia))
      le_rfl (by exact_mod_cast (show M + (n + 1) ≤ M + n + 1 by lia))
    have hint_all := ih_int.trans hstep.1
    refine ⟨hint_all, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih_int hstep.1, hstep.2]
    have hsum : ∑ m ∈ Finset.Ioc M (M + (n + 1)), (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ) =
        (∑ m ∈ Finset.Ioc M (M + n), (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ)) +
        (S ((M + (n + 1) : ℕ) : ℝ) - S ((M + n : ℕ) : ℝ)) * abelF ((M + (n + 1) : ℕ) : ℝ) := by
      have h1 : M + (n + 1) = (M + n) + 1 := by lia
      rw [h1, Finset.sum_Ioc_succ_top (by lia), Nat.add_sub_cancel]
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by lia))
    have hlogK : 0 < Real.log ((M + n : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M + n by lia))
    have hlogK1 : 0 < Real.log ((M + (n + 1) : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M + (n + 1) by lia))
    have hlog_add : Real.log (Real.log ((M + (n + 1) : ℕ) : ℝ) / Real.log (M : ℝ)) =
        Real.log (Real.log ((M + n : ℕ) : ℝ) / Real.log (M : ℝ)) +
        Real.log (Real.log ((M + (n + 1) : ℕ) : ℝ) / Real.log ((M + n : ℕ) : ℝ)) := by
      rw [← Real.log_mul (div_pos hlogK hlogM).ne' (div_pos hlogK1 hlogK).ne']
      congr 1; field_simp [hlogM.ne', hlogK.ne']
    rw [hsum, hlog_add]
    linarith [ih_eq]

/-- **Exact Continuous Integral Abel Identity** (zero discretization error!) for any floor-constant
    function `S(t) = S(⌊t⌋)` on `2 ≤ x ≤ y`, with `A = ⌈x⌉ - 1` and `B = ⌊y⌋`. -/
theorem abel_exact_step_fn {S : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → S t = S (Nat.floor t : ℝ))
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    let A := Nat.ceil x - 1
    let B := Nat.floor y
    IntervalIntegrable (fun t => (S t - t) * abelDF t) volume x y ∧
    (∑ m ∈ Finset.Ioc A B, (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ)) -
      Real.log (Real.log y / Real.log x) =
    (S (B : ℝ) - y) * abelF y - (S (A : ℝ) - x) * abelF x +
      ∫ t in x..y, (S t - t) * abelDF t := by
  intro A B
  have hA1 : 1 ≤ A := by
    have h2 : (2 : ℝ) ≤ (Nat.ceil x : ℝ) := hx.trans (Nat.le_ceil x)
    have : 2 ≤ Nat.ceil x := by exact_mod_cast h2
    lia
  have hA_lt_x : (A : ℝ) < x := (nat_le_ceil_sub_one_iff (by linarith)).mp le_rfl
  have hx_le_A1 : x ≤ ((A + 1 : ℕ) : ℝ) := by
    have hc1 : 1 ≤ Nat.ceil x := by lia
    have hA1_eq : A + 1 = Nat.ceil x := by lia
    rw [hA1_eq]; exact Nat.le_ceil x
  have hAB : A ≤ B := Nat.le_floor (lt_of_lt_of_le hA_lt_x hxy).le
  have hB_le_y : (B : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt_B1 : y < ((B + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y
  by_cases hEq : A = B
  · have hy_le_A1 : y ≤ ((A + 1 : ℕ) : ℝ) := by rw [hEq]; exact hy_lt_B1.le
    have hp := abel_piece (k := A) (u := x) (v := y) hS (by linarith) hxy hA_lt_x.le hy_le_A1
    refine ⟨hp.1, ?_⟩
    rw [hEq] at hp ⊢
    rw [Finset.Ioc_eq_empty (lt_irrefl B), Finset.sum_empty, hp.2]
    ring
  · have hA1_le_B : A + 1 ≤ B := by lia
    have hp1 := abel_piece (k := A) (u := x) (v := ((A + 1 : ℕ) : ℝ)) hS (by linarith) hx_le_A1 hA_lt_x.le le_rfl
    have hmid := abel_int_steps hS (A + 1) (by lia) (B - (A + 1))
    have hBn : (A + 1) + (B - (A + 1)) = B := by lia
    rw [hBn] at hmid
    have hp2 := abel_piece (k := B) (u := (B : ℝ)) (v := y) hS
      (by exact_mod_cast (show 1 < B by lia)) hB_le_y le_rfl hy_lt_B1.le
    have hint12 := hp1.1.trans hmid.1
    have hint := hint12.trans hp2.1
    refine ⟨hint, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hp2.1,
        ← intervalIntegral.integral_add_adjacent_intervals hp1.1 hmid.1,
        hp1.2, hp2.2]
    have hsum : ∑ m ∈ Finset.Ioc A B, (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ) =
        (S ((A + 1 : ℕ) : ℝ) - S (A : ℝ)) * abelF ((A + 1 : ℕ) : ℝ) +
        ∑ m ∈ Finset.Ioc (A + 1) B, (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ) := by
      have hsplit : Finset.Ioc A B = insert (A + 1) (Finset.Ioc (A + 1) B) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; lia
      rw [hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogA1 : 0 < Real.log ((A + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A + 1 by lia))
    have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by lia))
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    have hlog_split : Real.log (Real.log y / Real.log x) =
        Real.log (Real.log ((A + 1 : ℕ) : ℝ) / Real.log x) +
        Real.log (Real.log (B : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)) +
        Real.log (Real.log y / Real.log (B : ℝ)) := by
      rw [← Real.log_mul (div_pos hlogA1 hlogx).ne' (div_pos hlogB hlogA1).ne',
          ← Real.log_mul (mul_pos (div_pos hlogA1 hlogx) (div_pos hlogB hlogA1)).ne' (div_pos hlogy hlogB).ne']
      congr 1; field_simp [hlogx.ne', hlogA1.ne', hlogB.ne']
    rw [hsum, hlog_split]
    linarith [hmid.2]

/-! ## Section 4: Explicit Integrals & Second Integration by Parts (`cesaroPsi1`) -/

private lemma hasDerivAt_log_sqrt_antideriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => -2 * (Real.log u + 3) / Real.sqrt u)
      ((Real.log t + 1) / (t * Real.sqrt t)) t := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hd_num : HasDerivAt (fun u : ℝ => -2 * (Real.log u + 3)) (-2 * t⁻¹) t := by
    have h := ((Real.hasDerivAt_log ht.ne').add_const (3 : ℝ)).const_mul (-2 : ℝ)
    simpa using h
  have hd := hd_num.div (Real.hasDerivAt_sqrt ht.ne') hsq.ne'
  convert hd using 1
  field_simp [ht.ne', hsq.ne']
  rw [Real.sq_sqrt ht.le]
  ring

private lemma integral_log_add_one_div_mul_sqrt {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Real.exp a..Real.exp b, (Real.log t + 1) / (t * Real.sqrt t) =
      2 * (a + 3) * Real.exp (-a / 2) - 2 * (b + 3) * Real.exp (-b / 2) := by
  have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t + 1) / (t * Real.sqrt t)) (uIcc (Real.exp a) (Real.exp b)) := by
    rw [uIcc_of_le hle]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos a) ht.1
    exact ((Real.continuousAt_log ht_pos.ne').add continuousAt_const |>.div
      (continuousAt_id.mul (Real.continuous_sqrt.continuousAt))
      (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos)).ne').continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => by
      rw [uIcc_of_le hle] at ht
      exact hasDerivAt_log_sqrt_antideriv (lt_of_lt_of_le (Real.exp_pos a) ht.1))
    hcont.intervalIntegrable
  rw [hftc, Real.log_exp, Real.log_exp]
  have hA : 1 / Real.sqrt (Real.exp a) = Real.exp (-a / 2) := (exp_neg_half_eq_inv_sqrt a).symm
  have hB : 1 / Real.sqrt (Real.exp b) = Real.exp (-b / 2) := (exp_neg_half_eq_inv_sqrt b).symm
  calc -2 * (b + 3) / Real.sqrt (Real.exp b) - -2 * (a + 3) / Real.sqrt (Real.exp a)
      = 2 * (a + 3) * (1 / Real.sqrt (Real.exp a)) - 2 * (b + 3) * (1 / Real.sqrt (Real.exp b)) := by ring
    _ = 2 * (a + 3) * Real.exp (-a / 2) - 2 * (b + 3) * Real.exp (-b / 2) := by rw [hA, hB]

private lemma two_mul_add_three_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * (a + 3) * Real.exp (-a / 2) - 2 * (b + 3) * Real.exp (-b / 2) ≤
      (b - a) * (a + 1) * Real.exp (-a / 2) := by
  -- Show `u ↦ (u + 1) * exp(-u / 2)` is antitone on `[1, ∞)`
  have hanti : AntitoneOn (fun u : ℝ => (u + 1) * Real.exp (-u / 2)) (Ici (1 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact ((continuous_id.add continuous_const).mul
        (Real.continuous_exp.comp (continuous_neg.div_const 2))).continuousOn
    · intro u _
      have hd_e : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-u / 2) * (-(1 / 2))) u := by
        have h1 : HasDerivAt (fun t : ℝ => -t / 2) (-(1 / 2)) u := by
          exact (((hasDerivAt_id u).neg).div_const (2 : ℝ)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp _).comp u h1
      exact (((hasDerivAt_id u).add_const (1 : ℝ)).mul hd_e).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : 1 < u := by simpa [interior_Ici] using hu
      have hd_e : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-u / 2) * (-(1 / 2))) u := by
        have h1 : HasDerivAt (fun t : ℝ => -t / 2) (-(1 / 2)) u := by
          exact (((hasDerivAt_id u).neg).div_const (2 : ℝ)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp _).comp u h1
      have hd : HasDerivAt (fun x : ℝ => (x + 1) * Real.exp (-x / 2))
          (1 * Real.exp (-u / 2) + (u + 1) * (Real.exp (-u / 2) * (-(1 / 2)))) u :=
        ((hasDerivAt_id u).add_const (1 : ℝ)).mul hd_e
      rw [hd.deriv]
      have he : 0 < Real.exp (-u / 2) := Real.exp_pos _
      nlinarith
  -- Show `g(t) = (t - a)(a + 1)e^{-a/2} - 2(a + 3)e^{-a/2} + 2(t + 3)e^{-t/2}` is monotone on `[a, ∞)`
  set g : ℝ → ℝ := fun t => (t - a) * (a + 1) * Real.exp (-a / 2) -
      2 * (a + 3) * Real.exp (-a / 2) + 2 * (t + 3) * Real.exp (-t / 2)
  have hmono : MonotoneOn g (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) ?_ ?_ ?_
    · exact ((((continuous_id.sub continuous_const).mul continuous_const).mul continuous_const).sub
        continuous_const |>.add
        ((continuous_const.mul (continuous_id.add continuous_const)).mul
          (Real.continuous_exp.comp (continuous_neg.div_const 2)))).continuousOn
    · intro t _
      have hd1 : HasDerivAt (fun u : ℝ => (u - a) * (a + 1) * Real.exp (-a / 2) - 2 * (a + 3) * Real.exp (-a / 2))
          ((a + 1) * Real.exp (-a / 2)) t := by
        have h := ((((hasDerivAt_id t).sub_const a).mul_const (a + 1)).mul_const (Real.exp (-a / 2))).sub_const
          (2 * (a + 3) * Real.exp (-a / 2))
        simpa using h
      have hd_e : HasDerivAt (fun u : ℝ => Real.exp (-u / 2)) (Real.exp (-t / 2) * (-(1 / 2))) t := by
        have h1 : HasDerivAt (fun u : ℝ => -u / 2) (-(1 / 2)) t := by
          exact (((hasDerivAt_id t).neg).div_const (2 : ℝ)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp _).comp t h1
      have hd2 : HasDerivAt (fun u : ℝ => 2 * (u + 3) * Real.exp (-u / 2))
          (2 * Real.exp (-t / 2) + 2 * (t + 3) * (Real.exp (-t / 2) * (-(1 / 2)))) t := by
        exact ((((hasDerivAt_id t).add_const (3 : ℝ)).const_mul (2 : ℝ)).mul hd_e).congr_deriv (by dsimp only [id]; ring)
      exact (hd1.add hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      have hta : a < t := by simpa [interior_Ici] using ht
      have hd1 : HasDerivAt (fun u : ℝ => (u - a) * (a + 1) * Real.exp (-a / 2) - 2 * (a + 3) * Real.exp (-a / 2))
          ((a + 1) * Real.exp (-a / 2)) t := by
        have h := ((((hasDerivAt_id t).sub_const a).mul_const (a + 1)).mul_const (Real.exp (-a / 2))).sub_const
          (2 * (a + 3) * Real.exp (-a / 2))
        simpa using h
      have hd_e : HasDerivAt (fun u : ℝ => Real.exp (-u / 2)) (Real.exp (-t / 2) * (-(1 / 2))) t := by
        have h1 : HasDerivAt (fun u : ℝ => -u / 2) (-(1 / 2)) t := by
          exact (((hasDerivAt_id t).neg).div_const (2 : ℝ)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp _).comp t h1
      have hd2 : HasDerivAt (fun u : ℝ => 2 * (u + 3) * Real.exp (-u / 2))
          (2 * Real.exp (-t / 2) + 2 * (t + 3) * (Real.exp (-t / 2) * (-(1 / 2)))) t := by
        exact ((((hasDerivAt_id t).add_const (3 : ℝ)).const_mul (2 : ℝ)).mul hd_e).congr_deriv (by dsimp only [id]; ring)
      have hdg : HasDerivAt g
          ((a + 1) * Real.exp (-a / 2) + (2 * Real.exp (-t / 2) + 2 * (t + 3) * (Real.exp (-t / 2) * (-(1 / 2))))) t :=
        hd1.add hd2
      rw [hdg.deriv]
      have hle := hanti ha (le_trans ha hta.le) hta.le
      linarith
  have hgb : g a ≤ g b := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab
  have hga : g a = 0 := by dsimp [g]; ring
  dsimp [g] at hgb; linarith

private lemma integral_inv_mul_sqrt {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Real.exp a..Real.exp b, 1 / (t * Real.sqrt t) =
      2 * Real.exp (-a / 2) - 2 * Real.exp (-b / 2) := by
  have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.sqrt t)) (uIcc (Real.exp a) (Real.exp b)) := by
    rw [uIcc_of_le hle]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos a) ht.1
    exact (continuousAt_const.div (continuousAt_id.mul Real.continuous_sqrt.continuousAt)
      (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos)).ne').continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -2 / Real.sqrt t)
    (fun t ht => by
      rw [uIcc_of_le hle] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos a) ht.1
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hd := (hasDerivAt_const t (-2 : ℝ)).div (Real.hasDerivAt_sqrt ht_pos.ne') hsq.ne'
      convert hd using 1
      field_simp [ht_pos.ne', hsq.ne']; rw [Real.sq_sqrt ht_pos.le]; ring)
    hcont.intervalIntegrable
  rw [hftc]
  have hA : 1 / Real.sqrt (Real.exp a) = Real.exp (-a / 2) := (exp_neg_half_eq_inv_sqrt a).symm
  have hB : 1 / Real.sqrt (Real.exp b) = Real.exp (-b / 2) := (exp_neg_half_eq_inv_sqrt b).symm
  calc -2 / Real.sqrt (Real.exp b) - -2 / Real.sqrt (Real.exp a)
      = 2 * (1 / Real.sqrt (Real.exp a)) - 2 * (1 / Real.sqrt (Real.exp b)) := by ring
    _ = 2 * Real.exp (-a / 2) - 2 * Real.exp (-b / 2) := by rw [hA, hB]

private def cesaroR1 (t : ℝ) : ℝ := SmoothExplicitFormula.cesaroPsi1 t - (1 / 2) * t ^ 2

private lemma psi_eq_sum_Icc (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 (Nat.floor x), Λ n := by
  unfold Chebyshev.psi
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; lia

private lemma cesaroPsi1_eq_linear_on_Icc {k : ℕ} {t : ℝ} (ht1 : (k : ℝ) ≤ t) (ht2 : t ≤ ((k + 1 : ℕ) : ℝ)) :
    SmoothExplicitFormula.cesaroPsi1 t =
      t * Chebyshev.psi (k : ℝ) - ∑ j ∈ Finset.Icc 1 k, (Λ j) * (j : ℝ) := by
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht1
  have hpsi : Chebyshev.psi (k : ℝ) = ∑ j ∈ Finset.Icc 1 k, (Λ j) := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast]
  rw [hpsi]
  unfold SmoothExplicitFormula.cesaroPsi1
  have hsum_k : ∑ j ∈ Finset.Icc 1 k, (Λ j) * (t - (j : ℝ)) =
      t * (∑ j ∈ Finset.Icc 1 k, Λ j) - ∑ j ∈ Finset.Icc 1 k, (Λ j) * (j : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  by_cases hlt : t < ((k + 1 : ℕ) : ℝ)
  · have hfl : Nat.floor t = k := (Nat.floor_eq_iff ht0).mpr ⟨ht1, by simpa [Nat.cast_add, Nat.cast_one] using hlt⟩
    rw [hfl, hsum_k]
  · have heq : t = ((k + 1 : ℕ) : ℝ) := le_antisymm ht2 (le_of_not_gt hlt)
    rw [heq, Nat.floor_natCast]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hsplit, Finset.sum_insert (by simp), sub_self, mul_zero, zero_add]
    simpa [heq] using hsum_k

private lemma cesaro_ibp_piece {k : ℕ} {u v : ℝ}
    (hu1 : 1 < u) (huv : u ≤ v) (hku : (k : ℝ) ≤ u) (hvk : v ≤ ((k + 1 : ℕ) : ℝ)) :
    IntervalIntegrable (fun t => cesaroR1 t * abelDDF t) volume u v ∧
    ∫ t in u..v, (Chebyshev.psi t - t) * abelDF t =
      cesaroR1 v * abelDF v - cesaroR1 u * abelDF u +
        ∫ t in u..v, cesaroR1 t * abelDDF t := by
  set Ck : ℝ := ∑ j ∈ Finset.Icc 1 k, (Λ j) * (j : ℝ)
  set rk : ℝ → ℝ := fun t => t * Chebyshev.psi (k : ℝ) - Ck - (1 / 2) * t ^ 2
  have hrk_eq : ∀ t ∈ Icc u v, cesaroR1 t = rk t := fun t ht => by
    unfold cesaroR1; dsimp [rk]
    rw [cesaroPsi1_eq_linear_on_Icc (hku.trans ht.1) (ht.2.trans hvk)]
  have hrk_deriv : ∀ t : ℝ, HasDerivAt rk (Chebyshev.psi (k : ℝ) - t) t := fun t => by
    dsimp [rk]
    have h1 : HasDerivAt (fun s : ℝ => s * Chebyshev.psi (k : ℝ) - Ck) (Chebyshev.psi (k : ℝ)) t := by
      simpa using ((hasDerivAt_id t).mul_const (Chebyshev.psi (k : ℝ))).sub_const Ck
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2) t t := by
      have h := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      convert h using 1; ring
    exact h1.sub h2
  have hcont1 : ContinuousOn (fun t : ℝ => (Chebyshev.psi (k : ℝ) - t) * abelDF t) (uIcc u v) := by
    rw [uIcc_of_le huv]
    intro t ht
    exact ((continuousAt_const.sub continuousAt_id).mul
      (hasDerivAt_abelDF (lt_of_lt_of_le hu1 ht.1)).continuousAt).continuousWithinAt
  have hcont2 : ContinuousOn (fun t : ℝ => rk t * abelDDF t) (uIcc u v) := by
    rw [uIcc_of_le huv]
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hu1 ht.1
    have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hcrk : ContinuousAt rk t := (hrk_deriv t).continuousAt
    have hcddf : ContinuousAt abelDDF t := by
      unfold abelDDF
      have hclog := Real.continuousAt_log ht_pos.ne'
      exact (((continuousAt_const.mul (hclog.pow 2)).add (continuousAt_const.mul hclog)).add continuousAt_const).div
        ((continuousAt_id.pow 3).mul (hclog.pow 3)) (by positivity)
    exact (hcrk.mul hcddf).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => rk t * abelDF t)
    (f' := fun t : ℝ => (Chebyshev.psi (k : ℝ) - t) * abelDF t - rk t * abelDDF t)
    (fun t ht => by
      rw [uIcc_of_le huv] at ht
      have hp := (hrk_deriv t).mul (hasDerivAt_abelDF (lt_of_lt_of_le hu1 ht.1))
      convert hp using 1; ring)
    (hcont1.intervalIntegrable.sub hcont2.intervalIntegrable)
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  have hpsi_ae : EqOn (fun t => (Chebyshev.psi t - t) * abelDF t)
      (fun t => (Chebyshev.psi (k : ℝ) - t) * abelDF t) (Ioo u v) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hfl : Nat.floor t = k := (Nat.floor_eq_iff ht0).mpr ⟨by linarith [ht.1], by
      have : t < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le ht.2 hvk
      simpa [Nat.cast_add, Nat.cast_one] using this⟩
    have hpsieq : Chebyshev.psi t = Chebyshev.psi (k : ℝ) := by
      rw [psi_eq_sum_Icc, psi_eq_sum_Icc,
          hfl, Nat.floor_natCast]
    dsimp only; rw [hpsieq]
  have hr_ae : EqOn (fun t => cesaroR1 t * abelDDF t) (fun t => rk t * abelDDF t) (Ioo u v) := fun t ht => by
    dsimp only; rw [hrk_eq t ⟨ht.1.le, ht.2.le⟩]
  obtain ⟨_, hpsi_eq⟩ := intervalIntegrable_congr_Ioo huv hcont1.intervalIntegrable hpsi_ae
  obtain ⟨hint_r, hr_eq⟩ := intervalIntegrable_congr_Ioo huv hcont2.intervalIntegrable hr_ae
  refine ⟨hint_r, ?_⟩
  rw [hpsi_eq, hr_eq, hrk_eq v ⟨huv, le_rfl⟩, hrk_eq u ⟨le_rfl, huv⟩]
  linarith

private lemma cesaro_ibp_int_steps (M : ℕ) (hM : 2 ≤ M) :
    ∀ n : ℕ,
      IntervalIntegrable (fun t => (Chebyshev.psi t - t) * abelDF t) volume (M : ℝ) ((M + n : ℕ) : ℝ) ∧
      IntervalIntegrable (fun t => cesaroR1 t * abelDDF t) volume (M : ℝ) ((M + n : ℕ) : ℝ) ∧
      ∫ t in (M : ℝ)..((M + n : ℕ) : ℝ), (Chebyshev.psi t - t) * abelDF t =
        cesaroR1 ((M + n : ℕ) : ℝ) * abelDF ((M + n : ℕ) : ℝ) -
          cesaroR1 (M : ℝ) * abelDF (M : ℝ) +
          ∫ t in (M : ℝ)..((M + n : ℕ) : ℝ), cesaroR1 t * abelDDF t
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ih1, ih2, iheq⟩ := cesaro_ibp_int_steps M hM n
    have hpsiS : ∀ t, 0 ≤ t → Chebyshev.psi t = Chebyshev.psi (Nat.floor t : ℝ) := fun t _ => by
      rw [psi_eq_sum_Icc, psi_eq_sum_Icc, Nat.floor_natCast]
    have hstep1 := abel_piece (S := Chebyshev.psi) (k := M + n)
      (u := ((M + n : ℕ) : ℝ)) (v := ((M + (n + 1) : ℕ) : ℝ))
      hpsiS (by exact_mod_cast (show 1 < M + n by lia))
      (by exact_mod_cast (show M + n ≤ M + (n + 1) by lia))
      le_rfl (by exact_mod_cast (show M + (n + 1) ≤ M + n + 1 by lia))
    have hstep2 := cesaro_ibp_piece (k := M + n)
      (u := ((M + n : ℕ) : ℝ)) (v := ((M + (n + 1) : ℕ) : ℝ))
      (by exact_mod_cast (show 1 < M + n by lia))
      (by exact_mod_cast (show M + n ≤ M + (n + 1) by lia))
      le_rfl (by exact_mod_cast (show M + (n + 1) ≤ M + n + 1 by lia))
    refine ⟨ih1.trans hstep1.1, ih2.trans hstep2.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih1 hstep1.1,
        ← intervalIntegral.integral_add_adjacent_intervals ih2 hstep2.1,
        iheq, hstep2.2]
    ring

private lemma integral_psi_sub_df_eq_cesaro {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => cesaroR1 t * abelDDF t) volume x y ∧
    ∫ t in x..y, (Chebyshev.psi t - t) * abelDF t =
      cesaroR1 y * abelDF y - cesaroR1 x * abelDF x +
        ∫ t in x..y, cesaroR1 t * abelDDF t := by
  have hpsiS : ∀ t, 0 ≤ t → Chebyshev.psi t = Chebyshev.psi (Nat.floor t : ℝ) := fun t _ => by
    rw [psi_eq_sum_Icc, psi_eq_sum_Icc, Nat.floor_natCast]
  set A := Nat.ceil x - 1
  set B := Nat.floor y
  have hA1 : 1 ≤ A := by
    have : (2 : ℝ) ≤ (Nat.ceil x : ℝ) := hx.trans (Nat.le_ceil x)
    have : 2 ≤ Nat.ceil x := by exact_mod_cast this
    lia
  have hA_lt_x : (A : ℝ) < x := (nat_le_ceil_sub_one_iff (by linarith)).mp le_rfl
  have hx_le_A1 : x ≤ ((A + 1 : ℕ) : ℝ) := by
    have : A + 1 = Nat.ceil x := by
      have : (2 : ℝ) ≤ (Nat.ceil x : ℝ) := hx.trans (Nat.le_ceil x)
      have : 2 ≤ Nat.ceil x := by exact_mod_cast this
      lia
    rw [this]; exact Nat.le_ceil x
  have hAB : A ≤ B := Nat.le_floor (lt_of_lt_of_le hA_lt_x hxy).le
  have hB_le_y : (B : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt_B1 : y < ((B + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y
  by_cases hEq : A = B
  · exact cesaro_ibp_piece (k := A) (by linarith) hxy hA_lt_x.le (by rw [hEq]; exact hy_lt_B1.le)
  · have hp1_a := abel_piece (k := A) (u := x) (v := ((A + 1 : ℕ) : ℝ)) hpsiS (by linarith) hx_le_A1 hA_lt_x.le le_rfl
    have hp1 := cesaro_ibp_piece (k := A) (u := x) (v := ((A + 1 : ℕ) : ℝ)) (by linarith) hx_le_A1 hA_lt_x.le le_rfl
    have hmid := cesaro_ibp_int_steps (A + 1) (by lia) (B - (A + 1))
    have hBn : (A + 1) + (B - (A + 1)) = B := by lia
    rw [hBn] at hmid
    have hp2_a := abel_piece (k := B) (u := (B : ℝ)) (v := y) hpsiS
      (by exact_mod_cast (show 1 < B by lia)) hB_le_y le_rfl hy_lt_B1.le
    have hp2 := cesaro_ibp_piece (k := B) (u := (B : ℝ)) (v := y)
      (by exact_mod_cast (show 1 < B by lia)) hB_le_y le_rfl hy_lt_B1.le
    refine ⟨(hp1.1.trans hmid.2.1).trans hp2.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hp1_a.1.trans hmid.1) hp2_a.1,
        ← intervalIntegral.integral_add_adjacent_intervals hp1_a.1 hmid.1,
        ← intervalIntegral.integral_add_adjacent_intervals (hp1.1.trans hmid.2.1) hp2.1,
        ← intervalIntegral.integral_add_adjacent_intervals hp1.1 hmid.2.1,
        hp1.2, hmid.2.2, hp2.2]
    ring

/-! ## Section 5: Real-Valued Harmonic Error Bounds (`th` & `ep`) -/

private lemma theta_step_diff (m : ℕ) (hm : 1 ≤ m) :
    Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ) =
      if m.Prime then Real.log (m : ℝ) else 0 := by
  rw [theta_eq_sum_primes (m : ℝ) (Nat.cast_nonneg m),
      theta_eq_sum_primes ((m - 1 : ℕ) : ℝ) (Nat.cast_nonneg _),
      Nat.floor_natCast, Nat.floor_natCast]
  have hsub : (Finset.Iic (m - 1)).filter Nat.Prime ⊆ (Finset.Iic m).filter Nat.Prime := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢; exact ⟨by lia, hp.2⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  by_cases hp : m.Prime
  · have hset : (Finset.Iic m).filter Nat.Prime \ (Finset.Iic (m - 1)).filter Nat.Prime = {m} := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hle, hq⟩, hnot⟩
        by_contra hne; exact hnot ⟨by lia, hq⟩
      · rintro rfl; exact ⟨⟨le_rfl, hp⟩, fun h => by lia⟩
    rw [hset, Finset.sum_singleton]; simp only [hp, ↓reduceIte]
  · have hset : (Finset.Iic m).filter Nat.Prime \ (Finset.Iic (m - 1)).filter Nat.Prime = ∅ := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hle, hq⟩, hnot⟩
      have hne : q ≠ m := fun h => hp (h ▸ hq)
      exact hnot ⟨by lia, hq⟩
    rw [hset, Finset.sum_empty]; simp only [hp, ↓reduceIte]

private lemma psi_step_diff (m : ℕ) (hm : 1 ≤ m) :
    Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ) = Λ m := by
  rw [psi_eq_sum_Icc, psi_eq_sum_Icc,
      Nat.floor_natCast, Nat.floor_natCast]
  have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), add_sub_cancel_right]

private lemma sumInvPrimesIcc_eq_theta_abel_sum {a b : ℝ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    let A := Nat.ceil (Real.exp a) - 1
    let B := Nat.floor (Real.exp b)
    sumInvPrimesIcc a b =
      ∑ m ∈ Finset.Ioc A B, (Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ) := by
  intro A B
  have hexpa : (2 : ℝ) ≤ Real.exp a := exp_one_ge_two.trans (Real.exp_le_exp.mpr ha)
  have hA1 : 1 ≤ A := by
    have : (2 : ℝ) ≤ (Nat.ceil (Real.exp a) : ℝ) := hexpa.trans (Nat.le_ceil _)
    have : 2 ≤ Nat.ceil (Real.exp a) := by exact_mod_cast this
    lia
  have hrhs : ∑ m ∈ Finset.Ioc A B, (Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ) =
      ∑ m ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; lia
    rw [theta_step_diff m (by lia)]
    by_cases hp : m.Prime
    · simp only [hp, ↓reduceIte]; unfold abelF
      have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by lia))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by lia)
      field_simp [hm_pos.ne', hlog.ne']
    · simp only [hp, ↓reduceIte, zero_mul]
  rw [hrhs]
  unfold sumInvPrimesIcc
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hp_fl⟩, hp_pr, hpa⟩
    refine ⟨⟨?_, hp_fl⟩, hp_pr⟩
    by_contra hle; push Not at hle
    have hlt : (p : ℝ) < Real.exp a := (nat_le_ceil_sub_one_iff (by linarith)).mp hle
    linarith
  · rintro ⟨⟨hp_gt, hp_fl⟩, hp_pr⟩
    have hpa : Real.exp a ≤ (p : ℝ) := by
      by_contra hlt; push Not at hlt
      have : p ≤ A := (nat_le_ceil_sub_one_iff (by linarith)).mpr hlt
      lia
    exact ⟨⟨hp_pr.two_le, hp_fl⟩, hp_pr, hpa⟩

private lemma sumInvPrimesIcc_le_psi_abel_sum {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    let A := Nat.ceil (Real.exp a) - 1
    let B := Nat.floor (Real.exp b)
    sumInvPrimesIcc a b ≤
      ∑ m ∈ Finset.Ioc A B, (Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ)) * abelF (m : ℝ) := by
  intro A B
  rw [sumInvPrimesIcc_eq_theta_abel_sum ha hab]
  refine Finset.sum_le_sum fun m hm => ?_
  have hexpa : (2 : ℝ) ≤ Real.exp a := exp_one_ge_two.trans (Real.exp_le_exp.mpr ha)
  have hA1 : 1 ≤ A := by
    have : (2 : ℝ) ≤ (Nat.ceil (Real.exp a) : ℝ) := hexpa.trans (Nat.le_ceil _)
    have : 2 ≤ Nat.ceil (Real.exp a) := by exact_mod_cast this
    lia
  have hm2 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; lia
  rw [theta_step_diff m (by lia), psi_step_diff m (by lia)]
  have hf_nn : 0 ≤ abelF (m : ℝ) := by
    unfold abelF
    have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by lia))
    positivity
  refine mul_le_mul_of_nonneg_right ?_ hf_nn
  by_cases hp : m.Prime
  · simp only [hp, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hp, le_rfl]
  · simp only [hp, ↓reduceIte, ArithmeticFunction.vonMangoldt_nonneg]

private lemma psi_sub_psi_ceil_sub_one_le {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi ((Nat.ceil x - 1 : ℕ) : ℝ) ≤ Real.log x := by
  rw [psi_eq_sum_Icc, psi_eq_sum_Icc,
      Nat.floor_natCast]
  by_cases hint : ((Nat.floor x : ℕ) : ℝ) = x
  · have hceil : Nat.ceil x = Nat.floor x := by rw [← hint, Nat.ceil_natCast, Nat.floor_natCast]
    have hfl1 : 1 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
    rw [hceil]
    have hsplit : Finset.Icc 1 (Nat.floor x) = insert (Nat.floor x) (Finset.Icc 1 (Nat.floor x - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), add_sub_cancel_right]
    exact (ArithmeticFunction.vonMangoldt_le_log).trans (by rw [hint])
  · have hlt : ((Nat.floor x : ℕ) : ℝ) < x := lt_of_le_of_ne (Nat.floor_le (by linarith)) hint
    have hceil : Nat.ceil x = Nat.floor x + 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le)
      · exact Nat.lt_ceil.mpr hlt
    rw [hceil, Nat.add_sub_cancel, sub_self]
    exact Real.log_nonneg (by linarith)

private lemma theta_le_psi (t : ℝ) (ht : 0 ≤ t) : Chebyshev.theta t ≤ Chebyshev.psi t := by
  rw [theta_eq_sum_primes t ht, psi_eq_sum_Icc]
  have hsub : (Finset.Iic (Nat.floor t)).filter Nat.Prime ⊆ Finset.Icc 1 (Nat.floor t) := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.one_le, hp.1⟩
  calc ∑ p ∈ (Finset.Iic (Nat.floor t)).filter Nat.Prime, Real.log (p : ℝ)
      = ∑ p ∈ (Finset.Iic (Nat.floor t)).filter Nat.Prime, Λ p := by
        refine Finset.sum_congr rfl fun p hp =>
          (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor t), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- Generic Abel bound from `θ` with constant `C` on `[e^a, e^b]`. -/
private lemma sumInvPrimesIcc_theta_abel_bound {a b C : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (_hC : 0 ≤ C)
    (hupper : ∀ t : ℝ, Real.exp a ≤ t → t ≤ Real.exp b →
      Chebyshev.theta t - t ≤ C * Real.sqrt t * (Real.log t) ^ 2)
    (hleft : -(thetaLeft (Real.exp a) - Real.exp a) ≤ C * Real.sqrt (Real.exp a) * a ^ 2) :
    sumInvPrimesIcc a b ≤
      Real.log (b / a) +
        C * (a * Real.exp (-a / 2) + b * Real.exp (-b / 2) +
          (2 * (a + 3) * Real.exp (-a / 2) - 2 * (b + 3) * Real.exp (-b / 2))) := by
  have hx2 : 2 ≤ Real.exp a := exp_one_ge_two.trans (Real.exp_le_exp.mpr ha)
  have hxy : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hS : ∀ t, 0 ≤ t → Chebyshev.theta t = Chebyshev.theta (Nat.floor t : ℝ) := fun t ht => by
    rw [theta_eq_sum_primes t ht, theta_eq_sum_primes _ (Nat.cast_nonneg _), Nat.floor_natCast]
  obtain ⟨hint, habel⟩ := abel_exact_step_fn hS hx2 hxy
  rw [← sumInvPrimesIcc_eq_theta_abel_sum ha hab, Real.log_exp, Real.log_exp] at habel
  -- Note `Chebyshev.theta (⌊exp b⌋) = Chebyshev.theta (exp b)` and `Chebyshev.theta (⌈exp a⌉ - 1) = thetaLeft (exp a)`
  have hB_eq : Chebyshev.theta ((Nat.floor (Real.exp b) : ℕ) : ℝ) = Chebyshev.theta (Real.exp b) :=
    (hS (Real.exp b) (Real.exp_pos b).le).symm
  have hA_eq : Chebyshev.theta ((Nat.ceil (Real.exp a) - 1 : ℕ) : ℝ) = thetaLeft (Real.exp a) := by
    rw [theta_eq_sum_primes _ (Nat.cast_nonneg _), Nat.floor_natCast]
    unfold thetaLeft
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    have hceil2 : 2 ≤ Nat.ceil (Real.exp a) := by
      have h2 : (2 : ℝ) ≤ (Nat.ceil (Real.exp a) : ℝ) := hx2.trans (Nat.le_ceil _)
      exact_mod_cast h2
    ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Iio]; lia
  rw [hB_eq, hA_eq] at habel
  -- Upper bound boundary at `y = exp b`
  have htermB : (Chebyshev.theta (Real.exp b) - Real.exp b) * abelF (Real.exp b) ≤ C * b * Real.exp (-b / 2) := by
    have hb_pos : 0 < b := by linarith
    have hf_nn : 0 ≤ abelF (Real.exp b) := by unfold abelF; rw [Real.log_exp]; positivity
    have h1 := mul_le_mul_of_nonneg_right (hupper (Real.exp b) hxy le_rfl) hf_nn
    rw [Real.log_exp] at h1
    refine h1.trans_eq ?_
    unfold abelF; rw [Real.log_exp, exp_neg_half_eq_inv_sqrt]
    have hsq : Real.sqrt (Real.exp b) * Real.sqrt (Real.exp b) = Real.exp b := Real.mul_self_sqrt (Real.exp_pos b).le
    have hsq_pos : 0 < Real.sqrt (Real.exp b) := Real.sqrt_pos.mpr (Real.exp_pos b)
    calc C * Real.sqrt (Real.exp b) * b ^ 2 * (1 / (Real.exp b * b))
        = C * Real.sqrt (Real.exp b) * b ^ 2 * (1 / ((Real.sqrt (Real.exp b) * Real.sqrt (Real.exp b)) * b)) := by rw [hsq]
      _ = C * b * (1 / Real.sqrt (Real.exp b)) := by field_simp [hsq_pos.ne', hb_pos.ne']
  -- Upper bound boundary at `x = exp a`
  have htermA : -(thetaLeft (Real.exp a) - Real.exp a) * abelF (Real.exp a) ≤ C * a * Real.exp (-a / 2) := by
    have ha_pos : 0 < a := by linarith
    have hf_nn : 0 ≤ abelF (Real.exp a) := by unfold abelF; rw [Real.log_exp]; positivity
    have h1 := mul_le_mul_of_nonneg_right hleft hf_nn
    refine h1.trans_eq ?_
    unfold abelF; rw [Real.log_exp, exp_neg_half_eq_inv_sqrt]
    have hsq : Real.sqrt (Real.exp a) * Real.sqrt (Real.exp a) = Real.exp a := Real.mul_self_sqrt (Real.exp_pos a).le
    have hsq_pos : 0 < Real.sqrt (Real.exp a) := Real.sqrt_pos.mpr (Real.exp_pos a)
    calc C * Real.sqrt (Real.exp a) * a ^ 2 * (1 / (Real.exp a * a))
        = C * Real.sqrt (Real.exp a) * a ^ 2 * (1 / ((Real.sqrt (Real.exp a) * Real.sqrt (Real.exp a)) * a)) := by rw [hsq]
      _ = C * a * (1 / Real.sqrt (Real.exp a)) := by field_simp [hsq_pos.ne', ha_pos.ne']
  -- Upper bound integral
  have hcont_rhs : ContinuousOn (fun t : ℝ => C * ((Real.log t + 1) / (t * Real.sqrt t))) (uIcc (Real.exp a) (Real.exp b)) := by
    rw [uIcc_of_le hxy]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos a) ht.1
    exact (continuousAt_const.mul (((Real.continuousAt_log ht_pos.ne').add continuousAt_const).div
      (continuousAt_id.mul Real.continuous_sqrt.continuousAt)
      (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos)).ne')).continuousWithinAt
  have hint_le : ∫ t in Real.exp a..Real.exp b, (Chebyshev.theta t - t) * abelDF t ≤
      C * (2 * (a + 3) * Real.exp (-a / 2) - 2 * (b + 3) * Real.exp (-b / 2)) := by
    rw [← integral_log_add_one_div_mul_sqrt hab, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxy hint hcont_rhs.intervalIntegrable fun t ht => ?_
    have ht1 : 1 < t := lt_of_lt_of_le (by linarith : (1 : ℝ) < Real.exp a) ht.1
    have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h1 := mul_le_mul_of_nonneg_right (hupper t ht.1 ht.2) (abelDF_nonneg ht1)
    refine h1.trans_eq ?_
    unfold abelDF
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    calc C * Real.sqrt t * Real.log t ^ 2 * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
        = C * Real.sqrt t * Real.log t ^ 2 * ((Real.log t + 1) / (t * (Real.sqrt t * Real.sqrt t) * Real.log t ^ 2)) := by
            rw [show t ^ 2 = t * (Real.sqrt t * Real.sqrt t) by rw [sq, hsq]]
      _ = C * ((Real.log t + 1) / (t * Real.sqrt t)) := by field_simp [ht_pos.ne', hsq_pos.ne', hlog_pos.ne']
  linarith [habel, htermB, htermA, hint_le]

/-- **Sharp GRH Large-Range Bound (`19 ≤ a ≤ b`)** via `cesaroPsi1` second integration by parts:
    `sumInvPrimesIcc a b ≤ log(b / a) + (1 / 20) * a * exp(-a / 2) + (1 / 20) * b * exp(-b / 2)`. -/
private theorem sumInvPrimesIcc_ep_large (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : ℝ} (ha : 19 ≤ a) (hab : a ≤ b) :
    sumInvPrimesIcc a b ≤
      Real.log (b / a) + (1 / 20 : ℝ) * a * Real.exp (-a / 2) + (1 / 20 : ℝ) * b * Real.exp (-b / 2) := by
  have hx19 : Real.exp 19 ≤ Real.exp a := Real.exp_le_exp.mpr ha
  have hx2 : 2 ≤ Real.exp a := exp_one_ge_two.trans (Real.exp_le_exp.mpr (by linarith))
  have hxy : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hpsiS : ∀ t, 0 ≤ t → Chebyshev.psi t = Chebyshev.psi (Nat.floor t : ℝ) := fun t _ => by
    rw [psi_eq_sum_Icc, psi_eq_sum_Icc, Nat.floor_natCast]
  obtain ⟨_, habel⟩ := abel_exact_step_fn hpsiS hx2 hxy
  have hle_psi := sumInvPrimesIcc_le_psi_abel_sum (by linarith) hab
  rw [Real.log_exp, Real.log_exp] at habel
  obtain ⟨hint_r, hibp⟩ := integral_psi_sub_df_eq_cesaro hx2 hxy
  have hB_eq : Chebyshev.psi ((Nat.floor (Real.exp b) : ℕ) : ℝ) = Chebyshev.psi (Real.exp b) :=
    (hpsiS (Real.exp b) (Real.exp_pos b).le).symm
  rw [hB_eq, hibp] at habel
  -- 1. Sharp Cesàro bound `|cesaroR1 t| ≤ (31/100) * t * √t` for `t ≥ exp 19`
  have hR1 : ∀ t : ℝ, Real.exp 19 ≤ t → |cesaroR1 t| ≤ (31 / 100 : ℝ) * (t * Real.sqrt t) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 19) ht
    have hsq_ge : (13359 : ℝ) ≤ Real.sqrt t := sqrt_ge_13359_of_exp19 ht
    have hraw := TailPureGRH.abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH ht_pos
    have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    rw [hrpow] at hraw
    have h25 : 25 * t ≤ (25 / 13359 : ℝ) * (t * Real.sqrt t) := by
      have : 25 * 13359 * t ≤ 25 * (t * Real.sqrt t) := by nlinarith [ht_pos]
      linarith
    have h24 : 24 * Real.sqrt t ≤ (24 / (13359 * 13359) : ℝ) * (t * Real.sqrt t) := by
      have ht_ge : (13359 * 13359 : ℝ) ≤ t := by
        have := exp_19_gt_13359_sq; rw [sq] at this; linarith
      have : 24 * (13359 * 13359) * Real.sqrt t ≤ 24 * (t * Real.sqrt t) := by
        nlinarith [Real.sqrt_nonneg t]
      linarith
    have hcoeff : (3 / 10 : ℝ) + 25 / 13359 + 24 / (13359 * 13359) ≤ 31 / 100 := by norm_num
    have htsq_nn : 0 ≤ t * Real.sqrt t := mul_nonneg ht_pos.le (Real.sqrt_nonneg t)
    unfold cesaroR1; nlinarith
  -- 2. Boundary terms from `ψ(y) - y` and `ψ(A) - x`
  have hpsiB : (Chebyshev.psi (Real.exp b) - Real.exp b) * abelF (Real.exp b) ≤
      (199 / 5000 : ℝ) * b * Real.exp (-b / 2) := by
    have hsch := (abs_le.mp (abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH (Real.exp b) (hx19.trans hxy))).2
    have hb_pos : 0 < b := by linarith
    have hf_nn : 0 ≤ abelF (Real.exp b) := by unfold abelF; rw [Real.log_exp]; positivity
    have h1 := mul_le_mul_of_nonneg_right hsch hf_nn
    rw [Real.log_exp] at h1
    refine h1.trans_eq ?_
    unfold abelF; rw [Real.log_exp, exp_neg_half_eq_inv_sqrt]
    have hsq : Real.sqrt (Real.exp b) * Real.sqrt (Real.exp b) = Real.exp b := Real.mul_self_sqrt (Real.exp_pos b).le
    have hsq_pos : 0 < Real.sqrt (Real.exp b) := Real.sqrt_pos.mpr (Real.exp_pos b)
    calc (199 / 5000 : ℝ) * Real.sqrt (Real.exp b) * b ^ 2 * (1 / (Real.exp b * b))
        = (199 / 5000 : ℝ) * Real.sqrt (Real.exp b) * b ^ 2 * (1 / ((Real.sqrt (Real.exp b) * Real.sqrt (Real.exp b)) * b)) := by rw [hsq]
      _ = (199 / 5000 : ℝ) * b * (1 / Real.sqrt (Real.exp b)) := by field_simp [hsq_pos.ne', hb_pos.ne']
  have hpsiA : -(Chebyshev.psi ((Nat.ceil (Real.exp a) - 1 : ℕ) : ℝ) - Real.exp a) * abelF (Real.exp a) ≤
      (199 / 5000 : ℝ) * a * Real.exp (-a / 2) + Real.exp (-a) := by
    have hsch := (abs_le.mp (abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH (Real.exp a) hx19)).1
    have hjump := psi_sub_psi_ceil_sub_one_le hx2
    rw [Real.log_exp] at hsch hjump
    have hdiff : -(Chebyshev.psi ((Nat.ceil (Real.exp a) - 1 : ℕ) : ℝ) - Real.exp a) ≤
        (199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 + a := by linarith
    have ha_pos : 0 < a := by linarith
    have hf_nn : 0 ≤ abelF (Real.exp a) := by unfold abelF; rw [Real.log_exp]; positivity
    have h1 := mul_le_mul_of_nonneg_right hdiff hf_nn
    refine h1.trans_eq ?_
    unfold abelF; rw [Real.log_exp, exp_neg_half_eq_inv_sqrt, Real.exp_neg]
    have hsq : Real.sqrt (Real.exp a) * Real.sqrt (Real.exp a) = Real.exp a := Real.mul_self_sqrt (Real.exp_pos a).le
    have hsq_pos : 0 < Real.sqrt (Real.exp a) := Real.sqrt_pos.mpr (Real.exp_pos a)
    calc ((199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 + a) * (1 / (Real.exp a * a))
        = (199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 * (1 / ((Real.sqrt (Real.exp a) * Real.sqrt (Real.exp a)) * a)) +
          a * (1 / (Real.exp a * a)) := by rw [hsq]; ring
      _ = (199 / 5000 : ℝ) * a * (1 / Real.sqrt (Real.exp a)) + (Real.exp a)⁻¹ := by
            field_simp [hsq_pos.ne', ha_pos.ne', (Real.exp_pos a).ne']
  -- 3. Cesàro boundary terms `|R1(y) df(y)| ≤ (1/50) e^{-b/2}` and `|R1(x) df(x)| ≤ (1/50) e^{-a/2}`
  have hces_bd : ∀ u : ℝ, 19 ≤ u → |cesaroR1 (Real.exp u) * abelDF (Real.exp u)| ≤ (1 / 50 : ℝ) * Real.exp (-u / 2) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hdf_nn : 0 ≤ abelDF (Real.exp u) := abelDF_nonneg (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      (exp_one_ge_two.trans (Real.exp_le_exp.mpr (by linarith))))
    rw [abs_mul, abs_of_nonneg hdf_nn]
    have h1 := mul_le_mul_of_nonneg_right (hR1 (Real.exp u) (Real.exp_le_exp.mpr hu)) hdf_nn
    have h2 : (31 / 100 : ℝ) * (Real.exp u * Real.sqrt (Real.exp u)) * abelDF (Real.exp u) =
        (31 / 100 : ℝ) * ((u + 1) / u ^ 2) * Real.exp (-u / 2) := by
      unfold abelDF; rw [Real.log_exp, exp_neg_half_eq_inv_sqrt]
      have hsq : Real.sqrt (Real.exp u) * Real.sqrt (Real.exp u) = Real.exp u := Real.mul_self_sqrt (Real.exp_pos u).le
      have hsq_pos : 0 < Real.sqrt (Real.exp u) := Real.sqrt_pos.mpr (Real.exp_pos u)
      calc (31 / 100 : ℝ) * (Real.exp u * Real.sqrt (Real.exp u)) * ((u + 1) / (Real.exp u ^ 2 * u ^ 2))
          = (31 / 100 : ℝ) * (Real.exp u * Real.sqrt (Real.exp u)) *
              ((u + 1) / (Real.exp u * (Real.sqrt (Real.exp u) * Real.sqrt (Real.exp u)) * u ^ 2)) := by rw [sq, hsq]
        _ = (31 / 100 : ℝ) * ((u + 1) / u ^ 2) * (1 / Real.sqrt (Real.exp u)) := by
              field_simp [(Real.exp_pos u).ne', hsq_pos.ne', hu_pos.ne']
    have hfrac : (31 / 100 : ℝ) * ((u + 1) / u ^ 2) ≤ 1 / 50 := by
      rw [mul_div_assoc', div_le_iff₀ (pow_pos hu_pos 2)]; nlinarith
    have h3 := mul_le_mul_of_nonneg_right hfrac (Real.exp_pos (-u / 2)).le
    linarith
  have hcesB : cesaroR1 (Real.exp b) * abelDF (Real.exp b) ≤ (1 / 50 : ℝ) * Real.exp (-b / 2) :=
    (le_abs_self _).trans (hces_bd b (ha.trans hab))
  have hcesA : -(cesaroR1 (Real.exp a) * abelDF (Real.exp a)) ≤ (1 / 50 : ℝ) * Real.exp (-a / 2) :=
    (neg_le_abs _).trans (hces_bd a ha)
  -- 4. Cesàro integral term `∫_x^y R1(t) ddf(t) dt ≤ (1/10) e^{-a/2}`
  have hces_int : ∫ t in Real.exp a..Real.exp b, cesaroR1 t * abelDDF t ≤ (1 / 10 : ℝ) * Real.exp (-a / 2) := by
    have hcont : ContinuousOn (fun t : ℝ => (1 / 20 : ℝ) * (1 / (t * Real.sqrt t))) (uIcc (Real.exp a) (Real.exp b)) := by
      rw [uIcc_of_le hxy]
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos a) ht.1
      exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.mul Real.continuous_sqrt.continuousAt)
        (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos)).ne')).continuousWithinAt
    have hmono : ∫ t in Real.exp a..Real.exp b, cesaroR1 t * abelDDF t ≤
        ∫ t in Real.exp a..Real.exp b, (1 / 20 : ℝ) * (1 / (t * Real.sqrt t)) := by
      refine intervalIntegral.integral_mono_on hxy hint_r hcont.intervalIntegrable fun t ht => ?_
      have ht19 : Real.exp 19 ≤ t := hx19.trans ht.1
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 19) ht19
      have hlog19 : 19 ≤ Real.log t := by rw [← Real.log_exp 19]; exact Real.log_le_log (Real.exp_pos 19) ht19
      have hlog_pos : 0 < Real.log t := by linarith
      have ht1 : 1 < t := lt_of_lt_of_le (by linarith : 1 < Real.exp a) ht.1
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hddf_le : abelDDF t ≤ (3 / 19 : ℝ) / t ^ 3 := by
        unfold abelDDF
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : 2 * Real.log t ^ 2 + 3 * Real.log t + 2 ≤ (3 / 19 : ℝ) * Real.log t ^ 3 := by
          have : 19 * (2 * Real.log t ^ 2 + 3 * Real.log t + 2) ≤ 3 * Real.log t ^ 3 := by
            have hl2 : 361 ≤ Real.log t ^ 2 := by nlinarith
            nlinarith
          linarith
        have h1 := mul_le_mul_of_nonneg_right hpoly (pow_pos ht_pos 3).le
        linarith
      have h1 : cesaroR1 t * abelDDF t ≤ ((31 / 100 : ℝ) * (t * Real.sqrt t)) * ((3 / 19 : ℝ) / t ^ 3) :=
        calc cesaroR1 t * abelDDF t ≤ |cesaroR1 t| * abelDDF t :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (abelDDF_nonneg ht1)
          _ ≤ ((31 / 100 : ℝ) * (t * Real.sqrt t)) * abelDDF t :=
              mul_le_mul_of_nonneg_right (hR1 t ht19) (abelDDF_nonneg ht1)
          _ ≤ ((31 / 100 : ℝ) * (t * Real.sqrt t)) * ((3 / 19 : ℝ) / t ^ 3) :=
              mul_le_mul_of_nonneg_left hddf_le (by positivity)
      have h2 : ((31 / 100 : ℝ) * (t * Real.sqrt t)) * ((3 / 19 : ℝ) / t ^ 3) =
          (93 / 1900 : ℝ) * (1 / (t * Real.sqrt t)) := by
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        calc ((31 / 100 : ℝ) * (t * Real.sqrt t)) * ((3 / 19 : ℝ) / t ^ 3)
            = ((31 / 100 : ℝ) * (t * Real.sqrt t)) * ((3 / 19 : ℝ) / (t * t * (Real.sqrt t * Real.sqrt t))) := by
                rw [hsq]; ring
          _ = (93 / 1900 : ℝ) * (1 / (t * Real.sqrt t)) := by field_simp [ht_pos.ne', hsq_pos.ne']; ring
      have h3 : (93 / 1900 : ℝ) * (1 / (t * Real.sqrt t)) ≤ (1 / 20 : ℝ) * (1 / (t * Real.sqrt t)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    rw [intervalIntegral.integral_const_mul, integral_inv_mul_sqrt hab] at hmono
    have heB_nn : 0 ≤ Real.exp (-b / 2) := (Real.exp_pos _).le
    linarith
  -- 5. Combine all terms!
  have heA_extra : Real.exp (-a) ≤ (1 / 1000 : ℝ) * Real.exp (-a / 2) := by
    have hsplit : Real.exp (-a) = Real.exp (-a / 2) * Real.exp (-a / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hhalf : Real.exp (-a / 2) ≤ 1 / 1000 :=
      (Real.exp_le_exp.mpr (by linarith : -a / 2 ≤ -(19 / 2 : ℝ))).trans
        (exp_neg_9p5_lt.le.trans (by norm_num))
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le)
  have heA_pos : 0 < Real.exp (-a / 2) := Real.exp_pos _
  have heB_pos : 0 < Real.exp (-b / 2) := Real.exp_pos _
  have hcombineA : (199 / 5000 : ℝ) * a * Real.exp (-a / 2) + Real.exp (-a) +
      (1 / 50 : ℝ) * Real.exp (-a / 2) + (1 / 10 : ℝ) * Real.exp (-a / 2) ≤
      (1 / 20 : ℝ) * a * Real.exp (-a / 2) := by
    nlinarith
  have hcombineB : (199 / 5000 : ℝ) * b * Real.exp (-b / 2) + (1 / 50 : ℝ) * Real.exp (-b / 2) ≤
      (1 / 20 : ℝ) * b * Real.exp (-b / 2) := by
    nlinarith
  linarith [hle_psi, habel, hpsiB, hpsiA, hcesB, hcesA, hces_int]

/-- **Universal `th` Harmonic Error Bound (`8 ≤ a ≤ b`)**:
    `sumInvPrimesIcc a b ≤ log(b/a) + (1/25) * (a e^{-a/2} + b e^{-b/2} + (b - a)(a + 1) e^{-a/2})`. -/
theorem sumInvPrimesIcc_le_th_real (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
    sumInvPrimesIcc a b ≤
      Real.log (b / a) +
        (1 / 25 : ℝ) * (a * Real.exp (-a / 2) + b * Real.exp (-b / 2) +
          (b - a) * (a + 1) * Real.exp (-a / 2)) := by
  by_cases ha19 : 19 ≤ a
  · -- Use `ψ` + Schoenfeld (`199/5000`) directly on `19 ≤ a ≤ b`
    have hx19 : Real.exp 19 ≤ Real.exp a := Real.exp_le_exp.mpr ha19
    have hx2 : 2 ≤ Real.exp a := exp_one_ge_two.trans (Real.exp_le_exp.mpr (by linarith))
    have hxy : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    have hpsiS : ∀ t, 0 ≤ t → Chebyshev.psi t = Chebyshev.psi (Nat.floor t : ℝ) := fun t _ => by
      rw [psi_eq_sum_Icc, psi_eq_sum_Icc, Nat.floor_natCast]
    obtain ⟨hint, habel⟩ := abel_exact_step_fn hpsiS hx2 hxy
    have hle_psi := sumInvPrimesIcc_le_psi_abel_sum (by linarith) hab
    rw [Real.log_exp, Real.log_exp] at habel
    have hB_eq : Chebyshev.psi ((Nat.floor (Real.exp b) : ℕ) : ℝ) = Chebyshev.psi (Real.exp b) :=
      (hpsiS (Real.exp b) (Real.exp_pos b).le).symm
    rw [hB_eq] at habel
    have hpsiB : (Chebyshev.psi (Real.exp b) - Real.exp b) * abelF (Real.exp b) ≤
        (199 / 5000 : ℝ) * b * Real.exp (-b / 2) := by
      have hsch := (abs_le.mp (abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH (Real.exp b) (hx19.trans hxy))).2
      have hb_pos : 0 < b := by linarith
      have hf_nn : 0 ≤ abelF (Real.exp b) := by unfold abelF; rw [Real.log_exp]; positivity
      have h1 := mul_le_mul_of_nonneg_right hsch hf_nn
      rw [Real.log_exp] at h1
      refine h1.trans_eq ?_
      unfold abelF; rw [Real.log_exp, exp_neg_half_eq_inv_sqrt]
      have hsq : Real.sqrt (Real.exp b) * Real.sqrt (Real.exp b) = Real.exp b := Real.mul_self_sqrt (Real.exp_pos b).le
      have hsq_pos : 0 < Real.sqrt (Real.exp b) := Real.sqrt_pos.mpr (Real.exp_pos b)
      calc (199 / 5000 : ℝ) * Real.sqrt (Real.exp b) * b ^ 2 * (1 / (Real.exp b * b))
          = (199 / 5000 : ℝ) * Real.sqrt (Real.exp b) * b ^ 2 * (1 / ((Real.sqrt (Real.exp b) * Real.sqrt (Real.exp b)) * b)) := by rw [hsq]
        _ = (199 / 5000 : ℝ) * b * (1 / Real.sqrt (Real.exp b)) := by field_simp [hsq_pos.ne', hb_pos.ne']
    have hpsiA : -(Chebyshev.psi ((Nat.ceil (Real.exp a) - 1 : ℕ) : ℝ) - Real.exp a) * abelF (Real.exp a) ≤
        (1 / 25 : ℝ) * a * Real.exp (-a / 2) := by
      have hsch := (abs_le.mp (abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH (Real.exp a) hx19)).1
      have hjump := psi_sub_psi_ceil_sub_one_le hx2
      rw [Real.log_exp] at hsch hjump
      have hdiff : -(Chebyshev.psi ((Nat.ceil (Real.exp a) - 1 : ℕ) : ℝ) - Real.exp a) ≤
          (199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 + a := by linarith
      have ha_pos : 0 < a := by linarith
      have hf_nn : 0 ≤ abelF (Real.exp a) := by unfold abelF; rw [Real.log_exp]; positivity
      have h1 := mul_le_mul_of_nonneg_right hdiff hf_nn
      have heq : ((199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 + a) * abelF (Real.exp a) =
          (199 / 5000 : ℝ) * a * Real.exp (-a / 2) + Real.exp (-a) := by
        unfold abelF; rw [Real.log_exp, exp_neg_half_eq_inv_sqrt, Real.exp_neg]
        have hsq : Real.sqrt (Real.exp a) * Real.sqrt (Real.exp a) = Real.exp a := Real.mul_self_sqrt (Real.exp_pos a).le
        have hsq_pos : 0 < Real.sqrt (Real.exp a) := Real.sqrt_pos.mpr (Real.exp_pos a)
        calc ((199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 + a) * (1 / (Real.exp a * a))
            = (199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 * (1 / ((Real.sqrt (Real.exp a) * Real.sqrt (Real.exp a)) * a)) +
              a * (1 / (Real.exp a * a)) := by rw [hsq]; ring
          _ = (199 / 5000 : ℝ) * a * (1 / Real.sqrt (Real.exp a)) + (Real.exp a)⁻¹ := by
                field_simp [hsq_pos.ne', ha_pos.ne', (Real.exp_pos a).ne']
      have heA : Real.exp (-a) ≤ (1 / 5000 : ℝ) * a * Real.exp (-a / 2) := by
        have hsplit : Real.exp (-a) = Real.exp (-a / 2) * Real.exp (-a / 2) := by rw [← Real.exp_add]; congr 1; ring
        have hhalf : Real.exp (-a / 2) ≤ (1 / 5000 : ℝ) * a :=
          (Real.exp_le_exp.mpr (by linarith : -a / 2 ≤ -(19 / 2 : ℝ))).trans
            (exp_neg_9p5_lt.le.trans (by linarith))
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
      linarith
    have hcont_rhs : ContinuousOn (fun t : ℝ => (199 / 5000 : ℝ) * ((Real.log t + 1) / (t * Real.sqrt t)))
        (uIcc (Real.exp a) (Real.exp b)) := by
      rw [uIcc_of_le hxy]
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos a) ht.1
      exact (continuousAt_const.mul (((Real.continuousAt_log ht_pos.ne').add continuousAt_const).div
        (continuousAt_id.mul Real.continuous_sqrt.continuousAt)
        (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos)).ne')).continuousWithinAt
    have hint_le : ∫ t in Real.exp a..Real.exp b, (Chebyshev.psi t - t) * abelDF t ≤
        (199 / 5000 : ℝ) * ((b - a) * (a + 1) * Real.exp (-a / 2)) := by
      have h1 : ∫ t in Real.exp a..Real.exp b, (Chebyshev.psi t - t) * abelDF t ≤
          (199 / 5000 : ℝ) * (2 * (a + 3) * Real.exp (-a / 2) - 2 * (b + 3) * Real.exp (-b / 2)) := by
        rw [← integral_log_add_one_div_mul_sqrt hab, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hxy hint hcont_rhs.intervalIntegrable fun t ht => ?_
        have ht19 : Real.exp 19 ≤ t := hx19.trans ht.1
        have ht1 : 1 < t := lt_of_lt_of_le (by linarith : 1 < Real.exp a) ht.1
        have ht_pos : 0 < t := by linarith
        have hlog_pos : 0 < Real.log t := Real.log_pos ht1
        have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have hsch := (abs_le.mp (abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH t ht19)).2
        have hm := mul_le_mul_of_nonneg_right hsch (abelDF_nonneg ht1)
        refine hm.trans_eq ?_
        unfold abelDF
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        calc (199 / 5000 : ℝ) * Real.sqrt t * Real.log t ^ 2 * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
            = (199 / 5000 : ℝ) * Real.sqrt t * Real.log t ^ 2 * ((Real.log t + 1) / (t * (Real.sqrt t * Real.sqrt t) * Real.log t ^ 2)) := by
                rw [show t ^ 2 = t * (Real.sqrt t * Real.sqrt t) by rw [sq, hsq]]
          _ = (199 / 5000 : ℝ) * ((Real.log t + 1) / (t * Real.sqrt t)) := by
                field_simp [ht_pos.ne', hsq_pos.ne', hlog_pos.ne']
      exact h1.trans (mul_le_mul_of_nonneg_left (two_mul_add_three_sub_le (by linarith) hab) (by norm_num))
    have hnn1 : 0 ≤ b * Real.exp (-b / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have hnn2 : 0 ≤ (b - a) * (a + 1) * Real.exp (-a / 2) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
    linarith [hle_psi, habel, hpsiB, hpsiA, hint_le]
  · -- `8 ≤ a < 19`: use `θ` everywhere (`θ ≤ ψ` for `t ≥ exp 19`!)
    push Not at ha19
    have hupper : ∀ t : ℝ, Real.exp a ≤ t → t ≤ Real.exp b →
        Chebyshev.theta t - t ≤ (199 / 5000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
      intro t hta _
      have ht2980 : 2980 ≤ t := exp_8_ge_2980.trans ((Real.exp_le_exp.mpr ha).trans hta)
      by_cases ht1 : t ≤ 163844
      · exact (abs_le.mp (abs_theta_sub_le_small ht2980 ht1)).2
      · push Not at ht1
        by_cases ht2 : t ≤ Real.exp 19
        · have hmid := (abs_le.mp (abs_theta_sub_le_mid ht1.le (ht2.trans exp_19_lt_178683908.le))).2
          have hnn : 0 ≤ Real.sqrt t * (Real.log t) ^ 2 := by positivity
          linarith
        · push Not at ht2
          have hsch := (abs_le.mp (abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH t ht2.le)).2
          have htp := theta_le_psi t (by linarith)
          linarith
    have hleft : -(thetaLeft (Real.exp a) - Real.exp a) ≤
        (199 / 5000 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 := by
      have ha2980 : 2980 ≤ Real.exp a := exp_8_ge_2980.trans (Real.exp_le_exp.mpr ha)
      by_cases ha1 : Real.exp a ≤ 163844
      · have h := (abs_le.mp (abs_thetaLeft_sub_le_small ha2980 ha1)).1
        rw [Real.log_exp] at h; linarith
      · push Not at ha1
        have ha_lt : Real.exp a ≤ 178683908 := (Real.exp_le_exp.mpr ha19.le).trans exp_19_lt_178683908.le
        have h := (abs_le.mp (abs_thetaLeft_sub_le_mid ha1.le ha_lt)).1
        rw [Real.log_exp] at h
        have hnn : 0 ≤ Real.sqrt (Real.exp a) * a ^ 2 := by positivity
        linarith
    have hmain := sumInvPrimesIcc_theta_abel_bound (by linarith) hab (by norm_num) hupper hleft
    have h23 := two_mul_add_three_sub_le (by linarith) hab
    have hnnA : 0 ≤ a * Real.exp (-a / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have hnnB : 0 ≤ b * Real.exp (-b / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have hnnD : 0 ≤ (b - a) * (a + 1) * Real.exp (-a / 2) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
    linarith

/-- Sharp mid-range (`u0 ≤ a ≤ b ≤ 19`) Abel bound using `C = 1/50`. -/
private lemma sumInvPrimesIcc_mid_sharp {a b : ℝ}
    (ha : Real.log (163844 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 19) :
    sumInvPrimesIcc a b ≤
      Real.log (b / a) +
        (1 / 50 : ℝ) * ((3 * a + 6) * Real.exp (-a / 2) - (b + 6) * Real.exp (-b / 2)) := by
  have hu0_gt12 := log_163844_bounds.1
  have h163 : (163844 : ℝ) ≤ Real.exp a := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 163844)]; exact Real.exp_le_exp.mpr ha
  have h178 : Real.exp b ≤ 178683908 := (Real.exp_le_exp.mpr hb).trans exp_19_lt_178683908.le
  have hupper : ∀ t : ℝ, Real.exp a ≤ t → t ≤ Real.exp b →
      Chebyshev.theta t - t ≤ (1 / 50 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := fun t h1 h2 =>
    (abs_le.mp (abs_theta_sub_le_mid (h163.trans h1) (h2.trans h178))).2
  have hleft : -(thetaLeft (Real.exp a) - Real.exp a) ≤ (1 / 50 : ℝ) * Real.sqrt (Real.exp a) * a ^ 2 := by
    have h := (abs_le.mp (abs_thetaLeft_sub_le_mid h163 ((Real.exp_le_exp.mpr hab).trans h178))).1
    rw [Real.log_exp] at h; linarith
  have hmain := sumInvPrimesIcc_theta_abel_bound (by linarith) hab (by norm_num) hupper hleft
  linarith

/-- Sharp bound on `[u0, b]` for all `u0 ≤ a ≤ b` (both `b ≤ 19` and `19 < b`). -/
private lemma sumInvPrimesIcc_from_u0 (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : ℝ} (ha : Real.log (163844 : ℝ) ≤ a) (hab : a ≤ b) :
    sumInvPrimesIcc a b ≤
      Real.log (b / a) +
        (1 / 50 : ℝ) * (3 * a + 6) * Real.exp (-a / 2) +
        (9 / 20 : ℝ) * Real.exp (-(19 / 2 : ℝ)) +
        (1 / 20 : ℝ) * b * Real.exp (-b / 2) := by
  have hu0_gt12 := log_163844_bounds.1
  by_cases ha19 : 19 ≤ a
  · have h := sumInvPrimesIcc_ep_large hGRH ha19 hab
    have h1 : (1 / 20 : ℝ) * a * Real.exp (-a / 2) ≤ (1 / 50 : ℝ) * (3 * a + 6) * Real.exp (-a / 2) := by
      have : (1 / 20 : ℝ) * a ≤ (1 / 50 : ℝ) * (3 * a + 6) := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    have h2 : 0 ≤ (9 / 20 : ℝ) * Real.exp (-(19 / 2 : ℝ)) := by positivity
    linarith
  · push Not at ha19
    by_cases hb19 : b ≤ 19
    · have h := sumInvPrimesIcc_mid_sharp ha hab hb19
      have h1 : 0 ≤ (b + 6) * Real.exp (-b / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
      have h2 : 0 ≤ (9 / 20 : ℝ) * Real.exp (-(19 / 2 : ℝ)) := by positivity
      have h3 : 0 ≤ (1 / 20 : ℝ) * b * Real.exp (-b / 2) := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le
      linarith
    · push Not at hb19
      have hsp := sumInvPrimesIcc_split ha19.le hb19.le
      have h1 := sumInvPrimesIcc_mid_sharp ha ha19.le le_rfl
      have h2 := sumInvPrimesIcc_ep_large hGRH le_rfl hb19.le
      have ha_pos : 0 < a := by linarith
      have hb_pos : 0 < b := by linarith
      have hlog : Real.log (19 / a) + Real.log (b / 19) = Real.log (b / a) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [ha_pos.ne']
      have he95 : Real.exp (-(19 : ℝ) / 2) = Real.exp (-(19 / 2 : ℝ)) := by congr 1; ring
      rw [he95] at h1 h2
      linarith

/-- **Universal `ep` Harmonic Error Bound (`3.2 ≤ a ≤ b`)**:
    `sumInvPrimesIcc a b ≤ log(b / a) + (3 / 25) * a * exp(-a / 2) + (3 / 25) * b * exp(-b / 2)`. -/
theorem sumInvPrimesIcc_le_ep_real (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : ℝ} (ha : 32 / 10 ≤ a) (hab : a ≤ b) :
    sumInvPrimesIcc a b ≤
      Real.log (b / a) + (3 / 25 : ℝ) * a * Real.exp (-a / 2) + (3 / 25 : ℝ) * b * Real.exp (-b / 2) := by
  set u0 : ℝ := Real.log (163844 : ℝ)
  have hu0_b := log_163844_bounds
  by_cases ha19 : 19 ≤ a
  · have h := sumInvPrimesIcc_ep_large hGRH ha19 hab
    have hA : 0 ≤ a * Real.exp (-a / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have hB : 0 ≤ b * Real.exp (-b / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  · push Not at ha19
    by_cases ha_u0 : u0 ≤ a
    · have h := sumInvPrimesIcc_from_u0 hGRH ha_u0 hab
      have he95_le : Real.exp (-(19 / 2 : ℝ)) ≤ Real.exp (-a / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hA_coeff : (1 / 50 : ℝ) * (3 * a + 6) + 9 / 20 ≤ (3 / 25 : ℝ) * a := by
        have : 12 < a := lt_of_lt_of_le hu0_b.1 ha_u0
        linarith
      have hA : (1 / 50 : ℝ) * (3 * a + 6) * Real.exp (-a / 2) + (9 / 20 : ℝ) * Real.exp (-(19 / 2 : ℝ)) ≤
          (3 / 25 : ℝ) * a * Real.exp (-a / 2) := by
        have h1 : (9 / 20 : ℝ) * Real.exp (-(19 / 2 : ℝ)) ≤ (9 / 20 : ℝ) * Real.exp (-a / 2) :=
          mul_le_mul_of_nonneg_left he95_le (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right hA_coeff (Real.exp_pos (-a / 2)).le
        linarith
      have hB : (1 / 20 : ℝ) * b * Real.exp (-b / 2) ≤ (3 / 25 : ℝ) * b * Real.exp (-b / 2) := by
        have : 0 ≤ b * Real.exp (-b / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
        linarith
      linarith
    · push Not at ha_u0
      have hea_lo : (49 / 2 : ℝ) ≤ Real.exp a := exp_3p2_ge_24p5.trans (Real.exp_le_exp.mpr ha)
      have hea_hi : Real.exp a ≤ 163844 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 163844)]
        exact Real.exp_le_exp.mpr ha_u0.le
      have hlowA := small_mertens_lower_left hea_lo hea_hi
      rw [Real.log_exp] at hlowA
      have hlowA' : (C0_SW18 : ℝ) / SW18 + Real.log a - primeRecipSumLeft (Real.exp a) +
          (TAIL_U0_SW18 : ℝ) / SW18 ≤ (3 / 25 : ℝ) * a * Real.exp (-a / 2) := by
        rw [exp_neg_half_eq_inv_sqrt]; linarith [show (3 / 25 : ℝ) * a * (1 / Real.sqrt (Real.exp a)) =
          (3 / 25 : ℝ) * a / Real.sqrt (Real.exp a) by ring]
      by_cases hb_u0 : b ≤ u0
      · have heb_lo : (49 / 2 : ℝ) ≤ Real.exp b := hea_lo.trans (Real.exp_le_exp.mpr hab)
        have heb_hi : Real.exp b ≤ 163844 := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 163844)]
          exact Real.exp_le_exp.mpr hb_u0
        have hupB := small_mertens_upper heb_lo heb_hi
        rw [Real.log_exp] at hupB
        have hupB' : primeRecipSum (Real.exp b) - Real.log b - (C0_SW18 : ℝ) / SW18 ≤
            (3 / 25 : ℝ) * b * Real.exp (-b / 2) := by
          rw [exp_neg_half_eq_inv_sqrt]; linarith [show (3 / 25 : ℝ) * b * (1 / Real.sqrt (Real.exp b)) =
            (3 / 25 : ℝ) * b / Real.sqrt (Real.exp b) by ring]
        have htail_nn : 0 ≤ (TAIL_U0_SW18 : ℝ) / SW18 := by
          unfold TAIL_U0_SW18 SW18; norm_num
        rw [sumInvPrimesIcc_eq_sub (by linarith) hab, Real.log_div (by linarith) (by linarith)]
        linarith
      · push Not at hb_u0
        have hMnp : ¬ Nat.Prime 163844 := fun hp => by rcases hp.eq_one_or_self_of_dvd 2 ⟨81922, rfl⟩ with h | h <;> lia
        have hsplit := sumInvPrimesIcc_split_nonprime (M := 163844) (by linarith) (by decide) hMnp ha_u0.le hb_u0.le
        have h163 := primeRecipSum_163844_sub_c0_le
        have hpart2 := sumInvPrimesIcc_from_u0 hGRH le_rfl hb_u0.le
        -- Combine `[a, u0]` and `[u0, b]`
        have htail_val : (TAIL_U0_SW18 : ℝ) / SW18 = 315 / 100000 := by
          unfold TAIL_U0_SW18 SW18; norm_num
        have hpart1 : primeRecipSum (163844 : ℝ) - primeRecipSumLeft (Real.exp a) ≤
            Real.log u0 - Real.log a + (3 / 25 : ℝ) * a * Real.exp (-a / 2) - 295 / 100000 := by
          linarith [h163, hlowA', htail_val]
        have hu0_exp : Real.exp (-u0 / 2) ≤ 1 / 404 := by
          rw [exp_neg_half_eq_inv_sqrt, Real.exp_log (by norm_num : (0 : ℝ) < 163844)]
          have h404 : (404 : ℝ) ≤ Real.sqrt 163844 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          exact one_div_le_one_div_of_le (by norm_num) h404
        have hu0_term : (1 / 50 : ℝ) * (3 * u0 + 6) * Real.exp (-u0 / 2) ≤ (9 / 10 : ℝ) * (1 / 404) := by
          have h1 : (1 / 50 : ℝ) * (3 * u0 + 6) ≤ 9 / 10 := by linarith [hu0_b.2]
          exact mul_le_mul h1 hu0_exp (Real.exp_pos _).le (by norm_num)
        have h95_term : (9 / 20 : ℝ) * Real.exp (-(19 / 2 : ℝ)) ≤ (9 / 20 : ℝ) * (1 / 13359) :=
          mul_le_mul_of_nonneg_left exp_neg_9p5_lt.le (by norm_num)
        have hslack : (9 / 10 : ℝ) * (1 / 404) + (9 / 20 : ℝ) * (1 / 13359) ≤ 295 / 100000 := by norm_num
        have hlog_eq : (Real.log u0 - Real.log a) + Real.log (b / u0) = Real.log (b / a) := by
          rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
          ring
        have hB : (1 / 20 : ℝ) * b * Real.exp (-b / 2) ≤ (3 / 25 : ℝ) * b * Real.exp (-b / 2) := by
          have : 0 ≤ b * Real.exp (-b / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
          linarith
        dsimp only [u0] at hpart1 hu0_exp hu0_term hlog_eq
        push_cast at hsplit
        linarith [hsplit, hpart1, hpart2, hu0_term, h95_term, hslack, hlog_eq, hB]

/-! ## Section 6: Outward `SW18` & `SW22` Soundness Bridges -/

private lemma logPntErrHi18_sound {t : RatQ} (ht : t.isPos = true) :
    (3 / 25 : ℝ) * t.val * Real.exp (-t.val / 2) ≤ (logPntErrHi18 t : ℝ) / SW18 := by
  unfold logPntErrHi18
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht_pos : 0 < t.val := RatQ.isPos_val ht
  have ht_wf : t.WF := RatQ.wf_of_isPos ht
  have hnum_pos : 0 < t.num := RatQ.num_pos_of_isPos ht
  have hc1 : (3 / 25 : ℝ) * t.val ≤
      (ceilDiv (3 * t.num * SW18) (25 * (t.den : ℤ)) : ℝ) / SW18 := by
    have hden_pos : (0 : ℤ) < 25 * (t.den : ℤ) := by
      have : 0 < t.den := ht_wf; positivity
    have hcd := le_ceilDiv_real (n := 3 * t.num * SW18) (d := 25 * (t.den : ℤ)) (hd := hden_pos)
    rw [le_div_iff₀ SW18_real_pos]
    have hlhs : (3 / 25 : ℝ) * t.val * SW18 = ((3 * t.num * SW18 : ℤ) : ℝ) / ((25 * (t.den : ℤ) : ℤ) : ℝ) := by
      unfold RatQ.val; push_cast
      have hd : (t.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_wf.ne'
      field_simp [hd]
    rw [hlhs]; exact hcd
  have he : Real.exp (-t.val / 2) ≤ (expNegHi18 t.num.toNat (2 * t.den) : ℝ) / SW18 := by
    have h1 := expNegHi18_sound t.num.toNat (den := 2 * t.den) (Nat.mul_pos two_pos ht_wf)
    have harg : -((t.num.toNat : ℝ) / ((2 * t.den : ℕ) : ℝ)) = -t.val / 2 := by
      rw [← RatQ.toNat_num_div_den hnum_pos.le]; push_cast; ring
    rwa [harg] at h1
  exact mulHi18_sound (by positivity) (Real.exp_pos _).le hc1 he

private lemma logPntErrHi22_sound {t : RatQ} (ht : t.isPos = true) :
    (3 / 25 : ℝ) * t.val * Real.exp (-t.val / 2) ≤ (logPntErrHi22 t : ℝ) / SW22 := by
  unfold logPntErrHi22
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht_pos : 0 < t.val := RatQ.isPos_val ht
  have ht_wf : t.WF := RatQ.wf_of_isPos ht
  have hnum_pos : 0 < t.num := RatQ.num_pos_of_isPos ht
  have hc1 : (3 / 25 : ℝ) * t.val ≤
      (ceilDiv (3 * t.num * SW22) (25 * (t.den : ℤ)) : ℝ) / SW22 := by
    have hden_pos : (0 : ℤ) < 25 * (t.den : ℤ) := by
      have : 0 < t.den := ht_wf; positivity
    have hcd := le_ceilDiv_real (n := 3 * t.num * SW22) (d := 25 * (t.den : ℤ)) (hd := hden_pos)
    rw [le_div_iff₀ SW22_real_pos]
    have hlhs : (3 / 25 : ℝ) * t.val * SW22 = ((3 * t.num * SW22 : ℤ) : ℝ) / ((25 * (t.den : ℤ) : ℤ) : ℝ) := by
      unfold RatQ.val; push_cast
      have hd : (t.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_wf.ne'
      field_simp [hd]
    rw [hlhs]; exact hcd
  have he : Real.exp (-t.val / 2) ≤ (expNegHi22 t.num.toNat (2 * t.den) : ℝ) / SW22 := by
    have h1 := expNegHi22_sound t.num.toNat (den := 2 * t.den) (Nat.mul_pos two_pos ht_wf)
    have harg : -((t.num.toNat : ℝ) / ((2 * t.den : ℕ) : ℝ)) = -t.val / 2 := by
      rw [← RatQ.toNat_num_div_den hnum_pos.le]; push_cast; ring
    rwa [harg] at h1
  exact mulHi22_sound (by positivity) (Real.exp_pos _).le hc1 he

/-- **Main `SW18` Closed-Left Soundness (`sum_inv_primes_Icc_le_harmonicsHi18`)**:
    For any positive rationals `3.2 ≤ a ≤ b` (`b < a * 2^200`),
    `∑_{exp a ≤ p ≤ exp b} 1/p ≤ harmonicsHi18 a b / SW18`. -/
theorem sum_inv_primes_Icc_le_harmonicsHi18 (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (ha32 : (32 / 10 : ℝ) ≤ a.val) (hab : a.val ≤ b.val)
    (hlt : b.val < a.val * ((2 ^ 200 : ℕ) : ℝ)) :
    sumInvPrimesIcc a.val b.val ≤ (harmonicsHi18 a b : ℝ) / SW18 := by
  have ha_wf : a.WF := RatQ.wf_of_isPos ha
  have hb_wf : b.WF := RatQ.wf_of_isPos hb
  have hle_b : RatQ.le a b = true := (RatQ.le_iff ha_wf hb_wf).mpr hab
  unfold harmonicsHi18
  simp only [hle_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hlog : Real.log (b.val / a.val) ≤ (logRatHi18 b a : ℝ) / SW18 :=
    logRatHi18_sound hb ha hab hlt
  have hep : sumInvPrimesIcc a.val b.val - Real.log (b.val / a.val) ≤
      ((logPntErrHi18 a + logPntErrHi18 b : ℤ) : ℝ) / SW18 := by
    have h1 := sumInvPrimesIcc_le_ep_real hGRH ha32 hab
    have h2 := logPntErrHi18_sound ha
    have h3 := logPntErrHi18_sound hb
    rw [Int.cast_add, add_div]; linarith
  have herr : sumInvPrimesIcc a.val b.val - Real.log (b.val / a.val) ≤
      (harmonicBinErrHi18 a b : ℝ) / SW18 := by
    unfold harmonicBinErrHi18
    by_cases h8 : RatQ.le (RatQ.ofNat 8) a = true
    · simp only [h8, ↓reduceIte]
      have ha8 : (8 : ℝ) ≤ a.val := by
        simpa [RatQ.ofNat_val] using (RatQ.le_iff (RatQ.ofNat_wf 8) ha_wf).mp h8
      by_cases hpick : bleInt (logPntErrHi18 a + logPntErrHi18 b)
          (ceilDiv (mulHi18 a.to18Hi (expNegHi18 a.num.toNat (2 * a.den)) +
            mulHi18 b.to18Hi (expNegHi18 b.num.toNat (2 * b.den)) +
            mulHi18 ((b.sub a).mul (a.add (RatQ.ofNat 1))).to18Hi (expNegHi18 a.num.toNat (2 * a.den))) 25) = true
      · simp only [hpick, ↓reduceIte]; exact hep
      · simp only [hpick, Bool.false_eq_true, ↓reduceIte]
        have hth := sumInvPrimesIcc_le_th_real hGRH ha8 hab
        have hnumA := RatQ.num_pos_of_isPos ha
        have hnumB := RatQ.num_pos_of_isPos hb
        have heA : Real.exp (-a.val / 2) ≤ (expNegHi18 a.num.toNat (2 * a.den) : ℝ) / SW18 := by
          have h1 := expNegHi18_sound a.num.toNat (den := 2 * a.den) (Nat.mul_pos two_pos ha_wf)
          have harg : -((a.num.toNat : ℝ) / ((2 * a.den : ℕ) : ℝ)) = -a.val / 2 := by
            rw [← RatQ.toNat_num_div_den hnumA.le]; push_cast; ring
          rwa [harg] at h1
        have heB : Real.exp (-b.val / 2) ≤ (expNegHi18 b.num.toNat (2 * b.den) : ℝ) / SW18 := by
          have h1 := expNegHi18_sound b.num.toNat (den := 2 * b.den) (Nat.mul_pos two_pos hb_wf)
          have harg : -((b.num.toNat : ℝ) / ((2 * b.den : ℕ) : ℝ)) = -b.val / 2 := by
            rw [← RatQ.toNat_num_div_den hnumB.le]; push_cast; ring
          rwa [harg] at h1
        have ht1 : a.val * Real.exp (-a.val / 2) ≤
            (mulHi18 a.to18Hi (expNegHi18 a.num.toNat (2 * a.den)) : ℝ) / SW18 :=
          mulHi18_sound (RatQ.isPos_val ha).le (Real.exp_pos _).le (RatQ.le_to18Hi ha_wf) heA
        have ht2 : b.val * Real.exp (-b.val / 2) ≤
            (mulHi18 b.to18Hi (expNegHi18 b.num.toNat (2 * b.den)) : ℝ) / SW18 :=
          mulHi18_sound (RatQ.isPos_val hb).le (Real.exp_pos _).le (RatQ.le_to18Hi hb_wf) heB
        have hdiff_val : ((b.sub a).mul (a.add (RatQ.ofNat 1))).val = (b.val - a.val) * (a.val + 1) := by
          rw [RatQ.mul_val (RatQ.sub_wf b a) (RatQ.add_wf a _), RatQ.sub_val hb_wf ha_wf,
              RatQ.add_val ha_wf (RatQ.ofNat_wf 1), RatQ.ofNat_val]; norm_num
        have ht3 : (b.val - a.val) * (a.val + 1) * Real.exp (-a.val / 2) ≤
            (mulHi18 ((b.sub a).mul (a.add (RatQ.ofNat 1))).to18Hi (expNegHi18 a.num.toNat (2 * a.den)) : ℝ) / SW18 :=
          mulHi18_sound (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
            (hdiff_val ▸ RatQ.le_to18Hi (RatQ.mul_wf _ _)) heA
        set S := mulHi18 a.to18Hi (expNegHi18 a.num.toNat (2 * a.den)) +
            mulHi18 b.to18Hi (expNegHi18 b.num.toNat (2 * b.den)) +
            mulHi18 ((b.sub a).mul (a.add (RatQ.ofNat 1))).to18Hi (expNegHi18 a.num.toNat (2 * a.den))
        have hcd := le_ceilDiv_real (n := S) (d := 25) (hd := by norm_num)
        have hdiv : ((S : ℝ) / SW18) / 25 ≤ (ceilDiv S 25 : ℝ) / SW18 := by
          rw [div_div, le_div_iff₀ SW18_real_pos]
          have : (S : ℝ) / (SW18 * 25) * SW18 = (S : ℝ) / 25 := by field_simp [SW18_real_pos.ne']
          rw [this]; simpa using hcd
        have hS_split : (S : ℝ) / SW18 =
            (mulHi18 a.to18Hi (expNegHi18 a.num.toNat (2 * a.den)) : ℝ) / SW18 +
            (mulHi18 b.to18Hi (expNegHi18 b.num.toNat (2 * b.den)) : ℝ) / SW18 +
            (mulHi18 ((b.sub a).mul (a.add (RatQ.ofNat 1))).to18Hi (expNegHi18 a.num.toNat (2 * a.den)) : ℝ) / SW18 := by
          dsimp [S]; push_cast; ring
        linarith
    · simp only [h8, Bool.false_eq_true, ↓reduceIte]; exact hep
  rw [Int.cast_add, add_div]; linarith

/-- **Main `SW18` Open-Left Soundness (`sum_inv_primes_Ioc_le_harmonicsHi18`)**:
    For any positive rationals `3.2 ≤ a ≤ b` (`b < a * 2^200`),
    `∑_{exp a < p ≤ exp b} 1/p ≤ harmonicsHi18 a b / SW18`. -/
theorem sum_inv_primes_Ioc_le_harmonicsHi18 (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (ha32 : (32 / 10 : ℝ) ≤ a.val) (hab : a.val ≤ b.val)
    (hlt : b.val < a.val * ((2 ^ 200 : ℕ) : ℝ)) :
    sumInvPrimesIoc a.val b.val ≤ (harmonicsHi18 a b : ℝ) / SW18 :=
  (sumInvPrimesIoc_le_Icc a.val b.val).trans (sum_inv_primes_Icc_le_harmonicsHi18 hGRH ha hb ha32 hab hlt)

/-- **Main `SW22` Open-Left Soundness (`sum_inv_primes_Ioc_le_harmonicsHi22`)**:
    For any positive rationals `3.2 ≤ a ≤ b` (`b < a * 2^200`),
    `∑_{exp a < p ≤ exp b} 1/p ≤ harmonicsHi22 a b / SW22`. -/
theorem sum_inv_primes_Ioc_le_harmonicsHi22 (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (ha32 : (32 / 10 : ℝ) ≤ a.val) (hab : a.val ≤ b.val)
    (hlt : b.val < a.val * ((2 ^ 200 : ℕ) : ℝ)) :
    sumInvPrimesIoc a.val b.val ≤ (harmonicsHi22 a b : ℝ) / SW22 := by
  refine (sumInvPrimesIoc_le_Icc a.val b.val).trans ?_
  have ha_wf : a.WF := RatQ.wf_of_isPos ha
  have hb_wf : b.WF := RatQ.wf_of_isPos hb
  have hle_b : RatQ.le a b = true := (RatQ.le_iff ha_wf hb_wf).mpr hab
  unfold harmonicsHi22
  simp only [hle_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hlog : Real.log (b.val / a.val) ≤ (FiniteSlabs.logRatHi22 b a : ℝ) / SW22 :=
    logRatHi22_cert_sound hb ha hab hlt
  have hep : sumInvPrimesIcc a.val b.val - Real.log (b.val / a.val) ≤
      ((logPntErrHi22 a + logPntErrHi22 b : ℤ) : ℝ) / SW22 := by
    have h1 := sumInvPrimesIcc_le_ep_real hGRH ha32 hab
    have h2 := logPntErrHi22_sound ha
    have h3 := logPntErrHi22_sound hb
    rw [Int.cast_add, add_div]; linarith
  have herr : sumInvPrimesIcc a.val b.val - Real.log (b.val / a.val) ≤
      (harmonicBinErrHi22 a b : ℝ) / SW22 := by
    unfold harmonicBinErrHi22
    by_cases h8 : RatQ.le (RatQ.ofNat 8) a = true
    · simp only [h8, ↓reduceIte]
      have ha8 : (8 : ℝ) ≤ a.val := by
        simpa [RatQ.ofNat_val] using (RatQ.le_iff (RatQ.ofNat_wf 8) ha_wf).mp h8
      set eA := expNegHi22 a.num.toNat (2 * a.den)
      set eB := expNegHi22 b.num.toNat (2 * b.den)
      set a22 := ceilDiv (a.num * SW22) (a.den : ℤ)
      set b22 := ceilDiv (b.num * SW22) (b.den : ℤ)
      set diffQ := (b.sub a).mul (a.add (RatQ.ofNat 1))
      set d22 := ceilDiv (diffQ.num * SW22) (diffQ.den : ℤ)
      set S := mulHi22 a22 eA + mulHi22 b22 eB + mulHi22 d22 eA
      by_cases hpick : bleInt (logPntErrHi22 a + logPntErrHi22 b) (ceilDiv S 25) = true
      · simp only [hpick, ↓reduceIte]; exact hep
      · simp only [hpick, Bool.false_eq_true, ↓reduceIte]
        have hth := sumInvPrimesIcc_le_th_real hGRH ha8 hab
        have hnumA := RatQ.num_pos_of_isPos ha
        have hnumB := RatQ.num_pos_of_isPos hb
        have heA_bd : Real.exp (-a.val / 2) ≤ (eA : ℝ) / SW22 := by
          have h1 := expNegHi22_sound a.num.toNat (den := 2 * a.den) (Nat.mul_pos two_pos ha_wf)
          have harg : -((a.num.toNat : ℝ) / ((2 * a.den : ℕ) : ℝ)) = -a.val / 2 := by
            rw [← RatQ.toNat_num_div_den hnumA.le]; push_cast; ring
          rwa [harg] at h1
        have heB_bd : Real.exp (-b.val / 2) ≤ (eB : ℝ) / SW22 := by
          have h1 := expNegHi22_sound b.num.toNat (den := 2 * b.den) (Nat.mul_pos two_pos hb_wf)
          have harg : -((b.num.toNat : ℝ) / ((2 * b.den : ℕ) : ℝ)) = -b.val / 2 := by
            rw [← RatQ.toNat_num_div_den hnumB.le]; push_cast; ring
          rwa [harg] at h1
        have ha22_bd : a.val ≤ (a22 : ℝ) / SW22 := by
          have h1 := le_to22Hi ha_wf; unfold to22Hi at h1
          have hne : (a.den == 0) = false := beq_false_of_ne ha_wf.ne'
          simpa [hne, a22] using h1
        have hb22_bd : b.val ≤ (b22 : ℝ) / SW22 := by
          have h1 := le_to22Hi hb_wf; unfold to22Hi at h1
          have hne : (b.den == 0) = false := beq_false_of_ne hb_wf.ne'
          simpa [hne, b22] using h1
        have hdiff_wf : diffQ.WF := RatQ.mul_wf _ _
        have hdiff_val : diffQ.val = (b.val - a.val) * (a.val + 1) := by
          dsimp [diffQ]
          rw [RatQ.mul_val (RatQ.sub_wf b a) (RatQ.add_wf a _), RatQ.sub_val hb_wf ha_wf,
              RatQ.add_val ha_wf (RatQ.ofNat_wf 1), RatQ.ofNat_val]; norm_num
        have hd22_bd : (b.val - a.val) * (a.val + 1) ≤ (d22 : ℝ) / SW22 := by
          rw [← hdiff_val]
          have h1 := le_to22Hi hdiff_wf; unfold to22Hi at h1
          have hne : (diffQ.den == 0) = false := beq_false_of_ne hdiff_wf.ne'
          simpa [hne, d22] using h1
        have ht1 := mulHi22_sound (RatQ.isPos_val ha).le (Real.exp_pos _).le ha22_bd heA_bd
        have ht2 := mulHi22_sound (RatQ.isPos_val hb).le (Real.exp_pos _).le hb22_bd heB_bd
        have ht3 := mulHi22_sound (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le hd22_bd heA_bd
        have hcd := le_ceilDiv_real (n := S) (d := 25) (hd := by norm_num)
        have hdiv : ((S : ℝ) / SW22) / 25 ≤ (ceilDiv S 25 : ℝ) / SW22 := by
          rw [div_div, le_div_iff₀ SW22_real_pos]
          have : (S : ℝ) / (SW22 * 25) * SW22 = (S : ℝ) / 25 := by field_simp [SW22_real_pos.ne']
          rw [this]; simpa using hcd
        have hS_split : (S : ℝ) / SW22 =
            (mulHi22 a22 eA : ℝ) / SW22 + (mulHi22 b22 eB : ℝ) / SW22 + (mulHi22 d22 eA : ℝ) / SW22 := by
          dsimp [S]; push_cast; ring
        linarith
    · simp only [h8, Bool.false_eq_true, ↓reduceIte]; exact hep
  rw [Int.cast_add, add_div]; linarith

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
