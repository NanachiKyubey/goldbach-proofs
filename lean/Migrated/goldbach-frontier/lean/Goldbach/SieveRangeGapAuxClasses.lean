import Goldbach.SieveRangeGapAuxLargest
import Goldbach.SieveRangeGapAuxPrime
import Goldbach.PowerSavingElementary

/-! Uniform class distribution of the signed sieve weight. -/

namespace Goldbach

open Finset
open scoped Classical

namespace SieveRangeGap

lemma eps_pos (p : SRParams) : 0 < srEps p := by
  unfold srEps srLambda srR
  linarith only [p.t_lt_a]

lemma nu_pos (p : SRParams) : 0 < srNu p := by
  unfold srNu
  linarith only [p.quarter_lt]

lemma cutoff_cast_le (X : ℕ) (p : SRParams) : (srR₀ X p : ℝ) ≤ x X ^ srNu p :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)

lemma cutoff_le_X {X : ℕ} (hX : 1 ≤ X) (p : SRParams) : srR₀ X p ≤ X := by
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr hX
  have hν : srNu p ≤ 1 := by unfold srNu; linarith only [p.t_lt_a, p.a_le_third]
  have h := Real.rpow_le_rpow_of_exponent_le hx hν
  rw [Real.rpow_one] at h
  exact Nat.cast_le.mp ((cutoff_cast_le X p).trans h)

private lemma cutoff_lt_z {X : ℕ} (hX : 1 < X) (p : SRParams) : srR₀ X p < srZ X p := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hν : srNu p < p.t := by unfold srNu; linarith only [p.quarter_lt]
  exact Nat.cast_lt.mp ((cutoff_cast_le X p).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx hν).trans_le (Nat.le_ceil (x X ^ p.t))))

private lemma coprime_of_rough {X j d : ℕ} {p : SRParams} (hd : 0 < d)
    (hdz : d < srZ X p) (hrough : srPhi (srZ X p) j = 1) : j.Coprime d := by
  obtain ⟨hj, hrough⟩ := phi_eq_one.mp hrough
  apply (Nat.disjoint_primeFactors hj.ne' hd.ne').mp
  exact disjoint_left.mpr fun q hq hqd =>
    (not_le_of_gt (hdz.trans_le (hrough q hq))) (Nat.le_of_mem_primeFactors hqd)

private lemma prime_interval_sub_prefix {d lo hi : ℕ} (χ : DirichletCharacter ℂ d) (hlo : lo ≤ hi) :
    (∑ q ∈ (Ioc lo hi).filter Nat.Prime, χ (q : ZMod d)) =
      (∑ q ∈ (Icc 1 hi).filter Nat.Prime, χ (q : ZMod d)) -
      (∑ q ∈ (Icc 1 lo).filter Nat.Prime, χ (q : ZMod d)) := by
  have hs : (Ioc lo hi).filter Nat.Prime ∪ (Icc 1 lo).filter Nat.Prime =
      (Icc 1 hi).filter Nat.Prime := by
    ext q
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    by_cases hq : q.Prime
    · simp only [hq, and_true]
      have := hq.pos
      omega
    · simp [hq]
  have hdis : Disjoint ((Ioc lo hi).filter Nat.Prime) ((Icc 1 lo).filter Nat.Prime) :=
    disjoint_left.mpr fun _ hq hq' =>
      (not_lt_of_ge (mem_Icc.mp (mem_filter.mp hq').1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  apply eq_sub_of_add_eq
  rw [← sum_union hdis, hs]

private lemma norm_prime_interval {X u d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (hu : 0 < u) {lo hi : ℕ} (hhi : hi ≤ X / 2 / u) :
    ‖∑ q ∈ (Ioc lo hi).filter Nat.Prime, χ (q : ZMod d)‖ ≤
      2 * C * Real.sqrt (x X / u) * L X ^ 3 := by
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hpref (y : ℕ) (hy : y ≤ X / 2 / u) :
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt (x X / u) * L X ^ 3 := by
    rcases Nat.eq_zero_or_pos y with rfl | hy₀
    · simp only [Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), filter_empty, sum_empty, norm_zero]
      positivity
    · have hyX : y ≤ X := hy.trans ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
      have hyY : y ≤ Y X := by unfold Y; omega
      have hmul : y * u ≤ X :=
        ((Nat.le_div_iff_mul_le hu).mp hy).trans (Nat.div_le_self _ _)
      have hy' : (y : ℝ) ≤ x X / (u : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hu)).mpr (by unfold x; exact_mod_cast hmul)
      exact (hprefix y hy₀ hyY).trans (by gcongr)
  by_cases hlo : lo ≤ hi
  · rw [prime_interval_sub_prefix χ hlo]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hpref hi hhi) (hpref lo (hlo.trans hhi))).trans_eq (by ring))
  · have hempty : Ioc lo hi = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      exact hlo ((mem_Ioc.mp hn).1.le.trans (mem_Ioc.mp hn).2)
    rw [hempty, filter_empty, sum_empty, norm_zero]
    positivity

private lemma recip_sqrt_sum_le (V : ℕ) :
    (∑ u ∈ Icc 1 V, (Real.sqrt (u : ℝ))⁻¹) ≤ 2 * Real.sqrt V := by
  induction V with
  | zero => simp
  | succ V ih =>
    have hset : Icc 1 (V + 1) = insert (V + 1) (Icc 1 V) := by
      ext u
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : V + 1 ∉ Icc 1 V := by simp
    have hs : 0 < Real.sqrt (↑(V + 1 : ℕ) : ℝ) := by positivity
    have hstep : (Real.sqrt (↑(V + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt (↑(V + 1 : ℕ) : ℝ) - Real.sqrt V) := by
      apply (inv_le_iff_one_le_mul₀ hs).mpr
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (V + 1))
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) V)
      rw [Nat.cast_add, Nat.cast_one] at h1 ⊢
      nlinarith only [h1, h0, sq_nonneg (Real.sqrt ((V : ℝ) + 1) - Real.sqrt V)]
    rw [hset, sum_insert hnot]
    linarith only [hstep, ih]

private lemma sqrt_cofactor_limit_le {X : ℕ} (hX : 0 < X) (p : SRParams) :
    Real.sqrt (cofactorLimit X p : ℝ) ≤ x X ^ ((1 - p.t) / 2) := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hz : 0 < x X ^ p.t := Real.rpow_pos_of_pos hx _
  have hceil : x X ^ p.t ≤ (srZ X p : ℝ) := Nat.le_ceil _
  have hmul : cofactorLimit X p * srZ X p ≤ X :=
    (Nat.div_mul_le_self (X / 2) (srZ X p)).trans (Nat.div_le_self X 2)
  have hV : (cofactorLimit X p : ℝ) ≤ x X ^ (1 - p.t) := calc
    _ ≤ x X / (srZ X p : ℝ) :=
      (le_div_iff₀ (hz.trans_le hceil)).mpr (by unfold x; exact_mod_cast hmul)
    _ ≤ x X / x X ^ p.t := div_le_div_of_nonneg_left hx.le hz hceil
    _ = x X ^ (1 : ℝ) / x X ^ p.t := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hx _ _).symm
  refine (Real.sqrt_le_sqrt hV).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  congr 1
  ring

/-- Summing the endpoint-scale prime bounds over the cofactors saves (t/2). -/
private lemma norm_rough_twist {X d : ℕ} {p : SRParams} (hX : 4 ≤ X) {C : ℝ} (hC : 0 < C)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (habs : ∀ j, |srW X p j| ≤ 2 * Real.log (x X))
    (hsupport : ∀ j, srW X p j ≠ 0 → srPhi (srZ X p) j = 1) :
    ‖∑ j ∈ srI X, srWC X p j * χ (j : ZMod d)‖ ≤
      16 * C * L X ^ 4 * x X ^ (1 - p.t / 2) := by
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hfiber (u : ℕ) (hu : u ∈ cofactors X p) :
      ‖∑ q ∈ primeFiber X p u, srWC X p (u * q) * χ (↑(u * q) : ZMod d)‖ ≤
        8 * C * L X ^ 4 * Real.sqrt (x X / u) := by
    by_cases hne : (primeFiber X p u).Nonempty
    · have hu₁ := (mem_Icc.mp (mem_filter.mp hu).1).1
      let B := 2 * C * Real.sqrt (x X / u) * L X ^ 3
      have hprime : ‖∑ q ∈ primeFiber X p u, χ (q : ZMod d)‖ ≤ B :=
        norm_prime_interval hC.le χ hprefix hu₁ le_rfl
      have hcorr : ‖∑ q ∈ markCorrection X p u, χ (q : ZMod d)‖ ≤ B :=
        norm_prime_interval hC.le χ hprefix hu₁ (min_le_left _ _)
      have hcoeff := mark_coefficient_le (by omega) hu hne habs
      have hlogL := log_X_le_L (X := X) (by omega)
      rw [twist_fiber hu χ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog]
      calc
        _ ≤ (Real.log (x X) * 1) * (3 * B + B) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (χ.norm_le_one _) hlog)
            ((norm_sub_le _ _).trans (add_le_add ?_ hcorr)) (norm_nonneg _) (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hcoeff hprime (norm_nonneg _) (by norm_num)
        _ = 8 * C * (Real.log (x X) * L X ^ 3) * Real.sqrt (x X / u) := by dsimp [B]; ring
        _ ≤ 8 * C * (L X * L X ^ 3) * Real.sqrt (x X / u) := by gcongr
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
      positivity
  rw [twist_by_largest hX χ hsupport]
  calc
    _ ≤ ∑ u ∈ cofactors X p, 8 * C * L X ^ 4 * Real.sqrt (x X / u) :=
      (norm_sum_le _ _).trans (sum_le_sum hfiber)
    _ ≤ ∑ u ∈ Icc 1 (cofactorLimit X p), 8 * C * L X ^ 4 * Real.sqrt (x X / u) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (8 * C * L X ^ 4 * Real.sqrt (x X)) *
        ∑ u ∈ Icc 1 (cofactorLimit X p), (Real.sqrt (u : ℝ))⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by
        rw [Real.sqrt_div hx.le, div_eq_mul_inv]
        ring
    _ ≤ (8 * C * L X ^ 4 * Real.sqrt (x X)) * (2 * Real.sqrt (cofactorLimit X p : ℝ)) :=
      mul_le_mul_of_nonneg_left (recip_sqrt_sum_le _) (by positivity)
    _ ≤ (8 * C * L X ^ 4 * Real.sqrt (x X)) * (2 * x X ^ ((1 - p.t) / 2)) := by
      gcongr
      exact sqrt_cofactor_limit_le (by omega) p
    _ = _ := by
      rw [show (8 * C * L X ^ 4 * Real.sqrt (x X)) * (2 * x X ^ ((1 - p.t) / 2)) =
        16 * C * L X ^ 4 * (Real.sqrt (x X) * x X ^ ((1 - p.t) / 2)) by ring,
        Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      congr 2
      ring

private lemma class_error_of_twists {X d b : ℕ} [NeZero d] {p : SRParams} {E : ℝ} (hE : 0 ≤ E)
    (hunit : ∀ j, srW X p j ≠ 0 → j.Coprime d)
    (htwist : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ j ∈ srI X, srWC X p j * χ (j : ZMod d)‖ ≤ E) :
    ‖classSum (srWC X p) (X / 4) (X / 2) d b - (srMass X p : ℂ) * dens d b‖ ≤ E := by
  by_cases hb : b.Coprime d
  · have hbu := (ZMod.isUnit_iff_coprime b d).mpr hb
    have hφ : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    let S (χ : DirichletCharacter ℂ d) := ∑ j ∈ srI X, srWC X p j * χ (j : ZMod d)
    let T (χ : DirichletCharacter ℂ d) := χ ((b : ZMod d)⁻¹) * S χ
    have hclass : (∑ χ, T χ) = (d.totient : ℂ) * classSum (srWC X p) (X / 4) (X / 2) d b := by
      simp only [T, S, mul_sum]
      rw [sum_comm]
      change _ = (d.totient : ℂ) * ∑ j ∈ (srI X).filter (fun j => j ≡ b [MOD d]), srWC X p j
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) *
            (srWC X p j * χ (j : ZMod d))) =
          (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) * χ (j : ZMod d)) * srWC X p j by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu]
      have hiff : (b : ZMod d) = (j : ZMod d) ↔ j ≡ b [MOD d] :=
        eq_comm.trans (ZMod.natCast_eq_natCast_iff j b d)
      by_cases hj : j ≡ b [MOD d] <;> simp [hj, hiff]
    have hSone : S 1 = (srMass X p : ℂ) := by
      unfold S srMass
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : srW X p j = 0
      · simp [srWC, hj]
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime j d).mpr (hunit j hj)), mul_one]
        rfl
    have hTone : T 1 = (d.totient : ℂ) * ((srMass X p : ℂ) * dens d b) := by
      have hbi : IsUnit ((b : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hbu
        rw [← hu, ZMod.inv_coe_unit]
        exact Units.isUnit _
      unfold T
      rw [hSone, MulChar.one_apply hbi, one_mul, dens, if_pos hb]
      have hφ' : (d.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      field_simp
    have herr : (d.totient : ℂ) * (classSum (srWC X p) (X / 4) (X / 2) d b -
        (srMass X p : ℂ) * dens d b) =
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ := by
      rw [mul_sub, ← hclass, ← hTone, ← sum_erase_add univ T (mem_univ 1), add_sub_cancel_right]
    have hcard : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hnorm : ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ‖ ≤ (d.totient : ℝ) * E := by
      calc
        _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), E := by
          apply (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
          change ‖χ ((b : ZMod d)⁻¹) * S χ‖ ≤ E
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
            (htwist χ (mem_erase.mp hχ).1)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hE
          rw [← hcard]
          exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    rw [← herr, norm_mul, Complex.norm_natCast] at hnorm
    exact le_of_mul_le_mul_left hnorm hφ
  · rw [dens, if_neg hb, mul_zero, sub_zero, classSum]
    have hz : (∑ j ∈ (Ioc (X / 4) (X / 2)).filter (fun j => j ≡ b [MOD d]),
        srWC X p j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjb := (mem_filter.mp hj).2
      have hj₀ : srW X p j = 0 := by
        by_contra hj₀
        have hu := (ZMod.isUnit_iff_coprime j d).mpr (hunit j hj₀)
        rw [(ZMod.natCast_eq_natCast_iff j b d).mpr hjb] at hu
        exact hb ((ZMod.isUnit_iff_coprime b d).mp hu)
      simp [srWC, hj₀]
    rwa [hz, norm_zero]

end SieveRangeGap

open SieveRangeGap

/-- The signed sieve weight is uniformly distributed over unit classes through the model cutoff. -/
theorem sr_classes_of (hsigns : sr_signs) : sr_classes := by
  intro H p
  obtain ⟨C, hC, hprefix⟩ := sr_prime_character_of H
  obtain ⟨Xs, _, hsign⟩ := hsigns p
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of (16 * C) (srEps p) 4 (eps_pos p)
  refine ⟨max 4 (max Xs Xl), by omega, ?_⟩
  intro X hX d b hd hdR
  have hX₄ : 4 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have : NeZero d := ⟨by omega⟩
  have hdX := hdR.trans (cutoff_le_X (by omega) p)
  have hdZ := hdR.trans_lt (cutoff_lt_z (by omega) p)
  have hsup (j : ℕ) := (hsign X (by omega) j).2.2.2.1
  have habs (j : ℕ) := (hsign X (by omega) j).1
  let E := 16 * C * L X ^ 4 * x X ^ (1 - p.t / 2)
  have hclass := class_error_of_twists (X := X) (b := b) (p := p) (E := E)
    (by dsimp [E]; positivity) (fun j hj => coprime_of_rough hd hdZ (hsup j hj))
    (fun χ hχ => norm_rough_twist hX₄ hC χ (hprefix X (by omega) d hdX χ hχ) habs hsup)
  have hbudget := hlog X (by omega)
  rw [abs_of_nonneg (by positivity : 0 ≤ 16 * C)] at hbudget
  calc
    _ ≤ E := hclass
    _ ≤ x X ^ srEps p * x X ^ (1 - p.t / 2) :=
      mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [mul_comm, ← Real.rpow_add hx]

end Goldbach
