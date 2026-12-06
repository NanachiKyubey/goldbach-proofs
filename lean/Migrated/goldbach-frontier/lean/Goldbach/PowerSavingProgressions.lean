import Goldbach.PowerSavingDefs
import Goldbach.PowerSavingProgressionsAuxGrid
import Goldbach.PowerSavingProgressionsAuxMultiples
import Goldbach.PowerSavingProgressionsAuxFiber

/-! Progression closing on the good grid set and assembly of the fixed power saving. -/

namespace Goldbach

open Finset PowerSavingProgressions
open scoped Classical

noncomputable section

private lemma target_mass_lower {X : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : Targets X A p) : x X ^ a p ≤ m A := by
  change x X ^ a p ≤ (A.card : ℝ)
  rw [hA.2]
  exact Nat.le_ceil _

private lemma progression_mass_bound {X N : ℕ} (hx : 0 < x X) (hN : 1 ≤ N)
    (p : PSExponents) {mass quotients periods : ℝ} (hm : 0 < mass)
    (hquot : v X p * mass ^ 2 / 4 ≤ quotients * (mass * Dv X p * Real.sqrt N))
    (hJ : (N : ℝ) * x X ^ (-42 * ξ p) / 1056 ≤ (J X N p : ℝ))
    (hmult : quotients * (J X N p : ℝ) ≤ Dv X p * periods) :
    mass * Real.sqrt N ≤ 4224 * periods * x X ^ (64 * ξ p) := by
  let root := Real.sqrt (N : ℝ)
  have hroot : 0 < root := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsq : root ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hd : 0 < Dv X p := Real.rpow_pos_of_pos hx _
  have hlin : v X p * mass / 4 ≤ quotients * (Dv X p * root) := by
    apply le_of_mul_le_mul_right _ hm
    calc
      _ = v X p * mass ^ 2 / 4 := by ring
      _ ≤ quotients * (mass * Dv X p * root) := hquot
      _ = _ := by ring
  have hprod : (v X p * mass / 4) * ((N : ℝ) * x X ^ (-42 * ξ p) / 1056) ≤
      (Dv X p * periods) * (Dv X p * root) := calc
    _ ≤ (v X p * mass / 4) * (J X N p : ℝ) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ (quotients * (Dv X p * root)) * (J X N p : ℝ) :=
      mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg _)
    _ = (quotients * (J X N p : ℝ)) * (Dv X p * root) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmult (by positivity)
  have hpower : v X p * x X ^ (-42 * ξ p) * x X ^ (64 * ξ p) = (Dv X p) ^ 2 := by
    unfold v Dv
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, pow_two, ← Real.rpow_add hx]
    congr 1
    ring
  change mass * root ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < (Dv X p) ^ 2 * root / 4224 by positivity)
  calc
    _ = (v X p * mass / 4) * ((N : ℝ) * x X ^ (-42 * ξ p) / 1056) *
        x X ^ (64 * ξ p) := by rw [← hpower, ← hsq]; ring
    _ ≤ (Dv X p * periods) * (Dv X p * root) * x X ^ (64 * ξ p) :=
      mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hx.le _)
    _ = _ := by ring

private lemma good_grid_period_count {X : ℕ} (p : PSExponents) {Θ : Finset ℕ}
    (hx : 1 ≤ x X) (hΘ : Θ ⊆ grid (P X)) (hR : 0 < (Θ.card : ℝ))
    (hgood : goodCountLower X p ≤ (Θ.card : ℝ)) (hsize : 2 * K X p * X < P X) :
    ((periodSet (P X) X Θ (ω X p)).card : ℝ) ≤ 16 * 33 ^ 3 * x X ^ (1 / 2 + 66 * ξ p) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hΘne : Θ.Nonempty := card_pos.mp (Nat.cast_pos.mp hR)
  obtain ⟨hω₀, hω₁⟩ := omega_bounds hx p
  have hdetector := ps_pi_grid_of (P X) X Θ (ω X p) hω₀ hω₁ hΘ hΘne hsize
  have hrecip : goodCountLower X p * (16 * x X ^ (1 / 2 + 3 * ξ p)) = (P X : ℝ) := calc
    _ = (P X : ℝ) * (x X ^ (-1 / 2 - 3 * ξ p) * x X ^ (1 / 2 + 3 * ξ p)) := by
      unfold goodCountLower
      ring
    _ = _ := by
      rw [← Real.rpow_add hx₀,
        show -1 / 2 - 3 * ξ p + (1 / 2 + 3 * ξ p) = 0 by ring, Real.rpow_zero, mul_one]
  have hratio : (P X : ℝ) / Θ.card ≤ 16 * x X ^ (1 / 2 + 3 * ξ p) := by
    apply (div_le_iff₀ hR).mpr
    calc
      _ = goodCountLower X p * (16 * x X ^ (1 / 2 + 3 * ξ p)) := hrecip.symm
      _ ≤ (Θ.card : ℝ) * (16 * x X ^ (1 / 2 + 3 * ξ p)) :=
        mul_le_mul_of_nonneg_right hgood (by positivity)
      _ = _ := by ring
  have hK := (detector_length_bounds hx p).2
  calc
    _ ≤ (K X p : ℝ) ^ 3 * (P X : ℝ) / Θ.card := hdetector
    _ = (K X p : ℝ) ^ 3 * ((P X : ℝ) / Θ.card) := mul_div_assoc _ _ _
    _ ≤ (33 * x X ^ (21 * ξ p)) ^ 3 * (16 * x X ^ (1 / 2 + 3 * ξ p)) := by
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 3) hratio (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le,
        show (21 * ξ p) * (3 : ℕ) = 63 * ξ p by push_cast; ring,
        show 1 / 2 + 66 * ξ p = 63 * ξ p + (1 / 2 + 3 * ξ p) by ring,
        Real.rpow_add hx₀ (63 * ξ p) (1 / 2 + 3 * ξ p)]
      ring

/-- Combine the common triples, progression fibers, multiples and grid count. -/
theorem ps_progression_close_of (hLog : ps_log_budget) (hDiv : ps_divisor_budget)
    (hCommon : ps_common_quotients) : ps_progression_close := by
  intro hGRH p
  obtain ⟨Xcommon, hXcommon, hcommon⟩ := hCommon p
  obtain ⟨Xfiber, hXfiber, hfiber⟩ := ps_progression_fiber_of hLog hGRH p
  obtain ⟨Xmult, hXmult, hmult⟩ := ps_multiples_of hDiv p
  obtain ⟨Xgrid, hXgrid, hgrid⟩ := eventually_grid_spacing p
  refine ⟨max Xcommon (max Xfiber (max Xmult Xgrid)), by omega, ?_⟩
  intro X hX A T Θ hA hT hΘ hgood hrow
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx₀ _).trans_le (target_mass_lower hA)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hR : 0 < (Θ.card : ℝ) := (show 0 < goodCountLower X p by
    unfold goodCountLower
    positivity).trans_le hgood
  have hΘne : Θ.Nonempty := card_pos.mp (Nat.cast_pos.mp hR)
  obtain ⟨hcommonMass, hquot⟩ := hcommon X (by omega) A T Θ hA hT hΘne hΘ hrow
  have hquotMass : v X p * (m A) ^ 2 / 4 ≤
      ((commonQuotients X A T.N Θ p).card : ℝ) * (m A * Dv X p * Real.sqrt T.N) := by
    refine hcommonMass.trans (card_le_image_mul (commonTriples X A T.N Θ p) tripleQuot _ ?_)
    intro h hh
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans
      (hfiber X (by omega) A T.N h hA.1 hT.2.1 (hquot h hh).1)
    intro t ht
    obtain ⟨htCommon, htQuot⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp htCommon).1, htQuot⟩
  obtain ⟨hJ, hcollision⟩ := hmult X (by omega) A T Θ hA hT hΘ hquot
  have hlower := progression_mass_bound hx₀ hT.2.1 p hm hquotMass hJ hcollision
  have hupper := good_grid_period_count p hx hΘ hR hgood (hgrid X (by omega))
  calc
    _ ≤ 4224 * ((periodSet (P X) X Θ (ω X p)).card : ℝ) * x X ^ (64 * ξ p) := hlower
    _ ≤ 4224 * (16 * 33 ^ 3 * x X ^ (1 / 2 + 66 * ξ p)) * x X ^ (64 * ξ p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper (by norm_num)) (by positivity)
    _ = _ := by
      rw [show 1 / 2 + 130 * ξ p = (1 / 2 + 66 * ξ p) + 64 * ξ p by ring,
        Real.rpow_add hx₀ (1 / 2 + 66 * ξ p) (64 * ξ p)]
      ring

/-- A large target set contradicts progression closing at any strict exponent margin. -/
theorem ps_no_subset_of (hLog : ps_log_budget) (hDiv : ps_divisor_budget)
    (hCommon : ps_common_quotients) (hShell : ps_shell_mass) (hGood : ps_good_piece) : ps_no_subset := by
  intro hGRH p hMargin
  obtain ⟨Xshell, hXshell, hshell⟩ := hShell hGRH p
  obtain ⟨Xgood, hXgood, hgood⟩ := hGood hGRH p
  obtain ⟨Xclose, hXclose, hclose⟩ := ps_progression_close_of hLog hDiv hCommon hGRH p
  let C : ℝ := 4224 * 16 * 33 ^ 3
  let exponent : ℝ := a p + r p / 2 - (1 / 2 + 130 * ξ p)
  have he : 0 < exponent := by
    dsimp only [exponent, a, c]
    linarith only [hMargin]
  obtain ⟨Xpower, hXpower, hpower⟩ := eventually_rpow_gt C exponent (by positivity) he
  refine ⟨max Xshell (max Xgood (max Xclose Xpower)), by omega, ?_⟩
  intro X hX A hA
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega : 0 < X)
  have hmass : x X / 8 ≤ gridMean (P X) (ℋ X A p) (F X) :=
    (show x X / 8 ≤ x X / 4 by linarith only [hx]).trans ((hshell X (by omega) A hA).2.1)
  obtain ⟨T, hT, hcount⟩ := hgood X (by omega) A (ℋ X A p) hA Subset.rfl hmass
  let Θ := 𝒢_T X A T (ℋ X A p) p
  have hΘ : Θ ⊆ grid (P X) :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
  have hrow : ∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k := fun _ hk => (mem_filter.mp hk).2
  have hresult := hclose X (by omega) A T Θ hA hT hΘ hcount hrow
  have hlength : x X ^ (r p / 2) ≤ Real.sqrt (T.N : ℝ) := by
    rw [show r p / 2 = r p * (1 / 2) by ring, Real.rpow_mul hx.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hT.2.2.2.1
  have hlower : x X ^ (a p + r p / 2) ≤ m A * Real.sqrt T.N := by
    rw [Real.rpow_add hx]
    exact mul_le_mul (target_mass_lower hA) hlength (Real.rpow_nonneg hx.le _) (by unfold m; positivity)
  have hlarger : C * x X ^ (1 / 2 + 130 * ξ p) < x X ^ (a p + r p / 2) := calc
    _ < x X ^ exponent * x X ^ (1 / 2 + 130 * ξ p) :=
      mul_lt_mul_of_pos_right (hpower X (by omega)) (Real.rpow_pos_of_pos hx _)
    _ = _ := by rw [← Real.rpow_add hx]; dsimp [exponent]; rw [sub_add_cancel]
  exact (not_lt_of_ge (hlower.trans hresult)) hlarger

/-- Round the large-`X` bound at the fixed exponents and absorb small `X` in the constant. -/
theorem ps_target_of (hLog : ps_log_budget) (hDiv : ps_divisor_budget)
    (hCommon : ps_common_quotients) (hShell : ps_shell_mass) (hGood : ps_good_piece) : ps_target := by
  intro hGRH
  have hMargin : fixedExponents.c + 130 * ξ fixedExponents < r fixedExponents / 2 := by
    norm_num [fixedExponents, c₀, ξ, s, r, u, a, c]
  obtain ⟨X₁, hX₁, hnone⟩ := ps_no_subset_of hLog hDiv hCommon hShell hGood hGRH fixedExponents hMargin
  refine ⟨(X₁ : ℝ) + 1, by positivity, ?_⟩
  intro X hX
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hpow : 1 ≤ (X : ℝ) ^ (1 / 2 - c₀) := Real.one_le_rpow hx (by norm_num [c₀])
  by_cases hlarge : X₁ ≤ X
  · have hcard : (sumFailures X).card < ⌈(X : ℝ) ^ (1 / 2 - c₀)⌉₊ := by
      by_contra! hge
      obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hge
      exact hnone X hlarge A ⟨hA, hcard⟩
    have hbound : ((sumFailures X).card : ℝ) < (X : ℝ) ^ (1 / 2 - c₀) := Nat.lt_ceil.mp hcard
    exact hbound.le.trans (le_mul_of_one_le_left (zero_le_one.trans hpow)
      (by linarith only [Nat.cast_nonneg (α := ℝ) X₁]))
  · calc
      _ ≤ (X : ℝ) + 1 := Exc.card_sumFailures_le X
      _ ≤ (X₁ : ℝ) + 1 := by
        have hsmall : (X : ℝ) ≤ (X₁ : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [hsmall]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

end
end Goldbach
