import Goldbach.DoubleSieve6Compare
import Goldbach.DoubleSieve5Closing

/-! The conditional join for a finite family of symmetric-comparison branches. -/

namespace Goldbach

open Finset DS6
open SieveRangeClosing (one_le_x x_pos)
open scoped Classical

noncomputable section

/-- At a DS5 record the existing branch theorem supplies the DS6 bound for
one decomposed factor and one centered whole factor. -/
theorem ds6_branch_of_ds5 (b : Branch) (p : DS5Plan.Params)
    (hWhole : DS5Plan.WholeOK (DS5Plan.whole b.whole b.profile) (DS5Plan.step b.whole b.profile))
    (hWeight : DS5Plan.Admissible b.decomposed p) : branchBound b p.primeSide p.a := by
  intro ε hε
  obtain ⟨hNorm, T, E, R, bs, hD, hT, hE, hBox, hModes⟩ := hWeight
  exact ds5_branch_of _ _ _ T E R bs ε hε hWhole hNorm p hD hT hE hBox hModes

/-- The finite mixed test contradicts the individual branch estimates. -/
theorem ds6_no_subset_of {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (a c : ℝ)
    (hc : 0 < c) (hGap : centeredGap B p c) (hBranch : ∀ i, branchBound (B i) p a) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ¬ DS6.Targets X a A := by
  let total := ∑ i, |(B i).coefficient|
  have hTotal : 0 ≤ total := sum_nonneg fun i _ => abs_nonneg _
  let ε := c / (total + 1)
  have hδ : 0 < total + 1 := by positivity
  have hε : 0 < ε := div_pos hc hδ
  have hBudget : ε * total < c := calc
    _ < ε * (total + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
    _ = c := div_mul_cancel₀ _ hδ.ne'
  obtain ⟨X₀, hX₀, hMixed⟩ := ds6_mixed_test B p c hGap
  have hAll := fun i => hBranch i ε hε
  choose threshold _hThreshold hAt using hAll
  refine ⟨max X₀ (univ.sup threshold), hX₀.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  have hx : 0 < x X := x_pos (hX₀.trans ((le_max_left _ _).trans hX))
  have hm : 0 < m A := by
    unfold m
    rw [hA.2]
    exact (Real.rpow_pos_of_pos hx a).trans_le (Nat.le_ceil _)
  have hLimit (i : ι) : threshold i ≤ X := ((le_sup (mem_univ i)).trans (le_max_right _ _)).trans hX
  have hLower := hMixed X ((le_max_left _ _).trans hX) A hA.1
  have hUpper : ∑ i, |(B i).coefficient| * (B i).mixed p X A ≤ (ε * total) * x X * m A := calc
    _ ≤ ∑ i, |(B i).coefficient| * (ε * x X * m A) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hAt i X (hLimit i) A hA).le (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; change total * (ε * x X * m A) = _; ring
  have hStrict := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hBudget hx) hm
  exact (not_lt_of_ge (hLower.trans hUpper)) hStrict

/-- A certified exponent gives the exceptional-set bound once the arithmetic
model and the finite family of branches have been supplied. -/
theorem ds6_target_of_certificate_of {w : Witness} (hc : Certificate w) (hAnalytic : analyticInputs w)
    (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (w.exponent : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  have ht₀q : (0 : ℚ) ≤ w.exponent := (by norm_num : (0 : ℚ) < 1 / 8).le.trans hc.range.1.le
  have htCapq : w.exponent < (1 / 6 : ℚ) := hc.range.2.trans (by norm_num)
  have ht₀ : (0 : ℝ) ≤ (w.exponent : ℝ) := by exact_mod_cast ht₀q
  have htCap : (w.exponent : ℝ) < 1 / 6 := by
    have hCast : (w.exponent : ℝ) < ((1 / 6 : ℚ) : ℝ) := by exact_mod_cast htCapq
    norm_num at hCast ⊢
    exact hCast
  obtain ⟨a, ha, haCap⟩ := exists_between (lt_min hθ htCap)
  obtain ⟨haθ, haSixth⟩ := lt_min_iff.mp haCap
  obtain ⟨n, B, p, c, hc₀, hPhysical, hModel, hBranch⟩ := hAnalytic H hc a ha haSixth
  have hGap := ds6_centered_gap_of B p c hPhysical hModel
  obtain ⟨X₀, _, hNo⟩ := ds6_no_subset_of B p a c hc₀ hGap hBranch
  have hCard (X : ℕ) (hX : X₀ ≤ X) : (dsTargetSet X).card < ⌈x X ^ a⌉₊ := by
    by_contra! h
    obtain ⟨A, hA, hSize⟩ := exists_subset_card_eq h
    exact hNo X hX A ⟨hA, hSize⟩
  obtain ⟨C, hC, hBound⟩ := ds5_cover_of a X₀ (ht₀.trans ha.le) hCard
  refine ⟨C, hC, fun X hX => (hBound X hX).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) haθ.le) hC.le

/-- The compact exponent can use the DS5 branch directly for each summand.
The hypotheses give the common model and the component admissibility proofs. -/
theorem ds6_target_of_ds5_admissible_of {w : Witness} (hc : Certificate w)
    (hRange : DS5Plan.theta ≤ (w.exponent : ℝ))
    (hInputs : DirichletLZerosOnLine → Certificate w → ∀ a : ℝ, DS5Plan.theta < a → a < 1 / 6 →
      ∃ (n : ℕ) (B : Fin n → Branch) (p : DS5Plan.Params) (c : ℝ),
        p.a = a ∧ 0 < c ∧ physicalComparison B ∧ modelLowerBound B p.primeSide c ∧
        ∀ i, DS5Plan.WholeOK (DS5Plan.whole (B i).whole (B i).profile)
            (DS5Plan.step (B i).whole (B i).profile) ∧ DS5Plan.Admissible (B i).decomposed p)
    (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (w.exponent : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  refine ds6_target_of_certificate_of hc ?_ H θ hθ
  intro H' hc' a ha haSixth
  obtain ⟨n, B, p, c, rfl, hc₀, hPhysical, hModel, hWeights⟩ :=
    hInputs H' hc' a (hRange.trans_lt ha) haSixth
  exact ⟨n, B, p.primeSide, c, hc₀, hPhysical, hModel,
    fun i => ds6_branch_of_ds5 (B i) p (hWeights i).1 (hWeights i).2⟩

end

end Goldbach
