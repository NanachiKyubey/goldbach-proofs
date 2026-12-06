import Goldbach.DoubleSieveVarianceClasses

/-! # Double sieve · module V: the restricted step variance of the overshoot weight

`ds_step_window_of : ds_box_window_fixed → ds_rho_regular → ds_step_window` (PLAN §2.6, Theorem V).

* `step_large`: for `X ≥ 16` at which the profile of the table is regular (the conclusion of
  `ds_rho_regular` at `(τ, X)`), Parseval and the reindexing (`grid_le_class_variance`) reduce the
  grid mean to the class sums of all windows, which are bounded in `class_variance`.
* The frozen `ds_rho_regular` gives a threshold that may depend on the table, and the statement
  is for all `X ≥ 3`. Both are handled by one finiteness argument: `dsStepR τ` depends on `τ` only
  through `dsNum τ`, i.e. through the values of `τ` on the finitely many eligible cell lists
  (`clip`), and a table with `dsTableOK` takes finitely many values there (`effTables_finite`).
  So the threshold is uniform, and below it the left side takes finitely many values, while the
  right side is at least `C`. -/

namespace Goldbach

open Finset Filter
open scoped Classical

noncomputable section

namespace DsV

/-- The conclusion of `ds_rho_regular` at one table and one `X`. -/
def Reg (Cρ : ℝ) (τ : DSTable) (X : ℕ) : Prop :=
  (∀ n : ℕ, 0 ≤ dsRho τ X n ∧ dsRho τ X n ≤ Cρ ∧ (dsRho τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |dsRho τ X (n + 1) - dsRho τ X n|) ≤ Cρ

/-- Theorem V for `X ≥ 16` at which the profile is regular. -/
theorem step_large {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound C K) {τ : DSTable}
    (hτ : dsTableOK τ) {X d H : ℕ} (hX : 16 ≤ X) (hd : 1 ≤ d) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    {Cρ : ℝ} (hreg : Reg Cρ τ X) :
    gridMean (P X) (grid (P X)) (fun α => dsStepR τ X d α * negativeBlock H ((d : ℝ) * α)) ≤
      CT C Cρ * x X * L X ^ (K + 3) * (H + (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hρ1 : ∀ n, |dsRho τ X n| ≤ Cρ := fun n => by
    rw [abs_of_nonneg (hreg.1 n).1]
    exact (hreg.1 n).2.1
  have h1 := grid_le_class_variance (seqV τ X d) hspan
  have h2 := class_variance hC hbox hτ hX hH hspan hρ1 hreg.2
  exact le_of_mul_le_mul_left (h1.trans h2) hd0

/-! ### Finitely many effective tables -/

/-- The effective part of a table: its values on the eligible cell lists. -/
def clip (τ : DSTable) : DSTable := fun b => if dsEligible b then τ b else 0

lemma dsNum_clip (τ : DSTable) : dsNum (clip τ) = dsNum τ := by
  funext cells
  unfold dsNum clip
  simp only
  split_ifs <;> rfl

lemma dsMarkValue_clip (τ : DSTable) : dsMarkValue (clip τ) = dsMarkValue τ := by
  funext plus v S
  unfold dsMarkValue
  rw [dsNum_clip]

lemma dsPoly_clip (τ : DSTable) : dsPoly (clip τ) = dsPoly τ := by
  funext plus v
  unfold dsPoly
  rw [dsMarkValue_clip]

lemma dsRNum_clip (τ : DSTable) : dsRNum (clip τ) = dsRNum τ := by
  funext cells
  unfold dsRNum
  rw [dsPoly_clip]

lemma dsPsi_clip (τ : DSTable) : dsPsi (clip τ) = dsPsi τ := by
  funext X ts
  unfold dsPsi
  rw [dsRNum_clip]

lemma dsOrd_clip (τ : DSTable) : dsOrd (clip τ) = dsOrd τ := by
  funext X n
  unfold dsOrd
  simp only [dsPsi_clip]

lemma dsR_clip (τ : DSTable) : dsR (clip τ) = dsR τ := by
  funext X n
  unfold dsR
  rw [dsOrd_clip]

lemma dsCont_clip (τ : DSTable) : dsCont (clip τ) = dsCont τ := by
  funext X y
  unfold dsCont
  simp only [dsPsi_clip]

lemma dsRho_clip (τ : DSTable) : dsRho (clip τ) = dsRho τ := by
  funext X n
  unfold dsRho
  rw [dsCont_clip]

lemma dsStepR_clip (τ : DSTable) : dsStepR (clip τ) = dsStepR τ := by
  funext X d α
  unfold dsStepR
  rw [dsR_clip, dsRho_clip]

/-- Tables with `dsTableOK` that vanish off the eligible cell lists. -/
def effTables : Set DSTable := {τ | dsTableOK τ ∧ ∀ b, dsEligible b = false → τ b = 0}

lemma clip_ok {τ : DSTable} (hτ : dsTableOK τ) : dsTableOK (clip τ) := by
  intro b
  unfold clip
  split_ifs
  · exact hτ b
  · simp

lemma clip_mem {τ : DSTable} (hτ : dsTableOK τ) : clip τ ∈ effTables := by
  refine ⟨clip_ok hτ, fun b hb => ?_⟩
  unfold clip
  rw [if_neg (by simp [hb])]

lemma eligible_finite : {b : List ℕ | dsEligible b = true}.Finite := by
  apply Set.Finite.subset (Finset.finite_toSet
    (((Finset.range 170).image (fun a => [a])) ∪
      ((Finset.range 170 ×ˢ Finset.range 170).image (fun p => [p.1, p.2])) ∪
      ((Finset.range 170 ×ˢ Finset.range 170 ×ˢ Finset.range 170).image
        (fun p => [p.1, p.2.1, p.2.2]))))
  intro b hb
  have hb' : dsEligible b = true := hb
  have hlen : 1 ≤ b.length ∧ b.length ≤ 3 := by
    simp only [dsEligible, Bool.and_eq_true, decide_eq_true_eq] at hb'
    exact hb'.1.1
  have hsum : b.sum < 170 := by
    simp only [dsEligible, Bool.and_eq_true, decide_eq_true_eq, dsU] at hb'
    exact of_decide_eq_true hb'.2
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, l⟩⟩⟩⟩
  · simp at hlen
  · simp only [List.sum_cons, List.sum_nil] at hsum
    exact Or.inl (Or.inl ⟨a, by omega, rfl⟩)
  · simp only [List.sum_cons, List.sum_nil] at hsum
    exact Or.inl (Or.inr ⟨a, b, ⟨by omega, by omega⟩, rfl⟩)
  · simp only [List.sum_cons, List.sum_nil] at hsum
    exact Or.inr ⟨a, b, c, ⟨by omega, by omega, by omega⟩, rfl⟩
  · simp only [List.length_cons] at hlen
    omega

/-- There are finitely many effective tables. -/
lemma effTables_finite : effTables.Finite := by
  have : Finite ↥{b : List ℕ | dsEligible b = true} := eligible_finite.to_subtype
  have hpi : (Set.pi Set.univ
      (fun _ : ↥{b : List ℕ | dsEligible b = true} => Set.Icc (-40000 : ℤ) 40000)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have himg : (fun (τ : DSTable) (b : ↥{b : List ℕ | dsEligible b = true}) => τ b.1) ''
      effTables ⊆ Set.pi Set.univ
        (fun _ : ↥{b : List ℕ | dsEligible b = true} => Set.Icc (-40000 : ℤ) 40000) := by
    rintro _ ⟨τ, hτ, rfl⟩ b _
    have := abs_le.mp (hτ.1 b.1)
    simpa [dsTabBound] using this
  refine Set.Finite.of_finite_image (hpi.subset himg) ?_
  intro τ₁ h₁ τ₂ h₂ heq
  funext b
  by_cases hb : dsEligible b = true
  · exact congrFun heq ⟨b, hb⟩
  · have hb' : dsEligible b = false := by simpa using hb
    rw [h₁.2 b hb', h₂.2 b hb']

/-- The left side of `ds_step_window` as a function of the table and of `(X, d, length)`. -/
def lhsV (p : DSTable × ℕ × ℕ × ℕ) : ℝ :=
  gridMean (P p.2.1) (grid (P p.2.1))
    (fun α => dsStepR p.1 p.2.1 p.2.2.1 α * negativeBlock p.2.2.2 ((p.2.2.1 : ℝ) * α))

lemma lhsV_clip (τ : DSTable) (X d len : ℕ) : lhsV (clip τ, X, d, len) = lhsV (τ, X, d, len) := by
  unfold lhsV
  simp only [dsStepR_clip]

/-- Below any bound for `X`, the left side is bounded uniformly in the table. -/
lemma small_bound (N : ℕ) : ∃ M : ℝ, ∀ τ : DSTable, dsTableOK τ → ∀ X d len : ℕ,
    X < N → d < N → len < N → lhsV (τ, X, d, len) ≤ M := by
  have hfin : (lhsV '' (effTables ×ˢ (Set.Iio N ×ˢ (Set.Iio N ×ˢ Set.Iio N)))).Finite :=
    (effTables_finite.prod ((Set.finite_Iio N).prod
      ((Set.finite_Iio N).prod (Set.finite_Iio N)))).image _
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M, fun τ hτ X d len hX hd hlen => ?_⟩
  rw [← lhsV_clip]
  exact hM ⟨(clip τ, X, d, len), ⟨clip_mem hτ, hX, hd, hlen⟩, rfl⟩

/-- A threshold for the regularity of the profile that does not depend on the table. -/
lemma uniform_threshold {Cρ : ℝ}
    (hreg : ∀ τ : DSTable, dsTableOK τ → sr2Eventually fun X => Reg Cρ τ X) :
    ∃ N : ℕ, ∀ τ : DSTable, dsTableOK τ → ∀ X : ℕ, N ≤ X → Reg Cρ τ X := by
  have hev : ∀ τ ∈ effTables, ∀ᶠ X in atTop, Reg Cρ τ X := by
    intro τ hτ
    obtain ⟨X₁, -, h⟩ := hreg τ hτ.1
    exact eventually_atTop.mpr ⟨X₁, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_all_finite effTables_finite).mpr hev)
  refine ⟨N, fun τ hτ X hX => ?_⟩
  have h := hN X hX (clip τ) (clip_mem hτ)
  unfold Reg at h ⊢
  rw [dsRho_clip] at h
  exact h

end DsV

open DsV

/-- **Module V** (PLAN §2.6, Theorem V): the restricted step variance of the overshoot weight,
from the window variance of prime boxes (module B, in the repaired form `ds_box_window_fixed`) and
the regularity of the profile (module A1). -/
theorem ds_step_window_of (hBox : ds_box_window_fixed) (hRho : ds_rho_regular) :
    ds_step_window := by
  intro hGRH
  obtain ⟨C, K, hC, hbox⟩ := hBox hGRH
  have hbox' : BoxBound C K := hbox
  obtain ⟨Cρ, -, hreg⟩ := hRho
  obtain ⟨N, hN⟩ := uniform_threshold (Cρ := Cρ) hreg
  obtain ⟨M, hM⟩ := small_bound (max N 16)
  have hCT := CT_pos hC Cρ
  refine ⟨CT C Cρ + max M 0, K + 3, by positivity, ?_⟩
  intro τ hτ X d len hX hd hlen hspan
  have hx : (3 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hLK : 1 ≤ L X ^ (K + 3) := one_le_pow₀ hL
  have hlenr : (1 : ℝ) ≤ len := by exact_mod_cast hlen
  have hZ0 : (0 : ℝ) ≤ (sr2Z X dsTheta : ℝ) := Nat.cast_nonneg _
  have hfac : (1 : ℝ) ≤ len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) := by
    have : 0 ≤ (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) := by positivity
    linarith
  have hfac0 : 0 ≤ x X * L X ^ (K + 3) * (len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) := by
    positivity
  by_cases hXN : max N 16 ≤ X
  · have h := step_large hC hbox' hτ (le_trans (le_max_right N 16) hXN) hd hlen hspan
      (hN τ hτ X (le_trans (le_max_left N 16) hXN))
    refine h.trans ?_
    have hmono : CT C Cρ ≤ CT C Cρ + max M 0 := le_add_of_nonneg_right (le_max_right M 0)
    calc CT C Cρ * x X * L X ^ (K + 3) * (len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))
        = CT C Cρ * (x X * L X ^ (K + 3) * (len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))) := by
          ring
      _ ≤ (CT C Cρ + max M 0) *
          (x X * L X ^ (K + 3) * (len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))) :=
          mul_le_mul_of_nonneg_right hmono hfac0
      _ = _ := by ring
  · have hXlt : X < max N 16 := not_le.mp hXN
    have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hlen).trans hspan
    have hlX : len ≤ X := (Nat.le_mul_of_pos_left len hd).trans hspan
    have h := hM τ hτ X d len hXlt (lt_of_le_of_lt hdX hXlt) (lt_of_le_of_lt hlX hXlt)
    have hone : (1 : ℝ) ≤ x X * L X ^ (K + 3) * (len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) := by
      have h1 : (1 : ℝ) ≤ x X := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ x X * L X ^ (K + 3) * (len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) :=
            mul_le_mul (mul_le_mul h1 hLK zero_le_one (by linarith)) hfac zero_le_one
              (by positivity)
    have hCM : 0 ≤ CT C Cρ + max M 0 := by positivity
    calc gridMean (P X) (grid (P X))
          (fun α => dsStepR τ X d α * negativeBlock len ((d : ℝ) * α)) = lhsV (τ, X, d, len) := rfl
      _ ≤ M := h
      _ ≤ CT C Cρ + max M 0 := by linarith [le_max_left M 0]
      _ = (CT C Cρ + max M 0) * 1 := (mul_one _).symm
      _ ≤ (CT C Cρ + max M 0) *
          (x X * L X ^ (K + 3) * (len + (len : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))) :=
          mul_le_mul_of_nonneg_left hone hCM
      _ = _ := by ring

end

end Goldbach
