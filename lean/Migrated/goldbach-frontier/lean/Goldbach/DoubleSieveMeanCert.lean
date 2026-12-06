import Goldbach.DoubleSieveMeanCertAuxSimplex

/-! # Double sieve, module C: limits of the means

The two frozen interfaces `ds_grid_error` and `ds_mean_lower` (certified bounds for an arbitrary
table).  Both take `ds_delay` (the delay equation of the seven-layer density `dsOmega`, proved in
module R as `ds_delay_of`) as the hypothesis that is part of their statements.

* `ds_grid_error_of` is proved in `DoubleSieveMeanCertAuxGrid` (the induction over the mesh `i/19200`).
* `ds_mean_lower_of` assembles, for every box of `dsMarkBoxes`, the cube midpoint bound
  (`cube_box_lower`, or the clipped equality `clip_full` on a full box) and the corner-simplex bound
  (`simplex_lower`), and sums them over the box list: the sum of the per-box lower bounds is
  `dsMeanLB τ f`. -/

namespace Goldbach

open DoubleSieveMeanCert

/-- Summing a per-box lower bound split into a cube part and a simplex part. -/
private lemma sum_split_lower {α : Type*} (xs : List α) (p q : α → Bool) {h₁ h₂ g : α → ℝ}
    (h : ∀ b ∈ xs, (if p b then h₁ b else 0) + (if q b then h₂ b else 0) ≤ g b) :
    ((xs.filter p).map h₁).sum + ((xs.filter q).map h₂).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs at ha ⊢ <;> (try simp only [List.map_cons, List.sum_cons]) <;> linarith only [ha, ht]

private lemma sum_map_sub' {α : Type*} (xs : List α) (u v : α → ℝ) :
    (xs.map fun b => u b - v b).sum = (xs.map u).sum - (xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A cube box: `Σ b + k ≤ 170`, or a triple with `Σ b = 168`. -/
private lemma cubeBox_iff (b : List ℕ) :
    dsCubeBox b = true ↔ (b.sum + b.length ≤ 170 ∨ (b.length = 3 ∧ b.sum = 168)) := by
  simp only [dsCubeBox, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  unfold dsU
  constructor <;> intro h <;> omega

/-- A simplex box: `Σ b + k > 170`. -/
private lemma simplexBox_iff (b : List ℕ) : dsSimplexBox b = true ↔ 170 < b.sum + b.length := by
  simp only [dsSimplexBox, decide_eq_true_eq]
  unfold dsU
  exact Iff.rfl

/-- Certified lower bound of the linear part of the limiting mean, for every table. -/
theorem ds_mean_lower_of : ds_mean_lower := by
  intro hDelay τ f _hτ hf
  set R : ℝ := dsBoxRemainder + dsGridErr with hR
  -- per-box lower bound
  have hBox : ∀ b ∈ dsMarkBoxes,
      (if dsCubeBox b then (dsMidTerm τ f b : ℝ)/10^12 - R*((dsErrorTerm τ b : ℝ)/10^8) else 0) +
      (if dsSimplexBox b then (dsSimplexTerm τ f b : ℝ)/10^12 else 0) ≤
        dsBoxCoeff τ b * dsIntBox dsClip b 1 := by
    intro b hb
    obtain ⟨hk1, hk3, -, hsum⟩ := marked_box_bounds hb
    by_cases hfull : b.sum + b.length ≤ 170
    · have hc : dsCubeBox b = true := (cubeBox_iff b).2 (Or.inl hfull)
      have hs : dsSimplexBox b = false := by
        rw [Bool.eq_false_iff]
        intro hs'
        have := (simplexBox_iff b).1 hs'
        omega
      have hq := cube_box_lower hDelay τ hf hb hc
      rw [clip_full hfull, hc, hs]
      simpa [boxBudget] using hq
    · have hs : dsSimplexBox b = true := (simplexBox_iff b).2 (by omega)
      have hq := simplex_lower hDelay τ hf hb hs
      rw [hs]
      by_cases h169 : b.sum = 169
      · have hc : dsCubeBox b = false := by
          rw [Bool.eq_false_iff]
          intro hc'
          have := (cubeBox_iff b).1 hc'
          omega
        rw [hc]
        simp only [clipPart, h169, if_true, one_mul] at hq
        simpa using hq
      · have h3 : b.length = 3 ∧ b.sum = 168 := by omega
        have hc : dsCubeBox b = true := (cubeBox_iff b).2 (Or.inr h3)
        have hcq := cube_box_lower hDelay τ hf hb hc
        rw [hc]
        simp only [clipPart, h169, if_false] at hq
        simp only [if_true]
        have : dsBoxCoeff τ b * (-1 * (dsIntBox dsF b 1 - dsIntBox dsClip b 1)) =
            dsBoxCoeff τ b * dsIntBox dsClip b 1 - dsBoxCoeff τ b * dsIntBox dsF b 1 := by ring
        rw [this] at hq
        simp only [boxBudget] at hcq
        linarith only [hq, hcq]
  have hSum := sum_split_lower dsMarkBoxes dsCubeBox dsSimplexBox hBox
  set C := dsMarkBoxes.filter dsCubeBox
  set S := dsMarkBoxes.filter dsSimplexBox
  have hSplit : (C.map fun b => (dsMidTerm τ f b : ℝ)/10^12 - R*((dsErrorTerm τ b : ℝ)/10^8)).sum =
      ((C.map (dsMidTerm τ f)).sum : ℝ)/10^12 - R*(((C.map (dsErrorTerm τ)).sum : ℝ)/10^8) := by
    rw [sum_map_sub']
    simp only [Int.cast_list_sum, Nat.cast_list_sum, List.map_map, Function.comp_def,
      div_eq_mul_inv, List.sum_map_mul_right, List.sum_map_mul_left]
  have hSimpSum : (S.map fun b => (dsSimplexTerm τ f b : ℝ)/10^12).sum =
      ((S.map (dsSimplexTerm τ f)).sum : ℝ)/10^12 := by
    simp only [Int.cast_list_sum, List.map_map, Function.comp_def, div_eq_mul_inv,
      List.sum_map_mul_right]
  rw [hSplit, hSimpSum] at hSum
  unfold dsMeanLB dsLin
  linarith only [hSum]

end Goldbach
