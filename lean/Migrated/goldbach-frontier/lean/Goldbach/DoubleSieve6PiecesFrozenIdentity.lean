import Goldbach.DoubleSieve6PiecesFrozenFamily
import Goldbach.DoubleSieve6PiecesDyads

/-! The concrete grid-box family sums to the exact frozen bare polynomial. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open DS5Plan (dyad boxSum)
open scoped Classical

noncomputable section

private def meshAtom {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (g : Grid) (D : Table)
    (p : RangeParams) (X j : ℕ) (key : ℕ × ℕ × ℕ) (e₁ e₂ q u v : ℕ) (α : ℝ) : ℂ :=
  if frozenTerm X g p key e₁ e₂ (M.interval X j) q u v then
    ((bareCoefficient D X e₁ e₂ * rectangleCoeff D key : ℝ) : ℂ) *
      e ((q * (e₁ * u) * (e₂ * v) : ℕ) * α)
  else 0

private theorem meshAtom_support {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ)
    (g : Grid) (p : RangeParams) {X j : ℕ} (hX : 3 ≤ X) (hj : j < M.count X)
    (key : ℕ × ℕ × ℕ) (e₁ e₂ q u v : ℕ)
    (h : frozenTerm X g p key e₁ e₂ (M.interval X j) q u v) :
    outputTest (I X) (q * (e₁ * u) * (e₂ * v) : ℕ) ∧ q.Prime ∧ sr2Z (Y X) p.t ≤ q := by
  let n := q * (e₁ * u) * (e₂ * v)
  obtain ⟨hp, hz, _, hU, hV, hnet, _⟩ := h
  have hU0 := zero_lt_one.trans hU.1
  have hV0 := zero_lt_one.trans hV.1
  have h₁ : 1 < n := hp.one_lt.trans_le ((Nat.le_mul_of_pos_right _ hU0).trans
    (Nat.le_mul_of_pos_right _ hV0))
  have hb := M.bounds X hX ⟨j, hj⟩
  simp only [OutputMesh.interval, dif_pos hj] at hnet
  exact ⟨⟨by exact_mod_cast h₁, hb.1.trans_lt hnet.1, hnet.2.trans hb.2.1⟩, hp, hz⟩

private theorem bareAtom_mesh {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ)
    (g : Grid) (D : Table) (p : RangeParams) {X : ℕ} (hX : 3 ≤ X)
    (e₁ e₂ q u v : ℕ) (h₁ : e₁ ∈ barePrefixes X p) (h₂ : e₂ ∈ barePrefixes X p) (α : ℝ) :
    (if q * (e₁ * u) * (e₂ * v) ≤ Y X then
      bareAtom g D p I M.reference X α q e₁ e₂ u v else 0) =
      ∑ j ∈ range (M.count X), ∑ key ∈ rectangleKeys g, meshAtom M g D p X j key e₁ e₂ q u v α := by
  let n := q * (e₁ * u) * (e₂ * v)
  by_cases h : n ≤ Y X ∧ outputTest (I X) n ∧ q.Prime ∧ sr2Z (Y X) p.t ≤ q
  · obtain ⟨hn, hout, hp, hz⟩ := h
    have hI : (n : ℝ) ∈ Set.Ioc (I X).1 (I X).2 := hout.2
    obtain ⟨j, hj, huniq⟩ := (M.cover X hX n).mp hI
    have hr : M.reference X n = (M.interval X j.val).1 := by
      rw [M.reference_eq hX j hI hj, OutputMesh.interval, dif_pos j.isLt]
    have hmem : j.val ∈ range (M.count X) := mem_range.mpr j.isLt
    rw [sum_eq_single_of_mem j.val hmem]
    · simp only [← show n = q * (e₁ * u) * (e₂ * v) from rfl, if_pos hn, bareAtom,
        hout, hp, hz, (mem_filter.mp h₁).2, (mem_filter.mp h₂).2, and_self, if_true]
      rw [hr, pairedColumn_eq_rectangles, mul_sum, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun key _ => ?_
      have hj' : (n : ℝ) ∈ Set.Ioc (M.interval X j.val).1 (M.interval X j.val).2 := by
        simpa only [OutputMesh.interval, dif_pos j.isLt] using hj
      have he :
          frozenTerm X g p key e₁ e₂ (M.interval X j.val) q u v ↔
            primeTest g key.1 (M.interval X j.val).1 q ∧
              sideTest g key.2.1 (M.interval X j.val).1 (e₁ * u) ∧
              sideTest g key.2.2 (M.interval X j.val).1 (e₂ * v) := by
        simp only [frozenTerm, ← show n = q * (e₁ * u) * (e₂ * v) from rfl, hp, hz, hj', hn,
          true_and, and_true]
      simp only [meshAtom, he]
      split_ifs <;> first | rfl | simp
    · intro i hi hne
      refine sum_eq_zero fun key _ => if_neg (fun hterm => hne ?_)
      have hi' := mem_range.mp hi
      have hi'' : (n : ℝ) ∈ Set.Ioc (M.ends X ⟨i, hi'⟩).1 (M.ends X ⟨i, hi'⟩).2 := by
        simpa only [OutputMesh.interval, dif_pos hi'] using hterm.2.2.2.2.2.1
      exact congrArg Fin.val (huniq ⟨i, hi'⟩ hi'')
  · have hzero : (if n ≤ Y X then bareAtom g D p I M.reference X α q e₁ e₂ u v else 0) = 0 := by
      by_cases hn : n ≤ Y X
      · rw [if_pos hn]
        exact if_neg (fun he => h ⟨hn, he.1, he.2.1, he.2.2.1⟩)
      · exact if_neg hn
    rw [hzero]
    symm
    exact sum_eq_zero fun j hj => sum_eq_zero fun key _ => if_neg fun ht =>
      h ⟨ht.2.2.2.2.2.2, meshAtom_support M g p hX (mem_range.mp hj) key e₁ e₂ q u v ht⟩

private theorem meshAtom_dyadic_support {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ)
    (g : Grid) (D : Table) (p : RangeParams) (X j : ℕ) (key : ℕ × ℕ × ℕ)
    {e₁ e₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (α : ℝ) :
    ∀ q u v, meshAtom M g D p X j key e₁ e₂ q u v α ≠ 0 →
      (e₁ * e₂) * q ∈ Icc 1 (Y X) ∧ u ∈ Icc 1 (Y X) ∧ v ∈ Icc 1 (Y X) := by
  intro q u v h
  have ht : frozenTerm X g p key e₁ e₂ (M.interval X j) q u v := by
    by_contra hn
    exact h (if_neg hn)
  obtain ⟨hp, _, _, hu, hv, _, hn⟩ := ht
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun he => by simp [he, sideTest] at hu)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun he => by simp [he, sideTest] at hv)
  have hl := Nat.mul_pos (Nat.mul_pos h₁ h₂) hp.pos
  have hcap : (e₁ * e₂) * q * u * v ≤ Y X :=
    (show (e₁ * e₂) * q * u * v = q * (e₁ * u) * (e₂ * v) by ac_rfl).trans_le hn
  exact ⟨mem_Icc.mpr ⟨hl,
      ((Nat.le_mul_of_pos_right _ hu0).trans (Nat.le_mul_of_pos_right _ hv0)).trans hcap⟩,
    mem_Icc.mpr ⟨hu0, ((Nat.le_mul_of_pos_left _ hl).trans
      (Nat.le_mul_of_pos_right _ hv0)).trans hcap⟩,
    mem_Icc.mpr ⟨hv0, (Nat.le_mul_of_pos_left _ (Nat.mul_pos hl hu0)).trans hcap⟩⟩

private theorem frozenBox_atoms {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ)
    (hI : SharpSupport I) (g : Grid) (D : Table) (p : RangeParams) {X : ℕ} (hX : 16 ≤ X)
    {i : FrozenIndex} (hi : i ∈ frozenIndexSet M g p X) (α : ℝ) :
    ((|frozenScalar D X i| : ℝ) : ℂ) * boxSum X (frozenBox M g D p X i) α =
      ∑ q ∈ undilatedDyad X (i.1.1.1 * i.1.1.2) i.2.1, ∑ u ∈ dyad X i.2.2.1,
        ∑ v ∈ dyad X i.2.2.2,
          meshAtom M g D p X i.1.2.1 i.1.2.2 i.1.1.1 i.1.1.2 q u v α := by
  have hX3 : 3 ≤ X := by omega
  obtain ⟨hpairs, hlabels⟩ := mem_product.mp (mem_product.mp hi).1
  obtain ⟨he₁, he₂⟩ := mem_product.mp hpairs
  obtain ⟨hj, _⟩ := mem_product.mp hlabels
  have hj' := mem_range.mp hj
  have h₁ := (mem_Icc.mp (mem_filter.mp he₁).1).1
  have h₂ := (mem_Icc.mp (mem_filter.mp he₂).1).1
  have hbase : 1 < (M.interval X i.1.2.1).1 := by
    have h16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
    have hlo := (hI X hX3).1.trans (M.bounds X hX3 ⟨_, hj'⟩).1
    simpa only [OutputMesh.interval, dif_pos hj'] using
      (show 1 < (M.ends X ⟨_, hj'⟩).1 by linarith only [h16, hlo])
  simp only [frozenBox, frozenRectangleBox_sum X g p _ h₁ h₂ _ _ hbase, mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold meshAtom
  split_ifs
  · rw [← mul_assoc, abs_mul_frozenSign, frozenScalar]
  · simp

theorem frozenFourier_eq {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ)
    (hI : SharpSupport I) (g : Grid) (D : Table) (p : RangeParams) :
    sr2Eventually fun X => ∀ α : ℝ, dsWhat (pairedUnstoppedAt g D p I M.reference) X α =
      frozenFourier M g D p X α := by
  refine ⟨16, by omega, fun X hX α => ?_⟩
  have hX3 : 3 ≤ X := by omega
  let S := Icc 1 (Y X)
  let A := barePrefixes X p
  let J := range (M.count X)
  let C := rectangleKeys g
  let side := srSides X
  let raw (q e₁ e₂ u v : ℕ) := if q * (e₁ * u) * (e₂ * v) ≤ Y X then
    bareAtom g D p I M.reference X α q e₁ e₂ u v else 0
  let F (j : ℕ) (key : ℕ × ℕ × ℕ) (e₁ e₂ q u v : ℕ) := meshAtom M g D p X j key e₁ e₂ q u v α
  calc
    _ = ∑ q ∈ S, ∑ e₁ ∈ S, ∑ u ∈ S, ∑ e₂ ∈ S, ∑ v ∈ S, raw q e₁ e₂ u v :=
      pairedUnstoppedAt_factorization g D p I M.reference X α
    _ = ∑ e₁ ∈ S, ∑ e₂ ∈ S, ∑ q ∈ S, ∑ u ∈ S, ∑ v ∈ S, raw q e₁ e₂ u v := by
      rw [sum_comm]
      refine sum_congr rfl fun e₁ _ => ?_
      calc
        _ = ∑ q ∈ S, ∑ e₂ ∈ S, ∑ u ∈ S, ∑ v ∈ S, raw q e₁ e₂ u v :=
          sum_congr rfl fun q _ => sum_comm
        _ = _ := sum_comm
    _ = ∑ e₁ ∈ A, ∑ e₂ ∈ A, ∑ q ∈ S, ∑ u ∈ S, ∑ v ∈ S, raw q e₁ e₂ u v := by
      have hzero {e₁ e₂ : ℕ} (h : ¬barePrefix X p e₁ ∨ ¬barePrefix X p e₂) (q u v : ℕ) :
          raw q e₁ e₂ u v = 0 := by
        rcases h with h | h <;> simp only [raw, bareAtom, h, and_false, false_and, if_false, ite_self]
      change _ = ∑ e₁ ∈ S.filter (barePrefix X p), ∑ e₂ ∈ S.filter (barePrefix X p), _
      rw [sum_filter]
      refine sum_congr rfl fun e₁ _ => ?_
      by_cases h₁ : barePrefix X p e₁
      · rw [if_pos h₁, sum_filter]
        refine sum_congr rfl fun e₂ _ => ?_
        by_cases h₂ : barePrefix X p e₂
        · rw [if_pos h₂]
        · simp only [hzero (Or.inr h₂), if_neg h₂, sum_const_zero]
      · simp only [hzero (Or.inl h₁), if_neg h₁, sum_const_zero]
    _ = ∑ e₁ ∈ A, ∑ e₂ ∈ A, ∑ j ∈ J, ∑ key ∈ C,
        ∑ q ∈ S, ∑ u ∈ S, ∑ v ∈ S, F j key e₁ e₂ q u v := by
      refine sum_congr rfl fun e₁ h₁ => sum_congr rfl fun e₂ h₂ => ?_
      let H (w : ℕ × ℕ × ℕ) (label : ℕ × ℕ × ℕ × ℕ) :=
        F label.1 label.2 e₁ e₂ w.1 w.2.1 w.2.2
      calc
        _ = ∑ q ∈ S, ∑ u ∈ S, ∑ v ∈ S, ∑ j ∈ J, ∑ key ∈ C, F j key e₁ e₂ q u v :=
          sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
            bareAtom_mesh M g D p hX3 e₁ e₂ q u v h₁ h₂ α
        _ = ∑ w ∈ S ×ˢ S ×ˢ S, ∑ label ∈ J ×ˢ C, H w label := by simp only [sum_product]; rfl
        _ = ∑ label ∈ J ×ˢ C, ∑ w ∈ S ×ˢ S ×ˢ S, H w label := sum_comm
        _ = _ := by simp only [sum_product]; rfl
    _ = ∑ i ∈ frozenIndexSet M g p X,
        ∑ q ∈ undilatedDyad X (i.1.1.1 * i.1.1.2) i.2.1, ∑ u ∈ dyad X i.2.2.1,
          ∑ v ∈ dyad X i.2.2.2,
            F i.1.2.1 i.1.2.2 i.1.1.1 i.1.1.2 q u v := by
      simp only [frozenIndexSet, sum_product]
      refine sum_congr rfl fun e₁ h₁ => sum_congr rfl fun e₂ h₂ => ?_
      have h₁' := (mem_Icc.mp (mem_filter.mp h₁).1).1
      have h₂' := (mem_Icc.mp (mem_filter.mp h₂).1).1
      exact sum_congr rfl fun j _ => sum_congr rfl fun key _ =>
        sum_dyadic_triples X (Nat.mul_pos h₁' h₂') (F j key e₁ e₂)
          (meshAtom_dyadic_support M g D p X j key h₁' h₂' α)
    _ = ∑ i ∈ frozenIndices M g p X,
        ∑ q ∈ undilatedDyad X (i.1.1.1 * i.1.1.2) i.2.1, ∑ u ∈ dyad X i.2.2.1,
          ∑ v ∈ dyad X i.2.2.2, F i.1.2.1 i.1.2.2 i.1.1.1 i.1.1.2 q u v := by
      symm
      refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
      exact sum_eq_zero fun q hq => sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
        if_neg fun ht => hnot (mem_filter.mpr ⟨hi, q, hq, u, hu, v, hv, ht⟩)
    _ = _ := by
      exact sum_congr rfl fun i hi => (frozenBox_atoms M hI g D p hX (mem_filter.mp hi).1 α).symm

end

end Goldbach.DS6.Pieces
