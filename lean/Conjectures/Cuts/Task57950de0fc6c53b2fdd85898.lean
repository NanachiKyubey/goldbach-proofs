import Mathlib

namespace Conjectures.Cuts.Task57950de0fc6c53b2fdd85898_aux

open Classical in
/-- Pigeonhole on rows: some row value is taken by many rows. -/
private lemma exists_heavy_row {n : ℕ} {α : Type*} (f : Fin n → α) (hn : 0 < n) :
    ∃ v ∈ Set.range f, n ≤ (Finset.univ.filter (fun i => f i = v)).card * (Set.range f).ncard := by
  classical
  set T : Finset α := Finset.univ.image f with hTdef
  have hT : (T : Set α) = Set.range f := by
    ext y
    simp [hTdef]
  have hTcard : T.card = (Set.range f).ncard := by
    rw [← hT, Set.ncard_coe_finset]
  have hne : T.Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨v, hv_mem, hv⟩ := Finset.exists_max_image T
    (fun v => (Finset.univ.filter (fun i : Fin n => f i = v)).card) hne
  refine ⟨v, ?_, ?_⟩
  · rw [← hT]
    exact Finset.mem_coe.mpr hv_mem
  · have hcard := Finset.card_le_mul_card_image_of_maps_to (f := f)
      (s := (Finset.univ : Finset (Fin n))) (t := T)
      (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a))
      ((Finset.univ.filter (fun i : Fin n => f i = v)).card)
      (fun w hw => hv w hw)
    rw [hTcard] at hcard
    simpa [Finset.card_univ, Fintype.card_fin] using hcard

end Conjectures.Cuts.Task57950de0fc6c53b2fdd85898_aux

theorem Conjectures.Cuts.Task57950de0fc6c53b2fdd85898 :
    ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → (↑(Set.range x3).ncard : ℝ) ≤ Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x3 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  intro x1 x2 x3 hx1 hx2 hb hr _ _ hN
  classical
  open Conjectures.Cuts.Task57950de0fc6c53b2fdd85898_aux in
  obtain ⟨v, hv_mem, hv⟩ := exists_heavy_row (fun i : Fin x1 => x3 i) hx1
  obtain ⟨i0, hi0⟩ := hv_mem
  have hbool : ∀ j : Fin x2, v j = 0 ∨ v j = 1 := by
    intro j
    have heq : x3 i0 j = v j := congrFun hi0 j
    rcases hb i0 j with h | h
    · left
      rw [← heq]
      exact h
    · right
      rw [← heq]
      exact h
  set R : Finset (Fin x1) := Finset.univ.filter (fun i => x3 i = v) with hRdef
  set C0 : Finset (Fin x2) := Finset.univ.filter (fun j => v j = 0) with hC0def
  set C1 : Finset (Fin x2) := Finset.univ.filter (fun j => v j = 1) with hC1def
  have hunion : C0 ∪ C1 = Finset.univ := by
    ext j
    rcases hbool j with h | h <;> simp [hC0def, hC1def, h]
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]
    intro a ha0 ha1
    have h0 : v a = 0 := (Finset.mem_filter.mp ha0).2
    have h1 : v a = 1 := (Finset.mem_filter.mp ha1).2
    rw [h0] at h1
    norm_num at h1
  have hsum : C0.card + C1.card = x2 := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h
    have h' : x2 = C0.card + C1.card := by simpa using h
    omega
  have hpick : ∃ (C : Finset (Fin x2)) (b : ℝ), (b = 0 ∨ b = 1) ∧ (∀ j ∈ C, v j = b) ∧
      x2 ≤ 2 * C.card := by
    rcases le_total C1.card C0.card with h | h
    · refine ⟨C0, 0, Or.inl rfl, fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩
      omega
    · refine ⟨C1, 1, Or.inr rfl, fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩
      omega
  obtain ⟨C, b, hb01, hCmem, hC2⟩ := hpick
  have hgood : ∀ x14 ∈ R.product C, x3 x14.1 x14.2 = b := by
    intro x14 hx14
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hx14
    have h1 : x3 x14.1 = v := (Finset.mem_filter.mp hi).2
    have h2 : v x14.2 = b := hCmem x14.2 hj
    rw [congrFun h1 x14.2, h2]
  refine ⟨R, C, b, hb01, ?_, ?_⟩
  · have hempty : {x14 ∈ R.product C | x3 x14.1 x14.2 ≠ b} = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun x hx => by simp [hgood x hx])
    rw [hempty, Finset.card_empty]
    simp
  · have hrange : Set.range (fun i : Fin x1 => x3 i) = Set.range x3 := rfl
    have hvr : (x1 : ℝ) ≤ (R.card : ℝ) * ((Set.range x3).ncard : ℝ) := by
      rw [← hrange]
      exact_mod_cast hv
    have hx1r : (x1 : ℝ) ≤ (R.card : ℝ) * Real.rpow 2 (300 * (x3.rank : ℝ).rpow (49999 / 100000)) :=
      hvr.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
    have hx2r : (x2 : ℝ) ≤ 2 * (C.card : ℝ) := by exact_mod_cast hC2
    have hr1 : (1 : ℝ) ≤ (x3.rank : ℝ) := by exact_mod_cast hr
    have hp : (1 : ℝ) ≤ (x3.rank : ℝ).rpow (49999 / 100000) :=
      Real.one_le_rpow hr1 (by norm_num)
    have hA0 : (0 : ℝ) ≤ Real.rpow 2 (300 * (x3.rank : ℝ).rpow (49999 / 100000)) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have hrew : Real.rpow (2 : ℝ) (1 + 300 * (x3.rank : ℝ).rpow (49999 / 100000)) =
        2 * Real.rpow 2 (300 * (x3.rank : ℝ).rpow (49999 / 100000)) := by
      have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1
        (300 * (x3.rank : ℝ).rpow (49999 / 100000))
      simpa using h
    have h2A : 2 * Real.rpow 2 (300 * (x3.rank : ℝ).rpow (49999 / 100000)) ≤
        Real.rpow 2 (301 * (x3.rank : ℝ).rpow (49999 / 100000)) := by
      rw [← hrew]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith
    calc (x1 : ℝ) * (x2 : ℝ)
        ≤ ((R.card : ℝ) * Real.rpow 2 (300 * (x3.rank : ℝ).rpow (49999 / 100000))) *
            (2 * (C.card : ℝ)) :=
          mul_le_mul hx1r hx2r (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA0)
      _ = (R.card : ℝ) * (C.card : ℝ) *
            (2 * Real.rpow 2 (300 * (x3.rank : ℝ).rpow (49999 / 100000))) := by ring
      _ ≤ (R.card : ℝ) * (C.card : ℝ) *
            Real.rpow 2 (301 * (x3.rank : ℝ).rpow (49999 / 100000)) :=
          mul_le_mul_of_nonneg_left h2A (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
