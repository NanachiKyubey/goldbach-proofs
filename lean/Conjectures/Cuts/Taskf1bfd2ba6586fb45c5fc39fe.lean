import Mathlib

namespace Conjectures.Cuts.Taskf1bfd2ba6586fb45c5fc39fe_aux

/-- A column of a Boolean matrix is encoded by the finset of rows where it is `1`.
Adapted from Conjectures.Cuts.Task666f92d1a54e7e13c77b107b. -/
private noncomputable def rowSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => A i j = 1)

/-- A pigeonhole step: some column pattern is taken by at least `m / 2 ^ n` columns.
Adapted from Conjectures.Cuts.Task8f8f8a5150e5def44c1ecf86. -/
private lemma exists_heavy_pattern {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (hm : 0 < m) :
    ∃ v : Finset (Fin n), m ≤
      (Finset.univ.filter (fun j : Fin m => rowSet A j = v)).card * 2 ^ n := by
  classical
  have hne : (Finset.univ : Finset (Finset (Fin n))).Nonempty :=
    ⟨rowSet A ⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun v => (Finset.univ.filter (fun j : Fin m => rowSet A j = v)).card) hne
  refine ⟨v, ?_⟩
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (f := rowSet A) (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Finset (Fin n))))
    (fun _ _ => Finset.mem_univ _)
    ((Finset.univ.filter (fun j : Fin m => rowSet A j = v)).card)
    (fun b _ => hv b (Finset.mem_univ b))
  simpa [Finset.card_univ, Fintype.card_finset] using hcard

/-- The size of the monochromatic rectangle is large enough.
Adapted from Conjectures.Cuts.Task654281cec338342933bea601. -/
private lemma size_bound {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (hn2000 : n ≤ 2000)
    (hr : 1 ≤ A.rank) (c : ℕ) (R : Finset (Fin n)) (hcardR : (n : ℝ) / 2 ≤ (R.card : ℝ))
    (hcardC : (m : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ n) :
    (n : ℝ) * (m : ℝ) ≤ (R.card : ℝ) * (c : ℝ) *
      Real.rpow (2 : ℝ) (2002 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  have hstep : (n : ℝ) * (m : ℝ) ≤ ((R.card : ℝ) * (c : ℝ)) * (2 : ℝ) ^ (n + 1) := by
    calc (n : ℝ) * (m : ℝ) ≤ (2 * (R.card : ℝ)) * (m : ℝ) := by nlinarith
      _ ≤ (2 * (R.card : ℝ)) * ((c : ℝ) * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hcardC (by positivity)
      _ = ((R.card : ℝ) * (c : ℝ)) * (2 : ℝ) ^ (n + 1) := by ring
  have hpow : (2 : ℝ) ^ (n + 1) ≤
      Real.rpow (2 : ℝ) (2002 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hr1 : (1 : ℝ) ≤ (A.rank : ℝ) := by exact_mod_cast hr
    have hp : (1 : ℝ) ≤ (A.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      Real.one_le_rpow hr1 (by norm_num)
    have h2002 : (2002 : ℝ) ≤ 2002 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2002)
      linarith
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2002 := by exact_mod_cast (by omega : n + 1 ≤ 2002)
    exact hn1.trans h2002
  calc (n : ℝ) * (m : ℝ) ≤ ((R.card : ℝ) * (c : ℝ)) * (2 : ℝ) ^ (n + 1) := hstep
    _ ≤ ((R.card : ℝ) * (c : ℝ)) *
        Real.rpow (2 : ℝ) (2002 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)

end Conjectures.Cuts.Taskf1bfd2ba6586fb45c5fc39fe_aux

theorem Conjectures.Cuts.Taskf1bfd2ba6586fb45c5fc39fe :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → x2 ≤ (2000 : ℕ) → (0 : ℕ) < x3 → (∀ (x9 : Fin x2) (x10 : Fin x3), x4 x9 x10 = (0 : ℝ) ∨ x4 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x4 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1 := by
  refine ⟨2002, by norm_num, ?_⟩
  intro n m A hn _ hn2000 hm hb hr
  classical
  open Conjectures.Cuts.Taskf1bfd2ba6586fb45c5fc39fe_aux in
  obtain ⟨v, hv⟩ := exists_heavy_pattern A hm
  set C : Finset (Fin m) := Finset.univ.filter (fun j => rowSet A j = v)
  have hcardC : (m : ℝ) ≤ (C.card : ℝ) * (2 : ℝ) ^ n := by
    have h : m ≤ C.card * 2 ^ n := hv
    exact_mod_cast h
  have hmono1 : ∀ i ∈ v, ∀ j ∈ C, A i j = 1 := by
    intro i hi j hj
    have hRj : rowSet A j = v := (Finset.mem_filter.mp hj).2
    have hmem : i ∈ rowSet A j := by rw [hRj]; exact hi
    exact (Finset.mem_filter.mp hmem).2
  have hmono0 : ∀ i ∈ Finset.univ \ v, ∀ j ∈ C, A i j = 0 := by
    intro i hi j hj
    have hRj : rowSet A j = v := (Finset.mem_filter.mp hj).2
    have hnot1 : A i j ≠ 1 := by
      intro h1
      have hmem : i ∈ rowSet A j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [hRj] at hmem
      exact (Finset.mem_sdiff.mp hi).2 hmem
    rcases hb i j with h0 | h1
    · exact h0
    · exact absurd h1 hnot1
  have hempty : ∀ (R : Finset (Fin n)) (b : ℝ),
      (∀ i ∈ R, ∀ j ∈ C, A i j = b) →
      {x14 ∈ R.product C | A x14.1 x14.2 ≠ b} = ∅ := by
    intro R b hmono
    refine Finset.filter_eq_empty_iff.mpr ?_
    intro x hx
    have hx' := Finset.mem_product.mp hx
    have h := hmono x.1 hx'.1 x.2 hx'.2
    simp [h]
  by_cases hbig : (n : ℝ) / 2 ≤ (v.card : ℝ)
  · refine ⟨v, C, 1, Or.inr rfl, ?_, ?_, by norm_num⟩
    · rw [hempty v 1 hmono1, Finset.card_empty]
      simp
    · exact size_bound A hn2000 hr C.card v hbig hcardC
  · refine ⟨Finset.univ \ v, C, 0, Or.inl rfl, ?_, ?_, by norm_num⟩
    · rw [hempty (Finset.univ \ v) 0 hmono0, Finset.card_empty]
      simp
    · have hvsub : v.card ≤ n := by
        calc v.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ v)
          _ = n := by simp
      have hsd : (Finset.univ \ v).card = n - v.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ v), Finset.card_univ, Fintype.card_fin]
      have hcardR : (n : ℝ) / 2 ≤ ((Finset.univ \ v).card : ℝ) := by
        rw [hsd, Nat.cast_sub hvsub]
        nlinarith
      exact size_bound A hn2000 hr C.card (Finset.univ \ v) hcardR hcardC
