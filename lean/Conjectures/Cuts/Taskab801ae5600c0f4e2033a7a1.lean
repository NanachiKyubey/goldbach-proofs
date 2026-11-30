import Mathlib

namespace Conjectures.Cuts.Taskab801ae5600c0f4e2033a7a1_aux

/-- In a column of a 0/1 matrix, one of the two value classes holds at least half the rows.
Adapted from the accepted proofs of L-log-rank-cut-8bb3169921dcdbec7336f5cf and
L-log-rank-cut-8749c018722085a6b3c5c6e5. -/
private lemma majority {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ (R : Finset ι) (b : ℝ), (b = 0 ∨ b = 1) ∧ (∀ i ∈ R, f i = b) ∧ Fintype.card ι ≤ 2 * R.card := by
  classical
  set s : Finset ι := Finset.univ.filter (fun i => f i = 1) with hs
  set t : Finset ι := Finset.univ.filter (fun i => ¬ f i = 1) with ht
  have hsum : s.card + t.card = Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i => f i = 1)
    simpa [hs, ht] using h
  have htz : ∀ i ∈ t, f i = 0 := by
    intro i hi
    have hni : ¬ f i = 1 := (Finset.mem_filter.mp hi).2
    rcases hf i with h0 | h1
    · exact h0
    · exact absurd h1 hni
  rcases le_total (Fintype.card ι) (2 * s.card) with h | h
  · refine ⟨s, 1, Or.inr rfl, ?_, h⟩
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  · refine ⟨t, 0, Or.inl rfl, htz, ?_⟩
    omega

/-- If a set of columns spans the column space, two rows agreeing on those columns agree
everywhere. -/
private lemma agree_of_agree_on {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {κ : Type*} [Fintype κ] (a : κ → n)
    (hspan : Submodule.span ℝ (Set.range (A.col ∘ a)) = Submodule.span ℝ (Set.range A.col))
    {i i' : m} (h : ∀ k, A i (a k) = A i' (a k)) (j : n) : A i j = A i' j := by
  have hmem : A.col j ∈ Submodule.span ℝ (Set.range (A.col ∘ a)) := by
    rw [hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have h1 : A i j = ∑ k, c k * A i (a k) := by
    have hcon := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Matrix.col_apply] at hcon
    exact hcon.symm
  have h2 : A i' j = ∑ k, c k * A i' (a k) := by
    have hcon := congrFun hc i'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Matrix.col_apply] at hcon
    exact hcon.symm
  rw [h1, h2]
  exact Finset.sum_congr rfl (fun k _ => by rw [h k])

end Conjectures.Cuts.Taskab801ae5600c0f4e2033a7a1_aux

/-- General monochromatic rectangle at cost `2 ^ (rank + 1)`: on a nonempty restriction, the
rows are grouped by their pattern on a set of basis columns (of size the rank), and inside the
largest class a majority of columns has one colour. -/
theorem Conjectures.Cuts.Taskab801ae5600c0f4e2033a7a1 :
    ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (∀ (x4 : Fin x1) (x5 : Fin x2), x3 x4 x5 = (0 : ℝ) ∨ x3 x4 x5 = (1 : ℝ)) → ∀ (x5 : Finset (Fin x1)) (x6 : Finset (Fin x2)), x5.Nonempty → x6.Nonempty → ∃ (x9 : Finset (Fin x1)) (x10 : Finset (Fin x2)) (x11 : ℝ), x9 ⊆ x5 ∧ x10 ⊆ x6 ∧ (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧ (∀ x12 ∈ x9, ∀ x14 ∈ x10, x3 x12 x14 = x11) ∧ ↑x5.card * ↑x6.card ≤ ↑x9.card * ↑x10.card * (2 : ℝ) ^ ((x3.submatrix (fun (x12 : ↥x5) => ↑x12) fun (x12 : ↥x6) => ↑x12).rank + (1 : ℕ)) := by
  intro x1 x2 x3 hb x5 x6 hx5 hx6
  classical
  open Conjectures.Cuts.Taskab801ae5600c0f4e2033a7a1_aux in
  set A : Matrix ↥x5 ↥x6 ℝ :=
    x3.submatrix (fun (i : ↥x5) => i.val) (fun (j : ↥x6) => j.val)
  have hA : ∀ (i : ↥x5) (j : ↥x6), A i j = 0 ∨ A i j = 1 := by
    intro i j
    exact hb i.val j.val
  -- basis columns of the restriction
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcardκ : Fintype.card κ = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  have : Nonempty ↥x5 := hx5.coe_sort
  have : Nonempty ↥x6 := hx6.coe_sort
  -- patterns of the rows on the basis columns
  set g : ↥x5 → (κ → Bool) := fun i k => decide (A i (a k) = 1)
  set s : Finset ↥x5 := Finset.univ
  set T : Finset (κ → Bool) := s.image g
  have hsne : s.Nonempty := Finset.univ_nonempty
  have hTne : T.Nonempty := hsne.image g
  obtain ⟨p, hpT, hmax⟩ :=
    Finset.exists_max_image T (fun q => (s.filter (fun i => g i = q)).card) hTne
  set R' : Finset ↥x5 := s.filter (fun i => g i = p)
  have hsum : s.card = ∑ q ∈ T, (s.filter (fun i => g i = q)).card :=
    Finset.card_eq_sum_card_image g s
  have hle : ∑ q ∈ T, (s.filter (fun i => g i = q)).card ≤ T.card * R'.card := by
    calc ∑ q ∈ T, (s.filter (fun i => g i = q)).card
        ≤ ∑ q ∈ T, R'.card := Finset.sum_le_sum (fun q hq => hmax q hq)
      _ = T.card * R'.card := by simp
  have hcardT : T.card ≤ 2 ^ Fintype.card κ := by
    calc T.card ≤ (Finset.univ : Finset (κ → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ Fintype.card κ := by simp
  have hscard : s.card = x5.card := by simp [s]
  have hR'card : x5.card ≤ 2 ^ A.rank * R'.card := by
    have hthis : s.card ≤ T.card * R'.card := by rw [hsum]; exact hle
    calc x5.card = s.card := hscard.symm
      _ ≤ T.card * R'.card := hthis
      _ ≤ 2 ^ Fintype.card κ * R'.card := Nat.mul_le_mul_right _ hcardT
      _ = 2 ^ A.rank * R'.card := by rw [hcardκ]
  have hR'ne : R'.Nonempty := by
    obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hpT
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hip⟩⟩
  -- rows of `R'` agree on every column
  have hagree : ∀ i ∈ R', ∀ i' ∈ R', ∀ j, A i j = A i' j := by
    intro i hi i' hi' j
    have hgi : g i = p := (Finset.mem_filter.mp hi).2
    have hgi' : g i' = p := (Finset.mem_filter.mp hi').2
    have hgk : ∀ k, A i (a k) = A i' (a k) := by
      intro k
      have hd : decide (A i (a k) = 1) = decide (A i' (a k) = 1) := congrFun (hgi.trans hgi'.symm) k
      rcases hA i (a k) with h0 | h1 <;> rcases hA i' (a k) with h0' | h1'
      · rw [h0, h0']
      · rw [h0, h1'] at hd; simp at hd
      · rw [h1, h0'] at hd; simp at hd
      · rw [h1, h1']
    exact agree_of_agree_on A a hspan hgk j
  obtain ⟨i0, hi0⟩ := hR'ne
  -- majority colour over the columns
  obtain ⟨C', b, hb01, hC', hC'card⟩ := majority (fun j : ↥x6 => A i0 j) (fun j => hA i0 j)
  refine ⟨R'.image (fun i : ↥x5 => i.val), C'.image (fun j : ↥x6 => j.val), b, ?_, ?_,
    hb01, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact i.property
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact j.property
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have h1 : A i j = A i0 j := hagree i hi i0 hi0 j
    have h2 : A i0 j = b := hC' j hj
    simpa [A] using h1.trans h2
  · have hRcard : (R'.image (fun i : ↥x5 => i.val)).card = R'.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hCcard : (C'.image (fun j : ↥x6 => j.val)).card = C'.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hC'card2 : x6.card ≤ 2 * C'.card := by simpa using hC'card
    have h1 : (x5.card : ℝ) ≤ (2 : ℝ) ^ A.rank * (R'.card : ℝ) := by exact_mod_cast hR'card
    have h2 : (x6.card : ℝ) ≤ 2 * (C'.card : ℝ) := by exact_mod_cast hC'card2
    have h3 : (x5.card : ℝ) * (x6.card : ℝ) ≤
        ((2 : ℝ) ^ A.rank * (R'.card : ℝ)) * (2 * (C'.card : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [hRcard, hCcard]
    have h4 : (2 : ℝ) ^ (A.rank + 1) = (2 : ℝ) ^ A.rank * 2 := by ring
    rw [h4]
    linarith [h3]
