import Mathlib

namespace Conjectures.Cuts.Task8f8f8a5150e5def44c1ecf86_aux

/-- A column of a Boolean matrix is encoded by the finset of rows where it is `1`. -/
private noncomputable def rowSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => A i j = 1)

/-- A pigeonhole step: some column pattern is taken by at least `m / 2 ^ n` columns. -/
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

/-- The size of the monochromatic rectangle is large enough. -/
private lemma size_bound {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (hn : 0 < n) (hn1000 : n ≤ 1000)
    (hr : 1 ≤ A.rank) (c : ℕ) (x10 : Finset (Fin n)) (hcard10 : (n : ℝ) / 2 ≤ (x10.card : ℝ))
    (hcard11 : (m : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ n) :
    (n : ℝ) * (m : ℝ) ≤ (x10.card : ℝ) * (c : ℝ) *
      Real.rpow (2 : ℝ) (1001 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  have h10 : (0 : ℝ) ≤ (x10.card : ℝ) := Nat.cast_nonneg _
  have hstep : (n : ℝ) * (m : ℝ) ≤ ((x10.card : ℝ) * (c : ℝ)) * (2 : ℝ) ^ (n + 1) := by
    calc (n : ℝ) * (m : ℝ) ≤ (2 * (x10.card : ℝ)) * (m : ℝ) := by nlinarith
      _ ≤ (2 * (x10.card : ℝ)) * ((c : ℝ) * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hcard11 (by positivity)
      _ = ((x10.card : ℝ) * (c : ℝ)) * (2 : ℝ) ^ (n + 1) := by ring
  have hpow : (2 : ℝ) ^ (n + 1) ≤
      Real.rpow (2 : ℝ) (1001 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hr1 : (1 : ℝ) ≤ (A.rank : ℝ) := by exact_mod_cast hr
    have hp : (1 : ℝ) ≤ (A.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      Real.one_le_rpow hr1 (by norm_num)
    have h1001 : (1001 : ℝ) ≤ 1001 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1001)
      linarith
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 1001 := by exact_mod_cast (by omega : n + 1 ≤ 1001)
    exact hn1.trans h1001
  calc (n : ℝ) * (m : ℝ) ≤ ((x10.card : ℝ) * (c : ℝ)) * (2 : ℝ) ^ (n + 1) := hstep
    _ ≤ ((x10.card : ℝ) * (c : ℝ)) *
        Real.rpow (2 : ℝ) (1001 * ((A.rank : ℝ).rpow (49999 / 100000 : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)

end Conjectures.Cuts.Task8f8f8a5150e5def44c1ecf86_aux

theorem Conjectures.Cuts.Task8f8f8a5150e5def44c1ecf86 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → x2 ≤ (1000 : ℕ) → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  refine ⟨1001, by norm_num, ?_⟩
  intro n m A hn hn1000 hm hb hr
  classical
  open Conjectures.Cuts.Task8f8f8a5150e5def44c1ecf86_aux in
  obtain ⟨v, hv⟩ := exists_heavy_pattern A hm
  set x11 : Finset (Fin m) := Finset.univ.filter (fun j => rowSet A j = v)
  have hcard11 : (m : ℝ) ≤ (x11.card : ℝ) * (2 : ℝ) ^ n := by
    have : m ≤ x11.card * 2 ^ n := hv
    exact_mod_cast this
  by_cases hbig : (n : ℝ) / 2 ≤ (v.card : ℝ)
  · refine ⟨v, x11, 1, Or.inr rfl, ?_, ?_⟩
    · have hbad : {x13 ∈ v.product x11 | A x13.1 x13.2 ≠ (1 : ℝ)} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp1
        have hRj : rowSet A p.2 = v := (Finset.mem_filter.mp hj).2
        have h1 : A p.1 p.2 = 1 := by
          have : p.1 ∈ rowSet A p.2 := by rw [hRj]; exact hi
          exact (Finset.mem_filter.mp this).2
        exact hp2 h1
      rw [hbad, Finset.card_empty]
      simp
    · exact size_bound A hn hn1000 hr x11.card v hbig hcard11
  · refine ⟨Finset.univ \ v, x11, 0, Or.inl rfl, ?_, ?_⟩
    · have hbad : {x13 ∈ (Finset.univ \ v).product x11 | A x13.1 x13.2 ≠ (0 : ℝ)} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp1
        have hRj : rowSet A p.2 = v := (Finset.mem_filter.mp hj).2
        have hnot1 : A p.1 p.2 ≠ 1 := by
          intro h1
          have : p.1 ∈ rowSet A p.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          rw [hRj] at this
          exact (Finset.mem_sdiff.mp hi).2 this
        rcases hb p.1 p.2 with h0 | h1
        · exact hp2 h0
        · exact absurd h1 hnot1
      rw [hbad, Finset.card_empty]
      simp
    · have hvsub : v.card ≤ n := by
        calc v.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ v)
          _ = n := by simp
      have hsd : (Finset.univ \ v).card = n - v.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ v), Finset.card_univ, Fintype.card_fin]
      have hcard10 : (n : ℝ) / 2 ≤ ((Finset.univ \ v).card : ℝ) := by
        rw [hsd, Nat.cast_sub hvsub]
        nlinarith
      exact size_bound A hn hn1000 hr x11.card (Finset.univ \ v) hcard10 hcard11
