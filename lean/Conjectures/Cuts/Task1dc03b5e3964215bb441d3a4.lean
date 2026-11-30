import Mathlib

private def tupleCount (j b : ℕ) : ℕ :=
  ∑ f : Fin j → Fin 4, if ∑ i, 2 ^ (f i : ℕ) < b then 1 else 0

private theorem tupleCount_zero (b : ℕ) :
    tupleCount 0 b = if 0 < b then 1 else 0 := by
  simp [tupleCount]

private theorem tupleCount_succ (j b : ℕ) :
    tupleCount (j + 1) b = tupleCount j (b - 1) + tupleCount j (b - 2) +
      tupleCount j (b - 4) + tupleCount j (b - 8) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (j + 1) => Fin 4)
  let indicator (f : Fin (j + 1) → Fin 4) : ℕ :=
    if ∑ i, 2 ^ (f i : ℕ) < b then 1 else 0
  change (∑ f, indicator f) = _
  calc
    _ = ∑ z : Fin 4 × (Fin j → Fin 4), indicator (e z) := (e.sum_comp indicator).symm
    _ = ∑ a : Fin 4, tupleCount j (b - 2 ^ (a : ℕ)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a ha
      unfold tupleCount
      apply Finset.sum_congr rfl
      intro g hg
      change (if ∑ i, 2 ^ (Fin.cons (α := fun _ : Fin (j+1) => Fin 4) a g i).val < b then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h : 2 ^ (a : ℕ) + (∑ i, 2 ^ (g i : ℕ)) < b ↔
          (∑ i, 2 ^ (g i : ℕ)) < b - 2 ^ (a : ℕ) := by omega
      by_cases hgood : (∑ i, 2 ^ (g i : ℕ)) < b - 2 ^ (a : ℕ)
      · simp [hgood, h.mpr hgood]
      · simp [hgood, mt h.mp hgood]
    _ = _ := by norm_num [Fin.sum_univ_four]

private theorem tupleCount_tail (j : ℕ) (hj : 12 ≤ j) : tupleCount j 12 = 0 := by
  classical
  unfold tupleCount
  apply Finset.sum_eq_zero
  intro f hf
  have h : j ≤ ∑ i, 2 ^ (f i : ℕ) := by
    calc
      j = ∑ _ : Fin j, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => Nat.one_le_two_pow
  exact ite_eq_right (by omega)

private def boundedWordCount : ℕ → ℕ → ℕ
  | 0, b => if 0 < b then 1 else 0
  | j + 1, b =>
    if b = 0 then 0 else
      boundedWordCount j (b - 1) + boundedWordCount j (b - 2) +
        boundedWordCount j (b - 4) + boundedWordCount j (b - 8)

private theorem finiteBadCounts (T : ℕ → ℕ → ℕ)
    (hz : ∀ b, T 0 b = if 0 < b then 1 else 0)
    (hs : ∀ j b, T (j+1) b =
      T j (b-1) + T j (b-2) + T j (b-4) + T j (b-8)) :
    ∀ j, j ≤ 12 →
      T j 12 = ([1,4,13,35,70,117,159,148,101,46,11,1,0] : List ℕ).getD j 0 := by
  have hzero (j : ℕ) : T j 0 = 0 := by
    induction j with
    | zero => simpa using hz 0
    | succ j ih => simp [hs, ih]
  have hcount (j : ℕ) : ∀ b, T j b = boundedWordCount j b := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      intro b
      by_cases hb : b = 0
      · subst b
        exact hzero (j+1)
      · rw [hs j b, boundedWordCount, ite_eq_right hb, ih (b-1), ih (b-2), ih (b-4), ih (b-8)]
  intro j hj
  rw [hcount j 12]
  interval_cases j <;> decide +kernel

theorem Conjectures.Cuts.Task1dc03b5e3964215bb441d3a4 : (∀ (x1 : ℕ), (∑ x2 : Fin x1 → Fin (4 : ℕ), if ∑ x3 : Fin x1, (2 : ℕ) ^ (↑(x2 x3) : ℕ) < (12 : ℕ) then (1 : ℕ) else (0 : ℕ)) = (fun (x2 : ℕ) => [(1 : ℕ), (4 : ℕ), (13 : ℕ), (35 : ℕ), (70 : ℕ), (117 : ℕ), (159 : ℕ), (148 : ℕ), (101 : ℕ), (46 : ℕ), (11 : ℕ), (1 : ℕ), (0 : ℕ)].getD x2 (0 : ℕ)) x1) := by
  intro j
  change tupleCount j 12 = _
  by_cases hj : j ≤ 12
  · exact finiteBadCounts tupleCount tupleCount_zero tupleCount_succ j hj
  · rw [tupleCount_tail j (by omega)]
    have ht : j = (j - 13) + 13 := by omega
    rw [ht]
    rfl
