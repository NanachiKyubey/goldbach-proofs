import Mathlib

theorem Conjectures.Cuts.Taskd58ba706773339ee2240dc6f : (∀ (x1 x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ) (x5 : Finset (Fin x2)) (x6 : Finset (Fin x3)) (x7 : ℝ), (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → x7 = (0 : ℝ) ∨ x7 = (1 : ℝ) → x4.rank ≤ x1 + (1 : ℕ) → (4 : ℕ) * (x1 + (3 : ℕ)) * Nat.card { x11 : Fin x2 × Fin x3 // x11 ∈ x5.product x6 ∧ x4 x11.1 x11.2 ≠ x7 } ≤ x5.card * x6.card → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x3)), x12 ⊆ x5 ∧ x13 ⊆ x6 ∧ (∀ x14 ∈ x12, ∀ x16 ∈ x13, x4 x14 x16 = x7) ∧ x5.card * x6.card ≤ (4 : ℕ) * (x12.card * x13.card)) := by
  classical
  intro R m n M A B v _hBool _hv hrank hbudget
  by_cases hB0 : B.card = 0
  · refine ⟨∅, ∅, Finset.empty_subset A, Finset.empty_subset B, ?_, ?_⟩
    · intro i hi
      simp at hi
    · simp [hB0]
  have hBpos : 0 < B.card := Nat.pos_of_ne_zero hB0
  let deg : Fin m → ℕ := fun i => (B.filter (fun j => M i j ≠ v)).card
  have hcard_eq : Nat.card { p : Fin m × Fin n // p ∈ A.product B ∧ M p.1 p.2 ≠ v }
      = ((A.product B).filter (fun p => M p.1 p.2 ≠ v)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext p
    simp [Finset.mem_filter]
  have hE_sum : ((A.product B).filter (fun p => M p.1 p.2 ≠ v)).card = ∑ i ∈ A, deg i := by
    rw [Finset.product_eq_sprod, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [deg, Finset.card_filter]
  have hbudget_sum : 4 * (R + 2) * (∑ i ∈ A, deg i) ≤ A.card * B.card := by
    calc
      4 * (R + 2) * (∑ i ∈ A, deg i)
          ≤ 4 * (R + 3) * (∑ i ∈ A, deg i) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (R + 3) * Nat.card { p : Fin m × Fin n // p ∈ A.product B ∧ M p.1 p.2 ≠ v } := by
        rw [← hE_sum, ← hcard_eq]
      _ ≤ A.card * B.card := hbudget
  let V : Matrix (Fin m) (Fin n) ℝ := Matrix.vecMulVec (fun _ => v) (fun _ => 1)
  let M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => v - M i j)
  have hV_rank : V.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hM'_sub : LinearMap.range M'.mulVecLin ≤ LinearMap.range V.mulVecLin ⊔ LinearMap.range M.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hvec : M'.mulVec x = V.mulVec x + M.mulVec (-x) := by
      ext i
      simp [M', V, Matrix.mulVec, dotProduct, sub_eq_add_neg, add_mul, neg_mul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Matrix.vecMulVec]
    change M'.mulVec x ∈ LinearMap.range V.mulVecLin ⊔ LinearMap.range M.mulVecLin
    rw [hvec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨-x, rfl⟩
  have hM'_rank : M'.rank ≤ R + 2 := by
    have hmono : M'.rank ≤ Module.finrank ℝ ↥(LinearMap.range V.mulVecLin ⊔ LinearMap.range M.mulVecLin) :=
      Submodule.finrank_mono hM'_sub
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range V.mulVecLin) (LinearMap.range M.mulVecLin)
    change Module.finrank ℝ ↥(LinearMap.range V.mulVecLin ⊔ LinearMap.range M.mulVecLin)
      + Module.finrank ℝ ↥(LinearMap.range V.mulVecLin ⊓ LinearMap.range M.mulVecLin)
      = V.rank + M.rank at hsup
    omega
  let A₁ : Finset (Fin m) := A.filter (fun i => 2 * (R + 2) * deg i ≤ B.card)
  let A_bad : Finset (Fin m) := A.filter (fun i => B.card < 2 * (R + 2) * deg i)
  have hA_split : A₁.card + A_bad.card = A.card := by
    have hbad_eq : A_bad = A \ A₁ := by
      ext i
      simp only [A₁, A_bad, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      tauto
    rw [hbad_eq, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hA₁_half : A.card ≤ 2 * A₁.card := by
    by_cases hbad0 : A_bad = ∅
    · have hcard0 : A_bad.card = 0 := by simp [hbad0]
      omega
    · have hbad_ne : A_bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad0
      have hlt1 : A_bad.card * B.card < ∑ i ∈ A_bad, 2 * (R + 2) * deg i := by
        calc
          A_bad.card * B.card = ∑ _i ∈ A_bad, B.card := by simp [Finset.sum_const, smul_eq_mul]
          _ < ∑ i ∈ A_bad, 2 * (R + 2) * deg i :=
            Finset.sum_lt_sum_of_nonempty hbad_ne fun i hi => (Finset.mem_filter.mp hi).2
      have hle2 : ∑ i ∈ A_bad, 2 * (R + 2) * deg i ≤ 2 * (R + 2) * ∑ i ∈ A, deg i := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _)
      have hlt2 : 2 * A_bad.card * B.card < A.card * B.card := by
        have h1 : 2 * (A_bad.card * B.card) < 2 * (2 * (R + 2) * ∑ i ∈ A, deg i) :=
          Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt1 hle2) (by omega)
        calc
          2 * A_bad.card * B.card = 2 * (A_bad.card * B.card) := by ring
          _ < 2 * (2 * (R + 2) * ∑ i ∈ A, deg i) := h1
          _ = 4 * (R + 2) * ∑ i ∈ A, deg i := by ring
          _ ≤ A.card * B.card := hbudget_sum
      have hbad_lt : 2 * A_bad.card < A.card := Nat.lt_of_mul_lt_mul_right hlt2
      omega
  let row : Fin m → (Fin n → ℝ) := fun i j => M' i j
  let cands : Finset (Finset (Fin m)) :=
    A₁.powerset.filter (fun S => LinearIndepOn ℝ row (S : Set (Fin m)))
  have hempty : ∅ ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A₁), ?_⟩
    simp [linearIndepOn_empty]
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, hempty⟩
  obtain ⟨hS_pow, hS_li⟩ := Finset.mem_filter.mp hS_mem
  have hS_sub : S ⊆ A₁ := Finset.mem_powerset.mp hS_pow
  let U : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range row)
  have hU_finrank : Module.finrank ℝ U = M'.rank := M'.rank_eq_finrank_span_row.symm
  have hS_card : S.card ≤ R + 2 := by
    have hli_U : LinearIndependent ℝ (fun s : (S : Set (Fin m)) =>
        (⟨row s.1, Submodule.subset_span ⟨s.1, rfl⟩⟩ : U)) :=
      LinearIndependent.of_comp U.subtype hS_li
    have hcard_le := hli_U.fintype_card_le_finrank
    have hcard_eq : Fintype.card (S : Set (Fin m)) = Fintype.card S :=
      Fintype.card_congr (Equiv.refl _)
    rw [hcard_eq, Fintype.card_coe, hU_finrank] at hcard_le
    exact le_trans hcard_le hM'_rank
  have hS_span : ∀ i ∈ A₁, row i ∈ Submodule.span ℝ (row '' (S : Set (Fin m))) := by
    intro i hiA₁
    by_cases hiS : i ∈ S
    · exact Submodule.subset_span ⟨i, hiS, rfl⟩
    · by_contra hnot
      have hli_ins : LinearIndepOn ℝ row ((insert i S : Finset (Fin m)) : Set (Fin m)) := by
        rw [Finset.coe_insert]
        exact hS_li.insert hnot
      have hins_mem : insert i S ∈ cands := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hli_ins⟩
        exact Finset.insert_subset_iff.mpr ⟨hiA₁, hS_sub⟩
      have hcard_ins : (insert i S).card ≤ S.card := hS_max (insert i S) hins_mem
      rw [Finset.card_insert_of_notMem hiS] at hcard_ins
      omega
  let B' : Finset (Fin n) := B.filter (fun j => ∀ s ∈ S, M s j = v)
  have hmono : ∀ i ∈ A₁, ∀ j ∈ B', M i j = v := by
    intro i hiA₁ j hjB'
    have hj_S : ∀ s ∈ S, M s j = v := (Finset.mem_filter.mp hjB').2
    let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) j)
    have hSK : Submodule.span ℝ (row '' (S : Set (Fin m))) ≤ K := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      show row s j = 0
      simp [row, M', hj_S s hs]
    have hiK : row i ∈ K := hSK (hS_span i hiA₁)
    change row i j = 0 at hiK
    simp only [row, M', Matrix.of_apply, sub_eq_zero] at hiK
    exact hiK.symm
  have hB'_half : B.card ≤ 2 * B'.card := by
    have hsdiff_sub : B \ B' ⊆ S.biUnion (fun s => B.filter (fun j => M s j ≠ v)) := by
      intro j hj
      obtain ⟨hjB, hjnot⟩ := Finset.mem_sdiff.mp hj
      have hex : ∃ s ∈ S, M s j ≠ v := by
        by_contra hnone
        push Not at hnone
        exact hjnot (Finset.mem_filter.mpr ⟨hjB, hnone⟩)
      obtain ⟨s, hsS, hsne⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr ⟨hjB, hsne⟩⟩
    have hbadB_le : (B \ B').card ≤ ∑ s ∈ S, deg s :=
      le_trans (Finset.card_le_card hsdiff_sub) Finset.card_biUnion_le
    have hmul_bad : 2 * (R + 2) * (B \ B').card ≤ (R + 2) * B.card := by
      calc
        2 * (R + 2) * (B \ B').card ≤ 2 * (R + 2) * ∑ s ∈ S, deg s :=
          Nat.mul_le_mul_left _ hbadB_le
        _ = ∑ s ∈ S, 2 * (R + 2) * deg s := by rw [Finset.mul_sum]
        _ ≤ ∑ _s ∈ S, B.card := by
          refine Finset.sum_le_sum fun s hs => ?_
          exact (Finset.mem_filter.mp (hS_sub hs)).2
        _ = S.card * B.card := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (R + 2) * B.card := Nat.mul_le_mul_right B.card hS_card
    have hmul_bad' : (R + 2) * (2 * (B \ B').card) ≤ (R + 2) * B.card := by
      linarith
    have h2bad : 2 * (B \ B').card ≤ B.card :=
      Nat.le_of_mul_le_mul_left hmul_bad' (by omega)
    have hB_split : (B \ B').card + B'.card = B.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  refine ⟨A₁, B', Finset.filter_subset _ _, Finset.filter_subset _ _, hmono, ?_⟩
  calc
    A.card * B.card ≤ (2 * A₁.card) * (2 * B'.card) := Nat.mul_le_mul hA₁_half hB'_half
    _ = 4 * (A₁.card * B'.card) := by ring
