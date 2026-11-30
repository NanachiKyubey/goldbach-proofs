import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

private def taskHasWalk (G : Fin 17 → Fin 17 → Prop) : ℕ → Fin 17 → Prop
  | 0, _ => True
  | k + 1, x => ∃ y, G x y ∧ taskHasWalk G k y

private theorem task_exists_walk4_of_cover (GX GY : Fin 17 → Fin 17 → Prop)
    (hcov : ∀ u v : Fin 17, u ≠ v → GX u v ∨ GX v u ∨ GY u v ∨ GY v u) :
    (∃ x, taskHasWalk GX 4 x) ∨ (∃ x, taskHasWalk GY 4 x) := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨hX, hY⟩ := hnone
  let lvl : (Fin 17 → Fin 17 → Prop) → Fin 17 → Fin 4 := fun G x =>
    if taskHasWalk G 3 x then 3
    else if taskHasWalk G 2 x then 2
    else if taskHasWalk G 1 x then 1
    else 0
  have hlvl_ne : ∀ (G : Fin 17 → Fin 17 → Prop), (∀ z, ¬ taskHasWalk G 4 z) →
      ∀ {u v : Fin 17}, G u v → lvl G u ≠ lvl G v := by
    intro G hG4 u v huv
    have hw1 : taskHasWalk G 1 u := ⟨v, huv, trivial⟩
    by_cases h3 : taskHasWalk G 3 v
    · exact absurd ⟨v, huv, h3⟩ (hG4 u)
    · by_cases h2 : taskHasWalk G 2 v
      · have h3u : taskHasWalk G 3 u := ⟨v, huv, h2⟩
        simp only [lvl, if_pos h3u, if_neg h3, if_pos h2]
        decide
      · by_cases h1 : taskHasWalk G 1 v
        · have h2u : taskHasWalk G 2 u := ⟨v, huv, h1⟩
          by_cases h3u : taskHasWalk G 3 u
          · simp only [lvl, if_pos h3u, if_neg h3, if_neg h2, if_pos h1]
            decide
          · simp only [lvl, if_neg h3u, if_pos h2u, if_neg h3, if_neg h2, if_pos h1]
            decide
        · by_cases h3u : taskHasWalk G 3 u
          · simp only [lvl, if_pos h3u, if_neg h3, if_neg h2, if_neg h1]
            decide
          · by_cases h2u : taskHasWalk G 2 u
            · simp only [lvl, if_neg h3u, if_pos h2u, if_neg h3, if_neg h2, if_neg h1]
              decide
            · simp only [lvl, if_neg h3u, if_neg h2u, if_pos hw1, if_neg h3, if_neg h2, if_neg h1]
              decide
  have hcard : Fintype.card (Fin 4 × Fin 4) < Fintype.card (Fin 17) := by
    simp
  obtain ⟨u, v, huv_ne, hpair⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin 17 => (lvl GX x, lvl GY x)) hcard
  obtain ⟨hx_eq, hy_eq⟩ := Prod.ext_iff.mp hpair
  rcases hcov u v huv_ne with h | h | h | h
  · exact hlvl_ne GX hX h hx_eq
  · exact hlvl_ne GX hX h hx_eq.symm
  · exact hlvl_ne GY hY h hy_eq
  · exact hlvl_ne GY hY h hy_eq.symm

private def taskESingle (s t : Fin 17) : Fin 17 → Fin 17 → ℝ :=
  fun i j => if i = s ∧ j = t then 1 else 0

private theorem task_eSingle_nonneg (s t i j : Fin 17) : 0 ≤ taskESingle s t i j := by
  dsimp only [taskESingle]
  split_ifs <;> norm_num

private theorem task_eSingle_div (s t i : Fin 17) (f : Fin 17 → Fin 17 → ℝ) :
    (∑ j : Fin 17, taskESingle s t i j * f i j) -
      (∑ j : Fin 17, taskESingle s t j i * f j i) =
      (if i = s then f s t else 0) - (if i = t then f s t else 0) := by
  congr 1
  · by_cases his : i = s
    · subst his
      rw [Finset.sum_eq_single t]
      · simp [taskESingle]
      · intro j _ hjt
        simp [taskESingle, hjt]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    · rw [Finset.sum_eq_zero]
      · simp [his]
      · intro j _
        simp [taskESingle, his]
  · by_cases hit : i = t
    · subst hit
      rw [Finset.sum_eq_single s]
      · simp [taskESingle]
      · intro j _ hjs
        simp [taskESingle, hjs]
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    · rw [Finset.sum_eq_zero]
      · simp [hit]
      · intro j _
        simp [taskESingle, hit]

private theorem task_eSingle_obj (s t : Fin 17) (W : Fin 17 → Fin 17 → ℝ) :
    ∑ i : Fin 17, ∑ j : Fin 17, taskESingle s t i j * W i j = W s t := by
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp [taskESingle]
    · intro j _ hjt
      simp [taskESingle, hjt]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  · intro i _ his
    rw [Finset.sum_eq_zero]
    intro j _
    simp [taskESingle, his]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private theorem task_div4 (f1 f2 f3 f4 : Fin 17 → Fin 17 → ℝ) (g : Fin 17 → Fin 17 → ℝ)
    (i : Fin 17) :
    (∑ j : Fin 17, (f1 i j + f2 i j + f3 i j + f4 i j) * g i j) -
      (∑ j : Fin 17, (f1 j i + f2 j i + f3 j i + f4 j i) * g j i) =
      ((∑ j : Fin 17, f1 i j * g i j) - (∑ j : Fin 17, f1 j i * g j i)) +
      ((∑ j : Fin 17, f2 i j * g i j) - (∑ j : Fin 17, f2 j i * g j i)) +
      ((∑ j : Fin 17, f3 i j * g i j) - (∑ j : Fin 17, f3 j i * g j i)) +
      ((∑ j : Fin 17, f4 i j * g i j) - (∑ j : Fin 17, f4 j i * g j i)) := by
  simp only [add_mul, Finset.sum_add_distrib]
  ring

private theorem task_obj4 (f1 f2 f3 f4 : Fin 17 → Fin 17 → ℝ) (W : Fin 17 → Fin 17 → ℝ) :
    ∑ i : Fin 17, ∑ j : Fin 17, (f1 i j + f2 i j + f3 i j + f4 i j) * W i j =
      (∑ i : Fin 17, ∑ j : Fin 17, f1 i j * W i j) +
      (∑ i : Fin 17, ∑ j : Fin 17, f2 i j * W i j) +
      (∑ i : Fin 17, ∑ j : Fin 17, f3 i j * W i j) +
      (∑ i : Fin 17, ∑ j : Fin 17, f4 i j * W i j) := by
  simp only [add_mul, Finset.sum_add_distrib]

theorem Conjectures.Cuts.Task7b0f7fb8720c101c175accc7 : (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 : Fin (17 : ℕ) → ℝ) (x5 x6 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → x1 (x3 x8) (x4 x8) (x3 x9) (x4 x9) (x5 x8 x9) (x6 x8 x9)) → (∀ (x9 : Fin (17 : ℕ)), x5 x9 x9 = (0 : ℝ) ∧ x6 x9 x9 = (0 : ℝ)) → (∀ (x10 : Fin (17 : ℕ)), x4 x10 = (0 : ℝ)) → ∃ (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → ℝ) (x15 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x16 : Fin (17 : ℕ)), (0 : ℝ) ≤ x11 x16 ∧ (0 : ℝ) ≤ x12 x16 ∧ (0 : ℝ) ≤ x13 x16 ∧ (0 : ℝ) ≤ x14 x16) ∧ (∀ (x16 x17 : Fin (17 : ℕ)), (0 : ℝ) ≤ x15 x16 x17) ∧ (∀ (x16 : Fin (17 : ℕ)), x11 x16 - x12 x16 = ∑ x17 : Fin (17 : ℕ), x15 x16 x17 * x5 x16 x17 - ∑ x17 : Fin (17 : ℕ), x15 x17 x16 * x5 x17 x16) ∧ (∀ (x16 : Fin (17 : ℕ)), x13 x16 - x14 x16 = ∑ x17 : Fin (17 : ℕ), x15 x16 x17 * x6 x16 x17 - ∑ x17 : Fin (17 : ℕ), x15 x17 x16 * x6 x17 x16) ∧ ∑ x16 : Fin (17 : ℕ), (x12 x16 + x14 x16) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x16 : Fin (17 : ℕ), (x11 x16 + x12 x16 + x13 x16 + x14 x16) * (|x3 x16| + |x4 x16|) + ∑ x16 : Fin (17 : ℕ), ∑ x17 : Fin (17 : ℕ), x15 x16 x17 * (x2 (x3 x16) (x4 x16) (x5 x16 x17) (x6 x16 x17) + x2 (x3 x17) (x4 x17) (x5 x16 x17) (x6 x16 x17))) := by
  classical
  dsimp only
  intro a b p q hunit hnorm _hdiag hb0
  have ha_cases : ∀ i : Fin 17, a i = 1 ∨ a i = -1 := by
    intro i
    have hsq : a i ^ 2 = 1 := by
      have hi := hunit i
      rw [hb0 i] at hi
      linarith
    exact sq_eq_one_iff.mp hsq
  have hnorm_sum : ∀ i : Fin 17, |a i| + |b i| = 1 := by
    intro i
    rw [hb0 i, abs_zero]
    rcases ha_cases i with hi | hi <;> simp [hi]
  have hpq_cases : ∀ i j : Fin 17, i ≠ j →
      ((p i j = 1 ∨ p i j = -1) ∧ q i j = 0) ∨ (p i j = 0 ∧ (q i j = 1 ∨ q i j = -1)) := by
    intro i j hij
    rcases ha_cases i with hi | hi <;>
    rcases ha_cases j with hj | hj <;>
    rcases hnorm i j hij with h | h | h | h | h | h | h | h <;>
    simp only [hb0 i, hb0 j, hi, hj, neg_zero, neg_neg] at h <;>
    obtain ⟨hp, hq⟩ := Prod.ext_iff.mp h <;>
    tauto
  let W : Fin 17 → Fin 17 → ℝ := fun i j =>
    (|a i * p i j + b i * q i j| + |-b i * p i j + a i * q i j|) +
      (|a j * p i j + b j * q i j| + |-b j * p i j + a j * q i j|)
  have hwidth2 : ∀ i j : Fin 17, i ≠ j → W i j = 2 := by
    intro i j hij
    dsimp only [W]
    rcases ha_cases i with hi | hi <;>
    rcases ha_cases j with hj | hj <;>
    rcases hpq_cases i j hij with ⟨hp | hp, hq⟩ | ⟨hp, hq | hq⟩ <;>
    simp [hb0 i, hb0 j, hi, hj, hp, hq] <;>
    norm_num
  let GX : Fin 17 → Fin 17 → Prop := fun u v => u ≠ v ∧ (p u v = 1 ∨ p v u = -1)
  let GY : Fin 17 → Fin 17 → Prop := fun u v => u ≠ v ∧ (q u v = 1 ∨ q v u = -1)
  have hcov : ∀ u v : Fin 17, u ≠ v → GX u v ∨ GX v u ∨ GY u v ∨ GY v u := by
    intro u v huv
    rcases hpq_cases u v huv with ⟨hp | hp, _⟩ | ⟨_, hq | hq⟩
    · exact Or.inl ⟨huv, Or.inl hp⟩
    · exact Or.inr (Or.inl ⟨huv.symm, Or.inr hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨huv, Or.inl hq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨huv.symm, Or.inr hq⟩))
  let stepX : Fin 17 → Fin 17 → Fin 17 → Fin 17 → ℝ :=
    fun u v => if p u v = 1 then taskESingle u v else taskESingle v u
  let stepY : Fin 17 → Fin 17 → Fin 17 → Fin 17 → ℝ :=
    fun u v => if q u v = 1 then taskESingle u v else taskESingle v u
  have hstepX_nonneg : ∀ u v i j, 0 ≤ stepX u v i j := by
    intro u v i j
    dsimp only [stepX]
    split_ifs <;> exact task_eSingle_nonneg _ _ _ _
  have hstepY_nonneg : ∀ u v i j, 0 ≤ stepY u v i j := by
    intro u v i j
    dsimp only [stepY]
    split_ifs <;> exact task_eSingle_nonneg _ _ _ _
  have hstepX_props : ∀ {u v}, GX u v →
      (∀ i, (∑ j, stepX u v i j * p i j) - (∑ j, stepX u v j i * p j i) =
        (if i = u then 1 else 0) - (if i = v then 1 else 0)) ∧
      (∀ i, (∑ j, stepX u v i j * q i j) - (∑ j, stepX u v j i * q j i) = 0) ∧
      (∑ i, ∑ j, stepX u v i j * W i j = 2) := by
    intro u v ⟨huv, hpx⟩
    dsimp only [stepX]
    by_cases hp1 : p u v = 1
    · rw [if_pos hp1]
      have hq0 : q u v = 0 := by
        rcases hpq_cases u v huv with ⟨_, hq⟩ | ⟨hp0, _⟩
        · exact hq
        · linarith
      refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · rw [task_eSingle_div u v i p, hp1]
      · rw [task_eSingle_div u v i q, hq0]
        simp
      · rw [task_eSingle_obj u v W, hwidth2 u v huv]
    · rw [if_neg hp1]
      have hpneg : p v u = -1 := by
        rcases hpx with h | h
        · exact absurd h hp1
        · exact h
      have hq0 : q v u = 0 := by
        rcases hpq_cases v u huv.symm with ⟨_, hq⟩ | ⟨hp0, _⟩
        · exact hq
        · linarith
      refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · rw [task_eSingle_div v u i p, hpneg]
        split_ifs <;> ring
      · rw [task_eSingle_div v u i q, hq0]
        simp
      · rw [task_eSingle_obj v u W, hwidth2 v u huv.symm]
  have hstepY_props : ∀ {u v}, GY u v →
      (∀ i, (∑ j, stepY u v i j * p i j) - (∑ j, stepY u v j i * p j i) = 0) ∧
      (∀ i, (∑ j, stepY u v i j * q i j) - (∑ j, stepY u v j i * q j i) =
        (if i = u then 1 else 0) - (if i = v then 1 else 0)) ∧
      (∑ i, ∑ j, stepY u v i j * W i j = 2) := by
    intro u v ⟨huv, hqy⟩
    dsimp only [stepY]
    by_cases hq1 : q u v = 1
    · rw [if_pos hq1]
      have hp0 : p u v = 0 := by
        rcases hpq_cases u v huv with ⟨hp1 | hp1, hq0⟩ | ⟨hp0, _⟩
        · linarith
        · linarith
        · exact hp0
      refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · rw [task_eSingle_div u v i p, hp0]
        simp
      · rw [task_eSingle_div u v i q, hq1]
      · rw [task_eSingle_obj u v W, hwidth2 u v huv]
    · rw [if_neg hq1]
      have hqneg : q v u = -1 := by
        rcases hqy with h | h
        · exact absurd h hq1
        · exact h
      have hp0 : p v u = 0 := by
        rcases hpq_cases v u huv.symm with ⟨_, hq0⟩ | ⟨hp0, _⟩
        · linarith
        · exact hp0
      refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · rw [task_eSingle_div v u i p, hp0]
        simp
      · rw [task_eSingle_div v u i q, hqneg]
        split_ifs <;> ring
      · rw [task_eSingle_obj v u W, hwidth2 v u huv.symm]
  rcases task_exists_walk4_of_cover GX GY hcov with ⟨v0, hv0⟩ | ⟨v0, hv0⟩
  · rcases hv0 with ⟨v1, h01, v2, h12, v3, h23, v4, h34, -⟩
    rcases hstepX_props h01 with ⟨h1p, h1q, h1w⟩
    rcases hstepX_props h12 with ⟨h2p, h2q, h2w⟩
    rcases hstepX_props h23 with ⟨h3p, h3q, h3w⟩
    rcases hstepX_props h34 with ⟨h4p, h4q, h4w⟩
    let l : Fin 17 → ℝ := fun i => if i = v0 then 1 else 0
    let r : Fin 17 → ℝ := fun i => if i = v4 then 1 else 0
    let d : Fin 17 → ℝ := fun _ => 0
    let u : Fin 17 → ℝ := fun _ => 0
    let e : Fin 17 → Fin 17 → ℝ := fun i j =>
      stepX v0 v1 i j + stepX v1 v2 i j + stepX v2 v3 i j + stepX v3 v4 i j
    refine ⟨l, r, d, u, e, fun i => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · dsimp only [l, r, d, u]
      split_ifs <;> norm_num
    · dsimp only [e]
      linarith [hstepX_nonneg v0 v1 i j, hstepX_nonneg v1 v2 i j,
        hstepX_nonneg v2 v3 i j, hstepX_nonneg v3 v4 i j]
    · dsimp only [e, l, r]
      rw [task_div4 _ _ _ _ p i, h1p i, h2p i, h3p i, h4p i]
      ring
    · dsimp only [e, d, u]
      rw [task_div4 _ _ _ _ q i, h1q i, h2q i, h3q i, h4q i]
      ring
    · simp [r, u]
    · have hsum_lr : ∑ i : Fin 17, (l i + r i + d i + u i) * (|a i| + |b i|) = 2 := by
        simp only [hnorm_sum, mul_one]
        dsimp only [l, r, d, u]
        simp only [add_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        norm_num
      have hsum_e : ∑ i : Fin 17, ∑ j : Fin 17, e i j * W i j = 8 := by
        dsimp only [e]
        rw [task_obj4 _ _ _ _ W, h1w, h2w, h3w, h4w]
        norm_num
      change (2 : ℝ) * (467553 / 100000 : ℝ) ≤
        (∑ i : Fin 17, (l i + r i + d i + u i) * (|a i| + |b i|)) +
          ∑ i : Fin 17, ∑ j : Fin 17, e i j * W i j
      rw [hsum_lr, hsum_e]
      norm_num
  · rcases hv0 with ⟨v1, h01, v2, h12, v3, h23, v4, h34, -⟩
    rcases hstepY_props h01 with ⟨h1p, h1q, h1w⟩
    rcases hstepY_props h12 with ⟨h2p, h2q, h2w⟩
    rcases hstepY_props h23 with ⟨h3p, h3q, h3w⟩
    rcases hstepY_props h34 with ⟨h4p, h4q, h4w⟩
    let l : Fin 17 → ℝ := fun _ => 0
    let r : Fin 17 → ℝ := fun _ => 0
    let d : Fin 17 → ℝ := fun i => if i = v0 then 1 else 0
    let u : Fin 17 → ℝ := fun i => if i = v4 then 1 else 0
    let e : Fin 17 → Fin 17 → ℝ := fun i j =>
      stepY v0 v1 i j + stepY v1 v2 i j + stepY v2 v3 i j + stepY v3 v4 i j
    refine ⟨l, r, d, u, e, fun i => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · dsimp only [l, r, d, u]
      split_ifs <;> norm_num
    · dsimp only [e]
      linarith [hstepY_nonneg v0 v1 i j, hstepY_nonneg v1 v2 i j,
        hstepY_nonneg v2 v3 i j, hstepY_nonneg v3 v4 i j]
    · dsimp only [e, l, r]
      rw [task_div4 _ _ _ _ p i, h1p i, h2p i, h3p i, h4p i]
      ring
    · dsimp only [e, d, u]
      rw [task_div4 _ _ _ _ q i, h1q i, h2q i, h3q i, h4q i]
      ring
    · simp [r, u]
    · have hsum_lr : ∑ i : Fin 17, (l i + r i + d i + u i) * (|a i| + |b i|) = 2 := by
        simp only [hnorm_sum, mul_one]
        dsimp only [l, r, d, u]
        simp only [zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        norm_num
      have hsum_e : ∑ i : Fin 17, ∑ j : Fin 17, e i j * W i j = 8 := by
        dsimp only [e]
        rw [task_obj4 _ _ _ _ W, h1w, h2w, h3w, h4w]
        norm_num
      change (2 : ℝ) * (467553 / 100000 : ℝ) ≤
        (∑ i : Fin 17, (l i + r i + d i + u i) * (|a i| + |b i|)) +
          ∑ i : Fin 17, ∑ j : Fin 17, e i j * W i j
      rw [hsum_lr, hsum_e]
      norm_num
