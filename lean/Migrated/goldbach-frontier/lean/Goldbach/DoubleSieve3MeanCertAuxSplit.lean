import Goldbach.DoubleSieve3MeanCertAuxNest

/-! Double sieve 3, module C2: the box integral `ds3IntBox` as a nested unit integral, and the
subdivision of a box of cells of width `1/524` into the `4^k` sub-boxes of width `1/2096`
(`ds3Offsets`, the order of `ds3BoxBounds`). -/

namespace Goldbach.DoubleSieve3MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-- Unit weight of the cell `m`: `du/u = dv/(m + v)` for `u = (m + v)/S`. -/
def cellW (m : ℕ) : ℝ → ℝ := fun v => 1 / ((m : ℝ) + v)

lemma cellW_meas (m : ℕ) : Measurable (cellW m) :=
  measurable_const.div (measurable_const.add measurable_id)

lemma cellW_pos {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 < cellW m v := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact one_div_pos.2 (by linarith only [this, hv.1])

lemma cellW_le {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : cellW m v ≤ 1 / (m : ℝ) := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (by linarith only [this]) (by linarith only [hv.1])

lemma cellW_WOK {m : ℕ} (hm : 1 ≤ m) : WOK (cellW m) := by
  refine ⟨cellW_meas m, 1, fun v hv => ?_⟩
  have h1 := cellW_pos hm hv
  have h2 := cellW_le hm hv
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_of_pos h1]
  exact h2.trans ((div_le_one (by linarith only [this])).2 this)

lemma cellW_list {b : List ℕ} (hb : ∀ c ∈ b, 1 ≤ c) : ∀ q ∈ b.map cellW, WOK q := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
  exact cellW_WOK (hb c hc)

/-! ### `ds3IntBox` in unit coordinates -/

lemma intBox_cons (g : ℝ → ℝ) (b : ℕ) (bs : List ℕ) (s : ℝ) :
    ds3IntBox g (b::bs) s =
      ∫ v in (0:ℝ)..1, cellW b v * ds3IntBox g bs (s - ((b:ℝ)+v)/524) := by
  have h1 := intervalIntegral.integral_comp_div_add
    (fun u : ℝ => ds3IntBox g bs (s - u) / u) (a := 0) (b := 1) (c := 524) (by norm_num)
    ((b : ℝ)/524)
  have h2 : ∀ v : ℝ, ds3IntBox g bs (s - (v/524 + (b:ℝ)/524)) / (v/524 + (b:ℝ)/524) =
      524 * (cellW b v * ds3IntBox g bs (s - ((b:ℝ)+v)/524)) := by
    intro v
    have h : v/524 + (b:ℝ)/524 = ((b:ℝ)+v)/524 := by ring
    rw [h, cellW]
    by_cases hv : (b:ℝ) + v = 0
    · simp [hv]
    · field_simp
  have h3 : (∫ x in (0:ℝ)..1, ds3IntBox g bs (s - (x/524 + (b:ℝ)/524)) /
        (x/524 + (b:ℝ)/524)) =
      524 * ∫ v in (0:ℝ)..1, cellW b v * ds3IntBox g bs (s - ((b:ℝ)+v)/524) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun v _ => h2 v)
  have h4 : (0:ℝ)/524 + (b:ℝ)/524 = (b:ℝ)/524 := by ring
  have h5 : (1:ℝ)/524 + (b:ℝ)/524 = ((b:ℝ)+1)/524 := by ring
  rw [h4, h5, smul_eq_mul] at h1
  show (∫ u in (b:ℝ)/524..((b:ℝ)+1)/524, ds3IntBox g bs (s-u)/u) = _
  have h6 : 524 * (∫ u in (b:ℝ)/524..((b:ℝ)+1)/524, ds3IntBox g bs (s-u)/u) =
      524 * ∫ v in (0:ℝ)..1, cellW b v * ds3IntBox g bs (s - ((b:ℝ)+v)/524) := by
    rw [← h3]
    exact h1.symm
  linarith only [h6]

/-- The box integral is a nested unit integral with the weights `1/(b_i + v)`. -/
lemma intBox_eq_unest (g : ℝ → ℝ) (b : List ℕ) (s : ℝ) :
    ds3IntBox g b s = unest (fun y => g (y / 524)) (b.map cellW) (524 * s - b.sum) := by
  induction b generalizing s with
  | nil =>
    simp only [ds3IntBox, List.map_nil, unest_nil, List.sum_nil, Nat.cast_zero, sub_zero]
    congr 1
    ring
  | cons c b ih =>
    rw [intBox_cons, List.map_cons, unest_cons]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [ih]
    congr 2
    simp only [List.sum_cons, Nat.cast_add]
    ring

/-! ### Subdivision into `4^k` sub-boxes -/

private lemma iint_list_sum {ι : Type*} (L : List ι) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ L, IntervalIntegrable (F i) volume 0 1) :
    IntervalIntegrable (fun v => (L.map fun i => F i v).sum) volume 0 1 ∧
      (∫ v in (0:ℝ)..1, (L.map fun i => F i v).sum) = (L.map fun i => ∫ v in (0:ℝ)..1, F i v).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    obtain ⟨hI, hE⟩ := ih fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons]
    exact ⟨ha.add hI, by rw [intervalIntegral.integral_add ha hI, hE]⟩

/-- One quarter of a unit cell, rescaled to a unit cell of the next scale. -/
private lemma quarter (g : ℝ → ℝ) (j : ℕ) :
    (∫ v in (j:ℝ)/4..((j:ℝ)+1)/4, g v) = (1/4) * ∫ v in (0:ℝ)..1, g (v/4 + (j:ℝ)/4) := by
  have h1 := intervalIntegral.integral_comp_div_add g (a := 0) (b := 1) (c := 4) (by norm_num)
    ((j : ℝ)/4)
  have h4 : (0:ℝ)/4 + (j:ℝ)/4 = (j:ℝ)/4 := by ring
  have h5 : (1:ℝ)/4 + (j:ℝ)/4 = ((j:ℝ)+1)/4 := by ring
  rw [h4, h5, smul_eq_mul] at h1
  rw [h1]
  ring

private lemma four_quarters {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    (∫ v in (0:ℝ)..1, g v) = ((List.range 4).map fun j : ℕ =>
      ∫ v in (j:ℝ)/4..((j:ℝ)+1)/4, g v).sum := by
  have hsub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable g volume a b :=
    hg.mono_set (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (hsub 0 (1/4) le_rfl (by norm_num) (by norm_num)) (hsub (1/4) 1 (by norm_num) (by norm_num) le_rfl)
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (1/4) (2/4) (by norm_num) (by norm_num) (by norm_num))
    (hsub (2/4) 1 (by norm_num) (by norm_num) le_rfl)
  have e3 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (2/4) (3/4) (by norm_num) (by norm_num) (by norm_num))
    (hsub (3/4) 1 (by norm_num) (by norm_num) le_rfl)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num at e1 e2 e3 ⊢
  linarith only [e1, e2, e3]

/-- The weights of the sub-boxes of a box with offsets `js`. -/
def subCells (b js : List ℕ) : List ℕ := List.zipWith (fun c j => 4 * c + j) b js

lemma ds3Offsets_length : ∀ (k : ℕ), ∀ js ∈ ds3Offsets k, js.length = k
  | 0, js, h => by simp [ds3Offsets] at h; simp [h]
  | k + 1, js, h => by
    simp only [ds3Offsets, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨j, _, js', hjs', rfl⟩ := h
    simp [ds3Offsets_length k js' hjs']

lemma ds3Offsets_lt : ∀ (k : ℕ), ∀ js ∈ ds3Offsets k, ∀ j ∈ js, j < 4
  | 0, js, h, j, hj => by simp [ds3Offsets] at h; simp [h] at hj
  | k + 1, js, h, j, hj => by
    simp only [ds3Offsets, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨j', hj', js', hjs', rfl⟩ := h
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hj'
    · exact ds3Offsets_lt k js' hjs' j hj

private lemma sum_flatMap' {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma subCells_ge {b : List ℕ} {n : ℕ} (hb : ∀ c ∈ b, n ≤ c) :
    ∀ {js : List ℕ}, ∀ c' ∈ subCells b js, 4 * n ≤ c' := by
  induction b with
  | nil => intro js; simp [subCells]
  | cons c b ih =>
    intro js
    cases js with
    | nil => simp [subCells]
    | cons j js =>
      intro c' hc'
      simp only [subCells, List.zipWith_cons_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · have := hb c (by simp)
        omega
      · exact ih (fun c'' h => hb c'' (by simp [h])) c' hc'

private lemma split_step {Λ : ℝ → ℝ} (hΛ : LOK Λ) {c : ℕ} (hc : 1 ≤ c) {b : List ℕ}
    (hb : ∀ c' ∈ b, 1 ≤ c') (j : ℕ) (r : ℝ)
    (ih : ∀ r', unest Λ (b.map cellW) r' = ((ds3Offsets b.length).map fun js =>
      unest (fun y => Λ (y / 4)) ((subCells b js).map cellW) (4 * r' - js.sum)).sum) :
    (∫ v in (j:ℝ)/4..((j:ℝ)+1)/4, cellW c v * unest Λ (b.map cellW) (r - v)) =
      ((ds3Offsets b.length).map fun js => unest (fun y => Λ (y / 4))
        ((subCells (c :: b) (j :: js)).map cellW) (4 * r - (j :: js).sum)).sum := by
  have hΛ' : LOK (fun y => Λ (y / 4)) := hΛ.comp_div (by norm_num)
  have hc4 : 1 ≤ 4 * c + j := by omega
  let U : List ℕ → ℝ → ℝ := fun js => unest (fun y => Λ (y / 4)) ((subCells b js).map cellW)
  have hsub : ∀ js ∈ ds3Offsets b.length, ∀ c' ∈ subCells b js, 1 ≤ c' := by
    intro js _ c' hc'
    have := subCells_ge hb c' hc'
    omega
  have hterm : ∀ js ∈ ds3Offsets b.length, IntervalIntegrable (fun v => cellW (4*c+j) v *
      U js (4*r - (j + js.sum) - v)) volume 0 1 := fun js hjs =>
    iint_unest hΛ' (cellW_list (hsub js hjs)) (cellW_WOK hc4) _
  rw [quarter]
  calc (1/4) * ∫ v in (0:ℝ)..1, cellW c (v/4 + (j:ℝ)/4) * unest Λ (b.map cellW) (r - (v/4 + (j:ℝ)/4))
      = ∫ v in (0:ℝ)..1, ((ds3Offsets b.length).map fun js => cellW (4*c+j) v *
          U js (4*r - (j + js.sum) - v)).sum := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le zero_le_one] at hv
        rw [ih (r - (v/4 + (j:ℝ)/4)), List.sum_map_mul_left, ← mul_assoc]
        have hw : 1/4 * cellW c (v/4 + (j:ℝ)/4) = cellW (4*c+j) v := by
          have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
          have hpos : (0:ℝ) < (c:ℝ) + (v/4 + (j:ℝ)/4) := by
            have := hv.1
            positivity
          simp only [cellW]
          push_cast
          field_simp
          ring
        rw [hw]
        congr 2
        refine List.map_congr_left fun js _ => ?_
        congr 1
        ring
    _ = ((ds3Offsets b.length).map fun js => ∫ v in (0:ℝ)..1, cellW (4*c+j) v *
          U js (4*r - (j + js.sum) - v)).sum := (iint_list_sum _ _ hterm).2
    _ = _ := by
        refine congrArg List.sum (List.map_congr_left fun js _ => ?_)
        simp only [subCells, List.zipWith_cons_cons, List.map_cons, unest_cons, List.sum_cons,
          Nat.cast_add, U]

/-- Subdivision of a box into the `4^k` sub-boxes of the next scale. -/
lemma unest_split {Λ : ℝ → ℝ} (hΛ : LOK Λ) (b : List ℕ) (hb : ∀ c ∈ b, 1 ≤ c) (r : ℝ) :
    unest Λ (b.map cellW) r = ((ds3Offsets b.length).map fun js =>
      unest (fun y => Λ (y / 4)) ((subCells b js).map cellW) (4 * r - js.sum)).sum := by
  induction b generalizing r with
  | nil =>
    have h4 : 4 * r / 4 = r := by ring
    simp [ds3Offsets, subCells, h4]
  | cons c b ih =>
    have hc : 1 ≤ c := hb c (by simp)
    have hb' : ∀ c' ∈ b, 1 ≤ c' := fun c' hc' => hb c' (by simp [hc'])
    have hI := iint_unest hΛ (cellW_list hb') (cellW_WOK hc) r
    rw [List.map_cons, unest_cons, four_quarters hI, List.length_cons, ds3Offsets, sum_flatMap']
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    rw [split_step hΛ hc hb' j r (ih hb'), List.map_map]
    rfl

end

end Goldbach.DoubleSieve3MeanCert
