import Goldbach.DoubleSieve5MeanAuxReplacement
import Goldbach.DoubleSieve5ProfilesAuxStrips

/-! Relative score tests on each real log-coordinate fibre. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory DS5Plan DS5Profile
open scoped Classical

noncomputable section

def coverScore {k : ℕ} (g : Layout) (y : Fin k → ℝ) : ℝ :=
  10 ^ 5 * ((properGroups.filter fun S => (∑ i ∈ S, y i) ≤ 1 / 2 ∧
    ∃ b ∈ Icc 0 g.H, |(∑ i ∈ S, y i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36).card : ℝ)

theorem coverScore_measurable {k : ℕ} (g : Layout) : Measurable (coverScore (k := k) g) := by
  have he (y : Fin k → ℝ) : coverScore g y = 10 ^ 5 * ∑ S ∈ (properGroups : Finset (Finset (Fin k))),
      if (∑ i ∈ S, y i) ≤ 1 / 2 ∧ ∃ b ∈ Icc 0 g.H,
        |(∑ i ∈ S, y i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36 then (1 : ℝ) else 0 := by
    unfold coverScore
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [funext he]
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro S _
  have hm : Measurable (fun y : Fin k → ℝ => ∑ i ∈ S, y i) := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  apply Measurable.ite _ measurable_const measurable_const
  apply (measurableSet_le hm measurable_const).inter
  have hh : {y : Fin k → ℝ | ∃ b ∈ Icc 0 g.H,
      |(∑ i ∈ S, y i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36} =
      ⋃ b : (Icc 0 g.H : Finset ℕ), {y | |(∑ i ∈ S, y i) - (b.val : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36} := by
    ext y
    simp [Subtype.exists]
  change MeasurableSet {y : Fin k → ℝ | ∃ b ∈ Icc 0 g.H,
    |(∑ i ∈ S, y i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36}
  rw [hh]
  exact MeasurableSet.iUnion fun b => measurableSet_le (hm.sub_const ((b.val : ℝ) / g.H)).abs measurable_const

theorem coverScore_bounds {k : ℕ} (g : Layout) (y : Fin k → ℝ) : 0 ≤ coverScore g y ∧ coverScore g y ≤ 10 ^ 5 * 2 ^ k := by
  unfold coverScore
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  have hcard : ((properGroups : Finset (Finset (Fin k))).filter fun S => (∑ i ∈ S, y i) ≤ 1 / 2 ∧
      ∃ b ∈ Icc 0 g.H, |(∑ i ∈ S, y i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36).card ≤
      (univ : Finset (Fin k)).powerset.card :=
    (card_filter_le _ _).trans (card_filter_le _ _)
  rw [card_powerset, card_univ, Fintype.card_fin] at hcard
  exact_mod_cast hcard

def markedScore {k : ℕ} (g : Layout) (τ : Table) (cover : Bool) (y : Fin k → ℝ) : ℝ :=
  score g τ y + if cover then coverScore g y else 0

theorem markedScore_measurable {k : ℕ} (g : Layout) (τ : Table) (cover : Bool) :
    Measurable (markedScore (k := k) g τ cover) := by
  cases cover
  · rw [show markedScore (k := k) g τ false = score g τ by funext y; simp [markedScore]]
    exact score_measurable g τ
  · exact (score_measurable g τ).add (coverScore_measurable g)

theorem markedScore_bound {k : ℕ} (hk : k ≤ 7) (g : Layout) {τ : Table} (hτ : TableOK τ) (cover : Bool)
    (y : Fin k → ℝ) :
    |markedScore g τ cover y| ≤ 129 * 10 ^ 5 := by
  unfold markedScore
  calc _ ≤ |score g τ y| + |if cover then coverScore g y else 0| := abs_add_le _ _
       _ ≤ 10 ^ 5 + 10 ^ 5 * (2 : ℝ) ^ k := by
         apply add_le_add (score_abs_le_surcharge hk g hτ y)
         cases cover <;> simp only [Bool.false_eq_true, if_false, if_true, abs_zero]
         · positivity
         · rw [abs_of_nonneg (coverScore_bounds g y).1]
           exact (coverScore_bounds g y).2
       _ ≤ 10 ^ 5 + 10 ^ 5 * (2 : ℝ) ^ 7 := by gcongr; norm_num
       _ = _ := by norm_num

private def cuts (g : Layout) : Finset ℝ :=
  insert (1 / 2) (((Icc 0 g.H).image fun b : ℕ => (b : ℝ) / g.H) ∪
    ((Icc 0 g.H).image fun b : ℕ => (b : ℝ) / g.H - 256 / (10 : ℝ) ^ 36) ∪
    ((Icc 0 g.H).image fun b : ℕ => (b : ℝ) / g.H + 256 / (10 : ℝ) ^ 36))

private abbrev Test (g : Layout) (k : ℕ) := Finset (Fin k) × (cuts g) × Bool

def fibreCellCount (g : Layout) (k : ℕ) : ℕ := Fintype.card (Test g k → Bool)

private def relativeTag {k : ℕ} (g : Layout) (y : Fin k → ℝ) : Test g k → Bool :=
  fun test => if test.2.2 then decide ((∑ i ∈ test.1, y i) ≤ test.2.1.val)
    else decide (test.2.1.val ≤ ∑ i ∈ test.1, y i)

private theorem relativeTag_measurable {k : ℕ} (g : Layout) :
    Measurable (relativeTag (k := k) g) := by
  apply measurable_pi_iff.mpr
  rintro ⟨S, c, dir⟩
  have hm : Measurable (fun y : Fin k → ℝ => ∑ i ∈ S, y i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hbool {p : (Fin k → ℝ) → Prop} (hp : MeasurableSet {y | p y}) :
      Measurable (fun y => decide (p y)) := by
    convert Measurable.ite hp (measurable_const (a := true)) (measurable_const (a := false)) using 1
    funext y
    change decide (p y) = (if p y then true else false)
    by_cases hy : p y <;> simp [hy]
  cases dir
  · simpa only [relativeTag, Bool.false_eq_true, if_false] using hbool (measurableSet_le measurable_const hm)
  · simpa only [relativeTag, if_true] using hbool (measurableSet_le hm measurable_const)

private theorem relativeTag_le {k : ℕ} {g : Layout} {x y : Fin k → ℝ} (h : relativeTag g x = relativeTag g y)
    (S : Finset (Fin k)) {c : ℝ} (hc : c ∈ cuts g) :
    ((∑ i ∈ S, x i) ≤ c ↔ (∑ i ∈ S, y i) ≤ c) ∧ (c ≤ (∑ i ∈ S, x i) ↔ c ≤ ∑ i ∈ S, y i) := by
  constructor
  · simpa [relativeTag] using congrFun h (S, ⟨c, hc⟩, true)
  · simpa [relativeTag] using congrFun h (S, ⟨c, hc⟩, false)

private theorem subset_sum_range {k : ℕ} {y : Fin k → ℝ} (hy : ∀ i, 0 ≤ y i) (hys : (∑ i, y i) = 1)
    (S : Finset (Fin k)) : 0 ≤ (∑ i ∈ S, y i) ∧ (∑ i ∈ S, y i) ≤ 1 := by
  refine ⟨sum_nonneg (fun i _ => hy i), ?_⟩
  rw [← hys]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hy i)

private theorem floor_le_of_relativeTag {k : ℕ} {g : Layout} (hH : 0 < g.H) {x y : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) = 1) (hy : ∀ i, 0 ≤ y i)
    (h : relativeTag g x = relativeTag g y) (S : Finset (Fin k)) : groupFloor g x S ≤ groupFloor g y S := by
  let b := groupFloor g x S
  have hh : 0 < (g.H : ℝ) := Nat.cast_pos.mpr hH
  have hb : (b : ℝ) ≤ (g.H : ℝ) * ∑ i ∈ S, x i := Nat.floor_le
    (mul_nonneg hh.le (subset_sum_range hx hxs S).1)
  have hbc : b ≤ g.H := Nat.cast_le.mp (hb.trans ((mul_le_mul_of_nonneg_left (subset_sum_range hx hxs S).2 hh.le).trans_eq (mul_one _)))
  have hb₁ : (b : ℝ) / g.H ∈ cuts g := by
    have hbmem : (b : ℝ) / g.H ∈ (Icc 0 g.H).image (fun n : ℕ => (n : ℝ) / g.H) :=
      mem_image.mpr ⟨b, mem_Icc.mpr ⟨Nat.zero_le b, hbc⟩, rfl⟩
    unfold cuts
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ hbmem))
  have hbound : (b : ℝ) / g.H ≤ ∑ i ∈ S, y i :=
    (relativeTag_le h S hb₁).2.mp ((div_le_iff₀ hh).mpr (by simpa only [mul_comm] using hb))
  apply (Nat.le_floor_iff (mul_nonneg hh.le (sum_nonneg fun i _ => hy i))).mpr
  simpa only [mul_comm] using (div_le_iff₀ hh).mp hbound

private theorem score_eq_of_relativeTag {k : ℕ} {g : Layout} (hH : 0 < g.H) (τ : Table) {x y : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) = 1) (hy : ∀ i, 0 ≤ y i) (hys : (∑ i, y i) = 1)
    (h : relativeTag g x = relativeTag g y) : score g τ x = score g τ y := by
  have he (S : Finset (Fin k)) : groupFloor g x S = groupFloor g y S :=
    le_antisymm (floor_le_of_relativeTag hH hx hxs hy h S) (floor_le_of_relativeTag hH hy hys hx h.symm S)
  exact score_congr_floors g τ (fun i => by simpa [groupFloor] using he {i}) he

private theorem coverScore_eq_of_relativeTag {k : ℕ} {g : Layout} {x y : Fin k → ℝ}
    (h : relativeTag g x = relativeTag g y) : coverScore g x = coverScore g y := by
  unfold coverScore
  apply congrArg (fun S : Finset (Finset (Fin k)) => (10 : ℝ) ^ 5 * (S.card : ℝ))
  ext S
  simp only [mem_filter]
  have hhalf : (1 / 2 : ℝ) ∈ cuts g := mem_insert_self _ _
  have hstrip (b : ℕ) (hb : b ∈ Icc 0 g.H) :
      (|(∑ i ∈ S, x i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36) ↔
        |(∑ i ∈ S, y i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36 := by
    let w := 256 / (10 : ℝ) ^ 36
    let c := (b : ℝ) / g.H
    have hlmem : c - w ∈ (Icc 0 g.H).image (fun n : ℕ => (n : ℝ) / g.H - w) := mem_image.mpr ⟨b, hb, rfl⟩
    have humem : c + w ∈ (Icc 0 g.H).image (fun n : ℕ => (n : ℝ) / g.H + w) := mem_image.mpr ⟨b, hb, rfl⟩
    have hlow : c - w ∈ cuts g := mem_insert_of_mem (mem_union_left _ (mem_union_right _ hlmem))
    have hhi : c + w ∈ cuts g := mem_insert_of_mem (mem_union_right _ humem)
    change |(∑ i ∈ S, x i) - c| ≤ w ↔ |(∑ i ∈ S, y i) - c| ≤ w
    have hconv (z : ℝ) : |z - c| ≤ w ↔ c - w ≤ z ∧ z ≤ c + w := by
      rw [abs_le]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    rw [hconv, hconv, (relativeTag_le h S hlow).2, (relativeTag_le h S hhi).1]
  rw [(relativeTag_le h S hhalf).1]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun b =>
    and_congr_right (hstrip b)

private def rel {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ℝ := x i / ∑ j, x j

private theorem sum_measurable {k : ℕ} : Measurable (fun x : Fin k → ℝ => ∑ j, x j) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

private theorem rel_measurable {k : ℕ} : Measurable (rel (k := k)) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div sum_measurable

private theorem update_measurable {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    Measurable (Function.update x i : ℝ → Fin k → ℝ) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact measurable_id
  · simpa only [Function.update_of_ne hj] using (measurable_const (a := x j) : Measurable (fun _ : ℝ => x j))

private theorem total_update {k : ℕ} (x : Fin k → ℝ) (i : Fin k) (u : ℝ) :
    (∑ j, Function.update x i u j) = (∑ j ∈ univ.erase i, x j) + u := by
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _

private theorem rel_sum_of_pos {k : ℕ} {x : Fin k → ℝ} (h : 0 < ∑ j, x j) : (∑ j, rel x j) = 1 := by
  unfold rel
  rw [← sum_div, div_self h.ne']

private theorem group_sum_antitone {k : ℕ} {z : ℝ} (hz : 0 < z) (x : Fin k → ℝ) (i : Fin k)
    (S : Finset (Fin k)) (hi : i ∉ S) {D : Set ℝ} (hD : ∀ u ∈ D, ∀ j, z ≤ Function.update x i u j) :
    AntitoneOn (fun u => ∑ j ∈ S, rel (Function.update x i u) j) D := by
  intro u hu v hv huv
  have htotal (q : ℝ) (hq : q ∈ D) : 0 < ∑ j, Function.update x i q j := by
    exact hz.trans_le ((hD q hq i).trans (single_le_sum (fun j _ => hz.le.trans (hD q hq j)) (mem_univ _)))
  have hn (u : ℝ) : (∑ j ∈ S, Function.update x i u j) = ∑ j ∈ S, x j := by
    exact sum_congr rfl fun j hj => Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _
  have hnon : 0 ≤ ∑ j ∈ S, x j := by rw [← hn u]; exact sum_nonneg fun j _ => hz.le.trans (hD u hu j)
  simp only [rel, ← sum_div, hn]
  apply div_le_div_of_nonneg_left hnon (htotal u hu)
  rw [total_update, total_update]
  exact add_le_add_right huv _

private theorem group_sum_monotone_or_antitone {k : ℕ} {z : ℝ} (hz : 0 < z) (x : Fin k → ℝ) (i : Fin k)
    (S : Finset (Fin k)) {D : Set ℝ} (hD : ∀ u ∈ D, ∀ j, z ≤ Function.update x i u j) :
    MonotoneOn (fun u => ∑ j ∈ S, rel (Function.update x i u) j) D ∨
      AntitoneOn (fun u => ∑ j ∈ S, rel (Function.update x i u) j) D := by
  by_cases hi : i ∈ S
  · apply Or.inl
    let T := (univ : Finset (Fin k)) \ S
    have hn : i ∉ T := by simp [T, hi]
    have hanti := group_sum_antitone hz x i T hn hD
    have he (u : ℝ) (hu : u ∈ D) : (∑ j ∈ S, rel (Function.update x i u) j) =
        1 - ∑ j ∈ T, rel (Function.update x i u) j := by
      have htotal : 0 < ∑ j, Function.update x i u j :=
        hz.trans_le ((hD u hu i).trans (single_le_sum (fun j _ => hz.le.trans (hD u hu j)) (mem_univ _)))
      have hh := sum_sdiff (f := rel (Function.update x i u)) (subset_univ S)
      rw [rel_sum_of_pos htotal] at hh
      linarith only [hh]
    intro u hu v hv huv
    change (∑ j ∈ S, rel (Function.update x i u) j) ≤ ∑ j ∈ S, rel (Function.update x i v) j
    rw [he u hu, he v hv]
    exact sub_le_sub_left (hanti hu hv huv) _
  · exact Or.inr (group_sum_antitone hz x i S hi hD)

private theorem tag_cell_ordConnected {k : ℕ} {z : ℝ} (hz : 0 < z) {g : Layout} (x : Fin k → ℝ)
    (i : Fin k) {D : Set ℝ} (hord : Set.OrdConnected D) (hD : ∀ u ∈ D, ∀ j, z ≤ Function.update x i u j)
    (tag : Test g k → Bool) :
    Set.OrdConnected {u ∈ D | relativeTag g (rel (Function.update x i u)) = tag} := by
  rw [Set.ordConnected_def]
  intro u hu v hv w hw
  have hwD := (Set.ordConnected_def.mp hord hu.1 hv.1) hw
  refine ⟨hwD, ?_⟩
  funext T
  let f (q : ℝ) := ∑ j ∈ T.1, rel (Function.update x i q) j
  have he : relativeTag g (rel (Function.update x i u)) T =
      relativeTag g (rel (Function.update x i v)) T := congrFun (hu.2.trans hv.2.symm) T
  rw [← congrFun hu.2 T]
  have hcmp (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (t : ℝ) (d : Bool)
      (he : (if d then decide (a ≤ t) else decide (t ≤ a)) = (if d then decide (c ≤ t) else decide (t ≤ c))) :
      (if d then decide (b ≤ t) else decide (t ≤ b)) = (if d then decide (a ≤ t) else decide (t ≤ a)) := by
    cases d
    · simp only [Bool.false_eq_true, if_false, decide_eq_decide] at he ⊢
      exact ⟨fun h => he.mpr (h.trans hbc), fun h => h.trans hab⟩
    · simp only [if_true, decide_eq_decide] at he ⊢
      exact ⟨fun h => hab.trans h, fun h => hbc.trans (he.mp h)⟩
  rcases group_sum_monotone_or_antitone hz x i T.1 hD with hm | hm
  · exact hcmp (f u) (f w) (f v) (hm hu.1 hwD hw.1) (hm hwD hv.1 hw.2) _ _ he
  · exact (hcmp (f v) (f w) (f u) (hm hwD hv.1 hw.2) (hm hu.1 hwD hw.1) _ _ he.symm).trans he.symm

/-- The ordered composite model on an exponent window before squarefree deletion. -/
def windowIntegrand {k : ℕ} (z a b : ℝ) (F : (Fin k → ℝ) → ℝ) (W : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  if (∀ i, z ≤ x i) ∧ (∑ i, x i) ∈ Set.Ioc a b then W (∑ i, x i) * F (rel x) else 0

private theorem window_measurableSet {k : ℕ} (z a b : ℝ) :
    MeasurableSet {x : Fin k → ℝ | (∀ i, z ≤ x i) ∧ (∑ i, x i) ∈ Set.Ioc a b} := by
  rw [show {x : Fin k → ℝ | (∀ i, z ≤ x i) ∧ (∑ i, x i) ∈ Set.Ioc a b} =
    (⋂ i : Fin k, {x : Fin k → ℝ | z ≤ x i}) ∩ (fun x : Fin k → ℝ => ∑ i, x i) ⁻¹' Set.Ioc a b by
      ext x; simp]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_Ioc.preimage sum_measurable)

theorem windowIntegrand_measurable {k : ℕ} (z a b : ℝ) {F : (Fin k → ℝ) → ℝ} {W : ℝ → ℝ}
    (hF : Measurable F) (hW : Measurable W) :
    Measurable (windowIntegrand z a b F W) :=
  Measurable.ite (window_measurableSet z a b) ((hW.comp sum_measurable).mul (hF.comp rel_measurable)) measurable_const

theorem windowIntegrand_bound {k : ℕ} {z a b B C : ℝ} {F : (Fin k → ℝ) → ℝ} {W : ℝ → ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : ∀ y, |F y| ≤ B) (hW : ∀ s ∈ Set.Ioc a b, 0 ≤ W s ∧ W s ≤ C) :
    ∀ x, |windowIntegrand z a b F W x| ≤ C * B := by
  intro x
  unfold windowIntegrand
  split_ifs with hx
  · rw [abs_mul, abs_of_nonneg (hW _ hx.2).1]
    exact mul_le_mul (hW _ hx.2).2 (hF _) (abs_nonneg _) hC
  · simp [mul_nonneg hC hB]

private theorem fibreDomain_ordConnected {k : ℕ} (x : Fin k → ℝ) (i : Fin k) (z a b : ℝ) :
    Set.OrdConnected {u : ℝ | (∀ j, z ≤ Function.update x i u j) ∧
      (∑ j, Function.update x i u j) ∈ Set.Ioc a b} := by
  rw [Set.ordConnected_def]
  intro u hu v hv w hw
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using
        ((show z ≤ u by simpa only [Function.update_self] using hu.1 i).trans hw.1)
    · simpa only [Function.update_of_ne hj] using hu.1 j
  · have hu' := hu.2.1
    have hv' := hv.2.2
    rw [total_update] at hu' hv' ⊢
    exact ⟨lt_of_lt_of_le hu' (add_le_add_right hw.1 _), (add_le_add_right hw.2 _).trans hv'⟩

private theorem markedScore_fibre {k : ℕ} {g : Layout} (hH : 0 < g.H) (τ : Table) (cover : Bool)
    {z : ℝ} (hz : 0 < z) {x y : Fin k → ℝ} (hx : ∀ i, z ≤ x i) (hy : ∀ i, z ≤ y i)
    (i : Fin k) (htag : relativeTag g (rel x) = relativeTag g (rel y)) :
    markedScore g τ cover (rel x) = markedScore g τ cover (rel y) := by
  have hx₀ (j : Fin k) := hz.trans_le (hx j)
  have hy₀ (j : Fin k) := hz.trans_le (hy j)
  have hsx := (hx₀ i).trans_le (single_le_sum (fun j _ => (hx₀ j).le) (mem_univ i))
  have hsy := (hy₀ i).trans_le (single_le_sum (fun j _ => (hy₀ j).le) (mem_univ i))
  have he := score_eq_of_relativeTag hH τ (fun j => div_nonneg (hx₀ j).le hsx.le) (rel_sum_of_pos hsx)
    (fun j => div_nonneg (hy₀ j).le hsy.le) (rel_sum_of_pos hsy) htag
  change score g τ (rel x) = score g τ (rel y) at he
  unfold markedScore
  rw [he, coverScore_eq_of_relativeTag htag]

/-- The exact signed marked tests cut an exponent fibre into finitely many intervals.
Both endpoint conventions of every score and cover test persist in the comparison. -/
theorem marked_product_replacement {k : ℕ} (g : Layout) (hH : 0 < g.H) {τ : Table} (hτ : TableOK τ)
    (hk : k ≤ 7) (cover : Bool) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M ε z a b C : ℝ} (hM : 1 ≤ M) (hμ : μ.real Set.univ ≤ M) (hν : ν.real Set.univ ≤ M)
    (hε : 0 ≤ ε) (hdis : IntervalDiscrepancy μ ν ε) (hz : 0 < z)
    {W : ℝ → ℝ} (hW : Measurable W) (hmono : MonotoneOn W (Set.Ioc a b)) (hC : 0 ≤ C)
    (hcap : ∀ s ∈ Set.Ioc a b, 0 ≤ W s ∧ W s ≤ C) :
    let F := windowIntegrand z a b (markedScore g τ cover) W
    |(∫ x, F x ∂Measure.pi (fun _ : Fin k => μ)) - ∫ x, F x ∂Measure.pi (fun _ : Fin k => ν)| ≤
      (k : ℝ) * M ^ k * ((fibreCellCount g k : ℝ) * (129 * 10 ^ 5) * C * ε) := by
  dsimp only
  let B : ℝ := 129 * 10 ^ 5
  let T := Test g k → Bool
  let N := Fintype.card T
  let F := windowIntegrand (k := k) z a b (markedScore g τ cover) W
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine product_replacement hM hμ hν (by positivity : 0 ≤ (N : ℝ) * B * C * ε)
    (windowIntegrand_measurable z a b (markedScore_measurable g τ cover) hW)
    (windowIntegrand_bound hB hC (markedScore_bound hk g hτ cover) hcap) ?_
  intro i x
  let U := (Function.update x i : ℝ → Fin k → ℝ)
  let S (u : ℝ) := ∑ j, U u j
  let D : Set ℝ := {u | (∀ j, z ≤ U u j) ∧ S u ∈ Set.Ioc a b}
  let tag (u : ℝ) : T := relativeTag g (rel (U u))
  let cell (t : T) : Set ℝ := {u ∈ D | tag u = t}
  let G (u : ℝ) := W (S u)
  let coeff (t : T) : ℝ := if h : (cell t).Nonempty then markedScore g τ cover (rel (U h.some)) else 0
  have hD : MeasurableSet D := (window_measurableSet z a b).preimage (update_measurable x i)
  have htag : Measurable tag := (relativeTag_measurable g).comp (rel_measurable.comp (update_measurable x i))
  have hcell (t : T) : MeasurableSet (cell t) := hD.inter (htag (measurableSet_singleton t))
  have hord (t : T) : Set.OrdConnected (cell t) :=
    tag_cell_ordConnected hz x i (fibreDomain_ordConnected x i z a b) (fun _ hu j => hu.1 j) t
  have hG : Measurable G := hW.comp (sum_measurable.comp (update_measurable x i))
  have hGm (t : T) : MonotoneOn G (cell t) := by
    intro u hu v hv huv
    apply hmono hu.1.2 hv.1.2
    change (∑ j, Function.update x i u j) ≤ ∑ j, Function.update x i v j
    rw [total_update, total_update]
    exact add_le_add_right huv _
  have hGcap (t : T) (u : ℝ) (hu : u ∈ cell t) : 0 ≤ G u ∧ G u ≤ C := hcap _ hu.1.2
  have hc_eq (t : T) (u : ℝ) (hu : u ∈ cell t) : coeff t = markedScore g τ cover (rel (U u)) := by
    have h : (cell t).Nonempty := ⟨u, hu⟩
    have hv : h.some ∈ cell t := Set.Nonempty.some_mem h
    dsimp only [coeff]
    rw [dif_pos h]
    exact markedScore_fibre hH τ cover hz hv.1.1 hu.1.1 i (hv.2.trans hu.2.symm)
  have hc_cap (t : T) : |coeff t| ≤ B := by
    by_cases h : (cell t).Nonempty
    · exact (hc_eq t h.some h.some_mem).symm ▸ markedScore_bound hk g hτ cover _
    · simpa only [coeff, dif_neg h, abs_zero] using hB
  have hdecomp (u : ℝ) : F (U u) = ∑ t : T, coeff t * (cell t).indicator G u := by
    by_cases hu : u ∈ D
    · rw [Finset.sum_eq_single (tag u), Set.indicator_of_mem (show u ∈ cell (tag u) from ⟨hu, rfl⟩),
        hc_eq _ u ⟨hu, rfl⟩]
      · exact (if_pos hu).trans (mul_comm _ _)
      · intro t _ ht
        rw [Set.indicator_of_notMem (show u ∉ cell t from fun h => ht h.2.symm), mul_zero]
      · simp
    · have hnot (t : T) : u ∉ cell t := fun h => hu h.1
      have hF₀ : F (U u) = 0 := by
        unfold F windowIntegrand
        exact if_neg (show ¬ ((∀ j, z ≤ U u j) ∧ (∑ j, U u j) ∈ Set.Ioc a b) from hu)
      simp only [hF₀, Set.indicator_of_notMem (hnot _), mul_zero, sum_const_zero]
  have hintegral (ω : Measure ℝ) [IsFiniteMeasure ω] :
      (∫ u, F (U u) ∂ω) = ∑ t : T, coeff t * ∫ u in cell t, G u ∂ω := by
    simp_rw [hdecomp]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_indicator (hcell _)]
    · intro t _
      apply Integrable.const_mul _ _
      rw [integrable_indicator_iff (hcell t)]
      apply Measure.integrableOn_of_bounded (M := C) (measure_ne_top _ _) hG.aestronglyMeasurable
      exact (ae_restrict_iff' (hcell t)).mpr (.of_forall fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hGcap t u hu).1]
        exact (hGcap t u hu).2)
  rw [hintegral μ, hintegral ν, ← sum_sub_distrib]
  have ht (t : T) :
      |coeff t * (∫ u in cell t, G u ∂μ) - coeff t * ∫ u in cell t, G u ∂ν| ≤ B * C * ε := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (hc_cap t)
      (monotone_interval_replacement hdis (hcell t) (hord t) hG (hGm t) hC (hGcap t))
      (abs_nonneg _) hB).trans_eq (by ring)
  calc _ ≤ ∑ t : T, |coeff t * (∫ u in cell t, G u ∂μ) - coeff t * ∫ u in cell t, G u ∂ν| :=
        abs_sum_le_sum_abs _ _
       _ ≤ ∑ _t : T, B * C * ε := sum_le_sum fun t _ => ht t
       _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

end

end Goldbach.DS5Mean
