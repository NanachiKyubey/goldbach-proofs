import Goldbach.DoubleSieve5ProfilesAuxCoarea

/-! The symmetric enlarged-cell rule for the positive compensations. -/

namespace Goldbach.DS5Profile

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- All four table sums are determined by the singleton and subset floors. -/
theorem score_congr_floors {k : ℕ} (g : Layout) (τ : Table) {y z : Fin k → ℝ}
    (h₁ : ∀ i, g.floor (y i) = g.floor (z i))
    (h₂ : ∀ s, groupFloor g y s = groupFloor g z s) : score g τ y = score g τ z := by
  have he₁ : (fun i => g.floor (y i)) = (fun i => g.floor (z i)) := funext h₁
  have he₂ : groupFloor g y = groupFloor g z := funext h₂
  unfold score
  rw [he₁, he₂]

private theorem abs_sum_le_card_int {ι : Type*} (s : Finset ι) (f : ι → ℤ) {A : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ A) : |∑ i ∈ s, f i| ≤ (s.card : ℤ) * A := by
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by simp))

/-- The common `10^5` surcharge exceeds the absolute score, for all four coefficient columns. -/
theorem score_abs_le_surcharge {k : ℕ} (hk : k ≤ 7) (g : Layout) {τ : Table}
    (hτ : TableOK τ) (y : Fin k → ℝ) : |score g τ y| ≤ 10 ^ 5 := by
  let S : Finset (Finset (Fin k)) := properGroups
  let b := fun i => g.floor (y i)
  let f := groupFloor g y
  let T := (univ : Finset (Fin k)).filter fun i => g.admit (b i)
  let A : ℤ := 8 * 10 ^ 8
  have hA : 0 ≤ A := by norm_num [A]
  have hS : S.card ≤ 128 := by
    calc S.card ≤ (univ : Finset (Fin k)).powerset.card := card_le_card (filter_subset _ _)
      _ = 2 ^ k := by simp
      _ ≤ 128 := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hk
  have hT : T.card ≤ 7 := (card_le_card (filter_subset _ _)).trans (by simpa using hk)
  have hSi : (S.card : ℤ) ≤ 128 := by exact_mod_cast hS
  have hTi : (T.card : ℤ) ≤ 7 := by exact_mod_cast hT
  have hpow : (2 : ℤ) ^ (k - 1) ≤ 64 := pow_le_pow_right₀ (by decide) (by omega : k - 1 ≤ 6)
  let old (s : Finset (Fin k)) : ℤ :=
    if 2 * f s < g.H + g.L₀ then
      let d := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
      τ.coeff (.I ((s.toList.map fun i => g.L₀ + (b i - g.L₀) / d * d).insertionSort (· ≤ ·)))
    else 0
  let direct (i : Fin k) : ℤ := (2 : ℤ) ^ (k - 1) * τ.coeff (.D (b i))
  let bands (i : Fin k) (s : Finset (Fin k)) : ℤ :=
    if i ∉ s ∧ g.H / 4 ≤ f s ∧ f s < g.H / 2 then
      τ.coeff (.B (g.primeBucket (b i)) (g.groupBucket (f s))) else 0
  let joint (i : Fin k) (s : Finset (Fin k)) : ℤ :=
    let z := (univ : Finset (Fin k)) \ insert i s
    let u := g.groupBucket (f s)
    let v := g.groupBucket (f z)
    if i ∉ s ∧ z.Nonempty ∧ g.H / 4 ≤ min (f s) (f z) ∧ max (f s) (f z) < 3 * g.H / 5 then
      τ.coeff (.J (g.primeBucket (b i)) (min u v) (max u v)) else 0
  have hOld : |∑ s ∈ S, old s| ≤ 128 * A := by
    refine (abs_sum_le_card_int S old (fun s _ => ?_)).trans (mul_le_mul_of_nonneg_right hSi hA)
    dsimp [old]
    split_ifs <;> first | exact hτ.2 _ | simpa using hA
  have hDirect : |∑ i ∈ T, direct i| ≤ 7 * (64 * A) := by
    apply (abs_sum_le_card_int T direct (A := 64 * A) ?_).trans
      (mul_le_mul_of_nonneg_right hTi (by positivity))
    intro i _
    dsimp only [direct]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ (k - 1))]
    exact mul_le_mul hpow (hτ.2 _) (abs_nonneg _) (by norm_num)
  have hBoth (G : Fin k → Finset (Fin k) → ℤ) (hG : ∀ i s, |G i s| ≤ A) :
      |∑ i ∈ T, ∑ s ∈ S, G i s| ≤ 7 * (128 * A) := by
    refine (abs_sum_le_card_int T (fun i => ∑ s ∈ S, G i s) (A := 128 * A) (fun i _ => ?_)).trans
      (mul_le_mul_of_nonneg_right hTi (by positivity))
    exact (abs_sum_le_card_int S (G i) (fun s _ => hG i s)).trans (mul_le_mul_of_nonneg_right hSi hA)
  have hBands := hBoth bands (fun i s => by
    dsimp [bands]
    split_ifs
    · exact hτ.2 _
    · simpa using hA)
  have hJoint := hBoth joint (fun i s => by
    dsimp [joint]
    split_ifs
    · exact hτ.2 _
    · simpa using hA)
  change |((↑(τ.constant + (∑ s ∈ S, old s) + (∑ i ∈ T, direct i) +
    (∑ i ∈ T, ∑ s ∈ S, bands i s)) : ℝ) + (↑(∑ i ∈ T, ∑ s ∈ S, joint i s) : ℝ) / 2) / 10^8| ≤ _
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10^8), div_le_iff₀ (by positivity)]
  push_cast
  have h₁ : |(τ.constant : ℝ)| ≤ (A : ℝ) := by exact_mod_cast hτ.1
  have h₂ : |(↑(∑ s ∈ S, old s) : ℝ)| ≤ 128 * (A : ℝ) := by exact_mod_cast hOld
  have h₃ : |(↑(∑ i ∈ T, direct i) : ℝ)| ≤ 7 * (64 * (A : ℝ)) := by exact_mod_cast hDirect
  have h₄ : |(↑(∑ i ∈ T, ∑ s ∈ S, bands i s) : ℝ)| ≤ 7 * (128 * (A : ℝ)) := by exact_mod_cast hBands
  have h₅ : |(↑(∑ i ∈ T, ∑ s ∈ S, joint i s) : ℝ)| ≤ 7 * (128 * (A : ℝ)) := by exact_mod_cast hJoint
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(τ.constant : ℝ) + ↑(∑ s ∈ S, old s) + ↑(∑ i ∈ T, direct i) +
      ↑(∑ i ∈ T, ∑ s ∈ S, bands i s)| ≤ (A : ℝ) + 128 * A + 7 * (64 * A) + 7 * (128 * A) := by
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)
  norm_num [A] at htri h₅ ⊢
  linarith

def mesh : ℕ := 10 ^ 36

def cellLo (j : ℕ) : ℝ := (j : ℝ) / mesh

def cellHi (j : ℕ) : ℝ := (j + 1 : ℕ) / (mesh : ℝ)

def enlargedSlice {k : ℕ} (g : Layout) (j : Fin k → ℕ) : Set (Fin k → ℝ) :=
  {y | (∑ i, y i) = 1 ∧ (∀ i, g.cutoff ≤ y i) ∧
    ∀ i, y i ∈ Set.Icc (cellLo (j i) - 2 / (mesh : ℝ)) (cellHi (j i) + 2 / (mesh : ℝ))}

def wall {k : ℕ} (g : Layout) (y : Fin k → ℝ) : Prop :=
  ∃ s ∈ (properGroups : Finset (Finset (Fin k))), ∃ b ∈ Icc 0 g.H,
    (∑ i ∈ s, y i) = (b : ℝ) / g.H

def meetsWall {k : ℕ} (g : Layout) (j : Fin k → ℕ) : Prop :=
  ∃ y ∈ enlargedSlice g j, wall g y

/-- Charge the entire original box when its enlarged slice touches a proper wall. -/
def fineCoefficient {k : ℕ} (g : Layout) (F : (Fin k → ℝ) → ℝ) (j : Fin k → ℕ) : ℝ :=
  if (enlargedSlice g j).Nonempty then
    if meetsWall g j then 10 ^ 5 else sSup (F '' enlargedSlice g j)
  else 0

theorem fineCoefficient_bounds {k : ℕ} (g : Layout) (F : (Fin k → ℝ) → ℝ) (j : Fin k → ℕ)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 10 ^ 5) : 0 ≤ fineCoefficient g F j ∧ fineCoefficient g F j ≤ 10 ^ 5 := by
  unfold fineCoefficient
  split_ifs with hne hw
  · norm_num
  · obtain ⟨y, hy⟩ := hne
    have hb : BddAbove (F '' enlargedSlice g j) := ⟨10 ^ 5, fun _ hz => by
      obtain ⟨z, _, rfl⟩ := hz
      exact (hF z).2⟩
    exact ⟨(hF y).1.trans (le_csSup hb (Set.mem_image_of_mem F hy)),
      csSup_le ⟨F y, Set.mem_image_of_mem F hy⟩ fun _ hz => by
        obtain ⟨z, _, rfl⟩ := hz
        exact (hF z).2⟩
  · norm_num

theorem le_fineCoefficient {k : ℕ} (g : Layout) {F : (Fin k → ℝ) → ℝ} {j : Fin k → ℕ}
    (hF : ∀ y, F y ≤ 10 ^ 5) {y : Fin k → ℝ} (hy : y ∈ enlargedSlice g j) :
    F y ≤ fineCoefficient g F j := by
  rw [fineCoefficient, if_pos ⟨y, hy⟩]
  split_ifs
  · exact hF y
  · exact le_csSup ⟨10 ^ 5, fun _ hz => by obtain ⟨z, _, rfl⟩ := hz; exact hF z⟩
      (Set.mem_image_of_mem F hy)

/-- A surcharged box contributes only in the union of the proper-wall strips. -/
theorem enlarged_wall_strip {k : ℕ} {g : Layout} {j : Fin k → ℕ} {y : Fin k → ℝ}
    (hy : y ∈ enlargedSlice g j) (hwall : meetsWall g j) :
    ∃ s ∈ (properGroups : Finset (Finset (Fin k))), ∃ b ∈ Icc 0 g.H,
      |(∑ i ∈ s, y i) - (b : ℝ) / g.H| ≤ 5 * (k : ℝ) / mesh := by
  obtain ⟨z, hz, s, hs, b, hb, hEq⟩ := hwall
  refine ⟨s, hs, b, hb, ?_⟩
  rw [← hEq, ← sum_sub_distrib]
  calc _ ≤ ∑ i ∈ s, |y i - z i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, 5 / (mesh : ℝ) := by
      apply sum_le_sum
      intro i _
      have hy' := hy.2.2 i
      have hz' := hz.2.2 i
      have hwidth : cellHi (j i) - cellLo (j i) = 1 / (mesh : ℝ) := by
        unfold cellHi cellLo
        push_cast
        ring
      have hdiam : 5 / (mesh : ℝ) = 1 / (mesh : ℝ) + 2 / (mesh : ℝ) + 2 / (mesh : ℝ) := by ring
      rw [abs_le]
      exact ⟨by linarith [hy'.1, hz'.2, hdiam], by linarith [hy'.2, hz'.1, hdiam]⟩
    _ = (s.card : ℝ) * (5 / (mesh : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 5 * (k : ℝ) / mesh := by
      have hc : s.card ≤ k := by simpa using card_le_card (subset_univ s)
      calc _ ≤ (k : ℝ) * (5 / (mesh : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        _ = _ := by ring

private theorem enlargedSlice_segment {k : ℕ} {g : Layout} {j : Fin k → ℕ}
    {y z : Fin k → ℝ} (hy : y ∈ enlargedSlice g j) (hz : z ∈ enlargedSlice g j)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (fun i => (1 - a) * y i + a * z i) ∈ enlargedSlice g j := by
  obtain ⟨hySum, hyCut, hyBox⟩ := hy
  obtain ⟨hzSum, hzCut, hzBox⟩ := hz
  have hc (l u v : ℝ) (hu : l ≤ u) (hv : l ≤ v) : l ≤ (1 - a) * u + a * v := by
    have := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha'))
      (mul_le_mul_of_nonneg_left hv ha)
    linarith
  have hd (l u v : ℝ) (hu : u ≤ l) (hv : v ≤ l) : (1 - a) * u + a * v ≤ l := by
    have := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha'))
      (mul_le_mul_of_nonneg_left hv ha)
    linarith
  refine ⟨?_, fun i => hc _ _ _ (hyCut i) (hzCut i),
    fun i => ⟨hc _ _ _ (hyBox i).1 (hzBox i).1, hd _ _ _ (hyBox i).2 (hzBox i).2⟩⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hySum, hzSum]
  ring

private theorem ordered_floors_same {k : ℕ} {g : Layout} {j : Fin k → ℕ} {y z : Fin k → ℝ}
    (hH : 0 < g.H) (ht : 0 ≤ g.cutoff) (hy : y ∈ enlargedSlice g j) (hz : z ∈ enlargedSlice g j)
    (hnw : ¬ meetsWall g j) {s : Finset (Fin k)} (hs : s ∈ properGroups)
    (hle : groupFloor g y s ≤ groupFloor g z s) : groupFloor g y s = groupFloor g z s := by
  by_contra hne
  have hFy : groupFloor g y s < groupFloor g z s := lt_of_le_of_ne hle hne
  let u := (g.H : ℝ) * ∑ i ∈ s, y i
  let v := (g.H : ℝ) * ∑ i ∈ s, z i
  let b := groupFloor g z s
  have hHv : 0 < (g.H : ℝ) := Nat.cast_pos.mpr hH
  have hv : 0 ≤ v := mul_nonneg hHv.le (sum_nonneg fun i _ => ht.trans (hz.2.1 i))
  have hu : u < (b : ℝ) := (Nat.lt_floor_add_one u).trans_le (by exact_mod_cast hFy)
  have hb : (b : ℝ) ≤ v := Nat.floor_le hv
  have hvH : v ≤ g.H := by
    have hs' : (∑ i ∈ s, z i) ≤ 1 := by
      rw [← hz.1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => ht.trans (hz.2.1 i)
    simpa [v] using mul_le_mul_of_nonneg_left hs' hHv.le
  let a := ((b : ℝ) - u) / (v - u)
  have hd : 0 < v - u := by linarith
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu.le) hd.le
  have ha' : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hseg := enlargedSlice_segment hy hz ha ha'
  apply hnw
  refine ⟨_, hseg, s, hs, b, mem_Icc.mpr ⟨Nat.zero_le _, Nat.cast_le.mp (hb.trans hvH)⟩, ?_⟩
  rw [eq_div_iff hHv.ne']
  have he : ((∑ i ∈ s, ((1 - a) * y i + a * z i)) * (g.H : ℝ)) = u + a * (v - u) := by
    simp only [sum_add_distrib, ← mul_sum]
    dsimp [u, v]
    ring
  rw [he]
  dsimp [a]
  rw [div_mul_cancel₀ _ hd.ne']
  ring

/-- A nonsurcharged enlarged slice has a single value for all four table columns. -/
theorem score_constant_enlargedSlice {k : ℕ} (hk : 2 ≤ k) {g : Layout} (hH : 0 < g.H)
    (ht : 0 ≤ g.cutoff) (τ : Table) {j : Fin k → ℕ} {y z : Fin k → ℝ}
    (hy : y ∈ enlargedSlice g j) (hz : z ∈ enlargedSlice g j) (hnw : ¬ meetsWall g j) :
    score g τ y = score g τ z := by
  have h (s : Finset (Fin k)) (hs : s ∈ properGroups) : groupFloor g y s = groupFloor g z s := by
    rcases le_total (groupFloor g y s) (groupFloor g z s) with hle | hle
    · exact ordered_floors_same hH ht hy hz hnw hs hle
    · exact (ordered_floors_same hH ht hz hy hnw hs hle).symm
  apply score_congr_floors g τ
  · intro i
    have hs : ({i} : Finset (Fin k)) ∈ properGroups := by
      simp only [properGroups, mem_filter, mem_powerset, subset_univ, true_and, singleton_nonempty]
      intro h'
      have he := congrArg Finset.card h'
      simp at he
      omega
    simpa [groupFloor] using h {i} hs
  · intro s
    by_cases he : s = ∅
    · simp [groupFloor, he]
    by_cases hf : s = univ
    · simp [groupFloor, hf, hy.1, hz.1]
    exact h s (by simpa [properGroups, he, hf] using nonempty_iff_ne_empty.mpr he)

theorem fineCoefficient_of_constant {k : ℕ} {g : Layout} {j : Fin k → ℕ} {F : (Fin k → ℝ) → ℝ}
    {y : Fin k → ℝ} (hy : y ∈ enlargedSlice g j) (hnw : ¬ meetsWall g j)
    (hF : ∀ z ∈ enlargedSlice g j, F z = F y) : fineCoefficient g F j = F y := by
  rw [fineCoefficient, if_pos ⟨y, hy⟩, if_neg hnw]
  have he : F '' enlargedSlice g j = {F y} := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact Set.mem_singleton_iff.mpr (hF z hz)
    · rintro ht
      exact ⟨y, hy, (Set.mem_singleton_iff.mp ht).symm⟩
  rw [he, csSup_singleton]

end

end Goldbach.DS5Profile
