import Goldbach.DoubleSieveDefs
import Goldbach.PowerSavingShellAuxFourier
import Goldbach.ProgressionAuxResidues

/-! # Double sieve · V: Parseval and the reindexing from step windows to residue classes

For an arbitrary sequence `a` (in place of `vM - unitDensity d`), the private lemmas of
`PowerSavingRankRangeAuxReindex` are repeated: the grid mean of
`expSum a (Y X) α · negativeBlock length (d α)` is the sum of the squares of the progression sums
`∑_{j < length} a (τ + d j)`, and `d` times it is at most the sum over all clipped windows
`(s - h, s] ∩ [1, 2X]`, `h = d · length`, and all residue classes modulo `d` of the squared class
sums. -/

namespace Goldbach.DsV

open Finset
open scoped Classical

noncomputable section

/-- Start `s` represents the interval `(s - h, s]` clipped to `[1, hi]`. -/
def cWin (hi h s : ℕ) : Finset ℕ := Ioc (min hi (s - h)) (min hi s)

/-- Sum of a sequence over a residue class in a clipped window. -/
def classSumW {d : ℕ} (a : ℕ → ℂ) (hi h s : ℕ) (z : ZMod d) : ℂ :=
  ∑ n ∈ (cWin hi h s).filter (fun n : ℕ => (n : ZMod d) = z), a n

private def padded (a : ℕ → ℂ) (hi h n : ℕ) : ℂ :=
  if n ∈ Ioc h (h + hi) then a (n - h) else 0

private def coefficient (a : ℕ → ℂ) (hi d length t : ℕ) : ℂ :=
  ∑ j ∈ range length, padded a hi (d * length) (t + d * j)

private lemma step_product (a : ℕ → ℂ) (N d length : ℕ) (α : ℝ) :
    expSum a N α * negativeBlock length ((d : ℝ) * α) =
      ∑ t ∈ Icc (d + 1) (d * length + N),
        coefficient a N d length t * e (((t : ℝ) - (d * length : ℕ)) * α) := by
  let h := d * length
  rw [expSum, negativeBlock, mul_sum]
  simp_rw [coefficient, sum_mul]
  rw [sum_comm (s := Icc (d + 1) (h + N))]
  refine sum_congr rfl fun j hj => ?_
  have hspan : d * j + d ≤ h := by
    have := Nat.mul_le_mul_left d (show j + 1 ≤ length from mem_range.mp hj)
    simpa only [Nat.mul_add, Nat.mul_one, h] using this
  simp only [padded, ite_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun t _ => t + d * j - h) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := mem_Ioc.mp (mem_filter.mp ht).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro t ht u hu he
    have ht' := (mem_Ioc.mp (mem_filter.mp ht).2).1
    have hu' := (mem_Ioc.mp (mem_filter.mp hu).2).1
    omega
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine ⟨n + h - d * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Ioc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
  · intro t ht
    have ht' := (mem_Ioc.mp (mem_filter.mp ht).2).1
    rw [mul_assoc, ← Fourier.e_add]
    congr 2
    dsimp only [h]
    push_cast [Nat.cast_sub ht'.le]
    ring

private lemma grid_mean_eq_coefficients (a : ℕ → ℂ) {X d length : ℕ} (hh : d * length ≤ X) :
    gridMean (P X) (grid (P X)) (fun α => expSum a (Y X) α * negativeBlock length ((d : ℝ) * α)) =
      ∑ t ∈ Icc (d + 1) (d * length + Y X), ‖coefficient a (Y X) d length t‖ ^ 2 := by
  have hbound : d * length + Y X < P X := by
    have := PowerSavingShell.twice_Y_lt_P X
    unfold Y at *
    omega
  have hP : 0 < P X := by omega
  have hFourier := Fourier.parseval_gen (P X) hP (Icc (d + 1) (d * length + Y X))
    (coefficient a (Y X) d length) (fun t => (t : ℤ) - (d * length : ℕ)) (by
      intro t ht u hu hdvd
      have ht' := (mem_Icc.mp ht).2
      have hu' := (mem_Icc.mp hu).2
      have hdvd' : (P X : ℤ) ∣ (t : ℤ) - (u : ℤ) := by
        simpa only [sub_sub_sub_cancel_right] using hdvd
      have hzero := Int.eq_zero_of_abs_lt_dvd hdvd'
        (show |(t : ℤ) - (u : ℤ)| < (P X : ℤ) by rw [abs_lt]; omega)
      omega)
  have hphase (t k : ℕ) :
      (((t : ℤ) - (d * length : ℕ) : ℤ) : ℝ) * k / P X =
        ((t : ℝ) - (d * length : ℕ)) * gridPoint (P X) k := by
    simp [gridPoint, mul_div_assoc]
  simp_rw [hphase] at hFourier
  unfold gridMean grid
  simp_rw [step_product]
  rw [hFourier, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hP.ne')]

private lemma mem_cWin {hi h s n : ℕ} :
    n ∈ cWin hi h s ↔ n + h ∈ Ioc s (s + h) ∧ n + h ∈ Ioc h (h + hi) := by
  simp only [cWin, mem_Ioc]
  omega

private def offsetResidue (d h s b : ℕ) : ZMod d := (b : ZMod d) + (s + 1 : ℕ) - (h : ℕ)

private lemma offsetResidue_inj {d h s b b' : ℕ} (hb : b < d) (hb' : b' < d)
    (he : offsetResidue d h s b = offsetResidue d h s b') : b = b' := by
  unfold offsetResidue at he
  have hcast := add_right_cancel (sub_left_inj.mp he)
  simpa only [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hb'] using
    congrArg ZMod.val hcast

private lemma sum_offsetResidue {d : ℕ} [NeZero d] (h s : ℕ) (f : ZMod d → ℝ) :
    ∑ b ∈ range d, f (offsetResidue d h s b) = ∑ z : ZMod d, f z := by
  refine sum_bij (fun b _ => offsetResidue d h s b) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro b hb b' hb' he
    exact offsetResidue_inj (mem_range.mp hb) (mem_range.mp hb') he
  · intro z _
    let a : ZMod d := z + (h : ZMod d) - (s + 1 : ℕ)
    refine ⟨a.val, mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [offsetResidue, ZMod.natCast_zmod_val]
    dsimp only [a]
    abel

private lemma point_residue {d h s b j : ℕ} (hp : h ≤ Progression.point s d b j) :
    ((Progression.point s d b j - h : ℕ) : ZMod d) = offsetResidue d h s b := by
  rw [Nat.cast_sub hp]
  simp [Progression.point, offsetResidue, add_left_comm]

private lemma coefficient_eq_class (a : ℕ → ℂ) {hi d length s b : ℕ} (hd : 0 < d) (hb : b < d) :
    coefficient a hi d length (s + 1 + b) =
      classSumW a hi (d * length) s (offsetResidue d (d * length) s b) := by
  let h := d * length
  have hpoint (j : ℕ) : s + 1 + b + d * j = Progression.point s d b j := by
    simp only [Progression.point, add_assoc]
  simp only [coefficient, hpoint, padded, ← sum_filter, classSumW]
  refine sum_bij (fun j _ => Progression.point s d b j - h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    have hw := Progression.point_lt_in_window (s := s) hb (mem_range.mp hj)
    have hh := (mem_Ioc.mp hp).1.le
    apply mem_filter.mpr
    refine ⟨mem_cWin.mpr ?_, point_residue hh⟩
    rw [Nat.sub_add_cancel hh]
    exact ⟨mem_Ioc.mpr hw, hp⟩
  · intro i hi' j hj he
    have hiH := (mem_Ioc.mp (mem_filter.mp hi').2).1
    have hjH := (mem_Ioc.mp (mem_filter.mp hj).2).1
    exact (Progression.point_inj hd hb hb (by omega : Progression.point s d b i =
      Progression.point s d b j)).2
  · intro n hn
    obtain ⟨hnW, hnz⟩ := mem_filter.mp hn
    obtain ⟨b', hb', j, hj, hp⟩ := Progression.point_surj hd (mem_cWin.mp hnW).1
    have he : Progression.point s d b' j - h = n := by omega
    have hbEq := offsetResidue_inj (mem_range.mp hb') hb (calc
      _ = ((Progression.point s d b' j - h : ℕ) : ZMod d) := (point_residue (by omega)).symm
      _ = _ := by rw [he]; exact hnz)
    subst b'
    exact ⟨j, mem_filter.mpr ⟨hj, by rw [hp]; exact (mem_cWin.mp hnW).2⟩, he⟩

private lemma sum_coefficients_le_shifts (a : ℕ → ℂ) (hi d length b : ℕ) (hb : b < d) :
    ∑ t ∈ Icc (d + 1) (d * length + hi), ‖coefficient a hi d length t‖ ^ 2 ≤
      ∑ s ∈ range (d * length + hi), ‖coefficient a hi d length (s + 1 + b)‖ ^ 2 := by
  let support := Icc (d + 1) (d * length + hi)
  calc
    _ = ∑ s ∈ (range (d * length + hi)).filter (fun s => s + 1 + b ∈ support),
        ‖coefficient a hi d length (s + 1 + b)‖ ^ 2 := by
      refine sum_bij (fun t _ => t - (1 + b)) ?_ ?_ ?_ ?_
      · intro t ht
        have ht' := mem_Icc.mp ht
        have hid : t - (1 + b) + 1 + b = t := by omega
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [hid]⟩
      · intro t ht u hu he
        have ht' := (mem_Icc.mp ht).1
        have hu' := (mem_Icc.mp hu).1
        omega
      · intro s hs
        exact ⟨s + 1 + b, (mem_filter.mp hs).2, by omega⟩
      · intro t ht
        have ht' := (mem_Icc.mp ht).1
        rw [show t - (1 + b) + 1 + b = t by omega]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- Parseval on the grid and the average over the `d` offsets of each residue-class window, for
an arbitrary sequence. -/
theorem grid_le_class_variance (a : ℕ → ℂ) {X d length : ℕ} [NeZero d] (hh : d * length ≤ X) :
    (d : ℝ) * gridMean (P X) (grid (P X))
        (fun α => expSum a (Y X) α * negativeBlock length ((d : ℝ) * α)) ≤
      ∑ s ∈ range (d * length + Y X), ∑ z : ZMod d,
        ‖classSumW a (Y X) (d * length) s z‖ ^ 2 := by
  rw [grid_mean_eq_coefficients a hh]
  have hcopies : (∑ _b ∈ range d, ∑ t ∈ Icc (d + 1) (d * length + Y X),
      ‖coefficient a (Y X) d length t‖ ^ 2) =
      (d : ℝ) * ∑ t ∈ Icc (d + 1) (d * length + Y X), ‖coefficient a (Y X) d length t‖ ^ 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← hcopies]
  refine (sum_le_sum (s := range d) fun b hb =>
    sum_coefficients_le_shifts a (Y X) d length b (mem_range.mp hb)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ b ∈ range d,
        ‖classSumW a (Y X) (d * length) s (offsetResidue d (d * length) s b)‖ ^ 2 :=
      sum_congr rfl fun b hb => by rw [coefficient_eq_class a (NeZero.pos d) (mem_range.mp hb)]
    _ = _ := sum_offsetResidue (d * length) s
      (fun z => ‖classSumW a (Y X) (d * length) s z‖ ^ 2)

end

end Goldbach.DsV
