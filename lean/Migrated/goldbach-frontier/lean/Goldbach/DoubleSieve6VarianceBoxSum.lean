import Goldbach.DoubleSieve6VarianceAssembly

/-! The exact whole factor assembled from nonnegative prime and box terms. -/

namespace Goldbach.DS6

open Finset DS5Plan DS5Variance
open scoped Classical

noncomputable section

private theorem wholeFactor_ext {s : Slot} {t : ℝ} {U V : WholeFactor s t}
    (hW : U.weight = V.weight) (hP : U.profile = V.profile) (hM : U.mass = V.mass) : U = V := by
  cases U
  cases V
  cases hW
  cases hP
  cases hM
  rfl

private instance wholeAddComm {s : Slot} {t : ℝ} :
    Std.Commutative (WholeFactor.add (s := s) (t := t)) where
  comm U V := wholeFactor_ext (funext fun X => funext fun n => add_comm (U.weight X n) (V.weight X n))
    (funext fun X => funext fun n => add_comm (U.profile X n) (V.profile X n)) (add_comm U.mass V.mass)

private instance wholeAddAssoc {s : Slot} {t : ℝ} :
    Std.Associative (WholeFactor.add (s := s) (t := t)) where
  assoc U V W := wholeFactor_ext
    (funext fun X => funext fun n => add_assoc (U.weight X n) (V.weight X n) (W.weight X n))
    (funext fun X => funext fun n => add_assoc (U.profile X n) (V.profile X n) (W.profile X n))
    (add_assoc U.mass V.mass W.mass)

private theorem eval_wholeFold {s : Slot} {t : ℝ} {ι : Type}
    (e : WholeFactor s t → ℝ) (he : ∀ U V, e (U.add V) = e U + e V)
    (T : Finset ι) (U : WholeFactor s t) (V : ι → WholeFactor s t) :
    e (T.fold WholeFactor.add U V) = e U + ∑ i ∈ T, e (V i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [fold_insert hi, he, ih, sum_insert hi]; ring

private abbrev CompositeDegree := ↥(Icc (1 : ℕ) 6)

private def BoxLabels.degreeWhole {J : ℕ} (b : BoxLabels J) (H : DirichletLZerosOnLine) (s : Slot)
    {g : Layout} (hJ : 0 < J) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7)
    (zero : WholeFactor s g.cutoff) (d : CompositeDegree) : WholeFactor s g.cutoff :=
  let hk := mem_Icc.mp d.property
  (univ : Finset (FineCell J (d.val + 1))).fold WholeFactor.add zero fun j =>
    (WholeFactor.fine H hJ (by omega : 2 ≤ d.val + 1) (by omega : d.val + 1 ≤ 7) s ht ht' j).smul
      (b.degreeCoeff j) (div_nonneg (b.composite_nonneg _ _) (Nat.cast_nonneg _))

private def BoxLabels.boxSum {J : ℕ} (b : BoxLabels J) (H : DirichletLZerosOnLine) (s : Slot)
    {g : Layout} (hJ : 0 < J) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) :
    WholeFactor s g.cutoff :=
  let U := WholeFactor.prime H s (by linarith : 0 < g.cutoff) (by linarith : g.cutoff < 1)
  (univ : Finset CompositeDegree).fold WholeFactor.add (U.smul _ b.prime_nonneg)
    (b.degreeWhole H s hJ ht ht' (U.smul 0 le_rfl))

private theorem sum_degrees (f : ℕ → ℝ) : (∑ k : CompositeDegree, f k.val) = ∑ k ∈ Icc 1 6, f k := by
  exact sum_attach (s := Icc (1 : ℕ) 6) _

private theorem BoxLabels.boxSum_weight {J : ℕ} (b : BoxLabels J) (H : DirichletLZerosOnLine) (s : Slot)
    {g : Layout} (hJ : 0 < J) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) (X n : ℕ) :
    (b.boxSum H s hJ ht ht').weight X n = b.prime * primeWeight s g.cutoff X n +
      ∑ k ∈ Icc 1 6, ∑ j : FineCell J (k + 1), b.degreeCoeff j * fineWeight s g j X n := by
  unfold BoxLabels.boxSum
  rw [eval_wholeFold (fun U => U.weight X n) (fun _ _ => rfl)]
  congr 1
  rw [← sum_degrees (fun k => ∑ j : FineCell J (k + 1), b.degreeCoeff j * fineWeight s g j X n)]
  apply sum_congr rfl
  intro k _
  unfold BoxLabels.degreeWhole
  rw [eval_wholeFold (fun U => U.weight X n) (fun _ _ => rfl)]
  change 0 * primeWeight s g.cutoff X n + (∑ j : FineCell J (k.val + 1),
    b.degreeCoeff j * fineWeight s g j X n) = _
  ring

/-- An exact, physical boxed whole weight carrying its finite continuous
profile and the full step-window estimate. -/
def BoxLabels.wholeFactor {J : ℕ} (b : BoxLabels J) (H : DirichletLZerosOnLine) (s : Slot)
    {g : Layout} (hJ : 0 < J) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) :
    WholeFactor s g.cutoff :=
  let U := b.boxSum H s hJ ht ht'
  have hW (X : ℕ) (hX : 16 ≤ X) : b.weight s g.cutoff X = U.weight X := by
    funext n
    exact (b.weight_eq_sum hJ ht s hX n).trans (b.boxSum_weight H s hJ ht ht' X n).symm
  { U with
    weight := b.weight s g.cutoff
    atom := by
      obtain ⟨C, hC, M, _, hM⟩ := U.atom
      exact ⟨C, hC, max 16 M, by omega, fun X hX n hn => by
        rw [hW X ((le_max_left ..).trans hX)]
        exact hM X ((le_max_right ..).trans hX) n hn⟩
    variance := by
      obtain ⟨C, K, hC, M, _, hM⟩ := U.variance
      refine ⟨C, K, hC, max 16 M, by omega, fun X hX d h hd hh hspan => ?_⟩
      simpa only [step, dsWC, hW X ((le_max_left ..).trans hX)] using
        hM X ((le_max_right ..).trans hX) d h hd hh hspan }

theorem BoxLabels.wholeFactor_mass {J : ℕ} (b : BoxLabels J) (H : DirichletLZerosOnLine) (s : Slot)
    {g : Layout} (hJ : 0 < J) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) :
    (b.wholeFactor H s hJ ht ht').mass = b.prime +
      ∑ k ∈ Icc 1 6, ∑ j : FineCell J (k + 1), b.degreeCoeff j * fineMass g j := by
  change (b.boxSum H s hJ ht ht').mass = _
  unfold BoxLabels.boxSum
  rw [eval_wholeFold WholeFactor.mass (fun _ _ => rfl)]
  change b.prime * 1 + _ = _
  rw [mul_one]
  congr 1
  rw [← sum_degrees (fun k => ∑ j : FineCell J (k + 1), b.degreeCoeff j * fineMass g j)]
  apply sum_congr rfl
  intro k _
  unfold BoxLabels.degreeWhole
  rw [eval_wholeFold WholeFactor.mass (fun _ _ => rfl)]
  change 0 * 1 + (∑ j : FineCell J (k.val + 1), b.degreeCoeff j * fineMass g j) = _
  ring

end

end Goldbach.DS6
