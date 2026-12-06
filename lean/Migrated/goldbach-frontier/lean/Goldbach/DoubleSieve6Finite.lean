import Goldbach.DoubleSieve6FiniteMean
import Goldbach.DoubleSieve6FiniteResidual

/-! A finite partition carries the data that the signed mean and peak
checks consume. The two witness slots need not have the same partition. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory Set
open scoped Classical Function

noncomputable section

structure DegreePartition (g : Grid) (t : ℚ) (n : ℕ) where
  count : ℕ
  simplex : Fin count → Simplex n
  sample : Fin count → Point (n + 1)
  massBounds : Fin count → Interval
  cuts : ∀ i, (simplex i).chamberCheck (sample i) g = true
  disjoint : Pairwise (AEDisjoint volume on fun i => (simplex i).hull g)
  cover : (⋃ i, (simplex i).hull g) = sortedSlice t n
  mass : ∀ i, (massBounds i).Contains (∫ x in (simplex i).hull g, density x)

private theorem DegreePartition.within {n : ℕ} {g : Grid} {t : ℚ} (S : DegreePartition g t n)
    (i : Fin S.count) : (S.simplex i).hull g ⊆ sortedSlice t n := by
  rw [← S.cover]
  exact subset_iUnion (fun j => (S.simplex j).hull g) i

/-- The generated cells cover every composite type that the frozen peak
condition tests, including sorting ties away from the grid walls. -/
theorem DegreePartition.comparison_cover {n : ℕ} {g : Grid} {t : ℚ} (S : DegreePartition g t n)
    (hg : g.Valid t) {u : Fin (n + 1) → ℝ} (hu : g.openType (.composite (n + 1) u)) :
    ∃ i, Comparisons g (S.sample i).below u := by
  let x := fun j : Fin n => u j.castSucc
  have hu' : DS5Plan.closeSlice x = u := closeSlice_recover hu.2.2.1
  have hx : x ∈ sortedSlice t n := by
    change Monotone (DS5Plan.closeSlice x) ∧ _
    rw [hu']
    exact ⟨hu.2.1, fun j => hg.exponent_eq ▸ hu.2.2.2.1 j⟩
  rw [← S.cover, mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  have h := Simplex.chamberCheck_sound hg (S.cuts i) hi (by rwa [hu'])
  simpa only [hu'] using h

def DegreePartition.price {n : ℕ} {g : Grid} {t : ℚ} (S : DegreePartition g t n) (c : Fin S.count → ℝ) : Interval :=
  ⟨∑ i, ((S.massBounds i).charge (c i)).low, ∑ i, ((S.massBounds i).charge (c i)).high⟩

/-- The lower and upper directed mass endpoints can be accumulated after the
actual coefficient signs have been applied. -/
theorem DegreePartition.price_sound {n : ℕ} {g : Grid} {t : ℚ} (S : DegreePartition g t n)
    (hn : 1 ≤ n) (hg : g.Valid t) (ht : 0 < (t : ℝ)) (f : RoughType → ℝ) (c : Fin S.count → ℝ)
    (hc : ∀ i x, x ∈ (S.simplex i).hull g → g.openType (.composite (n + 1) (DS5Plan.closeSlice x)) →
      f (.composite (n + 1) (DS5Plan.closeSlice x)) = c i) :
    (S.price c).Contains (∫ x in sortedSlice t n, f (.composite (n + 1) (DS5Plan.closeSlice x)) /
      ∏ i, DS5Plan.closeSlice x i) := by
  rw [degree_mean_from_cells hn hg ht S.simplex S.within S.disjoint S.cover f c hc]
  unfold Interval.Contains DegreePartition.price
  constructor
  · exact sum_le_sum (s := univ) fun (i : Fin S.count) _ => (Interval.charge_sound (S.mass i) (c i)).1
  · exact sum_le_sum (s := univ) fun (i : Fin S.count) _ => (Interval.charge_sound (S.mass i) (c i)).2

/-- A twice-scaled score numerator, computed at a sample, is the signed
integrand value used on its whole open chamber. -/
theorem DegreePartition.score_price {n : ℕ} {g : Grid} {t : ℚ} (S : DegreePartition g t n)
    (hn : 1 ≤ n) (hg : g.Valid t) (ht : 0 < (t : ℝ)) (D : NatTable) :
    let c (i : Fin S.count) := ((eval g D (S.sample i).below).value : ℝ) / (2 * D.scale)
    (S.price c).Contains (∫ x in sortedSlice t n,
      D.table.score g (.composite (n + 1) (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) := by
  apply S.price_sound hn hg ht
  intro i x hx ho
  exact (eval_score g t hg D _ _ (Simplex.chamberCheck_sound hg (S.cuts i) hx ho)).symm

/-- The entire type mean adds one prime atom and the prices of the composite
degrees specified by the frozen exponent. -/
theorem typeMean_interval {t : ℚ} (f : RoughType → ℝ) (prime : Interval)
    (degree : ℕ → Interval) (hPrime : prime.Contains (f .prime))
    (hDegree : ∀ n ∈ Finset.Icc 1 (⌈(1 / t : ℚ)⌉₊ - 2), (degree n).Contains
      (∫ x : Fin n → ℝ in sortedSlice t n, f (.composite (n + 1) (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i)) :
    (⟨prime.low + ∑ n ∈ Finset.Icc 1 (⌈(1 / t : ℚ)⌉₊ - 2), (degree n).low,
      prime.high + ∑ n ∈ Finset.Icc 1 (⌈(1 / t : ℚ)⌉₊ - 2), (degree n).high⟩ : Interval).Contains
      (typeMean t f) := by
  exact ⟨add_le_add hPrime.1 (sum_le_sum fun n hn => (hDegree n hn).1),
    add_le_add hPrime.2 (sum_le_sum fun n hn => (hDegree n hn).2)⟩

end
end Goldbach.DS6.Finite
