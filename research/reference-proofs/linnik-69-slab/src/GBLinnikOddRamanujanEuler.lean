import GBLinnikMajorAnalyticCompactMersenneFinite
import GBLinnikMajorAnalyticCompactMersenneTailBound
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

open Finset Filter Topology Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactSquaredEuler

noncomputable section

def oddRamTerm (h q : ℕ) : ℝ := if Odd q ∧ Squarefree q then ramScore q h else 0

def oddRamSeries (h : ℕ) : ℝ := ∑' q : ℕ, oddRamTerm h q

def oddPrimeSet (X : ℕ) : Finset ℕ := (Icc 1 X).filter (fun p => p.Prime ∧ Odd p)

def oddPrimeProduct (X : ℕ) : ℕ := ∏ p ∈ oddPrimeSet X, p

private theorem oddPrimeSet_mem {p X : ℕ} :
    p ∈ oddPrimeSet X ↔ p ≤ X ∧ p.Prime ∧ Odd p := by
  simp only [oddPrimeSet,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨_,h₁⟩,h₂,h₃⟩; exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨⟨h₂.one_le,h₁⟩,h₂,h₃⟩

theorem oddPrimeProduct_factors (X : ℕ) : (oddPrimeProduct X).primeFactors = oddPrimeSet X :=
  Nat.primeFactors_prod (fun _ hp => (oddPrimeSet_mem.mp hp).2.1)

theorem oddPrimeProduct_sf (X : ℕ) : Squarefree (oddPrimeProduct X) := by
  unfold oddPrimeProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (oddPrimeSet_mem.mp ha).2.1
      (oddPrimeSet_mem.mp hb).2.1).mpr hab)
  · exact fun p hp => (oddPrimeSet_mem.mp hp).2.1.squarefree

theorem oddPrimeProduct_odd (X : ℕ) : Odd (oddPrimeProduct X) := by
  unfold oddPrimeProduct
  have aux (s : Finset ℕ) (hs : ∀ p ∈ s, Odd p) : Odd (∏p∈s,p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n t hn ih =>
      rw [prod_insert hn]
      exact (hs n (mem_insert_self _ _)).mul (ih fun i hi => hs i (mem_insert_of_mem hi))
  exact aux _ fun _ hp => (oddPrimeSet_mem.mp hp).2.2

theorem oddSquarefree_dvd_oddPrimeProduct {q X : ℕ} (hq : q ≤ X) (hodd : Odd q)
    (hsf : Squarefree q) : q ∣ oddPrimeProduct X := by
  calc
    q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf).symm
    _ ∣ oddPrimeProduct X := by
      rw [Nat.prod_primeFactors_dvd_iff (oddPrimeProduct_sf X).ne_zero, oddPrimeProduct_factors]
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpo : Odd p := by
        apply Nat.not_even_iff_odd.mp
        intro he
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hpd))
      exact oddPrimeSet_mem.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsf.ne_zero) hpd).trans hq,
        Nat.prime_of_mem_primeFactors hp,hpo⟩

theorem oddRamTerm_summable {h : ℕ} (hh : 0<h) : Summable (oddRamTerm h) := by
  apply Summable.of_norm
  apply summable_of_sum_range_le (fun _ => norm_nonneg _)
    (c := ∑ d ∈ h.divisors, invPhi d*1.416)
  intro X
  have hA : (∑ q ∈ range X, ‖oddRamTerm h q‖) ≤
      ∑ q ∈ (sqOdds X).filter (fun q => 0<q), |ramScore q h| := by
    have hs : (range X).filter (fun q => Odd q ∧ Squarefree q) ⊆ (sqOdds X).filter (fun q => 0<q) := by
      intro q hq
      obtain ⟨hr,hodd,hsf⟩ := mem_filter.mp hq
      have hp := Nat.pos_of_ne_zero hsf.ne_zero
      exact mem_filter.mpr ⟨sqOdds_mem.mpr ⟨hp,(mem_range.mp hr).le,hodd,hsf⟩,hp⟩
    calc
      _ = ∑ q ∈ (range X).filter (fun q => Odd q ∧ Squarefree q), |ramScore q h| := by
        rw [sum_filter]
        apply sum_congr rfl
        intro q _
        by_cases hp : Odd q ∧ Squarefree q <;> simp [oddRamTerm,hp,Real.norm_eq_abs]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  refine hA.trans ((ram_tail_convolution 0 X h hh).trans ?_)
  calc
    _ ≤ ∑ d ∈ oddD h X, invPhi d*1.416 := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (invPhi_nonneg d)
      unfold oddTotTail
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (sqfree_phi2_cap (X/d))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun d _ _ => mul_nonneg (invPhi_nonneg d) (by norm_num))

private theorem support_divisor_ok {X q : ℕ} (hq : q ∈ (oddPrimeProduct X).divisors) :
    Odd q ∧ Squarefree q := by
  have hd := Nat.dvd_of_mem_divisors hq
  refine ⟨?_, (oddPrimeProduct_sf X).squarefree_of_dvd hd⟩
  apply Nat.not_even_iff_odd.mp
  intro he
  exact (Nat.not_even_iff_odd.mpr (oddPrimeProduct_odd X))
    (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hd))

/-- Signed Euler partial products converge to the true absolutely convergent
odd squarefree Ramanujan series, not to a finite numeric substitute. -/
theorem oddRam_euler_tendsto {h : ℕ} (hh : 0<h) :
    Tendsto (fun X : ℕ => ∏ p ∈ oddPrimeSet X, (1+primeRamCoeff h p)) atTop (𝓝 (oddRamSeries h)) := by
  classical
  let F (X : ℕ) := (oddPrimeProduct X).divisors ∪ range (X+1)
  have hF : Tendsto F atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range s
    filter_upwards [eventually_ge_atTop k] with X hX
    exact hk.trans ((Finset.range_mono (by omega : k ≤ X+1)).trans subset_union_right)
  have hlim := (oddRamTerm_summable hh).hasSum.comp hF
  have heq (X : ℕ) : (∑ q ∈ F X, oddRamTerm h q) =
      ∏ p ∈ oddPrimeSet X, (1+primeRamCoeff h p) := by
    rw [← ramScore_finite_product (fun p hp => (oddPrimeSet_mem.mp hp).2.1) h]
    change (∑ q ∈ F X, oddRamTerm h q) = ∑ q ∈ (oddPrimeProduct X).divisors, ramScore q h
    have he : ∑ q ∈ F X, oddRamTerm h q =
        ∑ q ∈ (oddPrimeProduct X).divisors, oddRamTerm h q := by
      symm
      apply Finset.sum_subset (show _ ⊆ F X from subset_union_left)
      intro q hq hnot
      have hr : q ∈ range (X+1) := (mem_union.mp hq).resolve_left hnot
      rw [oddRamTerm, ite_eq_right]
      rintro ⟨ho,hsf⟩
      exact hnot (Nat.mem_divisors.mpr
        ⟨oddSquarefree_dvd_oddPrimeProduct (Nat.le_of_lt_succ (mem_range.mp hr)) ho hsf,
          (oddPrimeProduct_sf X).ne_zero⟩)
    rw [he]
    exact sum_congr rfl fun q hq => by rw [oddRamTerm, ite_eq_left (support_divisor_ok hq)]
  exact hlim.congr' (Filter.Eventually.of_forall heq)

end
end GBLinnikMajorAnalyticCompactGeometryPull

#print axioms GBLinnikMajorAnalyticCompactGeometryPull.oddRam_euler_tendsto
