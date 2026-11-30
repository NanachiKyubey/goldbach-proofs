import GBLinnikAngularMomentActual
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii

def residueFreq (i : ℕ) : ℕ := 2^(i+1)
def lhist (K d r : ℕ) : ℕ := hist (range K) (fun i => w3 K (i+1)) residueFreq d r

def stepHist (K d r : ℕ) : ℕ :=
  (if 2^(K-1)%d=r then 1 else 0) +
  (if 2^K%d=r then 1 else 0) +
  (if 2^(K+1)%d=r then 1 else 0)

/-- End weights advance as three extra coefficient-1 frequencies.
This exact positive recurrence caches the quadratic and quartic residue
histograms across the entire list of slab indices. -/
theorem increment_w3 {K i : ℕ} (hK : 4≤K) (hi : i<K) :
    w3 (K+1) (i+1) = w3 K (i+1)+
      (if i=K-2 then 1 else 0)+(if i=K-1 then 1 else 0) := by
  unfold w3
  split_ifs <;> omega

theorem lhist_step (K d r : ℕ) (hK : 4≤K) :
    lhist (K+1) d r = lhist K d r + stepHist K d r := by
  unfold lhist hist
  simp only [sum_filter]
  rw [sum_range_succ]
  have hpoint (i : ℕ) (hi : i∈range K) :
    (if residueFreq i%d=r then w3 (K+1) (i+1) else 0) =
      (if residueFreq i%d=r then w3 K (i+1) else 0) +
      (if i=K-2 then (if residueFreq (K-2)%d=r then 1 else 0) else 0) +
      (if i=K-1 then (if residueFreq (K-1)%d=r then 1 else 0) else 0) := by
    rw [increment_w3 hK (mem_range.mp hi)]
    by_cases h : residueFreq i%d=r
    · simp [h]
      split_ifs <;> simp_all <;> omega
    · simp [h]
      split_ifs <;> simp_all <;> omega
  have hsum := sum_congr rfl hpoint
  rw [hsum,sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq']
  have h2 : K-2∈range K := mem_range.mpr (by omega)
  have h1 : K-1∈range K := mem_range.mpr (by omega)
  have hw : w3 (K+1) (K+1)=1 := by simp [w3]
  rw [hw]
  simp only [if_pos h1,if_pos h2]
  unfold stepHist residueFreq
  rw [show K-2+1=K-1 by omega,show K-1+1=K by omega]
  omega

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.lhist_step
