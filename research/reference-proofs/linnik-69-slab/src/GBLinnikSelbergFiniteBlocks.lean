import GBLinnikSelbergFiniteReference

open Finset
namespace GBLinnikSelbergFiniteReference
open GBLinnikSelbergWeighted

def batchTerm (index n : ℕ) : ℕ :=
  if Odd n ∧ Squarefree n then
    if index = 0 then 1 else
      let d := phiStarNat n
      if index = 1 then scale / d else
        let m := (selbergMaskRows[index-2]?.getD (1,1,1)).1
        if m.Coprime n then (scale*n+d-1)/d else 0
  else 0

def batch (a b i : ℕ) : ℕ := ∑ n ∈ Ico a b, batchTerm i n

def batchCode (a b : ℕ) : List ℕ := (List.range 10).map (batch a b)

theorem batch_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : ℕ) :
    batch a b i + batch b c i = batch a c i := by
  unfold batch
  exact Finset.sum_Ico_consecutive _ hab hbc

noncomputable section

theorem batch_cnt (z : ℕ) : batch 1 z 0 = (phiStarSet z).card := by
  calc
    _ = ∑ n ∈ phiStarSet z, (1:ℕ) := by
      unfold batch phiStarSet
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      simp [batchTerm]
    _ = _ := by simp

theorem batch_G (z : ℕ) : batch 1 z 1 = Gint scale z := by
  unfold batch Gint phiStarSet
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  simp [batchTerm]

theorem batch_A (z k : ℕ) :
    batch 1 z (k+2) =
      Aint scale z (selbergMaskRows[k]?.getD (1,1,1)).1 := by
  unfold batch Aint phiStarSet
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro n hn
  have h1 : ¬k+2=1 := by omega
  simp [batchTerm, h1]

end
end GBLinnikSelbergFiniteReference

namespace GBLinnikSelbergFiniteReference
open GBLinnikSelbergWeighted

private def filled (n d : ℕ) : Vector ℕ 10 :=
  Vector.ofFn fun i =>
    if i.val = 0 then 1 else if i.val = 1 then scale/d else
      let m := (selbergMaskRows[i.val-2]?.getD (1,1,1)).1
      if m.Coprime n then (scale*n+d-1)/d else 0

/-- All ten accumulators share a single primal-factor-list traversal. -/
def contribVector (n : ℕ) : Vector ℕ 10 :=
  if Odd n then
    let f := n.primeFactorsList
    if f.Nodup then filled n (f.map (·-2)).prod
    else Vector.replicate 10 0
  else Vector.replicate 10 0

theorem contribVector_get (n i : ℕ) (hi : i < 10) :
    (contribVector n)[i] = batchTerm i n := by
  unfold contribVector batchTerm
  by_cases ho : Odd n
  · have hn0 : n ≠ 0 := by rintro rfl; simp at ho
    rw [ite_eq_left ho]
    have eqv := Nat.squarefree_iff_nodup_primeFactorsList hn0
    by_cases hsq : Squarefree n
    · rw [ite_eq_left (eqv.mp hsq), ite_eq_left ⟨ho,hsq⟩]
      have hden : (n.primeFactorsList.map (·-2)).prod = phiStarNat n := by
        unfold phiStarNat
        rw [← Nat.toFinset_factors, List.prod_toFinset _ (eqv.mp hsq)]
      rw [hden]
      simp [filled]
    · rw [ite_eq_right (mt eqv.mpr hsq), ite_eq_right (fun hh => hsq hh.2)]
      simp
  · rw [ite_eq_right ho, ite_eq_right (fun hh => ho hh.1)]
    simp

/-- Executable per-interval fold over mathematical factor lists. -/
def batchVector (a b : ℕ) : Vector ℕ 10 :=
  (List.range' a (b-a)).foldl (fun v n => v.zipWith (·+·) (contribVector n))
    (Vector.replicate 10 0)

private theorem vector_fold_get (xs : List ℕ) (ini : Vector ℕ 10) (i : ℕ) (hi : i < 10) :
    (xs.foldl (fun v n => v.zipWith (·+·) (contribVector n)) ini)[i] =
      ini[i] + (xs.map (batchTerm i)).sum := by
  induction xs generalizing ini with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons,
      Vector.getElem_zipWith, contribVector_get, add_assoc]

theorem batchVector_get {a b : ℕ} (hab : a ≤ b) (i : ℕ) (hi : i < 10) :
    (batchVector a b)[i] = batch a b i := by
  unfold batchVector batch
  rw [vector_fold_get, Vector.getElem_replicate, zero_add, ← List.sum_toFinset _ List.nodup_range',
    List.toFinset_range'_1, Nat.add_sub_of_le hab]

end GBLinnikSelbergFiniteReference

#print axioms GBLinnikSelbergFiniteReference.batchVector_get

namespace GBLinnikSelbergFiniteReference
open GBLinnikSelbergWeighted

theorem batchVector_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (batchVector a b).zipWith (·+·) (batchVector b c) = batchVector a c := by
  ext i hi
  rw [Vector.getElem_zipWith, batchVector_get hab, batchVector_get hbc,
    batchVector_get (hab.trans hbc), batch_add hab hbc]

/-- A reflected row is only a ten-integer calculation; no arithmetic-function
    evaluation remains once the vector has been checked in batches. -/
def DirectedVector (v : Vector ℕ 10) : Prop :=
  ∀ i : Fin 8,
    let k := selbergMaskRows[i.val]?.getD (1,1,1)
    (2041*k.2.1) * v[i.val+2]^2 ≤ (1000*k.2.2) * scale * v[1] * v[0]^2

theorem directedRows_of_vector {z : ℕ} (hz : 1 ≤ z) {v : Vector ℕ 10}
    (he : batchVector 1 z = v) (hv : DirectedVector v) : DirectedRows scale z := by
  intro k hk
  obtain ⟨i,hi,hik⟩ := List.mem_iff_getElem.mp hk
  have hi8 : i < 8 := hi
  have hki : selbergMaskRows[i]?.getD (1,1,1) = k := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some, hik]
  subst v
  simpa only [batchVector_get hz, batch_cnt, batch_G, batch_A, hki] using hv ⟨i,hi8⟩

end GBLinnikSelbergFiniteReference

#print axioms GBLinnikSelbergFiniteReference.directedRows_of_vector
