import GBLinnikAngularExactRetained
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii

def sparseBlock (tab : Array (ℤ×ℤ)) (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    (l u : ℕ) : ℕ :=
  ∑ a∈(Ico l u).filter (fun a => q.Coprime a), rawEnv (sparseXY tab q a B W) K d q

theorem block_join (tab : Array (ℤ×ℤ)) (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    {l m u : ℕ} (hl : l≤m) (hu : m≤u) :
    sparseBlock tab K d q B W l m+sparseBlock tab K d q B W m u =
      sparseBlock tab K d q B W l u := by
  unfold sparseBlock
  simp only [sum_filter]
  exact sum_Ico_consecutive _ hl hu

theorem block_num (tab : Array (ℤ×ℤ)) (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ) :
    sparseBlock tab K d q B W 0 q = sparseNum tab K d q B W := by
  simp [sparseBlock,sparseNum,aSet,Nat.Ico_zero_eq_range]

theorem block_extend (tab : Array (ℤ×ℤ)) (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    {l m u v v' : ℕ} (hl : l≤m) (hu : m≤u)
    (h : sparseBlock tab K d q B W l m = v)
    (h' : sparseBlock tab K d q B W m u = v') :
    sparseBlock tab K d q B W l u = v+v' := by
  rw [←h,←h',block_join tab K d q B W hl hu]

end GBLinnikAngularExactRetained
