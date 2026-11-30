import GBLinnikAngularPackedConvolution
import GBLinnikAngularMomentFast
open Finset
namespace GBLinnikAngularMomentHistogram

def coeffArray (K d : ℕ) : Array ℕ := bucketArray (List.finRange K) (rawW K) (rawF K) d

theorem coeff_lookup (K d r : ℕ) (hr : r<d) :
    (coeffArray K d)[r]! = hist (univ : Finset (Fin K)) (rawW K) (rawF K) d r := by
  unfold coeffArray
  rw [bucket_lookup _ _ _ _ _ hr (List.nodup_finRange K),List.toFinset_finRange]

def digitEnergy (d b pp : ℕ) : ℕ :=
  ∑ r ∈ range d, (digit b pp r+digit b pp (r+d))^2

def arrayEnergy4 (d : ℕ) (A : Array ℕ) : ℕ :=
  let h := fun r => A[r]!
  let b := base d h
  digitEnergy d b ((pack b d h)^2)

theorem arrayEnergy4_eq (K d : ℕ) (hd : 0<d) :
    arrayEnergy4 d (coeffArray K d) =
      collision ((univ : Finset (Fin K)).product univ) (W2 K) (F2 K) d := by
  let U := (univ : Finset (Fin K)).product (univ : Finset (Fin K))
  let H := hist (univ : Finset (Fin K)) (rawW K) (rawF K) d
  have hA (r : ℕ) (hr : r∈range d) : (coeffArray K d)[r]! = H r := coeff_lookup _ _ _ (mem_range.mp hr)
  have hconv (r : ℕ) :
      conv d (fun i => (coeffArray K d)[i]!) (fun i => (coeffArray K d)[i]!) r = conv d H H r := by
    unfold conv
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    dsimp only
    rw [hA x hx,hA y hy]
  have h1 : arrayEnergy4 d (coeffArray K d) =
      ∑ r ∈ range d, (hist U (W2 K) (F2 K) d r)^2 := by
    unfold arrayEnergy4 digitEnergy
    dsimp only
    apply sum_congr rfl
    intro r hr
    change (convPacked d (fun i => (coeffArray K d)[i]!) r)^2 = _
    rw [convPacked_sound _ _ _ (mem_range.mp hr),hconv]
    have h : hist U (W2 K) (F2 K) d r = conv d H H r :=
      pair_hist_conv (univ : Finset (Fin K)) (rawW K) (rawF K) hd r
    rw [h]
  rw [h1]
  unfold collision
  change ∑ r ∈ range d, (hist U (W2 K) (F2 K) d r)^2 =
    ∑ r ∈ support U (F2 K) d, (hist U (W2 K) (F2 K) d r)^2
  have hsub : support U (F2 K) d ⊆ range d := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hd)
  symm
  apply sum_subset hsub
  intro r _ hr
  have he : U.filter (fun i => F2 K i%d=r) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    exact hr (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  simp [hist,he]

def n4radix (K q : ℕ) : ℤ :=
  ∑ d ∈ q.divisors, (d:ℤ)*ArithmeticFunction.moebius (q/d)*(arrayEnergy4 d (coeffArray K d):ℤ)

theorem n4radix_eq (K q : ℕ) : n4radix K q = num4 K q := by
  unfold n4radix num4 momentNum
  apply sum_congr rfl
  intro d hd
  rw [arrayEnergy4_eq _ _ (Nat.pos_of_mem_divisors hd)]

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.n4radix_eq
