import GBLinnikAngularMomentQCharge
open Finset
namespace GBLinnikAngularMomentHistogram

def bucketStep {ι : Type*} (w f : ι→ℕ) (d : ℕ) (a : Array ℕ) (i : ι) : Array ℕ :=
  a.modify (f i%d) (fun n => n+w i)

def bucketArray {ι : Type*} (l : List ι) (w f : ι→ℕ) (d : ℕ) : Array ℕ :=
  l.foldl (bucketStep w f d) (Array.replicate d 0)

theorem bucket_size {ι : Type*} (l : List ι) (w f : ι→ℕ) (d : ℕ) (a : Array ℕ) :
    (l.foldl (bucketStep w f d) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp [List.foldl_cons,ih,bucketStep]

theorem bucket_lookup_add {ι : Type*} (l : List ι) (w f : ι→ℕ) (d r : ℕ)
    (a : Array ℕ) (hr : r<a.size) :
    (l.foldl (bucketStep w f d) a)[r]! =
      a[r]! + (l.map (fun i => if f i%d=r then w i else 0)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    have hh : r < (bucketStep w f d a i).size := by simpa [bucketStep] using hr
    rw [List.foldl_cons,ih _ hh]
    have hb : (bucketStep w f d a i)[r]! =
        a[r]! + (if f i%d=r then w i else 0) := by
      unfold bucketStep
      have ha : r < (a.modify (f i%d) (fun n => n+w i)).size := hh
      rw [getElem!_pos (a.modify (f i%d) (fun n => n+w i)) r ha,
        getElem!_pos a r hr,Array.getElem_modify ha]
      split_ifs <;> simp
    rw [hb,List.map_cons,List.sum_cons,add_assoc]

theorem bucket_lookup {ι : Type*} [DecidableEq ι] (l : List ι) (w f : ι→ℕ)
    (d r : ℕ) (hr : r<d) (hn : l.Nodup) :
    (bucketArray l w f d)[r]! = hist l.toFinset w f d r := by
  unfold bucketArray
  rw [bucket_lookup_add l w f d r _ (by simpa using hr)]
  rw [getElem!_pos _ _ (by simpa using hr)]
  simp only [Array.getElem_replicate,zero_add,hist,sum_filter]
  exact (List.sum_toFinset _ hn).symm

def collisionFast {ι : Type*} (l : List ι) (w f : ι→ℕ) (d : ℕ) : ℕ :=
  let h := bucketArray l w f d
  ∑ r ∈ range d, h[r]!^2

theorem collisionFast_eq {ι : Type*} [DecidableEq ι] (l : List ι) (w f : ι→ℕ) {d : ℕ}
    (hd : 0<d) (hn : l.Nodup) :
    collisionFast l w f d = collision l.toFinset w f d := by
  unfold collisionFast collision
  dsimp only
  have hs : support l.toFinset f d ⊆ range d := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hd)
  rw [show (∑ r ∈ range d, (bucketArray l w f d)[r]!^2) =
    (∑ r ∈ range d, (hist l.toFinset w f d r)^2) by
      apply sum_congr rfl
      intro r hr
      rw [bucket_lookup _ _ _ _ _ (mem_range.mp hr) hn]]
  symm
  apply sum_subset hs
  intro r _ hr
  have h : (l.toFinset.filter (fun i => f i%d=r)).Nonempty → False := by
    rintro ⟨i,hi⟩
    exact hr (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have he : l.toFinset.filter (fun i => f i%d=r) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    exact h
  simp [hist,he]

def momentFast {ι : Type*} (l : List ι) (w f : ι→ℕ) (q : ℕ) : ℤ :=
  ∑ d ∈ q.divisors, (d:ℤ)*ArithmeticFunction.moebius (q/d)*(collisionFast l w f d:ℤ)

theorem momentFast_eq {ι : Type*} [DecidableEq ι] (l : List ι) (w f : ι→ℕ)
    (q : ℕ) (hn : l.Nodup) :
    momentFast l w f q = momentNum l.toFinset w f q := by
  unfold momentFast momentNum
  apply sum_congr rfl
  intro d hd
  rw [collisionFast_eq _ _ _ (Nat.pos_of_mem_divisors hd) hn]

def n2fast (K q : ℕ) : ℤ := momentFast (List.finRange K) (rawW K) (rawF K) q
def n4fast (K q : ℕ) : ℤ :=
  momentFast ((List.finRange K).product (List.finRange K)) (W2 K) (F2 K) q

theorem n2fast_eq (K q : ℕ) : n2fast K q = num2 K q := by
  unfold n2fast num2
  rw [momentFast_eq _ _ _ _ (List.nodup_finRange K),List.toFinset_finRange]

theorem n4fast_eq (K q : ℕ) : n4fast K q = num4 K q := by
  unfold n4fast num4
  let l := (List.finRange K).product (List.finRange K)
  change momentFast l (W2 K) (F2 K) q = _
  have hn : l.Nodup := List.Nodup.product (List.nodup_finRange K) (List.nodup_finRange K)
  have h := momentFast_eq l (W2 K) (F2 K) q hn
  have he : l.toFinset = (univ : Finset (Fin K)).product univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      apply List.mem_toFinset.mpr
      change (x.1,x.2) ∈ (List.finRange K ×ˢ List.finRange K)
      exact List.mem_product.mpr ⟨by simp,by simp⟩
  rw [he] at h
  exact h

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.n4fast_eq
