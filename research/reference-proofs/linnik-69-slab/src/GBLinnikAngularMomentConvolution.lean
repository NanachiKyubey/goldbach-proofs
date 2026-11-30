import GBLinnikAngularMomentRecurrence
open Finset
namespace GBLinnikAngularMomentHistogram

def conv (d : ℕ) (u v : ℕ→ℕ) (r : ℕ) : ℕ :=
  ∑ x ∈ range d, ∑ y ∈ range d, if (x+y)%d=r then u x*v y else 0

lemma weighted_hist {ι : Type*} (s : Finset ι) (w f : ι→ℕ) {d : ℕ} (hd : 0<d)
    (A : ℕ→ℕ) :
    ∑ i ∈ s, w i*A (f i%d) = ∑ x ∈ range d, hist s w f d x*A x := by
  classical
  have hm (i : ι) (hi : i∈s) : f i%d∈range d := mem_range.mpr (Nat.mod_lt _ hd)
  rw [←sum_fiberwise_of_maps_to hm (fun i => w i*A (f i%d))]
  apply sum_congr rfl
  intro x hx
  unfold hist
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem pair_hist_conv {ι : Type*} (s : Finset ι) (w f : ι→ℕ) {d : ℕ}
    (hd : 0<d) (r : ℕ) :
    hist (s.product s) (fun (p : ι×ι) => w p.1*w p.2)
      (fun p => f p.1+f p.2) d r =
      conv d (hist s w f d) (hist s w f d) r := by
  classical
  unfold hist at ⊢
  -- Rewrite only the pair-set histogram to avoid unfolding each grouped factor.
  change (∑ p ∈ (s.product s).filter (fun (p : ι×ι) => (f p.1+f p.2)%d=r), w p.1*w p.2) =
    conv d (hist s w f d) (hist s w f d) r
  rw [sum_filter]
  let A := fun x y : ℕ => if (x+y)%d=r then 1 else 0
  have hx : (∑ p ∈ s.product s, if (f p.1+f p.2)%d=r then w p.1*w p.2 else 0) =
      ∑ i ∈ s, w i*(∑ j ∈ s, w j*A (f i%d) (f j%d)) := by
    trans (∑ i ∈ s, ∑ j ∈ s, if (f i+f j)%d=r then w i*w j else 0)
    · exact Finset.sum_product s s (fun p : ι×ι => if (f p.1+f p.2)%d=r then w p.1*w p.2 else 0)
    · apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold A
      rw [←Nat.add_mod]
      split <;> simp
  rw [hx]
  simp_rw [weighted_hist s w f hd (A _)]
  rw [weighted_hist s w f hd (fun x => ∑ y ∈ range d, hist s w f d y*A x y)]
  unfold conv
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  unfold A
  split <;> simp [mul_assoc]

theorem conv_add_left (d : ℕ) (u v w : ℕ→ℕ) (r : ℕ) :
    conv d (fun a => u a+v a) w r = conv d u w r+conv d v w r := by
  unfold conv
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  split <;> simp [add_mul]

theorem conv_add_right (d : ℕ) (u v w : ℕ→ℕ) (r : ℕ) :
    conv d u (fun a => v a+w a) r = conv d u v r+conv d u w r := by
  unfold conv
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  split <;> simp [mul_add]

theorem conv_comm (d : ℕ) (u v : ℕ→ℕ) (r : ℕ) : conv d u v r=conv d v u r := by
  unfold conv
  rw [sum_comm]
  simp_rw [add_comm, mul_comm]

theorem cached_pair_step (K d r : ℕ) (hK : 4≤K) :
    conv d (lhist (K+1) d) (lhist (K+1) d) r =
      conv d (lhist K d) (lhist K d) r +
        2*conv d (lhist K d) (stepHist K d) r +
        conv d (stepHist K d) (stepHist K d) r := by
  have hg : lhist (K+1) d = fun x => lhist K d x+stepHist K d x := by
    funext x
    exact lhist_step K d x hK
  rw [hg,conv_add_left,conv_add_right,conv_add_right]
  rw [conv_comm d (stepHist K d) (lhist K d)]
  omega

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.pair_hist_conv
#print axioms GBLinnikAngularMomentHistogram.cached_pair_step
