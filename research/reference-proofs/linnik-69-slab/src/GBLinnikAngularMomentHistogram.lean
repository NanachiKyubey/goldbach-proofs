import GBLinnikMajorAnalyticCompactAngularRamArithmetic
import Mathlib.Data.Nat.ModEq
open Finset ArithmeticFunction
namespace GBLinnikAngularMomentHistogram
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikMajorAnalyticRamanujan
open GBLinnikFourier GBLinnikCircle GBLinnikMajorAnalyticCompactPrimePower

def support {ι : Type*} (s : Finset ι) (f : ι→ℕ) (d : ℕ) : Finset ℕ :=
  s.image (fun i => f i%d)

def hist {ι : Type*} (s : Finset ι) (w f : ι→ℕ) (d a : ℕ) : ℕ :=
  ∑ i ∈ s.filter (fun i => f i%d=a), w i

def collision {ι : Type*} (s : Finset ι) (w f : ι→ℕ) (d : ℕ) : ℕ :=
  ∑ a ∈ support s f d, (hist s w f d a)^2

def momentNum {ι : Type*} (s : Finset ι) (w f : ι→ℕ) (q : ℕ) : ℤ :=
  ∑ d ∈ q.divisors, (d:ℤ) * ArithmeticFunction.moebius (q/d) * (collision s w f d:ℤ)

theorem collision_formula {ι : Type*} (s : Finset ι) (w f : ι→ℕ) (d : ℕ) :
    ∑ i ∈ s, ∑ j ∈ s, (if f i%d=f j%d then w i*w j else 0) = collision s w f d := by
  classical
  have hi (i : ι) :
      (∑ j ∈ s, (if f i%d=f j%d then w i*w j else 0)) =
        w i * hist s w f d (f i%d) := by
    unfold hist
    rw [mul_sum,sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : f i%d=f j%d
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [hi]
  unfold collision
  have hh (x : ι) (hx : x∈s) : f x%d∈support s f d := mem_image_of_mem _ hx
  rw [←sum_fiberwise_of_maps_to hh]
  apply sum_congr rfl
  intro a ha
  rw [pow_two]
  trans (∑ i ∈ s.filter (fun i => f i%d=a), w i*hist s w f d a)
  · apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  · rw [←sum_mul]
    rfl

theorem ram_neg (q : ℕ) (r : ℤ) : ram q (-r) = (starRingEnd ℂ) (ram q r) := by
  unfold ram
  rw [map_sum]
  simp only [wave_conj]

theorem ram_diff (q u v : ℕ) (hq : 0<q) :
    ram q ((u:ℤ)-(v:ℤ)) =
      ∑ d ∈ q.divisors, if u%d=v%d then (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℤ) else 0 := by
  rcases le_total u v with h | h
  · rw [show (u:ℤ)-(v:ℤ) = -(((v-u:ℕ):ℤ)) by omega,ram_neg,ram_nat_divisor_formula _ _ hq,
        map_sum]
    apply sum_congr rfl
    intro d hd
    have he : (d∣v-u) ↔ u%d=v%d := (Nat.modEq_iff_dvd' h).symm
    by_cases hs : u%d=v%d
    · simp [hs,he.mpr hs]
    · simp [hs,mt he.mp hs]
  · rw [show (u:ℤ)-(v:ℤ) = ((u-v:ℕ):ℤ) by omega,ram_nat_divisor_formula _ _ hq]
    apply sum_congr rfl
    intro d hd
    have he : (d∣u-v) ↔ v%d=u%d := (Nat.modEq_iff_dvd' h).symm
    have hh : (d∣u-v) ↔ u%d=v%d := he.trans eq_comm
    simp [hh]

noncomputable def lin {ι : Type*} (s : Finset ι) (w f : ι→ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, (w i:ℂ)*wave (f i:ℤ) t

lemma lin_sq {ι : Type*} (s : Finset ι) (w f : ι→ℕ) (t : ℝ) :
    ((‖lin s w f t‖^2 : ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (w i:ℂ)*(w j:ℂ)*wave ((f i:ℤ)-(f j:ℤ)) t := by
  have he : ((‖lin s w f t‖^2 : ℝ):ℂ) =
      lin s w f t * (starRingEnd ℂ) (lin s w f t) := by
    rw [Complex.mul_conj']
    norm_cast
  rw [he]
  unfold lin
  simp only [map_sum,map_mul,Complex.conj_natCast,wave_conj,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [sub_eq_add_neg,wave_add]
  ring

theorem linear_moment_histogram {ι : Type*} (s : Finset ι) (w f : ι→ℕ)
    (q : ℕ) (hq : 0<q) :
    ∑ a ∈ reduced q, ((‖lin s w f ((a.val:ℝ)/q)‖^2 : ℝ):ℂ) =
      (momentNum s w f q:ℂ) := by
  simp_rw [lin_sq]
  rw [sum_comm]
  trans (∑ i ∈ s, ∑ j ∈ s, (w i:ℂ)*(w j:ℂ)*ram q ((f i:ℤ)-(f j:ℤ)))
  · apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    unfold ram
    rw [mul_sum]
  simp_rw [ram_diff q _ _ hq, mul_sum]
  let F := fun (i j : ι) (d : ℕ) => (w i:ℂ)*(w j:ℂ) *
    (if f i%d=f j%d then (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℤ) else 0)
  change (∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ q.divisors, F i j d) = _
  have hswap : (∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ q.divisors, F i j d) =
      ∑ d ∈ q.divisors, ∑ i ∈ s, ∑ j ∈ s, F i j d := by
    trans (∑ i ∈ s, ∑ d ∈ q.divisors, ∑ j ∈ s, F i j d)
    · apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    · rw [sum_comm]
  rw [hswap]
  unfold momentNum
  push_cast
  apply sum_congr rfl
  intro d hd
  rw [←collision_formula]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases h : f i%d=f j%d <;> simp [F,h] <;> ring

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.linear_moment_histogram
