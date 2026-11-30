import GBLinnikDir13Recipe
import GBLinnikPureDir7ScalarGeneric

open MeasureTheory Set
noncomputable section
namespace GBLinnikDir13
open GBLinnikTransfer GBLinnikPolygon.Batch

theorem d13_share : probabilityWeight d13=(6:ℝ)/1411 := by
  norm_num [probabilityWeight,probabilityWeightQ,d13,weightNumerators]

set_option maxHeartbeats 1500000 in
theorem actual_group_slot {N K : ℕ} (hK : 71≤K) (hK' : K≤139)
    (hKN : GBLinnikSlabs.slab N=K)
    (layer : Layer) {t : ℚ} (ht : 0<t) (ht' : t≤16) {p : PhaseRecipe} (hp : PhaseOK t p)
    (A : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    {M a e j : ℕ} {eps x : ℚ}
    (hM : p.beta*p.lamNum^(K-41)≤M*GBLinnikDir13Pure.lamDen^(K-41))
    (hε : 0≤eps)
    (he : (e:ℚ)/10^45≤(6*eps)*GBLinnikPureDir7.rateQ^j)
    (hz : x+(7/20:ℚ)*(j:ℚ)≤t*((K-2:ℕ):ℚ)*(layer.hs d13).c)
    (hx : 0≤x)
    (ha : (a:ℚ)/10^8≤GBLinnikWeilExpCertificate.qSum (x/128) 24)
    (hm : M*1411*((10^8:ℕ)^128)*(10^45)≤a^128*e) :
    (volume ((Ioc (-A) (1-A) \ S) ∩ directionBad N layer d13)).toReal≤
      (eps:ℝ)*probabilityWeight d13 := by
  have hMoment := (moment_recipe hK hK' ht.le ht' hp).trans
    (GBLinnikDir14.cap_of_pow (by decide : 0<GBLinnikDir13Pure.lamDen) hM)
  let z := t*((K-2:ℕ):ℚ)*(layer.hs d13).c
  have hcoef := GBLinnikPureDir7.coefficient_of_rational M a e j (6*eps) z x
    (by positivity) he hz hx ha hm
  apply direction_probability_of_moment _ _ _ _ _ ((t:ℝ)*((K-2:ℕ):ℝ)) (M:ℝ) _
    (by
      have : 0<(t:ℝ) := by exact_mod_cast ht
      exact mul_pos this (by exact_mod_cast (show 0<K-2 by omega)))
  · exact actual_minor_bound (by omega) hKN layer t A S hS hMoment
  · rw [d13_share]
    unfold z at hcoef
    push_cast at hcoef
    convert hcoef using 1 <;> simp [GBLinnikPolygon.Rational.RH.real] <;> push_cast <;> ring

#print axioms actual_group_slot
end GBLinnikDir13
