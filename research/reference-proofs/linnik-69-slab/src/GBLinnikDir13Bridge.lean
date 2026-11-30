import GBLinnikDir13Shape
import GBLinnikSharedCW
import GBLinnikDir14Recipe

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikDir13
open GBLinnikTransfer GBLinnikGateFree GBLinnikPureDir7.FP GBLinnikSharedCW
open GBLinnikDir14 (Grid coeffs phases coeffs_model)

theorem osc_cont (t : ℚ) (p : ℚ×ℚ) : Continuous (osc t p) := by
  unfold osc energy GBLinnikDir14.energy
  fun_prop

theorem osc_period (t : ℚ) (p : ℚ×ℚ) : Function.Periodic (osc t p) 1 := by
  intro x
  unfold osc
  rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem osc_dominated {B : ℕ} {t : ℚ} {u : ℚ×ℚ} {W : List ℕ}
    (hB : 2<2^(B+1)) (ht : 0≤t) (ht' : t≤16) (hw : 0≤u.1) (hw' : u.1≤1)
    (he : |u.2|≤1/9)
    (hW : ∀ j : Grid B, gridWeight t u.1 u.2 (2^(B+1)) j.val≤readPow W j) :
    OrbitDominated B (osc t u) (row (B:=B) W) := by
  refine ⟨osc_cont _ _,osc_period _ _,fun _ => Real.exp_nonneg _,fun j => ?_,?_⟩
  · unfold row
    positivity
  · intro j x hx hy
    have hL : gridPhase (2^(B+1)) j.val ≤ 2*Real.pi*x := by
      unfold gridPhase
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have hR : 2*Real.pi*x ≤ gridPhase (2^(B+1)) (j.val+1) := by
      unfold gridPhase
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hy (by positivity)
    have hm := gridWeight_sound hw hw' he ht ht' hB j.isLt hL hR
    have hc : (gridWeight t u.1 u.2 (2^(B+1)) j.val:ℝ)≤readPow W j := by exact_mod_cast hW j
    unfold row osc
    have heq : (compactScale:ℝ)=(scale:ℝ) := rfl
    rw [heq] at hm
    nlinarith only [hm,div_le_div_of_nonneg_right hc (by positivity : (0:ℝ)≤scale)]

theorem pairSums_eq (v : List ℕ) :
    GBLinnikDir13Pure.pairSums v=GBLinnikGateFree.pairSums v := by
  match v with
  | [] => rfl
  | [a] => rfl
  | a::b::xs =>
    simp only [GBLinnikDir13Pure.pairSums,GBLinnikGateFree.pairSums,pairSums_eq xs]

theorem listStep_eq (w v : List ℕ) : GBLinnikDir13Pure.listStep w v=listStep w v := by
  unfold GBLinnikDir13Pure.listStep listStep
  rw [pairSums_eq]

theorem listSchedule_eq (W : List (List ℕ)) (v : List ℕ) :
    GBLinnikDir13Pure.listSchedule W v=W.foldr listStep v := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    change GBLinnikDir13Pure.listStep w (GBLinnikDir13Pure.listSchedule W v)=listStep w (W.foldr listStep v)
    rw [listStep_eq,ih]

theorem pointWeight_eq (N : ℕ) (t w e : ℚ) (j : ℕ) :
    GBLinnikDir13Pure.pointWeight N t w e j=gridWeight t w e N j := rfl


theorem orbit_osc_cont (K : ℕ) (t : ℚ) : Continuous (orbitProduct (oscillators K t)) := by
  apply orbitProduct_cont
  rw [List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
  exact osc_cont t p

theorem orbit_osc_period (K : ℕ) (t : ℚ) : Function.Periodic (orbitProduct (oscillators K t)) 1 := by
  apply orbitProduct_period
  rw [List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
  exact osc_period t p

theorem orbit_osc_nonneg (K : ℕ) (t : ℚ) : ∀ x, 0≤orbitProduct (oscillators K t) x := by
  apply orbitProduct_nonneg
  rw [List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
  intro x
  exact Real.exp_nonneg _

theorem integral_double_period (K : ℕ) (t : ℚ) (a : ℝ) :
    (∫ x in a..a+1, orbitProduct (oscillators K t) (2*x)) =
      ∫ x in (0:ℝ)..1, orbitProduct (oscillators K t) x := by
  let f := orbitProduct (oscillators K t)
  have hper : Function.Periodic f 1 := orbit_osc_period K t
  have hc : Continuous f := orbit_osc_cont K t
  have hper2 : Function.Periodic f 2 := by simpa using hper.nat_mul 2
  have h01 := hper.intervalIntegral_add_eq (1:ℝ) (0:ℝ)
  change (∫ x in a..a+1, f (2*x)) = ∫ x in (0:ℝ)..1, f x
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0)]
  simp only [smul_eq_mul]
  rw [show (2:ℝ)*(a+1)=2*a+2 by ring,hper2.intervalIntegral_add_eq (2*a) 0]
  norm_num
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (0:ℝ) 1) (hc.intervalIntegrable (μ:=volume) (1:ℝ) 2)
  have hh : (∫ x in (1:ℝ)..2, f x) = ∫ x in (0:ℝ)..1, f x := by simpa only [show (1:ℝ)+1=2 by norm_num,zero_add] using h01
  rw [hh] at hs
  linarith

theorem actual_minor_bound {K N : ℕ} (hK : 5≤K) (hKN : GBLinnikSlabs.slab N=K)
    (r : GBLinnikPolygon.Batch.Layer) (t : ℚ) (A : ℝ) (M : Set ℝ)
    (hM : MeasurableSet M)
    {U : ℝ} (hU : ∫ x in (0:ℝ)..1, orbitProduct (oscillators K t) x ≤ U) :
    ∫ x in Ioc (-A) (1-A) \ M,
      Real.exp (((t:ℝ)*((K-2:ℕ):ℝ))*GBLinnikPolygon.Batch.directionValue N r d13 x) ≤ U := by
  simp_rw [projection_moment K N hK hKN r]
  let f := fun x => orbitProduct (oscillators K t) (2*x)
  have hf : Continuous f := (orbit_osc_cont K t).comp (by fun_prop)
  have hI : IntegrableOn f (Ioc (-A) (1-A)) := (hf.intervalIntegrable _ _).1
  have hmono : (∫ x in Ioc (-A) (1-A) \ M, f x) ≤ ∫ x in Ioc (-A) (1-A), f x := by
    exact setIntegral_mono_set hI (Filter.Eventually.of_forall fun x => orbit_osc_nonneg K t (2*x))
      (ae_of_all _ fun _ hx => hx.1)
  have hperiod : (∫ x in Ioc (-A) (1-A), f x) = ∫ x in (0:ℝ)..1, orbitProduct (oscillators K t) x := by
    rw [← intervalIntegral.integral_of_le (by linarith : -A≤1-A)]
    simpa only [f,add_comm (-(A:ℝ)),sub_eq_add_neg] using integral_double_period K t (-A)
  exact hmono.trans (hperiod.le.trans hU)

#print axioms actual_minor_bound
end GBLinnikDir13
