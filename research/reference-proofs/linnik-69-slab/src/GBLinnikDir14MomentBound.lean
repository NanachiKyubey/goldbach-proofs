import GBLinnikDir14Shape
import GBLinnikGateFreeWeightLinkGeneral
import GBLinnikGateFreeRawGeneral

open MeasureTheory Finset Set
noncomputable section
namespace GBLinnikDir14
open GBLinnikTransfer GBLinnikGateFree GBLinnikPureDir7.FP

def weightCert (B : ℕ) (t : ℚ) (p : ℚ×ℚ) (W : List ℕ) : Prop :=
  (0≤p.1 ∧ p.1≤1 ∧ |p.2|≤1/9) ∧ W.length=2^(B+1) ∧
  ∀ j : Fin (2^(B+1)), gridWeight p.1 p.2 t (2^(B+1)) j.val ≤ readPow W j

theorem weightCert_of_eq {B : ℕ} {t : ℚ} {p : ℚ×ℚ} {W : List ℕ}
    (hp : 0≤p.1 ∧ p.1≤1 ∧ |p.2|≤1/9)
    (hW : (List.range (2^(B+1))).map (gridWeight p.1 p.2 t (2^(B+1)))=W) :
    weightCert B t p W := by
  refine ⟨hp, ?_,fun j => ?_⟩
  · exact (congrArg List.length hW).symm.trans (by rw [List.length_map,List.length_range])
  · exact (read_range_cache j.isLt _ _ hW).le

theorem osc_cont (t : ℚ) (p : ℚ×ℚ) : Continuous (osc t p) := by
  unfold osc energy
  fun_prop

theorem osc_period (t : ℚ) (p : ℚ×ℚ) : Function.Periodic (osc t p) 1 := by
  intro x
  unfold osc
  rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi]

theorem osc_cert {B : ℕ} {t : ℚ} {p : ℚ×ℚ} {W : List ℕ}
    (hB : 2<2^(B+1)) (ht : 0≤t) (ht' : t≤16) (hW : weightCert B t p W) :
    Continuous (osc t p) ∧ Function.Periodic (osc t p) 1 ∧ (∀ x, 0≤osc t p x) ∧
      ∀ (j : Fin (2^(B+1))) (x : ℝ), (j.val:ℝ)/2^(B+1)≤x →
        x≤((j.val:ℝ)+1)/2^(B+1) →
        osc t p x ≤ 2*((readPow W j:ℝ)/((2^60:ℕ):ℝ)) := by
  refine ⟨osc_cont _ _,osc_period _ _,fun _ => Real.exp_nonneg _,?_⟩
  intro j x hx hy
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
  have hj := gridWeight_sound p.1 p.2 t hW.1.1 hW.1.2.1 hW.1.2.2 ht ht' hB j.isLt hL hR
  have htr : (gridWeight p.1 p.2 t (2^(B+1)) j.val:ℝ) ≤ readPow W j := by exact_mod_cast hW.2.2 j
  have hk := hj.trans (div_le_div_of_nonneg_right htr (by positivity : 0≤(compactScale:ℝ)))
  change osc t p x / 2 ≤ (readPow W j:ℝ)/((2^60:ℕ):ℝ) at hk
  linarith

theorem integral_bound {B K U : ℕ} {t : ℚ} {ws : List (List ℕ)}
    (hB : 2<2^(B+1)) (ht : 0≤t) (ht' : t≤16)
    (hW : List.Forall₂ (weightCert B t) (coeffs K) ws)
    (hU : (listSchedule B ws).sum ≤ U*(2^60)^ws.length*2^(B+1)) :
    ∫ x in (0:ℝ)..1, orbitProduct (oscillators K t) x ≤ U := by
  unfold oscillators
  generalize hx : coeffs K = cs at hW ⊢
  clear hx
  apply listTransfer_bound (B:=B) (d:=2^60) (by decide) _ _ hU
  · clear hU
    induction hW with
    | nil => simp
    | cons h hs ih =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact h.2.1
      · exact ih _ hw
  · clear hU
    induction hW with
    | nil => exact List.Forall₂.nil
    | cons h hs ih => exact List.Forall₂.cons (osc_cert hB ht ht' h) ih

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
      Real.exp (((t:ℝ)*((K-2:ℕ):ℝ))*GBLinnikPolygon.Batch.directionValue N r ⟨14,by decide⟩ x) ≤ U := by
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
end GBLinnikDir14
