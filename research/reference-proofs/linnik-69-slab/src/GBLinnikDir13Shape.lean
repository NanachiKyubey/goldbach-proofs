import GBLinnikDir13Grid
import GBLinnikDir14Shape

open Finset
noncomputable section
namespace GBLinnikDir13
open GBLinnikWeights GBLinnikDirectionMomentLink GBLinnikTransfer
open GBLinnikDir14 (wQ eQ coeffs eQ_sum edge_term energy_sum)
open GBLinnikPureDir7.FP

def osc (t : ℚ) (u : ℚ×ℚ) (x : ℝ) : ℝ :=
  Real.exp ((t:ℝ)*energy u.1 u.2 (Real.cos (2*Real.pi*x)) (Real.sin (2*Real.pi*x)))

def oscillators (K : ℕ) (t : ℚ) : List (ℝ→ℝ) :=
  (coeffs K).map (osc t)

theorem energy_split (w e c s : ℝ) :
    energy w e c s = (p:ℝ)*GBLinnikDir14.energy w e c +
      (q:ℝ)*((w*(c+1/2)-3*e/2)*s) := by
  unfold energy GBLinnikDir14.energy
  ring

theorem wQ_cast (K i : ℕ) (h : i<K) : (wQ K i:ℝ)=wf K (i+1) := by
  unfold wQ
  rw [if_pos h,GBLinnikPureDir7.cast_wfQ]

theorem sine_sum (K : ℕ) (hK : 5≤K) (f g : ℕ→ℝ)
    (hs : ∀ i, g (i+1)=2*f i*g i) :
    (∑ i ∈ range (K+1), ((wQ K i:ℝ)*(f i+1/2)-3*(eQ K i:ℝ)/2)*g i) =
      ∑ i ∈ range K,wf K (i+1)*g i := by
  simp_rw [sub_mul,show ∀ e s : ℝ, (3*e/2)*s=(3/2)*(e*s) by intros; ring]
  rw [sum_sub_distrib,←mul_sum,eQ_sum K hK,sum_range_succ]
  have hzero : wQ K K=0 := by simp [wQ]
  simp only [hzero,Rat.cast_zero,zero_mul,add_zero]
  have hp (i : ℕ) (hi : i∈range K) :
      ((wQ K i:ℝ)*(f i+1/2))*g i =
        wf K (i+1)*g i + (1/2)*(wf K (i+1)*(g (i+1)-g i)) := by
    rw [wQ_cast _ _ (mem_range.mp hi),hs]
    ring
  rw [sum_congr rfl hp,sum_add_distrib,←mul_sum]
  have he := edge_term g K hK
  linarith only [he]

theorem energy_sum_both (K : ℕ) (hK : 5≤K) (f g : ℕ→ℝ)
    (hc : ∀ i, f (i+1)=2*(f i)^2-1) (hs : ∀ i, g (i+1)=2*f i*g i) :
    (∑ i ∈ range (K+1), energy (wQ K i:ℝ) (eQ K i:ℝ) (f i) (g i)) =
      ∑ i ∈ range K,wf K (i+1)*((-(p:ℝ))*f i+(q:ℝ)*g i) := by
  simp_rw [energy_split,sum_add_distrib,←mul_sum]
  rw [energy_sum K hK _ hc,sine_sum K hK f g hs]
  simp_rw [mul_add,sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;> ring

theorem actual_sin_doubling (i : ℕ) (x : ℝ) :
    Real.sin (2*Real.pi*((2:ℝ)^(i+1)*x)) =
      2*Real.cos (2*Real.pi*((2:ℝ)^i*x))*Real.sin (2*Real.pi*((2:ℝ)^i*x)) := by
  rw [show 2*Real.pi*((2:ℝ)^(i+1)*x)=2*(2*Real.pi*((2:ℝ)^i*x)) by rw [pow_succ]; ring]
  rw [Real.sin_two_mul]
  ring

theorem actual_proj_eq_energy (K : ℕ) (hK : 5≤K) (x : ℝ) :
    signal K (-(p:ℝ)) (q:ℝ) x =
      ∑ i ∈ range (K+1), energy (wQ K i:ℝ) (eQ K i:ℝ)
        (Real.cos (2*Real.pi*((2:ℝ)^i*(2*x)))) (Real.sin (2*Real.pi*((2:ℝ)^i*(2*x)))) := by
  rw [energy_sum_both K hK _ _ (fun i => GBLinnikDir14.actual_cos_doubling i (2*x))
    (fun i => actual_sin_doubling i (2*x))]
  unfold signal GBLinnikTransfer.dirProj
  simp_rw [←cos_phase_fract,←sin_phase_fract]
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ => wf K (i+1)*
    ((-(p:ℝ))*Real.cos (2*Real.pi*((2:ℝ)^i*(2*x)))+
      (q:ℝ)*Real.sin (2*Real.pi*((2:ℝ)^i*(2*x))))) K]
  apply sum_congr rfl
  intro i hi
  have he : (2:ℝ)^(i.val+1)*x=(2:ℝ)^i.val*(2*x) := by rw [pow_succ]; ring
  rw [he]

def d13 : Fin 28 := ⟨13,by decide⟩

theorem projection_moment (K N : ℕ) (hK : 5≤K) (hKN : GBLinnikSlabs.slab N=K)
    (r : GBLinnikPolygon.Batch.Layer) (t : ℚ) (x : ℝ) :
    Real.exp (((t:ℝ)*((K-2:ℕ):ℝ))*GBLinnikPolygon.Batch.directionValue N r d13 x) =
      orbitProduct (oscillators K t) (2*x) := by
  have ha : (r.hs d13).real.a = -(p:ℝ) := by
    norm_num [d13,p,GBLinnikPolygon.Batch.Layer.hs,GBLinnikPolygon.Rational.RH.real,GBLinnikPolygon.Batch.normals]
  have hb : (r.hs d13).real.b = (q:ℝ) := by
    norm_num [d13,q,GBLinnikPolygon.Batch.Layer.hs,GBLinnikPolygon.Rational.RH.real,GBLinnikPolygon.Batch.normals]
  have hp := actual_projection N r d13 x (by omega)
  rw [hKN,ha,hb,actual_proj_eq_energy K hK x] at hp
  rw [mul_assoc,hp,oscillators,coeffs,List.map_ofFn,GBLinnikPureDir7.orbitProduct_ofFn]
  simp only [Function.comp_apply,osc]
  rw [←Real.exp_sum,←mul_sum]
  congr 2
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => energy (wQ K i:ℝ) (eQ K i:ℝ)
    (Real.cos (2*Real.pi*((2:ℝ)^i*(2*x)))) (Real.sin (2*Real.pi*((2:ℝ)^i*(2*x))))) (K+1)).symm

#print axioms projection_moment
end GBLinnikDir13
