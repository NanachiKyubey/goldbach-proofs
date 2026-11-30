import GBLinnikDir14Coboundary
import GBLinnikDir14Grid
import GBLinnikPureDir7Link

open Finset
noncomputable section
namespace GBLinnikDir14
open GBLinnikWeights GBLinnikDirectionMomentLink GBLinnikTransfer
set_option maxHeartbeats 2500000

def wQ (K i : ℕ) : ℚ := if i < K then GBLinnikPureDir7.wfQ K (i+1) else 0
def eQ (K i : ℕ) : ℚ := if i < 3 then -1/9 else if K-2 ≤ i then 1/9 else 0
def coeffs (K : ℕ) : List (ℚ×ℚ) := List.ofFn (fun i : Fin (K+1) => (wQ K i.val,eQ K i.val))

noncomputable def osc (t : ℚ) (u : ℚ×ℚ) (x : ℝ) : ℝ :=
  Real.exp ((t:ℝ)*energy u.1 u.2 (Real.cos (2*Real.pi*x)))

noncomputable def oscillators (K : ℕ) (t : ℚ) : List (ℝ→ℝ) := (coeffs K).map (osc t)

theorem eQ_sum (K : ℕ) (hK : 5≤K) (f : ℕ→ℝ) :
    ∑ i ∈ range (K+1), (eQ K i:ℝ)*f i =
      (f (K-2)+f (K-1)+f K-f 0-f 1-f 2)/9 := by
  have hp (i : ℕ) (hi : i∈range (K+1)) :
      (eQ K i:ℝ)*f i =
      (if i=K-2 then f i/9 else 0)+(if i=K-1 then f i/9 else 0)+(if i=K then f i/9 else 0)-
      (if i=0 then f i/9 else 0)-(if i=1 then f i/9 else 0)-(if i=2 then f i/9 else 0) := by
    have h := mem_range.mp hi
    unfold eQ
    split_ifs <;> first | (ring; done) | (omega; done) | (norm_num; ring)
  rw [sum_congr rfl hp]
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',
    ite_eq_left (mem_range.mpr (by omega : K-2<K+1)),
    ite_eq_left (mem_range.mpr (by omega : K-1<K+1)),
    ite_eq_left (mem_range.mpr (by omega : K<K+1)),
    ite_eq_left (mem_range.mpr (by omega : 0<K+1)),
    ite_eq_left (mem_range.mpr (by omega : 1<K+1)),
    ite_eq_left (mem_range.mpr (by omega : 2<K+1))]
  ring

theorem energy_sum (K : ℕ) (hK : 5≤K) (f : ℕ→ℝ)
    (hf : ∀ i, f (i+1)=2*(f i)^2-1) :
    ∑ i ∈ range (K+1), energy (wQ K i:ℝ) (eQ K i:ℝ) (f i) =
      ∑ i ∈ range K, wf K (i+1)*(-f i) := by
  rw [negative_cos_fejer K hK f hf]
  unfold energy
  rw [sum_add_distrib,eQ_sum K hK,sum_sub_distrib, sum_range_succ, sum_range_succ]
  have h0 : wQ K K=0 := by simp [wQ]
  simp only [h0,Rat.cast_zero,zero_div,mul_zero,zero_mul,sub_zero,add_zero]
  have hw (i : ℕ) (hi : i∈range K) : (wQ K i:ℝ) = wf K (i+1) := by
    unfold wQ
    rw [ite_eq_left (mem_range.mp hi),GBLinnikPureDir7.cast_wfQ]
  rw [sum_congr rfl (fun i hi => congrArg (fun r : ℝ => r/2) (hw i hi)),
    sum_congr rfl (fun i hi => congrArg (fun r : ℝ => 2*r/3 * (f i+1/2)^2) (hw i hi))]
  congr 2
  · rw [←sum_div,weights_total K hK]
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem actual_proj_eq_energy (K : ℕ) (hK : 5≤K) (x : ℝ) :
    signal K (-1) 0 x =
      ∑ i ∈ range (K+1), energy (wQ K i:ℝ) (eQ K i:ℝ)
        (Real.cos (2*Real.pi*((2:ℝ)^i*(2*x)))) := by
  rw [energy_sum K hK _ (fun i => actual_cos_doubling i (2*x))]
  unfold signal GBLinnikTransfer.dirProj
  simp only [zero_mul,add_zero,neg_one_mul]
  simp_rw [←cos_phase_fract]
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ => wf K (i+1)*(-Real.cos (2*Real.pi*((2:ℝ)^i*(2*x))))) K]
  apply sum_congr rfl
  intro i hi
  congr 2
  rw [pow_succ]
  ring

theorem projection_moment (K N : ℕ) (hK : 5≤K) (hKN : GBLinnikSlabs.slab N=K)
    (r : GBLinnikPolygon.Batch.Layer) (t : ℚ) (x : ℝ) :
    Real.exp (((t:ℝ)*((K-2:ℕ):ℝ))*GBLinnikPolygon.Batch.directionValue N r ⟨14,by decide⟩ x) =
      orbitProduct (oscillators K t) (2*x) := by
  have ha : (r.hs (⟨14,by decide⟩ : Fin 28)).real.a = (-1:ℝ) := by
    norm_num [GBLinnikPolygon.Batch.Layer.hs,GBLinnikPolygon.Rational.RH.real,GBLinnikPolygon.Batch.normals]
  have hb : (r.hs (⟨14,by decide⟩ : Fin 28)).real.b = (0:ℝ) := by
    norm_num [GBLinnikPolygon.Batch.Layer.hs,GBLinnikPolygon.Rational.RH.real,GBLinnikPolygon.Batch.normals]
  have hp := actual_projection N r ⟨14,by decide⟩ x (by omega)
  rw [hKN,ha,hb,actual_proj_eq_energy K hK x] at hp
  rw [mul_assoc,hp, oscillators,coeffs,List.map_ofFn,GBLinnikPureDir7.orbitProduct_ofFn]
  simp only [Function.comp_apply,osc]
  rw [←Real.exp_sum,←mul_sum]
  congr 2
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => energy (wQ K i:ℝ) (eQ K i:ℝ)
    (Real.cos (2*Real.pi*((2:ℝ)^i*(2*x))))) (K+1)).symm

#print axioms projection_moment
end GBLinnikDir14
