import GBLinnikDir6GuardedMoment
import GBLinnikActualGuardTransport

open Set MeasureTheory Finset
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikTransfer GBLinnikSlabs GBLinnikDirectionMomentLink
open GBLinnikPolygon.Batch GBLinnikWeights GBLinnikShortDirection
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikOuterActual

theorem signal_sum (p q last : ℚ) (s : ℕ) (cs : List OscSpec) (x : ℝ) :
    guardedSignal p q last s cs x =
      ∑ i : Fin ((cs.map Prod.fst++[last]).length),
        ((((cs.map Prod.fst++[last])[i.val]!):ℚ):ℝ) *
          dirProj (p:ℝ) (q:ℝ) (2*Real.pi*((2:ℝ)^(s+i.val)*x)) := by
  induction cs generalizing s with
  | nil => simp [guardedSignal,Fin.sum_univ_one]
  | cons a cs ih =>
    simp only [guardedSignal,List.map_cons,List.cons_append]
    rw [ih (s+1)]
    change _ = ∑ i : Fin ((cs.map Prod.fst++[last]).length+1),
      ((((a.1::(cs.map Prod.fst++[last]))[i.val]!):ℚ):ℝ) *
        dirProj (p:ℝ) (q:ℝ) (2*Real.pi*((2:ℝ)^(s+i.val)*x))
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,List.getElem!_cons_zero,add_zero]
    apply congrArg (fun z : ℝ => (a.1:ℝ)*dirProj (p:ℝ) (q:ℝ) (2*Real.pi*((2:ℝ)^s*x))+z)
    apply Finset.sum_congr rfl
    intro i hi
    simp [Fin.val_succ,List.getElem!_cons_succ,add_assoc,add_left_comm,Nat.add_comm 1 i.val]

theorem guarded_signal_actual {N L : ℕ} {t : ℚ} (cs : List OscSpec) (last : OscSpec)
    (hL : slab N=L) (h4 : 4≤L)
    (hc : cs.map Prod.fst++[last.1]=List.ofFn (fun i : Fin L => t*wfQ L (i.val+1)))
    (r : Layer) (x : ℝ) :
    guardedSignal p q last.1 1 cs x =
      ((t:ℝ)*((L-2:ℕ):ℝ))*directionValue N r direction x := by
  rw [signal_sum,hc]
  try simp only [List.length_ofFn]
  have hGet (i : Fin L) :
      (List.ofFn (fun i : Fin L => t*wfQ L (i.val+1)))[i.val]! = t*wfQ L (i.val+1) := by
    rw [getElem!_pos _ _ (by simpa using i.isLt),List.getElem_ofFn]
  have hP := actual_projection N r direction x (hL ▸ h4)
  rw [hL] at hP
  rw [mul_assoc,hP]
  unfold GBLinnikDirectionMomentLink.signal
  rw [mul_sum]
  have ha : (r.hs direction).real.a=(p:ℝ) := by
    norm_num [direction,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,p]
  have hb : (r.hs direction).real.b=(q:ℝ) := by
    norm_num [direction,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,q]
  rw [ha,hb]
  have hLen : (List.ofFn (fun i : Fin L => t*wfQ L (i.val+1))).length=L := List.length_ofFn
  let e := finCongr hLen
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  have hv : (e i).val=i.val := rfl
  have hu : (List.ofFn (fun i : Fin L => t*wfQ L (i.val+1)))[i.val]! =
      t*wfQ L ((e i).val+1) := hGet (e i)
  rw [hu,hv]
  push_cast
  rw [cast_wfQ]
  unfold dirProj
  rw [cos_phase_fract,sin_phase_fract,Nat.add_comm 1 i.val]
  ring

theorem short_domain_moment {N L G M U : ℕ} {w : Record×Item} {a : Cap} {t : ℚ}
    (hL : slab N=L) (h4 : 4≤L) (hCap : lookupCap w.1.cell=some a)
    (hB : 12≤M) (hBits : bits a.L=M) (hCount : G<count a.L)
    (hδ : 0≤exactDelta w.2 N/(N:ℝ)) (hδ1 : exactDelta w.2 N/(N:ℝ)≤1)
    (cs : List OscSpec) (last : OscSpec) (r : Layer)
    (hc : cs.map Prod.fst++[last.1]=List.ofFn (fun i : Fin L => t*wfQ L (i.val+1)))
    (hSpecs : ∀ e∈cs, cap 11 p q e.1 e.2) (hLast : cap 11 p q last.1 last.2)
    (hNum : (∑ j∈range (2^12), guardedScheduleNat scale
       (runRows 12 M G 1 (cs.map readSpec)) (fun v => 2*readSpec last v) (runInit 12 j))
      ≤ U*scale*2^12) :
    (∫ x in domain N w, Real.exp (((t:ℝ)*((L-2:ℕ):ℝ))*directionValue N r direction x)) ≤ U := by
  let g := fun x => Real.exp (((t:ℝ)*((L-2:ℕ):ℝ))*directionValue N r direction x)
  change (∫ x in domain N w, g x) ≤ U
  have hG : Continuous g := Real.continuous_exp.comp (continuous_const.mul (directionValue_cont N r direction))
  have hP : Function.Periodic g 1 := by
    intro x
    unfold g directionValue
    rw [GBLinnikMajorAnalyticCompactGeometryPull.shift_period_one]
  rw [←guardUnit_integral hδ hδ1 hG hP]
  have hh := guardedIntegral_bound (B:=11) (M:=M) (K:=G) (p:=p) (q:=q) (E:=guardUnit N w)
    cs last hB hSpecs hLast (guardUnit_meas N w) (fun _ hx => hx.2)
    (fun x hx k hk => hBits ▸ guards_on_unit hCap hx (hk.trans_lt hCount)) hNum
  simp_rw [guarded_signal_actual cs last hL h4 hc r] at hh
  exact hh

end GBLinnikDir6
#print axioms GBLinnikDir6.short_domain_moment
