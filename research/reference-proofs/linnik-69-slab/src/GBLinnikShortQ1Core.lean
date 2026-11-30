import GBLinnikGatedFastFullMono
import GBLinnikDir6GuardedActual
import GBLinnikShortQ0Shape
import GBLinnikPureDir7PowerCap
import GBLinnikShortQ0Scalar

open Set MeasureTheory Finset
namespace GBLinnikShortQ1Core
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikSlabs
open GBLinnikDir6 (OscSpec readSpec guardedSignal guardedIntegral_bound)
open GBLinnikShortDirection (wfQ cast_wfQ)
open GBLinnikDirectionMomentLink GBLinnikPolygon.Batch
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikOuterActual

def a : ℚ := 180/181
def b : ℚ := 19/181
def dir : Fin 28 := 1
def w2 (w : List ℕ) := w.map (powWeight 1)
def w3 (w : List ℕ) := w.map (powWeight 2)
def cs (L : ℕ) (tilt : ℚ) (w : List ℕ) : List OscSpec :=
  (tilt/3,w) :: (2*tilt/3,w2 w) :: List.replicate (L-4) (tilt,w3 w) ++ [(2*tilt/3,w2 w)]
def last (tilt : ℚ) (w : List ℕ) : OscSpec := (tilt/3,w)
def ws (L : ℕ) (w : List ℕ) : List (List ℕ) := w :: w2 w :: List.replicate (L-4) (w3 w) ++ [w2 w]
def term (w : List ℕ) : List ℕ := w.map (fun n => 2*n)

theorem len_ws (L : ℕ) {w : List ℕ} (h : w.length = 1024) :
    ∀ v∈ws L w, v.length=1024 := by
  intro v hV
  simp only [ws,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,or_false] at hV
  rcases hV with (hx | hx | ⟨_,hx⟩) | hx
  all_goals subst v; simp [w2,w3,h]

theorem term_get (w : List ℕ) (j : ℕ) : (term w).getD j 0 = 2*(w.getD j 0) := by
  unfold term
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? <;> simp

theorem read_rows (L : ℕ) (tilt : ℚ) (w : List ℕ) :
    (ws L w).map (fun (l : List ℕ) (v : RunState) => l.getD v.1 0) = (cs L tilt w).map readSpec := by
  simp only [ws,cs,List.map_cons,List.map_append,List.map_replicate,List.map_nil]
  rfl

theorem fastTotal (L M K : ℕ) (tilt : ℚ) {w : List ℕ} (h : w.length=1024) :
    (Fast.backward 1024 (M-10+1) scale K 1 (ws L w) (Fast.ofList (M-10+1) (term w))).main.sum =
    ∑ j ∈ range (2^10), guardedScheduleNat scale (runRows 10 M K 1 ((cs L tilt w).map readSpec))
      (fun v => 2*readSpec (last tilt w) v) (runInit 10 j) := by
  have hl : (term w).length=2^(9+1) := by rw [term,List.length_map,h]; rfl
  have hv := Fast.backward_valid (B:=9) (M:=M) (d:=scale) (K:=K) 1 (ws L w) (term w) hl
    (len_ws L h)
  let F := Fast.backward 1024 (M-10+1) scale K 1 (ws L w) (Fast.ofList (M-10+1) (term w))
  change F.valid 10 (M-10+1) _ at hv
  rw [read_rows L tilt,show (fun (v : RunState) => (term w).getD v.1 0) =
      fun v => 2*readSpec (last tilt w) v from funext (fun v => term_get w v.1)] at hv
  have he : (List.ofFn (fun i : Fin (2^10) => F.main.getD i.val 0)).sum =
      ∑ i : Fin (2^10), F.main.getD i.val 0 := List.sum_ofFn
  have h1 : List.ofFn (fun i : Fin (2^10) => F.main.getD i.val 0) = F.main := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,hv.1]
    · intro j hj hj'
      rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hj']
  rw [h1,Fin.sum_univ_eq_sum_range (fun j => F.main.getD j 0) (2^10)] at he
  rw [he]
  exact Finset.sum_congr rfl fun j hj => hv.2.1 j (mem_range.mp hj)

theorem caps (L : ℕ) (tilt : ℚ) {w : List ℕ} (hl : w.length=1024) (hc : cap 9 a b (tilt/3) w) :
    (∀ e∈cs L tilt w, cap 9 a b e.1 e.2) ∧ cap 9 a b (last tilt w).1 (last tilt w).2 := by
  have h2 : cap 9 a b (2*tilt/3) (w2 w) := by
    rw [show 2*tilt/3 = (((1+1:ℕ):ℚ)*(tilt/3)) by push_cast; ring]
    exact cap_pow hc hl 1
  have h3 : cap 9 a b tilt (w3 w) := by
    rw [show tilt = (((2+1:ℕ):ℚ)*(tilt/3)) by push_cast; ring]
    exact cap_pow hc hl 2
  refine ⟨?_,hc⟩
  intro e he
  simp only [cs,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,or_false] at he
  rcases he with (he | he | ⟨_,he⟩) | he
  · subst e; exact hc
  · subst e; exact h2
  · subst e; exact h3
  · subst e; exact h2

theorem signal_actual {N : ℕ} (hL : 4≤slab N) (tilt : ℚ) (w : List ℕ) (r : Layer) (x : ℝ) :
    guardedSignal a b (last tilt w).1 1 (cs (slab N) tilt w) x =
      ((tilt:ℝ)*((slab N-2:ℕ):ℝ))*directionValue N r dir x := by
  rw [GBLinnikDir6.signal_sum]
  have hshape : (cs (slab N) tilt w).map Prod.fst ++ [(last tilt w).1] =
      GBLinnikShortQ0Shape.coeffs (slab N) tilt ++ [tilt/3] := by
    simp only [cs,last,GBLinnikShortQ0Shape.coeffs,List.map_cons,List.map_append,
      List.map_replicate,List.map_nil]
  rw [hshape]
  have hh : (GBLinnikShortQ0Shape.coeffs (slab N) tilt ++ [tilt/3]).length=slab N := by
    simp [GBLinnikShortQ0Shape.coeffs_length _ _ hL]
    omega
  have hP := actual_projection N r dir x hL
  rw [mul_assoc,hP]
  unfold GBLinnikDirectionMomentLink.signal
  rw [mul_sum]
  have ha : (r.hs dir).real.a=(a:ℝ) := by
    norm_num [dir,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,a]
  have hb : (r.hs dir).real.b=(b:ℝ) := by
    norm_num [dir,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,b]
  rw [ha,hb]
  let ei := finCongr hh
  refine Fintype.sum_equiv ei _ _ (fun i => ?_)
  have hv : (ei i).val=i.val := rfl
  have hu : (GBLinnikShortQ0Shape.coeffs (slab N) tilt ++ [tilt/3])[i.val]! =
      tilt*wfQ (slab N) ((ei i).val+1) :=
    GBLinnikShortQ0Shape.coeffs_entry hL tilt _ (ei i).isLt
  rw [hu,hv]
  push_cast
  rw [cast_wfQ]
  unfold dirProj
  rw [cos_phase_fract,sin_phase_fract,Nat.add_comm 1 i.val]
  ring
set_option maxRecDepth 12000 in
theorem moment_actual {N : ℕ} (M K : ℕ) (tilt : ℚ) (U : ℕ) (hM : 10 ≤ M) {z : Record×Item} {v : Cap}
    (hL : 4≤slab N) (hCap : lookupCap z.1.cell=some v)
    (hBits : bits v.L=M) (hCount : K<count v.L)
    (hδ : 0≤exactDelta z.2 N/(N:ℝ)) (hδ1 : exactDelta z.2 N/(N:ℝ)≤1)
    (w : List ℕ) (r : Layer) (hl : w.length=1024) (hc : cap 9 a b (tilt/3) w)
    (hn : ((Fast.backward 1024 (M-10+1) scale K 1 (ws (slab N) w) (Fast.ofList (M-10+1) (term w))).main.sum) ≤ U*scale*1024) :
    (∫ x in domain N z, Real.exp (((tilt:ℝ)*((slab N-2:ℕ):ℝ))*directionValue N r dir x)) ≤ U := by
  let g := fun x => Real.exp (((tilt:ℝ)*((slab N-2:ℕ):ℝ))*directionValue N r dir x)
  change (∫ x in domain N z,g x) ≤ U
  have hG : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (directionValue_cont N r dir))
  have hP : Function.Periodic g 1 := by
    intro x
    unfold g directionValue
    rw [GBLinnikMajorAnalyticCompactGeometryPull.shift_period_one]
  rw [←guardUnit_integral hδ hδ1 hG hP]
  have hh := guardedIntegral_bound (B:=9) (M:=M) (K:=K) (U:=U) (p:=a) (q:=b) (E:=guardUnit N z)
    (cs (slab N) tilt w) (last tilt w) hM (caps (slab N) tilt hl hc).1 (caps (slab N) tilt hl hc).2 (guardUnit_meas N z)
    (fun _ hx => hx.2) (fun x hx k hk => hBits ▸ guards_on_unit hCap hx (hk.trans_lt hCount))
    (by
      change (∑ j ∈ range (2^10), guardedScheduleNat scale
        (runRows 10 M K 1 ((cs (slab N) tilt w).map readSpec)) (fun v => 2*readSpec (last tilt w) v) (runInit 10 j)) ≤ U*scale*1024
      rw [←fastTotal _ _ _ _ hl]; exact hn)
  simp_rw [signal_actual hL tilt w r] at hh
  exact hh

def tilts : Array ℚ := #[141/100,81/50,54/25,7/2]
def tiltOf (j : Fin 4) : ℚ := tilts[j.val]!
theorem tiltOf_pos (j : Fin 4) : 0<tiltOf j :=
  (by decide +kernel : ∀ k : Fin 4, 0<tiltOf k) j

def ScalarOK {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U : ℕ) : Prop :=
  let e := b.eps[j]! * probabilityWeightQ dir
  let x := tiltOf q * ((L-2:ℕ):ℚ) * (b.layers[j]!.hs dir).c
  0≤e ∧ 0≤x ∧ (U:ℚ)≤e*GBLinnikShortQ0Scalar.expLo x

instance {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U : ℕ) :
    Decidable (ScalarOK b L j q U) := by unfold ScalarOK; infer_instance

theorem scalar_sound {i : Fin 104} (b' : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U : ℕ)
    (h : ScalarOK b' L j q U) :
    (U:ℝ) * Real.exp (-((tiltOf q:ℝ)*((L-2:ℕ):ℝ)*(b'.layers[j]!.hs dir).real.c))
      ≤ (b'.eps[j]!:ℝ)*probabilityWeight dir := by
  obtain ⟨he,hx,h⟩ := h
  have hh := GBLinnikShortQ0Scalar.cap_chernoff hx he h
  push_cast at hh
  exact hh

theorem probability_actual {N : ℕ} (M K : ℕ) (q : Fin 4) (U : ℕ) (hM : 10 ≤ M)
    {z : Record×Item} {v : Cap} {i : Fin 104}
    (hL : 4≤slab N) (hCap : lookupCap z.1.cell=some v)
    (hBits : bits v.L=M) (hCount : K<count v.L)
    (hδ : 0≤exactDelta z.2 N/(N:ℝ)) (hδ1 : exactDelta z.2 N/(N:ℝ)≤1)
    (w : List ℕ) (b' : CertifiedCase i) (j : ℕ)
    (hl : w.length=1024) (hc : cap 9 a b (tiltOf q/3) w)
    (hn : (Fast.backward 1024 (M-10+1) scale K 1 (ws (slab N) w)
      (Fast.ofList (M-10+1) (term w))).main.sum ≤ U*scale*1024)
    (hs : ScalarOK b' (slab N) j q U) :
    (volume (domain N z ∩ directionBad N b'.layers[j]! dir)).toReal ≤
      (b'.eps[j]!:ℝ)*probabilityWeight dir := by
  let A := exactDelta z.2 N/(N:ℝ)
  change (volume ((Ioc (-A) (1-A) \ GBLinnikOverlayFinalGateway.excluded N z) ∩
      directionBad N b'.layers[j]! dir)).toReal ≤ _
  have ht : 0<(tiltOf q:ℝ) := by exact_mod_cast tiltOf_pos q
  have hP : 0<((slab N-2:ℕ):ℝ) := by exact_mod_cast (show 0<slab N-2 by omega)
  apply direction_probability_of_moment _ _ _ _ _ ((tiltOf q:ℝ)*((slab N-2:ℕ):ℝ)) (U:ℝ) _
    (mul_pos ht hP)
  · exact moment_actual M K (tiltOf q) U hM hL hCap hBits hCount hδ hδ1 w b'.layers[j]! hl hc hn
  · simpa only [neg_mul] using scalar_sound b' (slab N) j q U hs

end GBLinnikShortQ1Core
