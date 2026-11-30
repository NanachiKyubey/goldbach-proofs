import GBLinnikGatedFastFullMono
import GBLinnikDir6GuardedActual
import GBLinnikShortQ0Shape
import GBLinnikPureDir7PowerCap
import GBLinnikShortQ0Scalar

open Set MeasureTheory Finset
namespace GBLinnikShortQ5Core
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikSlabs
open GBLinnikDir6 (OscSpec readSpec guardedSignal guardedIntegral_bound)
open GBLinnikShortDirection (wfQ cast_wfQ)
open GBLinnikDirectionMomentLink GBLinnikPolygon.Batch
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikOuterActual

def a : ℚ := 35/37
def b : ℚ := 12/37
def dir : Fin 28 := 5
def w2 (w : List ℕ) := w.map (powWeight 1)
def w3 (w : List ℕ) := w.map (powWeight 2)
def cs (L : ℕ) (tilt : ℚ) (w : List ℕ) : List OscSpec :=
  (tilt/3,w) :: (2*tilt/3,w2 w) :: List.replicate (L-4) (tilt,w3 w) ++ [(2*tilt/3,w2 w)]
def last (tilt : ℚ) (w : List ℕ) : OscSpec := (tilt/3,w)
def ws (L : ℕ) (w : List ℕ) : List (List ℕ) := w :: w2 w :: List.replicate (L-4) (w3 w) ++ [w2 w]
def term (w : List ℕ) : List ℕ := w.map (fun n => 2*n)

theorem len_ws (L : ℕ) {w : List ℕ} (h : w.length = 2048) :
    ∀ v∈ws L w, v.length=2048 := by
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

theorem caps (L : ℕ) (tilt : ℚ) {w : List ℕ} (hl : w.length=2048) (hc : cap 10 a b (tilt/3) w) :
    (∀ e∈cs L tilt w, cap 10 a b e.1 e.2) ∧ cap 10 a b (last tilt w).1 (last tilt w).2 := by
  have h2 : cap 10 a b (2*tilt/3) (w2 w) := by
    rw [show 2*tilt/3 = (((1+1:ℕ):ℚ)*(tilt/3)) by push_cast; ring]
    exact cap_pow hc hl 1
  have h3 : cap 10 a b tilt (w3 w) := by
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
def tilts : Array ℚ := #[38/25,49/25,137/50,7/2]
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


end GBLinnikShortQ5Core


