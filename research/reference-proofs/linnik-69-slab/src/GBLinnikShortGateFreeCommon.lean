import GBLinnikPolygonCaseIndex
import GBLinnikGateFreeMomentGeneral
import GBLinnikDirectionMomentLink
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import GBLinnikPureDir7FP
import GBLinnikGateFreeWeightLinkGeneral
import GBLinnikPolygonCasesMap
import GBLinnikPolygonBatchDirections
import GBLinnikPureDir7ScalarGeneric

open Finset Set MeasureTheory GBLinnikTransfer
namespace GBLinnikShortDirection
open GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikWeights GBLinnikDirectionMomentLink GBLinnikGateFree

variable (u v t : ℚ)


def coeffs (t : ℚ) (n : ℕ) : List ℚ := [t/3,2*t/3] ++ List.replicate n t ++ [2*t/3,t/3]
def wfQ (L m : ℕ) : ℚ := if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1

lemma cast_wfQ (L m : ℕ) : (wfQ L m:ℝ) = wf L m := by
  unfold wfQ wf
  split_ifs <;> norm_num


lemma oscillators_of_coeffs (n : ℕ) : oscillators u v t n = (coeffs t n).map (osc u v) := by
  simp [oscillators,coeffs,List.map_replicate]

lemma orbitProduct_ofFn {n : ℕ} (g : Fin n → ℝ → ℝ) (x : ℝ) :
    orbitProduct (List.ofFn g) x = ∏ i : Fin n, g i ((2:ℝ)^i.val*x) := by
  induction n generalizing x with
  | zero => simp [orbitProduct]
  | succ n ih =>
    rw [List.ofFn_succ,orbitProduct,Fin.prod_univ_succ]
    dsimp only
    rw [ih]
    simp only [Fin.val_zero,pow_zero,one_mul]
    congr 1
    apply prod_congr rfl
    intro i _
    congr 1
    simp only [Fin.val_succ,pow_succ]
    ring

lemma phase_coeffs (d : Fin 28) {L n : ℕ}
    (h : coeffs t n = List.ofFn (fun i : Fin L => t*wfQ L (i.val+1))) (N : ℕ)
    (hL : slab N=L) (h4 : 4≤L) (r : Layer) (x : ℝ)
    (ha : (r.hs d).real.a = (u:ℝ)) (hb : (r.hs d).real.b = (v:ℝ)) :
    Real.exp (((t:ℝ)*((L-2:ℕ):ℝ))*directionValue N r d x) =
      orbitProduct (oscillators u v t n) (2*x) := by
  have ht := actual_moment N r d x (t:ℝ) (hL ▸ h4)
  rw [hL] at ht
  rw [ht,oscillators_of_coeffs u v t,h,List.map_ofFn,orbitProduct_ofFn]
  apply prod_congr rfl
  intro i _
  rw [ha,hb]
  simp only [Function.comp_apply, osc, GBLinnikTransfer.dirProj]
  push_cast
  rw [cast_wfQ,←cos_phase_fract,←sin_phase_fract]
  rw [pow_succ]
  rw [show (2:ℝ)^i.val * 2 * x = (2:ℝ)^i.val * (2*x) by ring]

lemma orbit_osc_cont (n : ℕ) : Continuous (orbitProduct (oscillators u v t n)) := by
  apply orbitProduct_cont
  rw [oscillators_of_coeffs u v t,List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf

  unfold osc
  fun_prop

lemma orbit_osc_period (n : ℕ) : Function.Periodic (orbitProduct (oscillators u v t n)) 1 := by
  apply orbitProduct_period
  rw [oscillators_of_coeffs u v t,List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  intro x
  unfold osc
  rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]

lemma orbit_osc_nonneg (n : ℕ) : ∀ x, 0 ≤ orbitProduct (oscillators u v t n) x := by
  apply orbitProduct_nonneg
  rw [oscillators_of_coeffs u v t,List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  intro x
  exact (Real.exp_pos _).le

lemma integral_double_period (n : ℕ) (a : ℝ) :
    (∫ x in a..a+1, orbitProduct (oscillators u v t n) (2*x)) = moment u v t n := by
  let f := orbitProduct (oscillators u v t n)
  have hper : Function.Periodic f 1 := orbit_osc_period u v t n
  have hc : Continuous f := orbit_osc_cont u v t n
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

/-- Actual pure direction bound on the translated period, and thus on the
    minor subset. Only the numeric moment input is needed. -/
theorem actual_minor_moment (d : Fin 28) {L n : ℕ}
    (h : coeffs t n = List.ofFn (fun i : Fin L => t*wfQ L (i.val+1))) (N : ℕ)
    (hL : slab N=L) (h4 : 4≤L) (r : Layer) (A : ℝ) (M : Set ℝ)
    (ha : (r.hs d).real.a = (u:ℝ)) (hb : (r.hs d).real.b = (v:ℝ)) {U : ℝ} (hU : moment u v t n ≤ U) :
    ∫ x in Ioc (-A) (1-A) \ M,
      Real.exp (((t:ℝ)*((L-2:ℕ):ℝ))*directionValue N r d x) ≤ U := by
  simp_rw [fun x => phase_coeffs u v t d h N hL h4 r x ha hb]
  let f := fun x => orbitProduct (oscillators u v t n) (2*x)
  have hf : Continuous f := (orbit_osc_cont u v t n).comp (by fun_prop)
  have hI : IntegrableOn f (Ioc (-A) (1-A)) := (hf.intervalIntegrable _ _).1
  have hmono : (∫ x in Ioc (-A) (1-A) \ M, f x) ≤ ∫ x in Ioc (-A) (1-A), f x := by
    exact setIntegral_mono_set hI (Filter.Eventually.of_forall fun x => orbit_osc_nonneg u v t n (2*x))
      (ae_of_all _ fun _ hx => hx.1)
  have hperiod : (∫ x in Ioc (-A) (1-A), f x) = moment u v t n := by
    rw [← intervalIntegral.integral_of_le (by linarith : -A≤1-A)]
    simpa only [f, add_comm (-(A:ℝ)), sub_eq_add_neg] using integral_double_period u v t n (-A)
  exact hmono.trans (hperiod.le.trans hU)

end GBLinnikShortDirection



namespace GBLinnikGateFree

def body (w start : List ℕ) : ℕ → List ℕ
  | 0 => start
  | n+1 => listStep w (body w start n)

def finish (w1 w2 u : List ℕ) : ℕ := (listStep w1 (listStep w2 u)).sum

def scanFinish (w1 w2 w u : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => finish w1 w2 u :: scanFinish w1 w2 w (listStep w u) n

theorem body_push (w u : List ℕ) (n : ℕ) :
    body w (listStep w u) n = body w u (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [body, ih]

theorem scanFinish_get (w1 w2 w u : List ℕ) {count n : ℕ} (hn : n < count) :
    (scanFinish w1 w2 w u count)[n]? = some (finish w1 w2 (body w u n)) := by
  induction count generalizing u n with
  | zero => omega
  | succ count ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show (scanFinish w1 w2 w u (count+1))[n+1]? =
        (scanFinish w1 w2 w (listStep w u) count)[n]? from rfl]
      rw [ih _ (by omega),body_push]

theorem raw_sum_finish (B n : ℕ) (w1 w2 w3 : List ℕ) :
    (listSchedule B (weights n w1 w2 w3)).sum =
      finish w1 w2 (body w3
        (listStep w2 (listStep w1 (List.replicate (2^(B+1)) 1))) n) := by
  have hh (u : List ℕ) :
      (List.replicate n w3).foldr listStep u = body w3 u n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.foldr_cons,body,ih]
  simp only [listSchedule,weights,List.foldr_cons,List.foldr_append,List.foldr_nil,hh,finish]

def momentBatch (B count : ℕ) (w1 w2 w3 : List ℕ) : List ℕ :=
  scanFinish w1 w2 w3 (listStep w2 (listStep w1 (List.replicate (2^(B+1)) 1))) count

theorem momentBatch_get (B : ℕ) (w1 w2 w3 : List ℕ) {count n : ℕ} (hn : n < count) :
    (momentBatch B count w1 w2 w3)[n]? = some ((listSchedule B (weights n w1 w2 w3)).sum) := by
  rw [momentBatch,scanFinish_get _ _ _ _ hn,raw_sum_finish]

def momentRange (B start count : ℕ) (w1 w2 w3 : List ℕ) : List ℕ :=
  scanFinish w1 w2 w3
    (body w3 (listStep w2 (listStep w1 (List.replicate (2^(B+1)) 1))) start) count

theorem body_add (w u : List ℕ) (n start : ℕ) :
    body w (body w u start) n = body w u (start+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change listStep w (body w (body w u start) n) = listStep w (body w u (start+n))
    rw [ih]

theorem momentRange_get (B start : ℕ) (w1 w2 w3 : List ℕ)
    {count i : ℕ} (hi : i < count) :
    (momentRange B start count w1 w2 w3)[i]? =
      some ((listSchedule B (weights (start+i) w1 w2 w3)).sum) := by
  rw [momentRange,scanFinish_get _ _ _ _ hi,body_add,raw_sum_finish]

end GBLinnikGateFree

namespace GBLinnikGateFree

def rawBound (B start : ℕ) (M : ℕ → ℕ) (r k : ℕ) : Bool :=
  decide (r ≤ M k*scale^(start+k+4)*2^(B+1))

def rawBatchCheck (B start count : ℕ) (M : ℕ → ℕ) (w1 w2 w3 : List ℕ) : Bool :=
  ((momentRange B start count w1 w2 w3).zipWith (rawBound B start M) (List.range count)).all id

theorem rawBatchCheck_sound {B start count : ℕ} {M : ℕ → ℕ} {w1 w2 w3 : List ℕ}
    (h : rawBatchCheck B start count M w1 w2 w3 = true) {i : ℕ} (hi : i<count) :
    (listSchedule B (weights (start+i) w1 w2 w3)).sum ≤
      M i * scale^(weights (start+i) w1 w2 w3).length * 2^(B+1) := by
  let r := (listSchedule B (weights (start+i) w1 w2 w3)).sum
  let tail := (momentRange B start count w1 w2 w3).zipWith (rawBound B start M) (List.range count)
  have hm : tail[i]? = some (rawBound B start M r i) := by
    dsimp only [tail]
    rw [List.getElem?_zipWith, momentRange_get _ _ _ _ _ hi,List.getElem?_range hi]
  have hb : rawBound B start M r i = true :=
    List.all_eq_true.mp h _ (List.mem_of_getElem? hm)
  have he : (weights (start+i) w1 w2 w3).length = start+i+4 := by simp [weights]
  rw [he]
  exact of_decide_eq_true hb

end GBLinnikGateFree
open GBLinnikPolygon.Batch GBLinnikTableArithmetic GBLinnikWeilExpCertificate GBLinnikPureDir7
namespace GBLinnikShortDirection

def shortIndex (i : Fin 40) : Fin 104 := ⟨i.val, by omega⟩
def shortL (i : Fin 40) : ℕ := (manuscriptTable[(shortIndex i).val]!).cell.L
def shortLayer (i : Fin 40) (j : ℕ) : Layer := (certifiedAt (shortIndex i)).layers[j]!
def shortEps (i : Fin 40) (j : ℕ) : ℚ := (certifiedAt (shortIndex i)).eps[j]!

structure ScalarPacket where
  x : ℚ
  a : ℕ
  e : ℕ
  deriving Inhabited

abbrev shortGeom (i : Fin 40) : Prop :=
  71 ≤ shortL i ∧ shortL i ≤ 85 ∧ (certifiedAt (shortIndex i)).layers.size = 24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem shortGeometry : ∀ i : Fin 40, shortGeom i := by decide +kernel

abbrev packetRows (dir : Fin 28) (t : ℚ) (p : Fin 40 → ScalarPacket) (i : Fin 40) : Prop :=
  ∀ j : Fin 24, 0 ≤ shortEps i j.val ∧
    ((p i).e:ℚ)/10^45 ≤ shortEps i j.val*rateQ^(j.val+4) ∧
    (p i).x+(7/20:ℚ)*((j.val+4:ℕ):ℚ) ≤ t*((shortL i-2:ℕ):ℚ)*(shortLayer i j.val |>.hs dir).c

abbrev packetBounds (U : ℕ → ℕ) (p : Fin 40 → ScalarPacket) (i : Fin 40) : Prop :=
  0 ≤ (p i).x ∧ ((p i).a:ℚ)/10^8 ≤ qSum ((p i).x/128) 24 ∧
    (U (shortL i-71)*1411)*(10^8:ℕ)^128*10^45 ≤ (p i).a^128*(p i).e


theorem coefficient {dir : Fin 28} {t : ℚ} {p : Fin 40 → ScalarPacket} {U : ℕ → ℕ}
    (hprob : probabilityWeight dir = (1/1411:ℝ))
    (i : Fin 40) (j : Fin 24) (hrows : packetRows dir t p i)
    (hnum : packetBounds U p i) :
    (U (shortL i-71):ℝ)*Real.exp (-((t:ℝ)*((shortL i-2:ℕ):ℝ)*((shortLayer i j.val).hs dir).real.c)) ≤
      (shortEps i j.val:ℝ)*probabilityWeight dir := by
  rw [hprob]
  obtain ⟨he0,he,hz⟩ := hrows j
  obtain ⟨hx,ha,hm⟩ := hnum
  have h := coefficient_of_rational (U (shortL i-71)) (p i).a (p i).e (j.val+4) _ _ (p i).x he0 he hz hx ha hm
  push_cast at h
  exact h

end GBLinnikShortDirection


open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikGateFree GBLinnikTransfer
namespace GBLinnikShortDirection
open GBLinnikPureDir7

theorem moment_from_shortCache {B n U : ℕ} {p q t : ℚ} {v₁ v₂ v₃ : List ℕ}
    (hB : 2 < 2^(B+1)) (hpq : (p:ℝ)^2+(q:ℝ)^2=1) (ht0 : 0 ≤ t) (ht : t ≤ 16)
    (h1 : (List.range (2^(B+1))).map (FP.fixedGridTransferWeight p q (t/3) (2^(B+1))) = v₁)
    (h2 : (List.range (2^(B+1))).map (FP.fixedGridTransferWeight p q (2*t/3) (2^(B+1))) = v₂)
    (h3 : (List.range (2^(B+1))).map (FP.fixedGridTransferWeight p q t (2^(B+1))) = v₃)
    (hU : (listSchedule B (weights n v₁ v₂ v₃)).sum ≤
      U * scale^(weights n v₁ v₂ v₃).length * 2^(B+1)) :
    GBLinnikGateFree.moment p q t n ≤ U := by
  have cap1 := rawCap_of_eq h1
  have cap2 := rawCap_of_eq h2
  have cap3 := rawCap_of_eq h3
  exact moment_certified
    ⟨cap_fp_sound hB hpq (by linarith) (by linarith) cap1.1,cap1.2⟩
    ⟨cap_fp_sound hB hpq (by linarith) (by linarith) cap2.1,cap2.2⟩
    ⟨cap_fp_sound hB hpq ht0 ht cap3.1,cap3.2⟩ hU

theorem actual_short {dir : Fin 28} {t u v : ℚ} {U : ℕ → ℕ} {p : Fin 40 → ScalarPacket}
    (hp : 0<t) (hprob : probabilityWeight dir = (1/1411:ℝ))
    (hPhase : ∀ k : Fin 15, coeffs t (67+k.val) =
      List.ofFn (fun j : Fin (71+k.val) => t*wfQ (71+k.val) (j.val+1)))
    (hm : ∀ k : Fin 15, GBLinnikGateFree.moment u v t (67+k.val) ≤ (U k.val:ℝ))
    (hr : ∀ i : Fin 40, packetRows dir t p i) (hc : ∀ i : Fin 40, packetBounds U p i)
    (ha : ∀ r : Layer, (r.hs dir).real.a = (u:ℝ))
    (hb : ∀ r : Layer, (r.hs dir).real.b = (v:ℝ))
    (N : ℕ) (i : Fin 40) (hN : slab N = shortL i) (j : Fin 24) (A : ℝ) (M : Set ℝ) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (shortLayer i j.val) dir)).toReal ≤
      (shortEps i j.val:ℝ)*probabilityWeight dir := by
  obtain ⟨hlo,hhi,_⟩ := shortGeometry i
  let k : Fin 15 := ⟨shortL i-71,by omega⟩
  have hL : 71+k.val = shortL i := by dsimp [k]; omega
  have h4 : 4 ≤ shortL i := by omega
  have htp : (0:ℝ)< (t:ℝ)*((shortL i-2:ℕ):ℝ) := by
    exact mul_pos (by exact_mod_cast hp) (by exact_mod_cast (show 0<shortL i-2 by omega))
  apply direction_probability_of_moment _ _ _ _ _ _ _ _ htp
  · have hh := actual_minor_moment u v t dir (hPhase k) N (hN.trans hL.symm) (by omega)
      (shortLayer i j.val) A M (ha _) (hb _) (hm k)
    simpa only [hL] using hh
  · simpa only [neg_mul] using coefficient hprob i j (hr i) (hc i)

end GBLinnikShortDirection

namespace GBLinnikShortDirection
open GBLinnikPolygon.Batch GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
open GBLinnikSlabs Set MeasureTheory

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem short_archive_class : ∀ a : Fin 104,
    (manuscriptTable[a.val]!).cell.L ≤ 85 ↔ a.val < 40 := by decide +kernel

end GBLinnikShortDirection
