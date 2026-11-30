import GBLinnikDirectionDomainReflection
import GBLinnikDirectionMomentLink
import GBLinnikMajorAnalyticCompactPrimePower

open Set MeasureTheory
noncomputable section
namespace GBLinnikDirectionReflectionGate
open GBLinnikPolygon.Batch GBLinnikPolygon.Enclosure GBLinnikPolygon.Rational
open GBLinnikWeights GBLinnikSlabs GBLinnikCircle GBLinnikFourier
open GBLinnikOverlayFinalGateway GBLinnikRootPolygonBridge GBLinnikTable GBLinnikTableInterface
open GBLinnikMajorAnalyticCompactRowsCharge

def mirror (q : Fin 28) : Fin 28 := ⟨(28-q.val)%28, Nat.mod_lt _ (by decide)⟩

def embed (q : Fin 15) : Fin 28 := ⟨q.val,by omega⟩

theorem mirrored_normal : ∀ q : Fin 28,
    let (a,b,d) := normals[q.val]!
    normals[(mirror q).val]! = (a,-b,d) := by decide +kernel

theorem mirrored_index : ∀ q : Fin 28,
    min (mirror q).val (28-(mirror q).val) = min q.val (28-q.val) := by decide +kernel

theorem mirrored_weightQ : ∀ q : Fin 28, probabilityWeightQ (mirror q) = probabilityWeightQ q := by
  decide +kernel

theorem mirrored_weight (q : Fin 28) : probabilityWeight (mirror q)=probabilityWeight q := by
  unfold probabilityWeight
  rw [mirrored_weightQ]

theorem mirror_rep (q : Fin 28) (hq : ¬q.val<15) : (mirror q).val<15 := by
  have h : ∀ i : Fin 28, ¬i.val<15 → (mirror i).val<15 := by decide +kernel
  exact h q hq

theorem hs (r : Layer) (q : Fin 28) :
    (r.hs (mirror q)).a = (r.hs q).a ∧
    (r.hs (mirror q)).b = -(r.hs q).b ∧
    (r.hs (mirror q)).c = (r.hs q).c := by
  have hn := mirrored_normal q
  unfold Layer.hs
  generalize heq : normals[q.val]! = p at hn ⊢
  rcases p with ⟨a,b,d⟩
  dsimp only at hn
  rw [hn,mirrored_index]
  simp [neg_div]

theorem wave_reflect (k : ℤ) (x : ℝ) :
    wave k (1-x) = (starRingEnd ℂ) (wave k x) := by
  rw [show 1-x=-x+1 by ring, GBLinnikOddCirclePeriod.wave_period,
    GBLinnikMajorAnalyticCompactPrimePower.wave_conj]
  unfold wave
  congr 1
  push_cast
  ring

theorem spectrum_reflect (N : ℕ) (x : ℝ) :
    shiftSpectrum (slab N) (1-x) = (starRingEnd ℂ) (shiftSpectrum (slab N) x) := by
  unfold shiftSpectrum GBLinnikCircle.spectrum
  simp only [map_sum,map_mul,Complex.conj_ofReal,wave_reflect]

theorem direction_reflect (N : ℕ) (r : Layer) (q : Fin 28) (x : ℝ) :
    (1-x∈directionBad N r q) ↔ x ∈ directionBad N r (mirror q) := by
  obtain ⟨ha,hb,hc⟩ := hs r q
  simp only [directionBad,mem_ofPred_eq,spectrum_reflect,Complex.conj_re,Complex.conj_im,
    eval,RH.real]
  rw [ha,hb,hc]
  push_cast
  rw [mul_neg,neg_mul]

theorem reflect_mp :
    MeasurePreserving (fun x : ℝ => 1-x) (volume : Measure ℝ) volume := by
  have h := (measurePreserving_add_left (volume:Measure ℝ) (1:ℝ)).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  simpa only [Function.comp_def,sub_eq_add_neg] using h

theorem tail_reflect {E : Set ℝ} (hE : MeasurableSet E)
    (hdom : ∀ᵐ x : ℝ ∂volume, (1-x∈E) ↔ x∈E)
    (N : ℕ) (r : Layer) (q : Fin 28) :
    volume (E ∩ directionBad N r q) = volume (E ∩ directionBad N r (mirror q)) := by
  let A := E ∩ directionBad N r q
  let B := E ∩ directionBad N r (mirror q)
  have hA : MeasurableSet A := hE.inter (directionBad_open N r q).measurableSet
  have hp : (fun x : ℝ => 1-x) ⁻¹' A =ᵐ[volume] B := by
    filter_upwards [hdom] with x hx
    simpa only [A,B,mem_preimage,mem_inter_iff] using hx.and (direction_reflect N r q x)
  calc
    volume A = volume ((fun x : ℝ => 1-x) ⁻¹' A) := (reflect_mp.measure_preimage hA.nullMeasurableSet).symm
    _ = volume B := measure_congr hp

def representativeClaim (N : ℕ) (k : Fin 104) : Prop :=
  let b := certifiedAt k; let p := pairAt k; let L := exactDelta p.2 N/(N:ℝ)
  ∀ j < b.layers.size, ∀ q : Fin 15,
    (volume ((Ioc (-L) (1-L) \ excluded N p) ∩ directionBad N b.layers[j]! (embed q))).toReal ≤
        (b.eps[j]!:ℝ)*probabilityWeight (embed q)

theorem direction_from_representatives {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hreps : representativeClaim N (archiveIndex c hc.1)) :
    directionClaim N (archiveIndex c hc.1) := by
  let k := archiveIndex c hc.1
  let b := certifiedAt k
  let p := pairAt k
  let L := exactDelta p.2 N/(N:ℝ)
  let E := Ioc (-L) (1-L) \ excluded N p
  have hE : MeasurableSet E := measurableSet_Ioc.diff
    ((GBLinnikMajorAnalyticCompactGeometryPull.measurable_major _ _).union
      (GBLinnikDyadicOverlayGate.cellOmitted_meas N p))
  have hdom := GBLinnikDirectionDomainReflection.actual_for_cell hc
  change ∀ j<b.layers.size, ∀ q, (volume (E ∩ directionBad N b.layers[j]! q)).toReal ≤ _*probabilityWeight q
  intro j hj q
  by_cases hq : q.val<15
  · exact hreps j hj ⟨q.val,hq⟩
  · rw [tail_reflect hE hdom N b.layers[j]! q,←mirrored_weight q]
    exact hreps j hj ⟨(mirror q).val,mirror_rep q hq⟩

#print axioms direction_from_representatives
end GBLinnikDirectionReflectionGate
