import GBLinnikOuterCoreTail
import GBLinnikOddRevisedGateway
import GBLinnikMainModel

open Finset MeasureTheory Set Real
noncomputable section
namespace GBLinnikOuterActual
open GBLinnikOddCirclePeriod GBLinnikOuterCoreTail
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAbsolute
open GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikRevisedBudget
open GBLinnikStrictBudget GBLinnikStrictGroupOne GBLinnikSlabs
open GBLinnikFrozenAssembly GBLinnikPaperInterface GBLinnikCircle GBLinnikFourier LinnikMajorIndex

def G (N : ℕ) (x : ℝ) : ℝ := ‖shiftSpectrum (slab N) x‖^2

def E (N : ℕ) (D : Set ℝ) : ℝ := ∫ t in D, G N t*‖oddPrime N t‖^2

def Menergy (N q : ℕ) (L : ℝ) (B : Set ℝ) : ℝ :=
  ∫ t in B, G N t*‖model N q L t‖^2

def outsideCharge (N d q : ℕ) (L : ℝ) (B A : Set ℝ) : ℝ :=
  ∫ t in B \ A, ‖weight N d t‖*‖model N q L t‖^2

def J (N d : ℕ) (B : Set ℝ) : ℝ := ∫ t in B, (f N d t).re

theorem split_set {a b : Set ℝ} (hA : MeasurableSet a) (hAB : a ⊆ b)
    (g : ℝ→ℝ) (hg : IntegrableOn g b) :
    (∫ x in a, g x)+(∫ x in b \ a, g x) = ∫ x in b, g x := by
  have hd : Disjoint (b \ a) a := disjoint_sdiff_self_right.symm
  rw [add_comm,← setIntegral_union hd hA (hg.mono_set sdiff_subset) (hg.mono_set hAB),
    sdiff_union_of_subset hAB]

theorem weight_cont (N d : ℕ) : Continuous (weight N d) := by
  have h := shiftSpectrum_cont (slab N)
  unfold weight shiftedPolynomial GBLinnikFourier.wave
  fun_prop

theorem model_weight_integrable {N q : ℕ} {L : ℝ} (hL : 0≤L)
    (hS : 8*L*(q:ℝ)^2<1) (w : ℝ→ℂ) (hw : Continuous w) :
    IntegrableOn (fun x => w x*(model N q L x)^2) (major q L) := by
  unfold major
  rw [integrableOn_finset_iUnion]
  exact weighted_piece_integrable hL hS w hw

theorem norm_model_integrable {N q : ℕ} {L : ℝ} (hL : 0≤L)
    (hS : 8*L*(q:ℝ)^2<1) (w : ℝ→ℂ) (hw : Continuous w) :
    IntegrableOn (fun x => ‖w x‖*‖model N q L x‖^2) (major q L) := by
  simpa only [IntegrableOn,norm_mul,Complex.norm_pow] using (model_weight_integrable (N:=N) hL hS w hw).norm

theorem model_energy_int {N q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(q:ℝ)^2<1) :
    IntegrableOn (fun x => G N x*‖model N q L x‖^2) (major q L) := by
  have hc : Continuous (fun x => (G N x:ℂ)) :=
    Complex.continuous_ofReal.comp ((shiftSpectrum_cont (slab N)).norm.pow 2)
  have he (x : ℝ) : ‖(G N x:ℂ)‖ = G N x := by
    rw [Complex.norm_real,Real.norm_of_nonneg]
    unfold G
    positivity
  simpa only [he] using norm_model_integrable (N:=N) hL hS _ hc

theorem norm_difference_int {N q : ℕ} {L : ℝ} (hL : 0≤L)
    (hS : 8*L*(q:ℝ)^2<1) :
    IntegrableOn (fun x => ‖(oddPrime N x)^2-(model N q L x)^2‖) (major q L) := by
  have hs : Continuous (oddPrime N) := by
    rw [show oddPrime N=primeSpectrum N GBLinnikMajorAnalyticCompactOddFrozen.oddPrimeLog
      from funext (GBLinnikMajorAnalyticCompactOddFrozen.oddPrime_spectrum N)]
    exact primeSpectrum_cont _ _
  have hB := (major_containment hL hS).trans Ioc_subset_Icc_self
  have hy := ((hs.pow 2).integrableOn_Icc (μ:=volume) (a:=-L) (b:=1-L)).mono_set hB
  have hm : IntegrableOn (fun x => (model N q L x)^2) (major q L) := by
    simpa only [one_mul] using model_weight_integrable (N:=N) hL hS (fun _ => (1:ℂ)) continuous_const
  exact (hy.sub hm).norm

#print axioms model_energy_int
#print axioms norm_difference_int
end GBLinnikOuterActual
