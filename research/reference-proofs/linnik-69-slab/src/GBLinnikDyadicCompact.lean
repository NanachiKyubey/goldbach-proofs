import GBLinnikMajorAnalyticCompactFullQ
import GBLinnikDyadicParameters
import GBLinnikMajorAnalyticCompactUniform
import GBLinnikMajorAnalyticCompactRamanujan

open Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicCompact
open GBLinnikDyadicVertical (width)
open GBLinnikDyadicParameters (pad core window)
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticCompactUniform (cap primitiveCentered primitive_arc)
open GBLinnikMajorAnalyticCompactPerQ (angleEnergy)
open GBLinnikMajorAnalyticCompletedZeros (rightNonvanishing)

local instance (k : ℕ) : NeZero (2^k : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩

def reduced (k : ℕ) : Finset (ZMod (2^k)) := by
  classical
  exact univ.filter IsUnit

/-- The actual existing compact arc theorem applies at every dyadic modulus,
including narrow arcs whose physical U is below 60, by using the exact
shift padding 32*pi/(6/5). This deliberately retains the padded spectral cap. -/
theorem arc_energy (N k : ℕ) (hN : 0<N) (hGRH : rightNonvanishing)
    {d : ℝ} (hd : 0≤d) :
    (∫ β in -(width k d)..width k d, ∑ a ∈ reduced k,
      angleEnergy a (fun χ => primitiveCentered χ N β)) ≤
      ((2^k:ℕ):ℝ)*(cap N (2^k) (width k d) (window (paramN N)⁻¹ d k))^2 := by
  have hP : 0≤(paramN N)⁻¹ := by unfold paramN; positivity
  have hw : 0≤width k d := by unfold width; positivity
  apply primitive_arc (reduced k) hGRH hN hw (GBLinnikDyadicParameters.window_ge hP hd k)
  unfold window core pad shiftRate
  rw [div_eq_mul_inv]
  ring_nf
  exact le_rfl

theorem sum_arc_energy (N n : ℕ) (hN : 0<N) (hGRH : rightNonvanishing)
    {d : ℝ} (hd : 0≤d) :
    (∑ k ∈ range n, ∫ β in -(width k d)..width k d, ∑ a ∈ reduced k,
      angleEnergy a (fun χ => primitiveCentered χ N β)) ≤
    ∑ k ∈ range n, ((2^k:ℕ):ℝ)*(cap N (2^k) (width k d)
      (window (paramN N)⁻¹ d k))^2 :=
  sum_le_sum (fun k _ => arc_energy N k hN hGRH hd)

open GBLinnikMajorAnalyticCompactGauss (gauss phase)

/-- The dyadic principal pole is present only at levels 1 and 2. -/
theorem principal_coefficient (k a : ℕ) (ha : a.Coprime (2^k)) :
    gauss (phase (2^k) a) (1 : DirichletCharacter ℂ (2^k)) =
      if k=0 then 1 else if k=1 then -1 else 0 := by
  rw [GBLinnikMajorAnalyticCompactRamanujan.principal_gauss (2^k) a ha]
  by_cases hk : k=0
  · subst k
    norm_num
  · rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two hk,ite_eq_right hk]
    split_ifs <;> norm_num

open GBLinnikMajorAnalyticCompactFullQ (arcNorm actual_arc)
open GBLinnikMajorAnalyticCompactCorrections (centeredPrime)
open GBLinnikMajorAnalyticCompactCorrections (boundLevel)

def trueCap (N k : ℕ) (d : ℝ) : ℝ :=
  √((2^k:ℕ):ℝ)*cap N (2^k) (width k d) (window (paramN N)⁻¹ d k) +
    2*(√(((2^k:ℕ):ℝ)*(2*width k d))*boundLevel (2^k) N)

/-- Actual dyadic centered von Mangoldt discrepancy, including both
conductor induction and nonunit contamination. No unpadded claim. -/
theorem true_centered_arc (N k : ℕ) (hN : 0<N) (hGRH : rightNonvanishing)
    {d : ℝ} (hd : 0≤d) :
    arcNorm (reduced k) (width k d) (centeredPrime N) ≤ trueCap N k d := by
  have hP : 0≤(paramN N)⁻¹ := by unfold paramN; positivity
  have hw : 0≤width k d := by unfold width; positivity
  unfold trueCap
  apply actual_arc (reduced k) hGRH hN hw (GBLinnikDyadicParameters.window_ge hP hd k)
  unfold window core pad shiftRate
  rw [div_eq_mul_inv]
  ring_nf
  exact le_rfl

#print axioms sum_arc_energy
#print axioms principal_coefficient
#print axioms true_centered_arc
end GBLinnikDyadicCompact
