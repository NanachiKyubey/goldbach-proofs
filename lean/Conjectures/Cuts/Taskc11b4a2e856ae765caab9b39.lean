import Mathlib
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.TwinPrimes.UnconditionalShort

/- Uses the published B13 bilateral Vaughan reduction for the frozen left weight.
The progression estimates use the trusted twin-prime task UnconditionalShort.
Its Bombieri–Vinogradov and Siegel–Walfisz development comes from OpenAI
PrimeGaps and DFQDZZ's port, with related arithmetic lemmas from SaladDay.
See the upstream module and project PRs 316 and 2836, Apache-2.0. -/

section
open Finset ArithmeticFunction MeasureTheory Filter Asymptotics Topology
open scoped ArithmeticFunction.Moebius
open B13BilateralVaughanReductionProof DyadicMixedB4Scale
open DyadicMixedB4Geometric DyadicMixedB4Fourier DyadicMixedB4ArcDecomposition
open scoped Classical

namespace B13MiddleCentralSupport

noncomputable section

def trim (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (63 / 64 : ℝ)⌋₊

def rootCut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊

def selectedPrimes (n : ℕ) : Finset ℕ :=
  (Ioc (cofactorCap n) (rootCut n)).filter (fun b => b.Prime ∧ ¬b ∣ n)

def centralIndices (n : ℕ) : Finset ℕ := Ioo (trim n) (n-trim n)

end
end B13MiddleCentralSupport
end

section
open Finset MeasureTheory Filter Topology Asymptotics
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4EnergyTail DyadicMixedB4FinalGrowth DyadicMixedB4TailScale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport
open scoped Classical

namespace B13MiddleQuadratureScale

noncomputable section

set_option maxHeartbeats 13000000 in
theorem eventually_trim_ordered : ∀ᶠ n : ℕ in atTop, 2*trim n+1 ≤ n := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(1/64 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/64)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hp.eventually_ge_atTop (3 : ℝ)] with n hn h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have htrim : (trim n : ℝ) ≤ (n : ℝ)^(63/64 : ℝ) := Nat.floor_le (by positivity)
  have htrim1 : 1 ≤ trim n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hmul : (n : ℝ)^(63/64 : ℝ)*(n : ℝ)^(1/64 : ℝ) = n := by
    rw [← Real.rpow_add hn0]
    norm_num
  have hh : 3*(trim n : ℝ) ≤ n := by
    calc
      _ ≤ 3*(n : ℝ)^(63/64 : ℝ) := by gcongr
      _ ≤ (n : ℝ)^(1/64 : ℝ)*(n : ℝ)^(63/64 : ℝ) := by gcongr
      _ = _ := (mul_comm ..).trans hmul
  have hh' : 3*trim n ≤ n := by exact_mod_cast hh
  omega

end
end B13MiddleQuadratureScale
end

section
open Finset MeasureTheory Filter Topology
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport

open B13MiddleQuadratureScale

open scoped Classical

namespace B13ResonantAnalyticClosure

noncomputable section

def SublinearOnEven (F : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n → |(F n).re| ≤ ε*n

end
end B13ResonantAnalyticClosure
end

section
open Finset Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4PairIntegral
open B13MiddleCentralSupport
open B13ResonantAnalyticClosure
open scoped Classical ArithmeticFunction.Moebius

namespace B13ResonantMobiusSwitch

noncomputable section

noncomputable def mobiusPrefix (a T : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 T with d ∣ a, (μ d : ℂ)

end
end B13ResonantMobiusSwitch
end

section
open Finset MeasureTheory Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4PairIntegral DyadicMixedB4LowBand
open B13MiddleCentralSupport
open B13ResonantAnalyticClosure B13ResonantMobiusSwitch
open scoped Classical ArithmeticFunction.Moebius

namespace B13OriginalUpperPrefix

noncomputable section

def upperConditional (n : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
    (vonMangoldt b : ℂ) / (b : ℂ) * mobiusPrefix (n - m) (cutoffU n)

end
end B13OriginalUpperPrefix
end

section
open Finset Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4LowBand DyadicMixedB4Scale
open DyadicMixedB4PairIntegral DyadicMixedB4Geometric
open B13MiddleCentralSupport B13ResonantMobiusSwitch
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B13UnexpandedHit

noncomputable section

set_option maxHeartbeats 13000000 in
theorem lowMoebiusWeight_sign {U a : ℕ} (hU : 1≤U) (ha : U<a) :
    (lowMoebiusWeight U a : ℂ) = -mobiusPrefix a U := by
  have ha₀ : a≠0 := by omega
  have ha₁ : a≠1 := by omega
  have hTotal : (∑ d ∈ a.divisors, (μ d:ℂ)) = 0 := by
    have hz := congrArg (fun f : ArithmeticFunction ℂ => f a)
      (coe_moebius_mul_coe_zeta (R:=ℂ))
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne ha₁] at hz
    exact hz
  have hFilter : a.divisors.filter (fun d => ¬ U<d) = (Icc 1 U).filter fun d => d∣a := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors,not_lt]
    exact ⟨fun ⟨⟨hd,_⟩,hdU⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hdU⟩,hd⟩,
      fun ⟨⟨_,hdU⟩,hd⟩ => ⟨⟨hd,ha₀⟩,hdU⟩⟩
  have hSplit := sum_filter_add_sum_filter_not (s:=a.divisors) (p:=fun d => U<d)
    (f:=fun d => (μ d:ℂ))
  rw [hFilter,hTotal] at hSplit
  apply eq_neg_iff_add_eq_zero.mpr
  simpa [mobiusPrefix,lowMoebiusWeight,Complex.ofReal_sum] using hSplit

set_option maxHeartbeats 13000000 in
theorem lowCoefficients_eq_neg (n m : ℕ) (hU : 1≤cutoffU n) :
    lowCoefficients n m =
      -(∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < (m / a),
        mobiusPrefix a (cutoffU n)*(vonMangoldt (m/a):ℂ)) := by
  unfold lowCoefficients lowBandCoefficient
  push_cast
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have haU := (mem_filter.mp ha).2.1
  rw [lowMoebiusWeight_sign hU haU,neg_mul]

end
end B13UnexpandedHit
end

section
open Finset Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport B13ResonantMobiusSwitch B13OriginalUpperPrefix
open scoped Classical ArithmeticFunction.Moebius

namespace B13DensityExactBox

noncomputable section

set_option maxHeartbeats 13000000 in
private theorem divisor_box_reindex {R : Type*} [AddCommMonoid R]
    (E V U X : ℕ) (hV : 0 < V) (F : ℕ → ℕ → ℕ → R) :
    (∑ m ∈ Ioo E V, ∑ a ∈ m.divisors with U < a ∧ a ≤ X ∧ U < m/a, F m a (m/a)) =
      ∑ a ∈ Ioc U X, ∑ p ∈ Ioc (E/a) ((V-1)/a) with U < p, F (a*p) a p := by
  let A (m : ℕ) := m.divisors.filter (fun a => U < a ∧ a ≤ X ∧ U < m/a)
  let P (a : ℕ) := (Ioc (E/a) ((V-1)/a)).filter (fun p => U < p)
  change (∑ m ∈ Ioo E V, ∑ a ∈ A m, F m a (m/a)) =
    ∑ a ∈ Ioc U X, ∑ p ∈ P a, F (a*p) a p
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m,a⟩ hm
    obtain ⟨hmV, ha⟩ := mem_sigma.mp hm
    obtain ⟨haD, haU, haX, hq⟩ := mem_filter.mp ha
    have ha0 := Nat.pos_of_mem_divisors haD
    have hProd := Nat.mul_div_cancel' (Nat.mem_divisors.mp haD).1
    have hmI := mem_Ioo.mp hmV
    have hDown : E/a < m/a := by
      apply (Nat.div_lt_iff_lt_mul ha0).mpr
      rw [mul_comm, hProd]
      exact hmI.1
    have hUp : m/a ≤ (V-1)/a := by
      apply (Nat.le_div_iff_mul_le ha0).mpr
      rw [mul_comm, hProd]
      omega
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨haU,haX⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hDown,hUp⟩,hq⟩⟩
  · rintro ⟨m,a⟩ hm ⟨n,b⟩ hn h
    have hab : a = b := congrArg Sigma.fst h
    have hdiv : m/a = n/b := congrArg Sigma.snd h
    have hM := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hm).2).1).1
    have hN := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hn).2).1).1
    have hMN : m = n := by
      calc
        m = a*(m/a) := hM.symm
        _ = b*(n/b) := congrArg₂ (· * ·) hab hdiv
        _ = n := hN
    cases hab; cases hMN; rfl
  · rintro ⟨a,p⟩ hp
    obtain ⟨ha, hq⟩ := mem_sigma.mp hp
    obtain ⟨haU,haX⟩ := mem_Ioc.mp ha
    obtain ⟨hpI,hpU⟩ := mem_filter.mp hq
    obtain ⟨hpE,hpV⟩ := mem_Ioc.mp hpI
    have ha0 : 0 < a := (Nat.zero_le U).trans_lt haU
    have hp0 : 0 < p := (Nat.zero_le U).trans_lt hpU
    have hpD : a*p/a = p := by simp [ha0.ne']
    have hE : E < a*p := by simpa only [mul_comm a p] using (Nat.div_lt_iff_lt_mul ha0).mp hpE
    have hBound : p*a ≤ V-1 := (Nat.le_div_iff_mul_le ha0).mp hpV
    have hlt : a*p < V := by rw [mul_comm]; omega
    refine ⟨⟨a*p,a⟩, mem_sigma.mpr ⟨mem_Ioo.mpr ⟨hE,hlt⟩, ?_⟩, ?_⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos ha0 hp0).ne'⟩,
        haU,haX,hpD.symm ▸ hpU⟩
    · simp [hpD]
  · rintro ⟨m,a⟩ hm
    have haD := (mem_filter.mp (mem_sigma.mp hm).2).1
    dsimp only
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp haD).1]

def primeHarmonicRight (n : ℕ) : ℂ :=
  ∑ b ∈ selectedPrimes n, (vonMangoldt b : ℂ)/(b : ℂ)

def allPrimeWindow (n a d : ℕ) : ℝ :=
  ∑ p ∈ Ioc (trim n/a) ((n-trim n-1)/a) with cutoffU n < p ∧ d ∣ n-a*p, vonMangoldt p

 
set_option maxHeartbeats 13000000 in
theorem upperConditional_exact_box (n : ℕ) (hU : 1 ≤ cutoffU n) (hV : trim n < n) :
    upperConditional n (lowCoefficients n) = -primeHarmonicRight n *
      ∑ a ∈ Ioc (cutoffU n) (lowCut n), mobiusPrefix a (cutoffU n) *
        ∑ d ∈ Icc 1 (cutoffU n), (μ d : ℂ) * (allPrimeWindow n a d : ℂ) := by
  unfold upperConditional primeHarmonicRight
  simp_rw [B13UnexpandedHit.lowCoefficients_eq_neg n _ hU, ← sum_mul]
  simp_rw [show ∀ H L D : ℂ, -L*(H*D) = -H*(L*D) from fun H L D => by ring]
  rw [← mul_sum]
  congr 1
  simp_rw [sum_mul]
  unfold centralIndices
  rw [divisor_box_reindex (trim n) (n-trim n) (cutoffU n) (lowCut n) (Nat.sub_pos_of_lt hV)
    (fun m a p => (mobiusPrefix a (cutoffU n)*(vonMangoldt p : ℂ)) * mobiusPrefix (n-m) (cutoffU n))]
  apply sum_congr rfl
  intro a _
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  let P := (Ioc (trim n/a) ((n-trim n-1)/a)).filter (fun p => cutoffU n < p)
  calc
    _ = ∑ p ∈ P, ∑ d ∈ Icc 1 (cutoffU n),
        if d ∣ n-a*p then (vonMangoldt p:ℂ)*(μ d:ℂ) else 0 := by
      apply sum_congr rfl
      intro p _
      simp only [mobiusPrefix, mul_sum, sum_filter, mul_ite, mul_zero]
    _ = ∑ d ∈ Icc 1 (cutoffU n), ∑ p ∈ P,
        if d ∣ n-a*p then (vonMangoldt p:ℂ)*(μ d:ℂ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      have hS : P.filter (fun p => d ∣ n-a*p) = (Ioc (trim n/a) ((n-trim n-1)/a)).filter
          (fun p => cutoffU n < p ∧ d ∣ n-a*p) := by
        ext p
        simp only [P, mem_filter, and_assoc]
      rw [← sum_filter, hS, allPrimeWindow, Complex.ofReal_sum, mul_sum]
      exact sum_congr rfl (fun _ _ => mul_comm _ _)

end
end B13DensityExactBox
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace B13DensityFinite

noncomputable section

variable {R : Type*} [AddCommMonoid R]

 
set_option maxHeartbeats 13000000 in
theorem divisor_prime_class {a d n p : ℕ} (hd : 0<d) (hp : p.Prime)
    (hdp : d<p) (hn : a*p≤n) :
    let g := d.gcd n
    let q := d/g
    d ∣ n-a*p ↔ g∣a ∧ (a/g).Coprime q ∧ (a/g)*p ≡ n/g [MOD q] := by
  let g := d.gcd n
  let q := d/g
  have hg₀ : 0<g := Nat.gcd_pos_of_pos_left _ hd
  have hgd : g∣d := Nat.gcd_dvd_left _ _
  have hgn : g∣n := Nat.gcd_dvd_right _ _
  have hpd : p.Coprime d := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hdp) (Nat.le_of_dvd hd h))
  have hnorm (hga : g∣a) :
      d ∣ n-a*p ↔ (a/g)*p ≡ n/g [MOD q] := by
    have hgq : g*q = d := Nat.mul_div_cancel' hgd
    have hdiff : g*(n/g-(a/g)*p) = n-a*p := by
      rw [Nat.mul_sub_left_distrib, ← mul_assoc,
        Nat.mul_div_cancel' hgn, Nat.mul_div_cancel' hga]
    have hred : (a/g)*p ≤ n/g := by
      apply (Nat.le_div_iff_mul_le hg₀).mpr
      rw [mul_comm _ g, ← mul_assoc, Nat.mul_div_cancel' hga]
      exact hn
    rw [Nat.modEq_iff_dvd' hred]
    calc
      _ ↔ g*q ∣ g*(n/g-(a/g)*p) := by rw [hgq,hdiff]
      _ ↔ _ := Nat.mul_dvd_mul_iff_left hg₀
  change d ∣ n-a*p ↔ g∣a ∧ (a/g).Coprime q ∧ (a/g)*p ≡ n/g [MOD q]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := h
    have he : n = a*p + d*j := by omega
    have hgaeq : g = d.gcd a := by
      dsimp [g]
      rw [he, Nat.gcd_add_mul_left_right, Nat.gcd_comm d, mul_comm a p,
        hpd.gcd_mul_left_cancel a, Nat.gcd_comm]
    have hga : g∣a := by rw [hgaeq]; exact Nat.gcd_dvd_right d a
    have hc : (a/g).Coprime q := by
      dsimp [q]
      rw [hgaeq]
      exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hd)).symm
    exact ⟨hga,hc,(hnorm hga).mp ⟨j,hj⟩⟩
  · rintro ⟨hga,_,hr⟩
    exact (hnorm hga).mpr hr

set_option maxHeartbeats 13000000 in
theorem divisor_prime_class_target_unit {d n : ℕ} (hd : 0<d) :
    (n/d.gcd n).Coprime (d/d.gcd n) :=
  (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hd)).symm

 
set_option maxHeartbeats 13000000 in
theorem sum_multiples_Ioc (g U X : ℕ) (hg : 0<g) (f : ℕ → R) :
    (∑ a ∈ Ioc U X with g∣a, f a) = ∑ t ∈ Ioc (U/g) (X/g), f (g*t) := by
  classical
  refine sum_bij (fun a _ => a/g) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hI,hdiv⟩ := mem_filter.mp ha
    obtain ⟨haU,haX⟩ := mem_Ioc.mp hI
    refine mem_Ioc.mpr ⟨?_, Nat.div_le_div_right haX⟩
    rw [Nat.div_lt_iff_lt_mul hg, mul_comm, Nat.mul_div_cancel' hdiv]
    exact haU
  · intro a ha b hb h
    have h₁ := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have h₂ := Nat.mul_div_cancel' (mem_filter.mp hb).2
    rw [← h₁, ← h₂, h]
  · intro t ht
    obtain ⟨ht₁, ht₂⟩ := mem_Ioc.mp ht
    refine ⟨g*t, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right g t⟩,?_⟩
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hg).mp ht₁
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hg).mp ht₂
    · rw [mul_comm, Nat.mul_div_cancel _ hg]
  · intro a ha
    rw [Nat.mul_div_cancel' (mem_filter.mp ha).2]

 
set_option maxHeartbeats 13000000 in
theorem squarefree_divisor_sum_split (g k U : ℕ) (hg : 0<g) (w : ℕ → R)
    (hz : ∀ d, ¬ Squarefree d → w d = 0) :
    (∑ d ∈ Icc 1 U with d ∣ g*k, w d) =
      ∑ h ∈ g.divisors, ∑ r ∈ Icc 1 (U/h) with r ∣ k ∧ r.Coprime g, w (h*r) := by
  classical
  let S := (Icc 1 U).filter (fun d => d ∣ g*k)
  let T (h : ℕ) := (Icc 1 (U/h)).filter (fun r => r ∣ k ∧ r.Coprime g)
  let sf := S.filter Squarefree
  let rhs := g.divisors.sigma T
  let rs := rhs.filter (fun p => Squarefree (p.1*p.2))
  have left : S.sum w = sf.sum w := by
    symm
    apply sum_subset (filter_subset ..)
    intro d hd hds
    exact hz d (fun h => hds (mem_filter.mpr ⟨hd,h⟩))
  have right : (rs.sum fun p => w (p.1*p.2)) = rhs.sum (fun p => w (p.1*p.2)) := by
    apply sum_subset (filter_subset ..)
    intro p hp hps
    exact hz _ (fun h => hps (mem_filter.mpr ⟨hp,h⟩))
  change S.sum w = ∑ h ∈ g.divisors, (T h).sum (fun r => w (h*r))
  rw [left, sum_sigma', ← right]
  refine sum_bij (fun d _ => ⟨d.gcd g, d/(d.gcd g)⟩) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdS,hdSf⟩ := mem_filter.mp hd
    obtain ⟨hdu,hdk⟩ := mem_filter.mp hdS
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hdu
    let h := d.gcd g
    let r := d / h
    have hhg : h ∣ g := Nat.gcd_dvd_right _ _
    have hhd : h ∣ d := Nat.gcd_dvd_left _ _
    have hhprod : h*r = d := Nat.mul_div_cancel' hhd
    have hh₀ : 0<h := Nat.gcd_pos_of_pos_right _ hg
    have hr₀ : 0<r := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, mul_zero] at hhprod
      omega
    have hrq : r.Coprime g := Nat.coprime_div_gcd_of_squarefree hdSf
    have hrk : r ∣ k := hrq.dvd_of_dvd_mul_left ((dvd_mul_left r h).trans (hhprod.symm ▸ hdk))
    have hru : r ≤ U/h := (Nat.le_div_iff_mul_le hh₀).mpr (by rw [mul_comm,hhprod]; exact hd₂)
    change (⟨h,r⟩ : (_ : ℕ) × ℕ) ∈ rs
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hhg,hg.ne'⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hr₀, hru⟩,hrk,hrq⟩⟩, ?_⟩
    change Squarefree (h*r)
    rwa [hhprod]
  · intro a ha b hb he
    have he₁ := congrArg Sigma.fst he
    change a.gcd g = b.gcd g at he₁
    have he₂ : a/a.gcd g = b/b.gcd g := by simpa using congrArg Sigma.snd he
    calc
      a = a.gcd g * (a/a.gcd g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = b.gcd g * (b/b.gcd g) := congrArg₂ (· * ·) he₁ he₂
      _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  · rintro ⟨h,r⟩ hp
    obtain ⟨hpR,hpSf⟩ := mem_filter.mp hp
    obtain ⟨hh,hr⟩ := mem_sigma.mp hpR
    obtain ⟨hrI,hrk,hrq⟩ := mem_filter.mp hr
    obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hrI
    have hhg := (Nat.mem_divisors.mp hh).1
    have hh₀ := Nat.pos_of_mem_divisors hh
    have hd₀ : 1≤ h*r := Nat.succ_le_of_lt (Nat.mul_pos hh₀ hr₁)
    have hdU : h*r ≤ U := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hh₀).mp hr₂
    have hdg : (h*r).gcd g = h := by
      rw [mul_comm h r, hrq.gcd_mul_left_cancel h, Nat.gcd_eq_left hhg]
    refine ⟨h*r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₀,hdU⟩,
      mul_dvd_mul hhg hrk⟩,hpSf⟩,?_⟩
    simp [hdg,hh₀.ne']
  · intro d _
    dsimp only
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

end

end B13DensityFinite
end

section
namespace B13PrincipalPrimePass

open MeasureTheory Finset Filter Asymptotics OAI.LargePrimeGaps
open scoped Topology

 
set_option maxHeartbeats 13000000 in
theorem psi_log_saving (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x-x| ≤ C*x*(Real.log x)^(-A) := by
  obtain ⟨b,hb,C,hC,x₀,hx₀,hBV⟩ := roughFifthBV A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max x₀ 2),
    (isLittleO_log_rpow_rpow_atTop b (show (0:ℝ)<1/2 by norm_num)).bound
      (by norm_num : (0:ℝ)<1)] with x hx hxq
  have hx₁ : 1<x := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hx)
  have hlog : 0 < Real.log x := Real.log_pos hx₁
  have hxb := hBV x ((le_max_left _ _).trans hx)
  have hsmall : (Real.log x)^b ≤ x^(1/2:ℝ) := by
    change ‖(Real.log x)^b‖ ≤ (1:ℝ)*‖x^(1/2:ℝ)‖ at hxq
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlog.le _),
      abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx₁).le _),one_mul] using hxq
  have hFloor : 1 ≤ ⌊x^(1/2:ℝ)*(Real.log x)^(-b)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [Nat.cast_one, Real.rpow_neg hlog.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hlog _)).mpr hsmall
  have hclass : |Chebyshev.psi x - x| ≤ (endpointError x 1 : ℝ) := by
    unfold endpointError
    have ha := le_sup (s := range 1)
      (f := fun c => if c.Coprime 1 then
        NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ 1 c - x/(1:ℕ).totient|)
          (abs_nonneg _) else 0) (mem_range.mpr (by decide : (0:ℕ)<1))
    have h := NNReal.coe_le_coe.mpr ha
    have hfilter : (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => n % 1=0) = Ioc 0 ⌊x⌋₊ := by
      ext n
      simp [Nat.mod_one]
    simpa [residuePrefix,residueSlice,hfilter,Chebyshev.psi] using h
  have hsum : (endpointError x 1 : ℝ) ≤
      ∑ q ∈ Icc 1 ⌊x^(1/2:ℝ)*(Real.log x)^(-b)⌋₊, (endpointError x q : ℝ) :=
    single_le_sum (fun q _ => (endpointError x q).coe_nonneg) (mem_Icc.mpr ⟨le_rfl,hFloor⟩)
  exact hclass.trans (hsum.trans hxb)

end B13PrincipalPrimePass
end

section
open Finset Filter ArithmeticFunction OAI.LargePrimeGaps

namespace B13DensityBV

set_option maxHeartbeats 13000000 in
private theorem residueSlice_eq_sub {L U q c : ℕ} (hLU : L ≤ U) :
    residueSlice vonMangoldt L U q c =
      residuePrefix vonMangoldt U q c - residuePrefix vonMangoldt L q c := by
  classical
  simp only [residuePrefix, residueSlice, sum_filter]
  rw [← sum_Ioc_consecutive (fun n => if n % q = c then vonMangoldt n else 0)
    (Nat.zero_le L) hLU]
  ring

 
set_option maxHeartbeats 13000000 in
theorem residueSlice_error {L U q c : ℕ} (hLU : L ≤ U) (hc : c < q)
    (hcop : c.Coprime q) :
    |residueSlice vonMangoldt L U q c - ((U : ℝ) - L) / (q.totient : ℝ)| ≤
      (endpointError (U : ℝ) q : ℝ) + (endpointError (L : ℝ) q : ℝ) := by
  rw [residueSlice_eq_sub hLU]
  rw [show residuePrefix vonMangoldt U q c - residuePrefix vonMangoldt L q c -
      ((U : ℝ) - L) / (q.totient : ℝ) =
      (residuePrefix vonMangoldt U q c - (U : ℝ) / (q.totient : ℝ)) -
      (residuePrefix vonMangoldt L q c - (L : ℝ) / (q.totient : ℝ)) by ring]
  exact (abs_sub _ _).trans (add_le_add (endpointClassError_le U hc hcop)
    (endpointClassError_le L hc hcop))

set_option maxHeartbeats 13000000 in
private theorem cutoff_le_level {n x : ℕ} {b : ℝ}
    (hx : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ)) (hx' : 1 < (x : ℝ))
    (hlog : (Real.log (x : ℝ)) ^ b ≤ (x : ℝ) ^ (3 / 8 : ℝ)) :
    ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ ≤
      ⌊(x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (-b)⌋₊ := by
  have h1 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
      hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_mul (Nat.cast_nonneg n)] at h
    norm_num at h ⊢
    exact h
  have hxLog : 0 < Real.log (x : ℝ) := Real.log_pos hx'
  have h2 : (x : ℝ) ^ (1 / 8 : ℝ) ≤
      (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (-b) := by
    rw [Real.rpow_neg hxLog.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hxLog _)]
    calc
      _ ≤ (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [← Real.rpow_add (by linarith : 0 < (x : ℝ))]; norm_num
  exact Nat.floor_mono (h1.trans h2)

 
set_option maxHeartbeats 13000000 in
theorem fixed_left_lower_endpoint : ∀ᶠ n : ℕ in atTop, ∀ a : ℕ,
    0 < a → a ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ →
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (⌊(n : ℝ) ^ (63 / 64 : ℝ)⌋₊ / a : ℕ) := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (15 / 64 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 15 / 64)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (1 : ℕ)]
    with n hP hn a ha haN
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hroot : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hceil : (⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) by positivity)
    linarith
  have haR : (a : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    (Nat.le_floor_iff (by positivity)).mp haN
  have hProd : ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊ * a ≤ ⌊(n : ℝ) ^ (63 / 64 : ℝ)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    calc
      _ ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul hceil haR (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < (n : ℝ))]
        norm_num
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (15 / 64 : ℝ) := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by linarith : 0 < (n : ℝ))]
        norm_num
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le ha).mpr hProd))

 
set_option maxHeartbeats 13000000 in
theorem uniform_endpoint_error {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℕ,
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) →
      (∑ q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊, (endpointError (x : ℝ) q : ℝ)) ≤
        C * (x : ℝ) * (Real.log (n : ℝ)) ^ (-A) := by
  obtain ⟨b, _, M, hM, X, hX, hBV⟩ := roughFifthBV A hA
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp
    (eventually_log_rpow_le_rpow b (by norm_num : (0 : ℝ) < 3 / 8))
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine ⟨M * (2 : ℝ) ^ A, by positivity, ?_⟩
  filter_upwards [hT.eventually (eventually_ge_atTop (max X Z)), eventually_ge_atTop (2 : ℕ)]
    with n hn hn2 x hx
  have hxX : X ≤ (x : ℝ) := (le_max_left _ _).trans (hn.trans hx)
  have hxZ : Z ≤ (x : ℝ) := (le_max_right _ _).trans (hn.trans hx)
  have hx' : 1 < (x : ℝ) := hX.trans_le hxX
  have hcut := cutoff_le_level hx hx' (hZ _ hxZ)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hln := Real.log_pos hn'
  have hlogLower : Real.log (n : ℝ) / 2 ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < (n : ℝ) ^ (1 / 2 : ℝ)) hx
    rw [Real.log_rpow (by linarith : 0 < (n : ℝ))] at h
    linarith
  have hlogPow : (Real.log (x : ℝ)) ^ (-A) ≤
      (2 : ℝ) ^ A * (Real.log (n : ℝ)) ^ (-A) := by
    calc
      _ ≤ (Real.log (n : ℝ) / 2) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogLower (neg_nonpos.mpr hA.le)
      _ = _ := by
        rw [Real.div_rpow hln.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (-b)⌋₊,
        (endpointError (x : ℝ) q : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hcut) (by intros; positivity)
    _ ≤ M * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A) := hBV _ hxX
    _ ≤ (M * (2 : ℝ) ^ A) * (x : ℝ) * (Real.log (n : ℝ)) ^ (-A) := by
      convert mul_le_mul_of_nonneg_left hlogPow (by positivity : 0 ≤ M * (x : ℝ)) using 1
      ring

 
set_option maxHeartbeats 13000000 in
theorem uniform_slice_error {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (L U : ℕ) (c : ℕ → ℕ),
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) → L ≤ U →
      (∀ q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊, c q < q ∧ (c q).Coprime q) →
      (∑ q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊,
        |residueSlice vonMangoldt L U q (c q) - ((U : ℝ) - L) / (q.totient : ℝ)|) ≤
        C * (U : ℝ) * (Real.log (n : ℝ)) ^ (-A) := by
  obtain ⟨C, hC, h⟩ := uniform_endpoint_error hA
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h] with n hn L U c hL hLU hc
  have hLU' : (L : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr hLU
  have hboundL := hn L hL
  have hboundU := hn U (hL.trans hLU')
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊,
        ((endpointError (U : ℝ) q : ℝ) + (endpointError (L : ℝ) q : ℝ)) := by
      apply sum_le_sum
      intro q hq
      exact residueSlice_error hLU (hc q hq).1 (hc q hq).2
    _ ≤ _ := by
      rw [sum_add_distrib]
      have hL' : C * (L : ℝ) * (Real.log (n : ℝ)) ^ (-A) ≤
          C * (U : ℝ) * (Real.log (n : ℝ)) ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLU' hC.le) (by positivity)
      linarith

end B13DensityBV
end

section
open Finset Filter ArithmeticFunction OAI.LargePrimeGaps B13DensityFinite
open scoped ArithmeticFunction.Moebius

namespace B13DensityPrimeClass

set_option maxHeartbeats 13000000 in
private theorem unit_residue {q A t : ℕ} (hq : 0 < q)
    (hA : A.Coprime q) (ht : t.Coprime q) :
    ∃ c : ℕ, c < q ∧ c.Coprime q ∧ ∀ p : ℕ, (A*p ≡ t [MOD q]) ↔ p % q = c := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime A hA
  let v := ZMod.unitOfCoprime t ht
  let w := u⁻¹*v
  let c := (w : ZMod q).val
  have hlt : c < q := ZMod.val_lt _
  refine ⟨c, hlt, ZMod.val_coe_unit_coprime w, ?_⟩
  intro p
  have hc : (c : ZMod q) = (w : ZMod q) := ZMod.natCast_zmod_val _
  have hpClass : (p % q = c) ↔ (p : ZMod q) = (c : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt]
  rw [hpClass, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hc]
  change ((A : ZMod q)*(p : ZMod q) = (t : ZMod q)) ↔ (p : ZMod q) = (w : ZMod q)
  rw [← ZMod.coe_unitOfCoprime A hA, ← ZMod.coe_unitOfCoprime t ht]
  change ((u : ZMod q)*(p : ZMod q) = (v : ZMod q)) ↔ (p : ZMod q) = (w : ZMod q)
  constructor
  · intro h
    have h' := congrArg (fun z : ZMod q => (↑(u⁻¹) : ZMod q)*z) h
    simpa [w, ← mul_assoc] using h'
  · intro h
    rw [h]
    simp [w, ← mul_assoc]

 
set_option maxHeartbeats 13000000 in
theorem conditional_prime_class {a d n : ℕ} (hd : 0 < d)
    (hga : d.gcd n ∣ a) (hc : (a / d.gcd n).Coprime (d / d.gcd n)) :
    let q := d / d.gcd n
    ∃ c : ℕ, c < q ∧ c.Coprime q ∧ ∀ p : ℕ,
      p.Prime → d < p → a*p ≤ n → (d ∣ n-a*p ↔ p % q = c) := by
  let q := d / d.gcd n
  have hq : 0 < q := Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left n hd)
  obtain ⟨c, hqC, hcC, h⟩ := unit_residue hq hc (divisor_prime_class_target_unit hd)
  refine ⟨c,hqC,hcC,?_⟩
  intro p hp hdp hap
  have hPrime := divisor_prime_class hd hp hdp hap
  exact ⟨fun hdvd => (h p).mp (hPrime.mp hdvd).2.2,
    fun hClass => hPrime.mpr ⟨hga, hc, (h p).mpr hClass⟩⟩

noncomputable def conditionalPrimeCount (a d n L U : ℕ) : ℝ :=
  ∑ p ∈ Ioc L U with p.Prime ∧ d ∣ n-a*p, vonMangoldt p

 
set_option maxHeartbeats 13000000 in
theorem conditional_prime_mean_error {a d n L U : ℕ} (hd : 0 < d) (hLU : L ≤ U) (hU : 1 ≤ U)
    (hga : d.gcd n ∣ a) (hc : (a / d.gcd n).Coprime (d / d.gcd n))
    (hRange : ∀ p ∈ Ioc L U, d < p ∧ a*p ≤ n) :
    let q := d / d.gcd n
    |conditionalPrimeCount a d n L U - ((U : ℝ)-L)/(q.totient : ℝ)| ≤
      (endpointError U q : ℝ) + (endpointError L q : ℝ) +
        2*Real.sqrt (U : ℝ)*Real.log (U : ℝ) := by
  classical
  let q := d/d.gcd n
  obtain ⟨c, hlt, hcC, hC⟩ := conditional_prime_class hd hga hc
  let S := (Ioc L U).filter (fun p => p % q = c)
  have hS : conditionalPrimeCount a d n L U = ∑ p ∈ S with p.Prime, vonMangoldt p := by
    unfold conditionalPrimeCount
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [S, mem_filter]
    by_cases hp : p ∈ Ioc L U
    · by_cases hP : p.Prime
      · have h := hC p hP (hRange p hp).1 (hRange p hp).2
        simp only [hp, hP, h, true_and, and_true, q]
      · simp [hP]
    · simp [hp]
  have hSlice : residueSlice vonMangoldt L U q c = conditionalPrimeCount a d n L U +
      ∑ p ∈ S with ¬p.Prime, vonMangoldt p := by
    rw [hS]
    exact (sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt).symm
  have hPower : |∑ p ∈ S with ¬p.Prime, vonMangoldt p| ≤ 2*Real.sqrt (U : ℝ)*Real.log (U : ℝ) := by
    rw [abs_of_nonneg (sum_nonneg (by intros; positivity))]
    refine (le_trans ?_ (Chebyshev.psi_sub_theta_le (Nat.cast_le.mpr hU)))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p hp
    obtain ⟨hpS, hpP⟩ := mem_filter.mp hp
    have hpR := mem_Ioc.mp (mem_filter.mp hpS).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt hpR.1, hpR.2⟩, hpP⟩
  have hBV := B13DensityBV.residueSlice_error hLU hlt hcC
  have hEq : conditionalPrimeCount a d n L U - ((U : ℝ)-L)/(q.totient : ℝ) =
      (residueSlice vonMangoldt L U q c - ((U : ℝ)-L)/(q.totient : ℝ)) -
        ∑ p ∈ S with ¬p.Prime, vonMangoldt p := by rw [hSlice]; ring
  change |conditionalPrimeCount a d n L U - ((U : ℝ)-L)/(q.totient : ℝ)| ≤ _
  rw [hEq]
  exact (abs_sub _ _).trans (add_le_add hBV hPower)

set_option maxHeartbeats 13000000 in
private theorem gcd_modulus_sum (n a D : ℕ) (ha : a ≠ 0) (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ d ∈ Icc 1 D with d.gcd n ∣ a ∧ (a / d.gcd n).Coprime (d / d.gcd n), F (d/d.gcd n)) ≤
      (a.divisors.card : ℝ) * ∑ q ∈ Icc 1 D, F q := by
  classical
  let S := (Icc 1 D).filter (fun d => d.gcd n ∣ a ∧ (a / d.gcd n).Coprime (d / d.gcd n))
  let e (d : ℕ) := (d.gcd n, d/d.gcd n)
  have hInj : Set.InjOn e S := by
    intro d _ d' _ he
    have h := congrArg (fun p : ℕ × ℕ => p.1*p.2) he
    change d.gcd n*(d/d.gcd n) = d'.gcd n*(d'/d'.gcd n) at h
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h
  have hImage : S.image e ⊆ a.divisors ×ˢ Icc 1 D := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
    obtain ⟨hdR, hdG, _⟩ := mem_filter.mp hd
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdR
    have hG := Nat.gcd_pos_of_pos_left n hd1
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hdG, ha⟩, mem_Icc.mpr ⟨?_, Nat.div_le_self _ _ |>.trans hdD⟩⟩
    exact Nat.div_pos (Nat.gcd_le_left n hd1) hG
  calc
    _ ≤ ∑ p ∈ a.divisors ×ˢ Icc 1 D, F p.2 :=
      sum_le_sum_of_injOn e hInj hImage (by intros; rfl) (fun p _ _ => hF p.2)
    _ = _ := by simp [sum_product, sum_const, nsmul_eq_mul]

 
set_option maxHeartbeats 13000000 in
theorem fixed_left_error {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a L U : ℕ,
      a ≠ 0 → (n : ℝ)^(1/2:ℝ) ≤ (L : ℝ) → L ≤ U → 1 ≤ U →
      (∀ p ∈ Ioc L U, ⌊(n : ℝ)^(1/16:ℝ)⌋₊ < p ∧ a*p ≤ n) →
      |∑ d ∈ Icc 1 ⌊(n : ℝ)^(1/16:ℝ)⌋₊ with
          d.gcd n ∣ a ∧ (a / d.gcd n).Coprime (d / d.gcd n),
        (μ d : ℝ) *
          (conditionalPrimeCount a d n L U - ((U : ℝ)-L)/((d/d.gcd n).totient : ℝ))| ≤
      C * (a.divisors.card : ℝ) * (U : ℝ) * (Real.log n)^(-A) +
        (⌊(n : ℝ)^(1/16:ℝ)⌋₊ : ℝ) * (2*Real.sqrt (U : ℝ)*Real.log (U : ℝ)) := by
  obtain ⟨C, hC, hBV⟩ := B13DensityBV.uniform_endpoint_error hA
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hBV] with n hn a L U ha hL hLU hU hRange
  let D := ⌊(n : ℝ)^(1/16:ℝ)⌋₊
  let S := (Icc 1 D).filter (fun d => d.gcd n ∣ a ∧ (a / d.gcd n).Coprime (d / d.gcd n))
  let F (q : ℕ) : ℝ := (endpointError U q : ℝ) + (endpointError L q : ℝ)
  let R := 2*Real.sqrt (U : ℝ)*Real.log (U : ℝ)
  have hR : 0 ≤ R := by
    have hU' : (1 : ℝ) ≤ U := Nat.cast_le.mpr hU
    exact mul_nonneg (by positivity) (Real.log_nonneg hU')
  have hF (q : ℕ) : 0 ≤ F q := by dsimp [F]; positivity
  have hTotalF : ∑ q ∈ Icc 1 D, F q ≤ (2*C) * (U : ℝ) * (Real.log n)^(-A) := by
    have hLU' : (L : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr hLU
    have hUm := hn U (hL.trans hLU')
    have hLm := hn L hL
    have hMono : C * (L : ℝ) * (Real.log n)^(-A) ≤ C * (U : ℝ) * (Real.log n)^(-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLU' hC.le) (by positivity)
    dsimp only [F]
    rw [sum_add_distrib]
    linarith
  have hSum : |∑ d ∈ S, (μ d : ℝ) *
      (conditionalPrimeCount a d n L U - ((U : ℝ)-L)/((d/d.gcd n).totient : ℝ))| ≤
      ∑ d ∈ S, (F (d/d.gcd n) + R) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro d hd
    obtain ⟨hdI, hdGa, hdC⟩ := mem_filter.mp hd
    have hdR (p : ℕ) (hp : p ∈ Ioc L U) : d < p ∧ a*p ≤ n :=
      ⟨(mem_Icc.mp hdI).2.trans_lt (hRange p hp).1, (hRange p hp).2⟩
    have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans
      (conditional_prime_mean_error (mem_Icc.mp hdI).1 hLU hU hdGa hdC hdR)
  have hConstant : (∑ _ ∈ S, R) ≤ (D : ℝ)*R := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by
      simpa using card_le_card (filter_subset (s := Icc 1 D) _))) hR
  refine hSum.trans ?_
  rw [sum_add_distrib]
  have hMod := (gcd_modulus_sum n a D ha F hF).trans
    (mul_le_mul_of_nonneg_left hTotalF (by positivity : 0 ≤ (a.divisors.card : ℝ)))
  have hh := add_le_add hMod hConstant
  convert hh using 1
  ring

end B13DensityPrimeClass
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace B13DensityRightMean

noncomputable section

private def weight (d q : ℕ) : ℝ := (μ d : ℝ) / (q.totient : ℝ)

 
set_option maxHeartbeats 13000000 in
theorem right_mean_eq (n a U : ℕ) (hn : 0 < n) :
    (∑ d ∈ Icc 1 U with d.gcd n ∣ a ∧ (a / d.gcd n).Coprime (d / d.gcd n),
      (μ d : ℝ) / ((d / d.gcd n).totient : ℝ)) =
      ∑ g ∈ (a.gcd n).divisors, (μ g : ℝ) *
        ∑ q ∈ Icc 1 (U/g) with q.Coprime (a*n), (μ q : ℝ) / (q.totient : ℝ) := by
  classical
  let S := (Icc 1 U).filter (fun d => d.gcd n ∣ a ∧ (a / d.gcd n).Coprime (d / d.gcd n))
  let Q (g : ℕ) := (Icc 1 (U/g)).filter (fun q => q.Coprime (a*n))
  let T := (a.gcd n).divisors.sigma Q
  let S' := S.filter Squarefree
  let T' := T.filter (fun p => Squarefree (p.1 * p.2))
  have hS : (∑ d ∈ S, weight d (d / d.gcd n)) = ∑ d ∈ S', weight d (d / d.gcd n) := by
    symm
    apply sum_subset (filter_subset ..)
    intro d hd hmiss
    have hns : ¬Squarefree d := fun h => hmiss (mem_filter.mpr ⟨hd, h⟩)
    simp [weight, moebius_eq_zero_of_not_squarefree hns]
  have hT : (∑ p ∈ T, weight (p.1*p.2) p.2) = ∑ p ∈ T', weight (p.1*p.2) p.2 := by
    symm
    apply sum_subset (filter_subset ..)
    intro p hp hmiss
    have hns : ¬Squarefree (p.1*p.2) := fun h => hmiss (mem_filter.mpr ⟨hp, h⟩)
    simp [weight, moebius_eq_zero_of_not_squarefree hns]
  have hc : (a.gcd n) ≠ 0 := (Nat.gcd_pos_of_pos_right a hn).ne'
  have hRight : (∑ g ∈ (a.gcd n).divisors, (μ g : ℝ) *
      ∑ q ∈ Q g, weight q q) = ∑ p ∈ T, weight (p.1*p.2) p.2 := by
    rw [show T = (a.gcd n).divisors.sigma Q from rfl,
      ← sum_sigma' (a.gcd n).divisors Q (fun g q => weight (g*q) q)]
    apply sum_congr rfl
    intro g hg
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    have hgn : g ∣ n := (Nat.mem_divisors.mp hg).1.trans (Nat.gcd_dvd_right _ _)
    have hqg := ((Nat.coprime_mul_iff_right.mp (mem_filter.mp hq).2).2.coprime_dvd_right hgn).symm
    unfold weight
    rw [isMultiplicative_moebius.map_mul_of_coprime hqg, Int.cast_mul, mul_div_assoc]
  change (∑ d ∈ S, weight d (d / d.gcd n)) =
    ∑ g ∈ (a.gcd n).divisors, (μ g : ℝ) * ∑ q ∈ Q g, weight q q
  rw [hS, hRight, hT]
  refine sum_bij (fun d _ => ⟨d.gcd n, d / d.gcd n⟩) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdS, hsf⟩ := mem_filter.mp hd
    obtain ⟨hdRange, hga, hqA⟩ := mem_filter.mp hdS
    let g := d.gcd n
    let q := d / g
    have hgn : g ∣ n := Nat.gcd_dvd_right _ _
    have hg : 0 < g := Nat.gcd_pos_of_pos_right d hn
    have hgq : g*q = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hq : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, mul_zero] at hgq
      have := (mem_Icc.mp hdRange).1
      omega
    have hqU : q ≤ U/g := (Nat.le_div_iff_mul_le hg).mpr (by
      rw [mul_comm, hgq]
      exact (mem_Icc.mp hdRange).2)
    have hqn : q.Coprime n := Nat.coprime_div_gcd_of_squarefree hsf
    have hqg : q.Coprime g := hqn.coprime_dvd_right hgn
    have hqa : q.Coprime a := by
      rw [← Nat.mul_div_cancel' hga]
      exact hqg.mul_right hqA.symm
    change (⟨g, q⟩ : (_ : ℕ) × ℕ) ∈ T'
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hga hgn, hc⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hqU⟩, hqa.mul_right hqn⟩⟩, ?_⟩
    change Squarefree (g*q)
    rwa [hgq]
  · intro d _ e _ he
    have hg := congrArg Sigma.fst he
    have hq := congrArg Sigma.snd he
    calc
      d = d.gcd n * (d / d.gcd n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = e.gcd n * (e / e.gcd n) := congrArg₂ (· * ·) hg hq
      _ = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  · rintro ⟨g, q⟩ hp
    obtain ⟨hpT, hsf⟩ := mem_filter.mp hp
    obtain ⟨hg, hq⟩ := mem_sigma.mp hpT
    obtain ⟨hqRange, hqcop⟩ := mem_filter.mp hq
    obtain ⟨hq0, hqU⟩ := mem_Icc.mp hqRange
    have hgd := (Nat.mem_divisors.mp hg).1
    have hga := hgd.trans (Nat.gcd_dvd_left _ _)
    have hgn := hgd.trans (Nat.gcd_dvd_right _ _)
    have hg0 := Nat.pos_of_mem_divisors hg
    obtain ⟨hqa, hqn⟩ := Nat.coprime_mul_iff_right.mp hqcop
    have hGcd : (g*q).gcd n = g := by
      rw [mul_comm g q, hqn.gcd_mul_left_cancel g, Nat.gcd_eq_left hgn]
    have hDiv : g*q/g = q := by simp [hg0.ne']
    have hd : 1 ≤ g*q ∧ g*q ≤ U := ⟨Nat.mul_pos hg0 hq0, by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hg0).mp hqU⟩
    have hClass : (a/g).Coprime q := (hqa.coprime_dvd_right (Nat.div_dvd_of_dvd hga)).symm
    refine ⟨g*q, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr hd, ?_⟩, hsf⟩, ?_⟩
    · simpa [hGcd, hDiv] using And.intro hga hClass
    · simp [hGcd, hDiv]
  · intro d _
    dsimp only
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

end
end B13DensityRightMean
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

namespace B13MobiusCoprimePrefix

noncomputable section

def smoothSupport (N x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p∣x → p∣N

set_option maxHeartbeats 13000000 in
private theorem smoothSupport_one (N : ℕ) : smoothSupport N 1 :=
  fun _ hp h => False.elim (hp.not_dvd_one h)

set_option maxHeartbeats 13000000 in
private theorem smoothSupport_mul {N x y : ℕ} :
    smoothSupport N (x*y) ↔ smoothSupport N x ∧ smoothSupport N y := by
  constructor
  · intro h
    exact ⟨fun _ hp hd => h _ hp (hd.trans (dvd_mul_right _ _)),
      fun _ hp hd => h _ hp (hd.trans (dvd_mul_left _ _))⟩
  · rintro ⟨hx,hy⟩ p hp hp'
    exact (hp.dvd_mul.mp hp').elim (hx p hp) (hy p hp)

def smoothWeight (N : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun x => if x=0 then 0 else if smoothSupport N x then 1 else 0, by simp⟩

def coprimeMobius (N : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun x => if x.Coprime N then μ x else 0, by simp⟩

set_option maxHeartbeats 13000000 in
theorem smoothWeight_apply (N x : ℕ) (hx : x ≠ 0) :
    smoothWeight N x = if smoothSupport N x then 1 else 0 := by simp [smoothWeight,hx]

set_option maxHeartbeats 13000000 in
@[simp] theorem coprimeMobius_apply (N x : ℕ) :
    coprimeMobius N x = if x.Coprime N then μ x else 0 := rfl

set_option maxHeartbeats 13000000 in
private theorem smoothWeight_mul (N : ℕ) : (smoothWeight N).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [smoothWeight_apply, smoothSupport_one],?_⟩
  intro x y hx hy _
  rw [smoothWeight_apply N (x*y) (mul_ne_zero hx hy),
    smoothWeight_apply N x hx, smoothWeight_apply N y hy, smoothSupport_mul]
  by_cases hX : smoothSupport N x <;> by_cases hY : smoothSupport N y <;> simp [hX,hY]

set_option maxHeartbeats 13000000 in
private theorem coprimeMobius_mul (N : ℕ) : (coprimeMobius N).IsMultiplicative := by
  refine ⟨by simp,?_⟩
  intro x y hxy
  simp only [coprimeMobius_apply, Nat.coprime_mul_iff_left,
    isMultiplicative_moebius.map_mul_of_coprime hxy]
  by_cases hx : x.Coprime N
  · rw [ite_eq_left hx]
    by_cases hy : y.Coprime N
    · rw [ite_eq_left ⟨hx,hy⟩,ite_eq_left hy]
    · rw [ite_eq_right (fun h => hy h.2),ite_eq_right hy,mul_zero]
  · rw [ite_eq_right hx,ite_eq_right (fun h => hx h.1),zero_mul]

set_option maxHeartbeats 13000000 in
private theorem smoothSupport_primePow {p N : ℕ} (hp : p.Prime) (i : ℕ) :
    smoothSupport N (p^i) ↔ i=0 ∨ p∣N := by
  constructor
  · intro h
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      exact Or.inr (h p hp (dvd_pow_self _ (by omega)))
  · intro h
    rcases h with h | h
    · simpa [h] using smoothSupport_one N
    · intro l hl hld
      have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hld)
      rwa [he]

 
set_option maxHeartbeats 13000000 in
theorem coprimeMobius_eq_convolution (N : ℕ) :
    coprimeMobius N = (μ : ArithmeticFunction ℤ)*smoothWeight N := by
  apply ((coprimeMobius_mul N).eq_iff_eq_on_prime_powers _ _ 
    (isMultiplicative_moebius.mul (smoothWeight_mul N))).mpr
  intro p i hp
  by_cases hpN : p∣N
  · have hw (a : ℕ) (ha : a∣p^i) : smoothWeight N a = ζ a := by
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
      rw [smoothWeight_apply _ _ (pow_ne_zero _ hp.ne_zero)]
      simp [smoothSupport_primePow hp, hpN, zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
    have he : ((μ : ArithmeticFunction ℤ)*smoothWeight N) (p^i) =
        ((μ : ArithmeticFunction ℤ)*ζ) (p^i) := by
      simp only [ArithmeticFunction.mul_apply]
      apply sum_congr rfl
      intro t ht
      have ht₂ : t.2∣p^i := by
        rw [← (Nat.mem_divisorsAntidiagonal.mp ht).1]
        exact dvd_mul_left _ _
      rw [hw _ ht₂]
      rfl
    rw [he,moebius_mul_coe_zeta]
    cases i with
    | zero => simp
    | succ i =>
      have hp' : p^(i+1) ≠ 1 := Nat.ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
      have hc : ¬(p^(i+1)).Coprime N := fun h =>
        (hp.coprime_iff_not_dvd.mp
          (h.of_dvd_left (dvd_pow_self _ (by omega)))) hpN
      rw [coprimeMobius_apply,ite_eq_right hc]
      exact (one_apply_ne hp').symm
  · have hw (a : ℕ) (ha : a∣p^i) : smoothWeight N a = (1 : ArithmeticFunction ℤ) a := by
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
      rw [smoothWeight_apply _ _ (pow_ne_zero _ hp.ne_zero)]
      cases j with
      | zero => simp [smoothSupport_one]
      | succ j =>
        have hneq : p^(j+1)≠1 := Nat.ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
        simp [smoothSupport_primePow hp, hpN, one_apply_ne hneq]
    have he : ((μ : ArithmeticFunction ℤ)*smoothWeight N) (p^i) =
        ((μ : ArithmeticFunction ℤ)*(1 : ArithmeticFunction ℤ)) (p^i) := by
      simp only [ArithmeticFunction.mul_apply]
      apply sum_congr rfl
      intro t ht
      have ht₂ : t.2∣p^i := by
        rw [← (Nat.mem_divisorsAntidiagonal.mp ht).1]
        exact dvd_mul_left _ _
      rw [hw _ ht₂]
    rw [he,mul_one,coprimeMobius_apply]
    exact ite_eq_left ((hp.coprime_iff_not_dvd.mpr hpN).pow_left _)

 
set_option maxHeartbeats 13000000 in
theorem coprime_harmonic_prefix (N X : ℕ) :
    (∑ d ∈ Ioc 0 X with d.Coprime N, (μ d:ℝ)/(d:ℝ)) =
      ∑ b ∈ Ioc 0 X with smoothSupport N b, (b:ℝ)⁻¹ *
        ∑ d ∈ Ioc 0 (X/b), (μ d:ℝ)/(d:ℝ) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => (μ d:ℝ)/(d:ℝ), by simp⟩
  let B : ArithmeticFunction ℝ := ⟨fun b => (smoothWeight N b:ℝ)/(b:ℝ), by simp⟩
  have h (n : ℕ) : (B*F) n = (coprimeMobius N n:ℝ)/(n:ℝ) := by
    rw [coprimeMobius_eq_convolution, mul_comm (μ : ArithmeticFunction ℤ) (smoothWeight N)]
    simp only [ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul, sum_div]
    apply sum_congr rfl
    intro p hp
    change (smoothWeight N p.1:ℝ)/(p.1:ℝ)*((μ p.2:ℝ)/(p.2:ℝ)) =
      ((smoothWeight N p.1:ℝ)*(μ p.2:ℝ))/(n:ℝ)
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, div_mul_div_comm]
  calc
    _ = ∑ n ∈ Ioc 0 X, (B*F) n := by
      simp only [h,sum_filter,coprimeMobius_apply]
      apply sum_congr rfl
      intro n _
      by_cases hn : n.Coprime N
      · rw [ite_eq_left hn,ite_eq_left hn]
      · rw [ite_eq_right hn,ite_eq_right hn,Int.cast_zero,zero_div]
    _ = _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, sum_filter]
      apply sum_congr rfl
      intro b hb
      change (smoothWeight N b:ℝ)/(b:ℝ) * _ = _
      rw [smoothWeight_apply _ _ (ne_of_gt (mem_Ioc.mp hb).1)]
      by_cases hs : smoothSupport N b
      · rw [ite_eq_left hs,ite_eq_left hs,Int.cast_one,one_div]
        rfl
      · rw [ite_eq_right hs,ite_eq_right hs,Int.cast_zero,zero_div,zero_mul]

end

end B13MobiusCoprimePrefix
end

section
open Finset Filter ArithmeticFunction B13MobiusCoprimePrefix
open scoped ArithmeticFunction.zeta Classical

namespace B13SmoothEulerBound

noncomputable section

set_option maxHeartbeats 13000000 in
private theorem smooth_dvd_pow {N b X : ℕ} (hN : N ≠ 0) (hb : b ≠ 0)
    (hbX : b ≤ X) (hSmooth : smoothSupport N b) : b ∣ N^X := by
  rw [← Nat.factorization_le_iff_dvd hb (pow_ne_zero _ hN)]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ b.primeFactors
  · have hpN : p ∣ N := hSmooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hpN' : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, hpN, hN⟩
    have hp1 : 1 ≤ N.factorization p := Nat.pos_of_ne_zero (by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hpN')
    have hpb : b.factorization p ≤ b := by
      have h := Nat.mul_factorization_le (n := b) (p := p)
      exact (Nat.le_mul_of_pos_left _ (Nat.prime_of_mem_primeFactors hp).pos).trans h
    exact hpb.trans (hbX.trans (Nat.le_mul_of_pos_right _ hp1))
  · have hzero : b.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hp
    rw [hzero]
    exact Nat.zero_le _

private def rpowWeight (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨(fun n => if n = 0 then 0 else (n : ℝ)^(-s)), by simp⟩

set_option maxHeartbeats 13000000 in
private theorem rpowWeight_mul (s : ℝ) : (rpowWeight s).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [rpowWeight], ?_⟩
  intro a b ha hb _
  simp [rpowWeight, ha, hb, mul_ne_zero ha hb, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

set_option maxHeartbeats 13000000 in
private theorem geom_le_exp {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hR : R < 1) (X : ℕ) :
    (∑ j ∈ range X, r^j) ≤ Real.exp ((1-R)⁻¹*r) := by
  have hr1 : r < 1 := hrR.trans_lt hR
  have hGeom := geom_sum_mul_neg r X
  have hS : (∑ j ∈ range X, r^j) ≤ (1-r)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : 0 < 1-r), hGeom]
    linarith [pow_nonneg hr X]
  have hI : (1-r)⁻¹ = 1 + r/(1-r) := by
    field_simp [show (1-r) ≠ 0 by linarith]
    ring
  have hRatio : r/(1-r) ≤ (1-R)⁻¹*r := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hr (by linarith) (by linarith)
  refine hS.trans ?_
  rw [hI]
  linarith [Real.add_one_le_exp ((1-R)⁻¹*r)]

 
set_option maxHeartbeats 13000000 in
theorem smooth_power_bound {N X : ℕ} {s : ℝ} (hN : N ≠ 0) (hs : 0 < s) :
    (∑ b ∈ Ioc 0 X with smoothSupport N b, (b : ℝ)^(-s)) ≤
    Real.exp ((1-(2:ℝ)^(-s))⁻¹ * ∑ p ∈ N.primeFactors, (p : ℝ)^(-s)) := by
  by_cases hX : X = 0
  · simp [hX, Real.exp_nonneg]
  let F := rpowWeight s * (ζ : ArithmeticFunction ℝ)
  have hNX : N^X ≠ 0 := pow_ne_zero _ hN
  have hDiv (n : ℕ) : F n = ∑ d ∈ n.divisors, (d : ℝ)^(-s) := by
    unfold F
    rw [coe_mul_zeta_apply]
    apply sum_congr rfl
    intro d hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [rpowWeight, hd0]
  have hSum : (∑ b ∈ Ioc 0 X with smoothSupport N b, (b : ℝ)^(-s)) ≤ F (N^X) := by
    rw [hDiv]
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro b hb
    obtain ⟨hbi, hsB⟩ := mem_filter.mp hb
    exact Nat.mem_divisors.mpr ⟨smooth_dvd_pow hN (mem_Ioc.mp hbi).1.ne'
      (mem_Ioc.mp hbi).2 hsB, hNX⟩
  have hF : F.IsMultiplicative := (rpowWeight_mul s).mul isMultiplicative_zeta.natCast
  refine hSum.trans ?_
  rw [hF.multiplicative_factorization F hNX, Nat.prod_factorization_eq_prod_primeFactors,
    Nat.primeFactors_pow N hX, mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
  · rw [hDiv]
    exact sum_nonneg (by intros; positivity)
  · let r := (p : ℝ)^(-s)
    let R := (2 : ℝ)^(-s)
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hR : R < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
    have hrR : r ≤ R := Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (neg_nonpos.mpr hs.le)
    rw [hDiv, Nat.sum_divisors_prime_pow hpP]
    simp only [Nat.cast_pow, ← Real.rpow_natCast_mul hp0, mul_comm _ (-s), Real.rpow_mul hp0,
      Real.rpow_natCast]
    exact geom_le_exp (by positivity) hrR hR _

set_option maxHeartbeats 13000000 in
private theorem card_primeFactors_log {N : ℕ} (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
  have hProd : 2^N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hN' := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have hpow : ((2 : ℝ)^N.primeFactors.card) ≤ (N : ℝ) := by exact_mod_cast (hProd.trans hN')
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^N.primeFactors.card) hpow
  simpa only [Real.log_pow] using h

set_option maxHeartbeats 13000000 in
theorem primeFactors_reciprocal_bound {N : ℕ} (hN : N ≠ 0) :
    (∑ p ∈ N.primeFactors, (p : ℝ)⁻¹) ≤ 1 + Real.log (1 + Real.log N) + (Real.log 2)⁻¹ := by
  let S := N.primeFactors
  let T := 1 + Real.log (N : ℝ)
  let small (p : ℕ) : Prop := (p : ℝ) ≤ T
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have hT : 1 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hNR]
  have hPop := card_primeFactors_log hN
  have hTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLo : (∑ p ∈ S with small p, (p : ℝ)⁻¹) ≤ 1 + Real.log T := by
    have hSubset : S.filter small ⊆ Icc 1 ⌊T⌋₊ := by
      intro p hp
      obtain ⟨hpS, hpT⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpS).pos, Nat.le_floor hpT⟩
    refine (sum_le_sum_of_subset_of_nonneg hSubset (by intros; positivity)).trans ?_
    calc
      _ = (harmonic ⌊T⌋₊ : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log (⌊T⌋₊ : ℝ) := harmonic_le_one_add_log _
      _ ≤ _ := by
        have hF : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using hT)
        have hFpos : (0 : ℝ) < (⌊T⌋₊ : ℕ) := Nat.cast_pos.mpr hF
        exact add_le_add (le_refl (1:ℝ)) (Real.log_le_log hFpos (Nat.floor_le (by linarith)))
  have hHi : (∑ p ∈ S with ¬small p, (p : ℝ)⁻¹) ≤ (Real.log 2)⁻¹ := by
    have hCard : (((S.filter (fun p => ¬small p)).card : ℕ) : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    calc
      _ ≤ ∑ p ∈ S with ¬small p, T⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hpT : ¬(p : ℝ) ≤ T := (mem_filter.mp hp).2
        exact inv_anti₀ (by linarith) (le_of_lt (lt_of_not_ge hpT))
      _ ≤ (S.card : ℝ) * T⁻¹ := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCard (by positivity)
      _ ≤ (Real.log 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < T)]
        have hNlog : Real.log N ≤ (T / Real.log 2) * Real.log 2 := by
          rw [div_mul_cancel₀ _ hTwo.ne']
          dsimp [T]
          linarith
        simpa only [div_eq_mul_inv, mul_comm _ T] using
          (le_of_mul_le_mul_right (hPop.trans hNlog) hTwo)
  change (∑ p ∈ S, (p : ℝ)⁻¹) ≤ _
  rw [← sum_filter_add_sum_filter_not S small (fun p : ℕ => (p : ℝ)⁻¹)]
  exact add_le_add hLo hHi

set_option maxHeartbeats 13000000 in
theorem primeFactors_rankin_bound {N : ℕ} (hN : N ≠ 0) :
    (∑ p ∈ N.primeFactors, (p : ℝ)^(-(3/4 : ℝ))) ≤
      (1 + (Real.log 2)⁻¹) * (1 + Real.log N)^(5/8 : ℝ) := by
  let S := N.primeFactors
  let T := 1 + Real.log (N : ℝ)
  let R := Real.sqrt T
  let small (p : ℕ) : Prop := (p : ℝ) ≤ R
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have hT : 1 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hNR]
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hR0 : 0 < R := Real.sqrt_pos.mpr hT0
  have hTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCard : (S.card : ℝ) ≤ T / Real.log 2 := by
    apply (le_div_iff₀ hTwo).mpr
    exact (card_primeFactors_log hN).trans (by dsimp [T]; linarith)
  have hLo : (∑ p ∈ S with small p, (p : ℝ)^(-(3/4 : ℝ))) ≤ T^(5/8:ℝ) := by
    have hSubset : S.filter small ⊆ Icc 1 ⌊R⌋₊ := by
      intro p hp
      obtain ⟨hpS, hpR⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpS).pos, Nat.le_floor hpR⟩
    calc
      _ ≤ ∑ p ∈ S with small p, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hP : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show 1 ≤ p from (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hP
          (by norm_num : -(3/4:ℝ) ≤ 0)
      _ ≤ ∑ p ∈ Icc 1 ⌊R⌋₊, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg hSubset (by intros; positivity)
      _ ≤ R := by simpa using Nat.floor_le hR0.le
      _ ≤ _ := by
        rw [show R = T^(1/2 : ℝ) from Real.sqrt_eq_rpow _]
        exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hHi : (∑ p ∈ S with ¬small p, (p : ℝ)^(-(3/4 : ℝ))) ≤
      (Real.log 2)⁻¹ * T^(5/8:ℝ) := by
    calc
      _ ≤ ∑ p ∈ S with ¬small p, R^(-(3/4 : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hpR : ¬(p : ℝ) ≤ R := (mem_filter.mp hp).2
        exact Real.rpow_le_rpow_of_nonpos hR0 (le_of_lt (lt_of_not_ge hpR))
          (by norm_num)
      _ ≤ (S.card : ℝ) * R^(-(3/4 : ℝ)) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
      _ ≤ (T/Real.log 2) * R^(-(3/4 : ℝ)) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by
        rw [show R = T^(1/2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_mul hT0.le]
        rw [show (5/8 : ℝ) = 1 + 1/2 * -(3/4) by norm_num, Real.rpow_add hT0, Real.rpow_one]
        ring
  change (∑ p ∈ S, (p : ℝ)^(-(3/4 : ℝ))) ≤ _
  rw [← sum_filter_add_sum_filter_not S small (fun p : ℕ => (p : ℝ)^(-(3/4 : ℝ)))]
  simpa only [add_mul, one_mul] using add_le_add hLo hHi

 
set_option maxHeartbeats 13000000 in
theorem smooth_harmonic_bound {N X : ℕ} (hN : N ≠ 0) :
    (∑ b ∈ Ioc 0 X with smoothSupport N b, (b : ℝ)⁻¹) ≤
      Real.exp (2*(1+(Real.log 2)⁻¹)) * (1+Real.log N)^2 := by
  have hP := smooth_power_bound (X := X) hN (show (0 : ℝ) < 1 from zero_lt_one)
  simp only [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one] at hP
  norm_num at hP
  refine hP.trans ?_
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  let T := 1 + Real.log N
  have hT : 0 < T := by dsimp [T]; linarith [Real.log_nonneg hN']
  calc
    _ ≤ Real.exp (2*(1+(Real.log 2)⁻¹) + (Real.log T + Real.log T)) := by
      apply Real.exp_le_exp.mpr
      linarith [primeFactors_reciprocal_bound hN]
    _ = _ := by simp [Real.exp_add, Real.exp_log hT, T, pow_two]

 
set_option maxHeartbeats 13000000 in
theorem smooth_rankin_eventually {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N Y : ℕ, N ≠ 0 → (N : ℝ) ≤ (X : ℝ)^K →
      (∑ b ∈ Ioc 0 Y with smoothSupport N b, (b : ℝ)^(-(3/4:ℝ))) ≤ (X : ℝ)^ε := by
  let W := (1-(2:ℝ)^(-(3/4:ℝ)))⁻¹ * (1+(Real.log 2)⁻¹)
  let C := W*(K+1)^(5/8:ℝ)
  have hLogT : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hRpowT : Tendsto (fun X : ℕ => (Real.log (X : ℝ))^(3/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/8)).comp hLogT
  have hInv : 0 ≤ (1-(2:ℝ)^(-(3/4:ℝ)))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le)
  have hW : 0 ≤ W := mul_nonneg hInv (by positivity)
  filter_upwards [hLogT.eventually_ge_atTop 1, hRpowT.eventually_ge_atTop (C/ε),
    eventually_ge_atTop (1 : ℕ)] with X hLog hGrowth hX N Y hN hNX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hT : 0 ≤ 1+Real.log (N : ℝ) := by
    have hn := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (Nat.pos_of_ne_zero hN))
    linarith
  have hLogN : Real.log (N : ℝ) ≤ K*Real.log (X : ℝ) := by
    have h := Real.log_le_log hN0 hNX
    rwa [Real.log_rpow hX0] at h
  have hLp : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog
  refine (smooth_power_bound hN (by norm_num)).trans ?_
  rw [show (X : ℝ)^ε = Real.exp (ε*Real.log (X : ℝ)) by
    rw [Real.rpow_def_of_pos hX0, mul_comm (Real.log (X : ℝ)) ε]]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ W*(1+Real.log (N : ℝ))^(5/8:ℝ) := by
      unfold W
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (primeFactors_rankin_bound hN) hInv
    _ ≤ W*((K+1)*Real.log (X : ℝ))^(5/8:ℝ) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT ?_ (by norm_num)) hW
      linarith
    _ = C * (Real.log (X : ℝ))^(5/8:ℝ) := by
      rw [Real.mul_rpow (by linarith : 0 ≤ K+1) hLp.le]
      rw [← mul_assoc]
    _ ≤ (ε*(Real.log (X : ℝ))^(3/8:ℝ)) * (Real.log (X : ℝ))^(5/8:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hε).mp hGrowth]) (by positivity)
    _ = ε * Real.log (X : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hLp]
      norm_num

end
end B13SmoothEulerBound
end

section
open Finset ArithmeticFunction Filter OAI.LargePrimeGaps B13DensityFinite
open B13MobiusCoprimePrefix B13SmoothEulerBound
open scoped Classical

namespace B13DivisorHarmonicEnvelope

noncomputable section

set_option maxHeartbeats 13000000 in
theorem card_divisors_mul_le (g k : ℕ) :
    (g*k).divisors.card ≤ g.divisors.card*k.divisors.card := by
  by_cases hg : g = 0
  · simp [hg]
  by_cases hk : k = 0
  · simp [hk]
  let f (d : ℕ) := (d.gcd g,d/d.gcd g)
  have hInj : Set.InjOn f (g*k).divisors := by
    intro a _ b _ h
    have e := congrArg (fun p : ℕ × ℕ => p.1*p.2) h
    change a.gcd g*(a/a.gcd g) = b.gcd g*(b/b.gcd g) at e
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using e
  have hImage : ((g*k).divisors.image f) ⊆ g.divisors ×ˢ k.divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    let a := d.gcd g
    let b := d/a
    have ha : 0 < a := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hg)
    have hag : a ∣ g := Nat.gcd_dvd_right _ _
    have hab : a*b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hdProd := (Nat.mem_divisors.mp hd).1
    rw [← hab, ← Nat.mul_div_cancel' hag, mul_assoc] at hdProd
    have hdReduced := (Nat.mul_dvd_mul_iff_left ha).mp hdProd
    have hC : b.Coprime (g/a) := Nat.coprime_div_gcd_div_gcd ha
    have hbk : b ∣ k := hC.dvd_of_dvd_mul_left hdReduced
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hag,hg⟩, Nat.mem_divisors.mpr ⟨hbk,hk⟩⟩
  exact (Finset.card_image_of_injOn hInj).symm.le.trans (by simpa using card_le_card hImage)

set_option maxHeartbeats 13000000 in
theorem left_divisor_harmonic_multiple {g X : ℕ} (hg : 0 < g) :
    (∑ a ∈ Ioc 0 X with g ∣ a, (a.divisors.card : ℝ)/(a : ℝ)) ≤
      (g.divisors.card : ℝ)/(g : ℝ) * (harmonic X : ℝ)^2 := by
  rw [sum_multiples_Ioc _ _ _ hg, Nat.zero_div]
  have hM : (∑ k ∈ Ioc 0 (X/g), (k.divisors.card : ℝ)/(k : ℝ)) ≤ (harmonic X : ℝ)^2 := by
    have hInt : Ioc 0 (X/g) = Icc 1 (X/g) := by ext k; simp; omega
    rw [hInt]
    simp_rw [← divisorMultiplicity_two]
    refine (sum_divisorMultiplicity_reciprocal_le 2 (X/g)).trans ?_
    have hm : (harmonic (X/g) : ℝ) ≤ harmonic X := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_self _ _)) (by intros; positivity)
    exact pow_le_pow_left₀ (harmonic_real_nonneg _) hm 2
  calc
    _ ≤ ∑ k ∈ Ioc 0 (X/g), ((g.divisors.card : ℝ)/(g : ℝ)) * ((k.divisors.card : ℝ)/(k : ℝ)) := by
      apply sum_le_sum
      intro k _
      rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_divisors_mul_le g k) (by positivity)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hM (by positivity)

set_option maxHeartbeats 13000000 in
theorem divisor_moment_bound (n : ℕ) (s : ℝ) (hn : n ≠ 0) :
    (∑ g ∈ n.divisors, (g.divisors.card : ℝ)*(g:ℝ)^(-s)) ≤
      (∑ d ∈ n.divisors, (d:ℝ)^(-s))^2 := by
  classical
  let S := n.divisors.sigma (fun g => g.divisors)
  let e (p : (_ : ℕ) × ℕ) : ℕ × ℕ := (p.2,p.1/p.2)
  have hInj : Set.InjOn e S := by
    rintro ⟨g,d⟩ hg ⟨v,u⟩ hv he
    have hd := (Nat.mem_divisors.mp (mem_sigma.mp hg).2).1
    have hu := (Nat.mem_divisors.mp (mem_sigma.mp hv).2).1
    have hD : d = u := congrArg Prod.fst he
    have hF : d*(g/d) = u*(v/u) := congrArg (fun p : ℕ × ℕ => p.1*p.2) he
    have hG : g = v := by simpa only [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hu] using hF
    cases hG
    cases hD
    rfl
  have hImage : S.image e ⊆ n.divisors ×ˢ n.divisors := by
    intro p hp
    obtain ⟨⟨g,d⟩, hg, rfl⟩ := mem_image.mp hp
    obtain ⟨hgN, hdG⟩ := mem_sigma.mp hg
    have hg' := (Nat.mem_divisors.mp hgN).1
    have hd' := (Nat.mem_divisors.mp hdG).1
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd'.trans hg',hn⟩,
      Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hd').trans hg',hn⟩⟩
  have hTerm (p : (_ : ℕ) × ℕ) (hp : p ∈ S) :
      (p.1 : ℝ)^(-s) = ((e p).1 : ℝ)^(-s)*((e p).2 : ℝ)^(-s) := by
    change (p.1 : ℝ)^(-s) = (p.2 : ℝ)^(-s)*((p.1/p.2 : ℕ) : ℝ)^(-s)
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1]
  calc
    _ = ∑ p ∈ S, (p.1 : ℝ)^(-s) := by
      rw [show S = n.divisors.sigma (fun g => g.divisors) from rfl,
        ← sum_sigma' n.divisors (fun g => g.divisors) (fun g _ => (g:ℝ)^(-s))]
      simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ n.divisors ×ˢ n.divisors, (p.1 : ℝ)^(-s)*(p.2 : ℝ)^(-s) :=
      sum_le_sum_of_injOn e hInj hImage (fun p hp => (hTerm p hp).le) (by intros; positivity)
    _ = _ := by simp [sum_product, ← sum_mul, ← mul_sum, pow_two]

set_option maxHeartbeats 13000000 in
theorem smooth_dominates_divisors {n : ℕ} (s : ℝ) :
    (∑ d ∈ n.divisors, (d:ℝ)^(-s)) ≤ ∑ b ∈ Ioc 0 n with smoothSupport n b, (b:ℝ)^(-s) := by
  classical
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro d hd
  have hdN := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_mem_divisors hd
  have hn := Nat.pos_of_ne_zero ((Nat.mem_divisors.mp hd).2)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd0,Nat.le_of_dvd hn hdN⟩,
    fun _ _ h => h.trans hdN⟩

set_option maxHeartbeats 13000000 in
theorem divisor_harmonic_total : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ g ∈ n.divisors, (g.divisors.card : ℝ)/(g:ℝ)) ≤ C*(Real.log n)^4 := by
  let D := Real.exp (2*(1+(Real.log 2)⁻¹))
  refine ⟨16*D^2, by dsimp [D]; positivity, ?_⟩
  have hT := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hL hn
  change 1 ≤ Real.log (n : ℝ) at hL
  have hN : n ≠ 0 := by omega
  have hBase : (∑ d ∈ n.divisors, (d:ℝ)⁻¹) ≤ D*(1+Real.log n)^2 := by
    have h := smooth_dominates_divisors (n := n) 1
    simp only [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one] at h
    exact h.trans (smooth_harmonic_bound hN)
  have hMom := divisor_moment_bound n 1 hN
  simp only [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one, ← div_eq_mul_inv] at hMom
  refine hMom.trans ?_
  calc
    _ ≤ (D*(1+Real.log n)^2)^2 := pow_le_pow_left₀ (by positivity) hBase 2
    _ ≤ (D*(2*Real.log n)^2)^2 := by
      gcongr <;> linarith
    _ = _ := by ring

 
set_option maxHeartbeats 13000000 in
theorem divisor_harmonic_tail : ∀ᶠ n : ℕ in atTop,
    (∑ g ∈ n.divisors with ⌊(n:ℝ)^(1/32:ℝ)⌋₊ < g, (g.divisors.card : ℝ)/(g:ℝ)) ≤
      (n:ℝ)^(-(1/256:ℝ)) := by
  filter_upwards [smooth_rankin_eventually (show (0:ℝ) ≤ 1 by norm_num)
    (show (0:ℝ) < 1/512 by norm_num), eventually_ge_atTop (1 : ℕ)] with n hRank hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hN : n ≠ 0 := by omega
  let H := ⌊(n:ℝ)^(1/32:ℝ)⌋₊
  have hSM := (smooth_dominates_divisors (n := n) (3/4:ℝ)).trans
    (hRank n n hN (by rw [Real.rpow_one]))
  have hMom := (divisor_moment_bound n (3/4:ℝ) hN).trans
    (pow_le_pow_left₀ (by positivity) hSM 2)
  change (∑ g ∈ n.divisors with H < g, (g.divisors.card : ℝ)/(g:ℝ)) ≤ _
  calc
    _ ≤ ∑ g ∈ n.divisors with H < g,
        (n:ℝ)^(-(1/128:ℝ))*((g.divisors.card : ℝ)*(g:ℝ)^(-(3/4:ℝ))) := by
      apply sum_le_sum
      intro g hg
      have hgP := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
      have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hgP
      have hgH : (n:ℝ)^(1/32:ℝ) < g := Nat.lt_of_floor_lt (mem_filter.mp hg).2
      have hPow := Real.rpow_le_rpow_of_nonpos (show 0 < (n:ℝ)^(1/32:ℝ) by positivity)
        hgH.le (show -(1/4:ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul hn0.le, show (1/32:ℝ)*(-(1/4)) = -(1/128) by norm_num] at hPow
      have hgPow : (g:ℝ)⁻¹ = (g:ℝ)^(-(1/4:ℝ))*(g:ℝ)^(-(3/4:ℝ)) := by
        rw [← Real.rpow_add hg0, show -(1/4:ℝ)+ -(3/4) = -(1:ℝ) by norm_num,
          Real.rpow_neg hg0.le, Real.rpow_one]
      rw [div_eq_mul_inv, hgPow]
      convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (by positivity :
        0 ≤ (g:ℝ)^(-(3/4:ℝ)))) (by positivity : 0 ≤ (g.divisors.card:ℝ)) using 1
      ring
    _ ≤ (n:ℝ)^(-(1/128:ℝ))*(((n:ℝ)^(1/512:ℝ))^2) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans hMom
    _ = _ := by
      rw [← Real.rpow_two ((n:ℝ)^(1/512:ℝ)), ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 2
      norm_num

private def fourFactors (p : (_ : ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((p.2.1.gcd p.2.2, p.2.1 / p.2.1.gcd p.2.2),
    (p.2.2 / p.2.1.gcd p.2.2, p.1 / p.2.1.lcm p.2.2))

set_option maxHeartbeats 13000000 in
private theorem fourFactors_first (a d e : ℕ) :
    (fourFactors ⟨a,(d,e)⟩).1.1*(fourFactors ⟨a,(d,e)⟩).1.2 = d :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

set_option maxHeartbeats 13000000 in
private theorem fourFactors_second (a d e : ℕ) :
    (fourFactors ⟨a,(d,e)⟩).1.1*(fourFactors ⟨a,(d,e)⟩).2.1 = e :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

set_option maxHeartbeats 13000000 in
private theorem fourFactors_product {a d e : ℕ} (hd : d ∣ a) (he : e ∣ a) (hd0 : 0 < d) :
    let p := fourFactors ⟨a,(d,e)⟩
    p.1.1*p.1.2*p.2.1*p.2.2 = a := by
  let g := d.gcd e
  have hG : 0 < g := Nat.gcd_pos_of_pos_left _ hd0
  have hl : d.lcm e ∣ a := Nat.lcm_dvd hd he
  have hr : g*(d/g)*(e/g) = d.lcm e := by
    apply Nat.eq_of_mul_eq_mul_left hG
    have hD : g*(d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hE : g*(e/g) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    calc
      _ = (g*(d/g))*(g*(e/g)) := by ac_rfl
      _ = d*e := congrArg₂ (· * ·) hD hE
      _ = _ := (Nat.gcd_mul_lcm d e).symm
  change (g*(d/g)*(e/g))*(a/(d.lcm e)) = a
  rw [hr, Nat.mul_div_cancel' hl]

 
set_option maxHeartbeats 13000000 in
theorem divisor_square_harmonic (X : ℕ) :
    (∑ a ∈ Ioc 0 X, (a.divisors.card : ℝ)^2/(a:ℝ)) ≤ (harmonic X : ℝ)^4 := by
  let V := Ioc 0 X
  let S := V.sigma (fun a => a.divisors ×ˢ a.divisors)
  let T := (V ×ˢ V) ×ˢ (V ×ˢ V)
  have hProd (p : (_ : ℕ) × (ℕ × ℕ)) (hp : p ∈ S) :
      (fourFactors p).1.1*(fourFactors p).1.2*(fourFactors p).2.1*(fourFactors p).2.2 = p.1 := by
    have hd := (mem_product.mp (mem_sigma.mp hp).2).1
    have he := (mem_product.mp (mem_sigma.mp hp).2).2
    exact fourFactors_product (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1
      (Nat.pos_of_mem_divisors hd)
  have hInj : Set.InjOn fourFactors S := by
    rintro ⟨a, d, e⟩ ha ⟨b, r, s⟩ hb h
    have ha' := hProd _ ha
    have hb' := hProd _ hb
    dsimp only at ha' hb'
    have hab : a = b := by rw [← ha', ← hb', h]
    have hdr : d = r := by rw [← fourFactors_first a d e, ← fourFactors_first b r s, h]
    have hes : e = s := by rw [← fourFactors_second a d e, ← fourFactors_second b r s, h]
    cases hab; cases hdr; cases hes; rfl
  have hImage : S.image fourFactors ⊆ T := by
    intro p hp
    obtain ⟨⟨a,d,e⟩, ha, rfl⟩ := mem_image.mp hp
    have hA := mem_Ioc.mp (mem_sigma.mp ha).1
    change 0 < a ∧ a ≤ X at hA
    have hP := hProd _ ha
    let f := fourFactors ⟨a,(d,e)⟩
    change f.1.1*f.1.2*f.2.1*f.2.2 = a at hP
    have hG : 0 < f.1.1 ∧ 0 < f.1.2 ∧ 0 < f.2.1 ∧ 0 < f.2.2 := by
      have h : f.1.1*f.1.2*f.2.1*f.2.2 ≠ 0 := by rw [hP]; exact hA.1.ne'
      simpa only [Nat.pos_iff_ne_zero, mul_ne_zero_iff, and_assoc] using h
    have hMon (y : ℕ) (hy : y ∣ a) (hy0 : 0 < y) : y ∈ V :=
      mem_Ioc.mpr ⟨hy0,(Nat.le_of_dvd hA.1 hy).trans hA.2⟩
    have hMem1 : f.1.1 ∈ V := hMon _ ⟨f.1.2*f.2.1*f.2.2, by rw [← hP]; ac_rfl⟩ hG.1
    have hMem2 : f.1.2 ∈ V := hMon _ ⟨f.1.1*f.2.1*f.2.2, by rw [← hP]; ac_rfl⟩ hG.2.1
    have hMem3 : f.2.1 ∈ V := hMon _ ⟨f.1.1*f.1.2*f.2.2, by rw [← hP]; ac_rfl⟩ hG.2.2.1
    have hMem4 : f.2.2 ∈ V := hMon _ ⟨f.1.1*f.1.2*f.2.1, by rw [← hP]; ac_rfl⟩ hG.2.2.2
    exact mem_product.mpr ⟨mem_product.mpr ⟨hMem1,hMem2⟩, mem_product.mpr ⟨hMem3,hMem4⟩⟩
  let F (p : (ℕ × ℕ) × (ℕ × ℕ)) := (p.1.1:ℝ)⁻¹*(p.1.2:ℝ)⁻¹*((p.2.1:ℝ)⁻¹*(p.2.2:ℝ)⁻¹)
  calc
    _ = ∑ p ∈ S, (p.1:ℝ)⁻¹ := by
      rw [show S = V.sigma (fun a => a.divisors ×ˢ a.divisors) from rfl,
        ← sum_sigma' V (fun a => a.divisors ×ˢ a.divisors) (fun a _ => (a:ℝ)⁻¹)]
      simp [V, sum_const, nsmul_eq_mul, pow_two, div_eq_mul_inv]
    _ ≤ ∑ p ∈ T, F p := by
      refine sum_le_sum_of_injOn fourFactors hInj hImage ?_ (fun p _ _ => by dsimp [F]; positivity)
      intro p hp
      have h := congrArg (fun n : ℕ => (n:ℝ)⁻¹) (hProd p hp)
      simpa only [F, Nat.cast_mul, mul_inv, mul_assoc] using h.symm.le
    _ = _ := by
      have hV : Ioc 0 X = Icc 1 X := by ext d; simp; omega
      simp [T,F,V,hV,sum_product, ← mul_sum, ← sum_mul, harmonic_eq_sum_Icc, pow_succ]
      ring

end
end B13DivisorHarmonicEnvelope
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B13MobiusLogConvolution

noncomputable section

private def timesLog (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f.pmul ArithmeticFunction.log

set_option maxHeartbeats 13000000 in
private theorem timesLog_mul (f g : ArithmeticFunction ℝ) :
    timesLog (f*g) = timesLog f*g + f*timesLog g := by
  ext n
  simp only [timesLog, pmul_apply, log_apply, add_apply, ArithmeticFunction.mul_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hp₁ : (p.1:ℝ) ≠ 0 := by exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have hp₂ : (p.2:ℝ) ≠ 0 := by exact_mod_cast Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, Real.log_mul hp₁ hp₂]
  ring

set_option maxHeartbeats 13000000 in
private theorem timesLog_one : timesLog (1 : ArithmeticFunction ℝ) = 0 := by
  ext n
  by_cases h : n = 1 <;> simp [h,timesLog]

set_option maxHeartbeats 13000000 in
private theorem timesLog_zeta : timesLog (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  by_cases h : n = 0 <;> simp [h,timesLog]

set_option maxHeartbeats 13000000 in
theorem timesLog_mobius :
    timesLog (μ : ArithmeticFunction ℝ) = -((μ : ArithmeticFunction ℝ)*vonMangoldt) := by
  have h : (timesLog (μ : ArithmeticFunction ℝ) + (μ : ArithmeticFunction ℝ)*vonMangoldt)*ζ = 0 := by
    rw [add_mul, mul_assoc, vonMangoldt_mul_zeta, ← timesLog_zeta, ← timesLog_mul,
      coe_moebius_mul_coe_zeta, timesLog_one]
  have hz := congrArg (fun p : ArithmeticFunction ℝ => p*(μ : ArithmeticFunction ℝ)) h
  rw [mul_assoc,coe_zeta_mul_coe_moebius,mul_one,zero_mul] at hz
  exact eq_neg_of_add_eq_zero_left hz

 
set_option maxHeartbeats 13000000 in
theorem log_mobius_prefix (X : ℕ) :
    (∑ d ∈ Ioc 0 X, (μ d:ℝ)*Real.log d) =
     -(∑ d ∈ Ioc 0 X, (μ d:ℝ)*Chebyshev.psi ((X/d:ℕ):ℝ)) := by
  change (∑ d ∈ Ioc 0 X, timesLog (μ : ArithmeticFunction ℝ) d) = _
  rw [timesLog_mobius]
  simp only [neg_apply, sum_neg_distrib, neg_inj]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  simp [Chebyshev.psi]

end

end B13MobiusLogConvolution
end

section
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace B13HarmonicPrimeError

noncomputable section

private def scale (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

set_option maxHeartbeats 13000000 in
private theorem scale_mul (f g : ArithmeticFunction ℝ) :
    scale (f*g) = scale f * scale g := by
  ext n
  change (f*g) n / (n : ℝ) = (scale f*scale g) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
  apply sum_congr rfl
  intro p hp
  change f p.1 * g p.2 / (n : ℝ) = f p.1 / (p.1 : ℝ) * (g p.2 / (p.2 : ℝ))
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, div_mul_div_comm]

def primeHarmonic (x : ℝ) : ℝ := ∑ j ∈ Ioc 0 ⌊x⌋₊, vonMangoldt j / (j : ℝ)

def mobiusHarmonic (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ)

def primeError (c x : ℝ) : ℝ := primeHarmonic x - Real.log x - c

set_option maxHeartbeats 13000000 in
theorem primeHarmonic_eq_abel {x : ℝ} (hx : 1 ≤ x) :
    primeHarmonic x = Chebyshev.psi x / x +
      ∫ t in Set.Ioc 1 x, Chebyshev.psi t / t^2 := by
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc 1 x) :
      DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t :=
    (hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne').differentiableAt
  have hi : IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc 1 x) := by
    rw [deriv_inv']
    have hh : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc 1 x) :=
      ((continuousOn_id.pow 2).inv₀ (fun _ (ht : _ ∈ Set.Icc 1 x) =>
        pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')).neg
    exact hh.integrableOn_compact isCompact_Icc
  have h := sum_mul_eq_sub_sub_integral_mul vonMangoldt (show (0 : ℝ) ≤ 1 by norm_num)
    hx hdiff hi
  have hStart : (∑ k ∈ Icc 0 (1 : ℕ), vonMangoldt k) = 0 := by
    simpa [Chebyshev.psi_eq_sum_Icc] using Chebyshev.psi_one
  have hFloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  simp only [Nat.floor_one, hStart, mul_zero, sub_zero, deriv_inv, neg_mul, integral_neg,
    sub_neg_eq_add, ← Chebyshev.psi_eq_sum_Icc] at h
  have hSum := sum_Ioc_consecutive (fun j : ℕ => (j : ℝ)⁻¹ * vonMangoldt j)
    (Nat.zero_le 1) hFloor
  have hSingle : Ioc 0 1 = ({1} : Finset ℕ) := by decide
  rw [hSingle, sum_singleton, vonMangoldt_apply_one, mul_zero, zero_add, h] at hSum
  unfold primeHarmonic
  simpa only [div_eq_mul_inv, mul_comm] using hSum.symm

set_option maxHeartbeats 13000000 in
private theorem weighted_mobius_convolution (x : ℝ) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) *
      (Real.log (d : ℝ) + primeHarmonic (x/d)) = 0 := by
  let μr : ArithmeticFunction ℝ := μ
  have h := B13MobiusLogConvolution.timesLog_mobius
  change μr.pmul ArithmeticFunction.log = -(μr * vonMangoldt) at h
  have hs := congrArg scale h
  have hn (f : ArithmeticFunction ℝ) : scale (-f) = -(scale f) := by
    ext n
    change -(f n) / (n : ℝ) = -(f n / (n : ℝ))
    rw [neg_div]
  rw [hn, scale_mul] at hs
  simp only [mul_add, sum_add_distrib]
  change (∑ d ∈ Ioc 0 ⌊x⌋₊, μr d / (d : ℝ) * Real.log (d : ℝ)) +
    (∑ d ∈ Ioc 0 ⌊x⌋₊, μr d / (d : ℝ) * primeHarmonic (x/d)) = 0
  have hLeft : (∑ d ∈ Ioc 0 ⌊x⌋₊, μr d / (d : ℝ) * Real.log (d : ℝ)) =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, scale (μr.pmul ArithmeticFunction.log) d := by
    apply sum_congr rfl
    intro d _
    change μr d / (d : ℝ) * Real.log (d : ℝ) = (_ * _) / (d : ℝ)
    rw [ArithmeticFunction.log_apply]
    ring
  have hRight : (∑ d ∈ Ioc 0 ⌊x⌋₊, μr d / (d : ℝ) * primeHarmonic (x/d)) =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, (scale μr * scale vonMangoldt) d := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    apply sum_congr rfl
    intro d _
    rw [show primeHarmonic (x/d) = ∑ j ∈ Ioc 0 (⌊x⌋₊/d), scale vonMangoldt j by
      unfold primeHarmonic
      rw [Nat.floor_div_natCast]
      rfl]
    rfl
  rw [hLeft, hs, hRight, ← sum_add_distrib]
  simp

 
set_option maxHeartbeats 13000000 in
theorem mobiusHarmonic_primeError {x : ℝ} (hx : 1 ≤ x) (c : ℝ) :
    (Real.log x + c) * mobiusHarmonic x =
      -(∑ d ∈ Ioc 0 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) * primeError c (x/d)) := by
  apply eq_neg_of_add_eq_zero_left
  unfold mobiusHarmonic
  rw [mul_sum, ← sum_add_distrib]
  trans ∑ d ∈ Ioc 0 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) *
    (Real.log (d : ℝ) + primeHarmonic (x/d))
  · apply sum_congr rfl
    intro d hd
    have hdx : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
    unfold primeError
    rw [Real.log_div (by linarith : x ≠ 0) hdx]
    ring
  · exact weighted_mobius_convolution x

end
end B13HarmonicPrimeError
end

section
open Finset ArithmeticFunction B13HarmonicPrimeError
open scoped ArithmeticFunction.Moebius

namespace B13HarmonicTail

noncomputable section

private def initialSum (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, a d

set_option maxHeartbeats 13000000 in
private theorem by_parts (a f : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) :
    ∑ d ∈ Ioc L U, a d * f d = initialSum a U * f U - initialSum a L * f L +
      ∑ d ∈ Ico L U, initialSum a d * (f d - f (d+1)) := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ u hlu ih =>
    rw [sum_Ioc_succ_top hlu, sum_Ico_succ_top hlu, ih]
    rw [show initialSum a (u+1) = initialSum a u + a (u+1) by
      exact sum_Ioc_succ_top (Nat.zero_le u) a]
    ring

set_option maxHeartbeats 13000000 in
private theorem telescoping (f : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) :
    ∑ d ∈ Ico L U, (f d - f (d+1)) = f L - f U := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ u hlu ih => rw [sum_Ico_succ_top hlu, ih]; ring

set_option maxHeartbeats 13000000 in
private theorem tail_of_difference (a F G : ℕ → ℝ) (c M : ℝ) {L U : ℕ}
    (hLU : L ≤ U) (hM : 0 ≤ M) (hP : ∀ d ∈ Icc L U, |initialSum a d| ≤ M)
    (hF : AntitoneOn F (Icc L U)) (hG : AntitoneOn G (Icc L U)) :
    |∑ d ∈ Ioc L U, a d * (F d - G d - c)| ≤
      M * (|F U - G U - c| + |F L - G L - c| + (F L - F U) + (G L - G U)) := by
  let f : ℕ → ℝ := fun d => F d-G d-c
  rw [show (∑ d ∈ Ioc L U, a d * (F d-G d-c)) = _ from by_parts a f hLU]
  have hUL : U ∈ Icc L U := mem_Icc.mpr ⟨hLU, le_rfl⟩
  have hLL : L ∈ Icc L U := mem_Icc.mpr ⟨le_rfl, hLU⟩
  have hEndpoints : |initialSum a U * f U - initialSum a L * f L| ≤
      M * |f U| + M * |f L| := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hP U hUL) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hP L hLL) (abs_nonneg _))
  have hVariation : |∑ d ∈ Ico L U, initialSum a d * (f d - f (d+1))| ≤
      M*((F L-F U)+(G L-G U)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ Ico L U, M * ((F d - F (d+1))+(G d-G (d+1))) := by
        apply sum_le_sum
        intro d hd
        have hd0 := mem_Ico.mp hd
        have hd1 : d ∈ Icc L U := mem_Icc.mpr ⟨hd0.1, hd0.2.le⟩
        have hd2 : d+1 ∈ Icc L U := mem_Icc.mpr ⟨by omega, by omega⟩
        have hfD : 0 ≤ F d - F (d+1) := sub_nonneg.mpr (hF hd1 hd2 (by omega))
        have hgD : 0 ≤ G d - G (d+1) := sub_nonneg.mpr (hG hd1 hd2 (by omega))
        have hD : |f d - f (d+1)| ≤ (F d - F (d+1))+(G d-G (d+1)) := by
          change |F d - G d - c - (F (d+1) - G (d+1) - c)| ≤ _
          rw [show F d-G d-c-(F (d+1)-G (d+1)-c) =
            (F d-F (d+1))-(G d-G (d+1)) by ring]
          simpa only [abs_of_nonneg hfD, abs_of_nonneg hgD] using
            (abs_sub (F d-F (d+1)) (G d-G (d+1)))
        rw [abs_mul]
        exact mul_le_mul (hP d hd1) hD (abs_nonneg _) hM
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, telescoping F hLU, telescoping G hLU]
  exact (abs_add_le _ _).trans (by
    have := add_le_add hEndpoints hVariation
    dsimp only [f] at this
    convert this using 1
    ring)

set_option maxHeartbeats 13000000 in
private theorem mono_primeHarmonic : Monotone primeHarmonic := by
  intro x y hxy
  unfold primeHarmonic
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    (by intros; positivity)

 
set_option maxHeartbeats 13000000 in
theorem harmonic_error_tail {x c M : ℝ} {L U : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U)
    (hU : U ≤ ⌊x⌋₊) (hM : 0 ≤ M)
    (hP : ∀ d ∈ Icc L U, |mobiusHarmonic (d : ℝ)| ≤ M) :
    |∑ d ∈ Ioc L U, (μ d : ℝ) / (d : ℝ) * primeError c (x/d)| ≤
    M * (|primeError c (x/U)| + |primeError c (x/L)| +
      (primeHarmonic (x/L) - primeHarmonic (x/U)) + (Real.log (x/L) - Real.log (x/U))) := by
  let a : ℕ → ℝ := fun d => (μ d : ℝ) / (d : ℝ)
  have hx : 0 < x := by
    have hUF : 1 ≤ ⌊x⌋₊ := hL.trans (hLU.trans hU)
    exact zero_lt_one.trans_le (by exact_mod_cast (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mp hUF)
  have hAnti : AntitoneOn (fun d : ℕ => x/(d:ℝ)) (Icc L U) := by
    intro d hd e _ hde
    have hd0 : (0 : ℝ) < (d:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ) < 1) (hL.trans (mem_Icc.mp hd).1))
    exact div_le_div_of_nonneg_left hx.le hd0 (Nat.cast_le.mpr hde)
  refine tail_of_difference a (fun d => primeHarmonic (x/d))
    (fun d => Real.log (x/d)) c M hLU hM ?_ ?_ ?_
  · intro d hd
    simpa only [mobiusHarmonic, Nat.floor_natCast, initialSum, a] using hP d hd
  · intro d hd e he hde
    exact mono_primeHarmonic (hAnti hd he hde)
  · intro d hd e he hde
    have he0 : (0 : ℝ) < (e:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ) < 1) (hL.trans (mem_Icc.mp he).1))
    exact Real.log_le_log (div_pos hx he0) (hAnti hd he hde)

end
end B13HarmonicTail
end

section
open MeasureTheory Filter Set
open B13HarmonicPrimeError

namespace B13PrimeHarmonicSaving

noncomputable section

private def psiRatioError (t : ℝ) : ℝ := (Chebyshev.psi t - t) / t^2

set_option maxHeartbeats 13000000 in
private theorem psiRatioError_measurable : Measurable psiRatioError :=
  (Chebyshev.psi_mono.measurable.sub measurable_id).div (measurable_id.pow_const 2)

set_option maxHeartbeats 13000000 in
private theorem ratio_integrable_compact (x : ℝ) : IntegrableOn psiRatioError (Icc 1 x) := by
  have hPsi : IntegrableOn Chebyshev.psi (Icc 1 x) :=
    MonotoneOn.integrableOn_isCompact isCompact_Icc (Chebyshev.psi_mono.monotoneOn _)
  have hId : IntegrableOn (fun t : ℝ => t) (Icc 1 x) :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hInv : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc 1 x) :=
    (continuousOn_id.pow 2).inv₀ (fun _ ht => pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')
  exact ((hPsi.sub hId).mul_continuousOn hInv isCompact_Icc).congr_fun
    (fun _ _ => (div_eq_mul_inv _ _).symm) measurableSet_Icc

set_option maxHeartbeats 13000000 in
private theorem ratio_tail_bound {A C x : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hx : 1 < x)
    (hP : ∀ t ≥ x, |Chebyshev.psi t - t| ≤ C*t*(Real.log t)^(-(A+2))) :
    IntegrableOn psiRatioError (Ioi x) ∧
      |∫ t in Ioi x, psiRatioError t| ≤ C*(Real.log x)^(-A)*(Real.log x)⁻¹ := by
  let F : ℝ → ℝ := fun t => (C*(Real.log x)^(-A)) * (t⁻¹ / (Real.log t)^2)
  have hF : IntegrableOn F (Ioi x) := (integrableOn_inv_div_log_sq_Ioi hx).const_mul _
  have hNorm : ∀ᵐ t ∂(volume.restrict (Ioi x)), ‖psiRatioError t‖ ≤ F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have ht1 : 1 < t := hx.trans hxt
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hLog : 0 < Real.log t := Real.log_pos ht1
    have hLogX : 0 < Real.log x := Real.log_pos hx
    have hLogMono := Real.log_le_log (zero_lt_one.trans hx) hxt.le
    rw [Real.norm_eq_abs, psiRatioError, abs_div, abs_of_nonneg (by positivity : 0 ≤ t^2)]
    calc
      _ ≤ C*t*(Real.log t)^(-(A+2)) / t^2 :=
        div_le_div_of_nonneg_right (hP t hxt.le) (by positivity)
      _ = C * (Real.log t)^(-A) * (t⁻¹ / (Real.log t)^2) := by
        rw [show -(A+2) = -A + (-2 : ℝ) by ring, Real.rpow_add hLog]
        simp only [Real.rpow_neg hLog.le, Real.rpow_two]
        field_simp
      _ ≤ F t := by
        have hPow := Real.rpow_le_rpow_of_nonpos hLogX hLogMono (neg_nonpos.mpr hA)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC) (by positivity)
  have hInt : IntegrableOn psiRatioError (Ioi x) :=
    hF.mono' psiRatioError_measurable.aestronglyMeasurable hNorm
  refine ⟨hInt, ?_⟩
  have hBound := (norm_integral_le_integral_norm (f := psiRatioError)
    (μ := volume.restrict (Ioi x))).trans (integral_mono_ae hInt.norm hF hNorm)
  simpa only [Real.norm_eq_abs, F, integral_const_mul, integral_inv_div_log_sq_Ioi hx] using hBound

 
set_option maxHeartbeats 13000000 in
theorem primeError_log_saving : ∃ c : ℝ, ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |primeError c x| ≤ C * (Real.log x)^(-A) := by
  obtain ⟨C₀, hC₀, hP₀⟩ := B13PrincipalPrimePass.psi_log_saving 2 (by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hP₀
  let T := max 2 X₀
  have hT : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hTail := (ratio_tail_bound (A := 0) le_rfl hC₀.le hT
    (fun t ht => by simpa only [zero_add] using hX₀ t ((le_max_right _ _).trans ht))).1
  have hInt : IntegrableOn psiRatioError (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le]
    exact ((ratio_integrable_compact T).mono_set Ioc_subset_Icc_self).union hTail
  let c : ℝ := 1 + ∫ t in Ioi 1, psiRatioError t
  refine ⟨c, ?_⟩
  intro A hA
  obtain ⟨C, hC, hP⟩ := B13PrincipalPrimePass.psi_log_saving (A+2) (by linarith)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hP
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℝ)] with x hx hLog hx2
  have hx' : 1 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx0 : 0 < x := zero_lt_one.trans hx'
  have hTailBound := (ratio_tail_bound hA.le hC.le hx'
    (fun t ht => hX t (hx.trans ht))).2
  have hXBound : |(Chebyshev.psi x - x) / x| ≤ C * (Real.log x)^(-A) := by
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    refine (hX x hx).trans ?_
    have hPow := Real.rpow_le_rpow_of_exponent_le hLog (show -(A+2) ≤ -A by linarith)
    calc
      _ ≤ C*x*(Real.log x)^(-A) := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = _ := by ring
  have hIntegral : ∫ t in Ioc 1 x, t⁻¹ = Real.log x := by
    rw [← intervalIntegral.integral_of_le hx'.le, integral_inv_of_pos zero_lt_one hx0, div_one]
  have hSplit : (∫ t in Ioc 1 x, Chebyshev.psi t / t^2) =
      (∫ t in Ioc 1 x, psiRatioError t) + Real.log x := by
    have hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 x) :=
      ((continuousOn_id.inv₀ (fun _ (ht : _ ∈ Icc 1 x) =>
        (zero_lt_one.trans_le ht.1).ne')).integrableOn_compact
        (isCompact_Icc (a := (1 : ℝ)) (b := x))).mono_set Ioc_subset_Icc_self
    rw [← hIntegral, ← integral_add ((ratio_integrable_compact x).mono_set Ioc_subset_Icc_self) hInv]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
    unfold psiRatioError
    field_simp
    ring
  have hExact : primeError c x = (Chebyshev.psi x-x)/x - ∫ t in Ioi x, psiRatioError t := by
    unfold primeError
    rw [primeHarmonic_eq_abel hx'.le, hSplit,
      ← intervalIntegral.integral_of_le hx'.le, ← intervalIntegral.integral_Ioi_sub_Ioi hInt hx'.le]
    dsimp only [c]
    field_simp
    <;> ring
  rw [hExact]
  apply (abs_sub _ _).trans
  have hLogInv : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLog
  have hTail' := hTailBound.trans (mul_le_of_le_one_right (by positivity : 0 ≤ C*(Real.log x)^(-A)) hLogInv)
  linarith

end
end B13PrimeHarmonicSaving
end

section
open Finset Filter ArithmeticFunction B13HarmonicPrimeError
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B13MobiusHarmonicSaving

noncomputable section

set_option maxHeartbeats 13000000 in
private theorem floor_sum (X : ℕ) (hX : 1 ≤ X) :
    ∑ d ∈ Ioc 0 X, (μ d : ℝ) * (X/d : ℕ) = 1 := by
  have h := sum_Ioc_mul_zeta_eq_sum (μ : ArithmeticFunction ℝ) X
  rw [coe_moebius_mul_coe_zeta] at h
  change (∑ d ∈ Ioc 0 X, (1 : ArithmeticFunction ℝ) d) =
    (∑ d ∈ Ioc 0 X, (μ d : ℝ) * (X/d : ℕ)) at h
  rw [← h]
  classical
  have h1 : 1 ∈ Ioc 0 X := mem_Ioc.mpr ⟨by decide, hX⟩
  simp [ArithmeticFunction.one_apply, h1]

 
set_option maxHeartbeats 13000000 in
theorem mobiusHarmonic_abs_le_two {x : ℝ} (hx : 1 ≤ x) : |mobiusHarmonic x| ≤ 2 := by
  let X := ⌊x⌋₊
  have hX : 1 ≤ X := Nat.le_floor (by simpa using hx)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hFloor : (∑ d ∈ Ioc 0 X, (μ d : ℝ) * (⌊x/(d:ℝ)⌋₊ : ℝ)) = 1 := by
    simp only [Nat.floor_div_natCast]
    exact floor_sum X hX
  have hEq : x * mobiusHarmonic x = 1 +
      ∑ d ∈ Ioc 0 X, (μ d : ℝ) * (x/d - (⌊x/(d:ℝ)⌋₊ : ℝ)) := by
    change x * (∑ d ∈ Ioc 0 X, (μ d : ℝ) / (d : ℝ)) = _
    simp_rw [mul_sum, mul_sub, sum_sub_distrib, hFloor]
    rw [add_comm (1 : ℝ), sub_add_cancel]
    apply sum_congr rfl
    intro d _
    ring
  have hBound : |∑ d ∈ Ioc 0 X, (μ d : ℝ) * (x/d - (⌊x/(d:ℝ)⌋₊ : ℝ))| ≤ (X : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Ioc 0 X, (1 : ℝ) := by
        apply sum_le_sum
        intro d hd
        have hNonneg : 0 ≤ x / (d : ℝ) - (⌊x/(d:ℝ)⌋₊ : ℝ) :=
          sub_nonneg.mpr (Nat.floor_le (by positivity))
        have hDiff : x / (d : ℝ) - (⌊x/(d:ℝ)⌋₊ : ℝ) ≤ 1 := by
          have h := Nat.lt_floor_add_one (x / (d : ℝ))
          linarith
        have hMu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        rw [abs_mul, abs_of_nonneg hNonneg]
        calc
          _ ≤ 1 * (x / (d : ℝ) - (⌊x/(d:ℝ)⌋₊ : ℝ)) := mul_le_mul_of_nonneg_right hMu hNonneg
          _ ≤ 1 := by simpa using hDiff
      _ = _ := by simp
  have hXx : (X : ℝ) ≤ x := Nat.floor_le hx0.le
  have hEqAbs : x * |mobiusHarmonic x| = |1 +
      ∑ d ∈ Ioc 0 X, (μ d : ℝ) * (x/d - (⌊x/(d:ℝ)⌋₊ : ℝ))| := by
    rw [← hEq, abs_mul, abs_of_pos hx0]
  have hAbs := (abs_add_le (1 : ℝ)
    (∑ d ∈ Ioc 0 X, (μ d : ℝ) * (x/d - (⌊x/(d:ℝ)⌋₊ : ℝ)))).trans
      (add_le_add (le_refl |(1 : ℝ)|) hBound)
  rw [← hEqAbs, abs_one] at hAbs
  have h := (le_div_iff₀ hx0).mpr (show |mobiusHarmonic x| * x ≤ 2*x by linarith)
  simpa [hx0.ne'] using h

private def bootstrapCutoff (x : ℝ) : ℕ := ⌊x / Real.exp (Real.sqrt (Real.log x))⌋₊

 
set_option maxHeartbeats 13000000 in
theorem bootstrap_cutoff_bounds {x : ℝ} (hx : 0 < x) (hLog : 16 ≤ Real.log x) :
    let L := bootstrapCutoff x
    1 ≤ L ∧ L ≤ ⌊x⌋₊ ∧ Real.log x / 2 ≤ Real.log (L : ℝ) ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ L → Real.sqrt (Real.log x) ≤ Real.log (x/(d : ℝ))) ∧
      Real.log (x/(L : ℝ)) ≤ Real.sqrt (Real.log x) + Real.log 2 := by
  let s := Real.sqrt (Real.log x)
  let t := x / Real.exp s
  let L := bootstrapCutoff x
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s^2 = Real.log x := Real.sq_sqrt (by linarith)
  have hs₄ : 4 ≤ s := by nlinarith
  have hsQ : s ≤ Real.log x / 4 := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₄)]
  have ht : 0 < t := div_pos hx (Real.exp_pos _)
  have hLogt : Real.log t = Real.log x - s := by
    simp [t, Real.log_div hx.ne' (Real.exp_ne_zero _)]
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have ht2 : 2 ≤ t := (Real.log_le_log_iff (by norm_num) ht).mp (by linarith)
  have hL1 : 1 ≤ L := Nat.le_floor (by linarith)
  have hLx : L ≤ ⌊x⌋₊ := by
    apply Nat.floor_mono
    exact div_le_self hx.le (Real.one_le_exp_iff.mpr hs)
  have hLR : (L : ℝ) ≤ t := Nat.floor_le ht.le
  have hHalf : t / 2 ≤ (L : ℝ) := by
    have h := Nat.lt_floor_add_one t
    change t < (L : ℝ) + 1 at h
    linarith
  have hL0 : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL1)
  have hLogL : Real.log x / 2 ≤ Real.log (L : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < t/2) hHalf
    rw [Real.log_div ht.ne' (by norm_num), hLogt] at h
    linarith
  refine ⟨hL1, hLx, hLogL, ?_, ?_⟩
  · intro d hd hdL
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    have hdt : (d : ℝ) ≤ t := (Nat.cast_le.mpr hdL).trans hLR
    rw [Real.log_div hx.ne' hd0.ne']
    have h := Real.log_le_log hd0 hdt
    linarith
  · have h := Real.log_le_log (by positivity : 0 < t/2) hHalf
    rw [Real.log_div ht.ne' (by norm_num), hLogt] at h
    rw [Real.log_div hx.ne' hL0.ne']
    linarith

set_option maxHeartbeats 13000000 in
private theorem error_bounded {c : ℝ}
    (h : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
        |primeError c x| ≤ C * (Real.log x)^(-A)) :
    ∃ E : ℝ, 0 < E ∧ ∀ x ≥ 1, |primeError c x| ≤ E := by
  obtain ⟨C, hC, hP⟩ := h 1 (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hP
  let X := max (Real.exp 1) T
  have hX1 : 1 ≤ X := (Real.one_le_exp_iff.mpr (by norm_num)).trans (le_max_left _ _)
  have hHmono : Monotone primeHarmonic := by
    intro x y hxy
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
      (by intros; positivity)
  have hH0 (x : ℝ) : 0 ≤ primeHarmonic x := sum_nonneg (by intros; positivity)
  refine ⟨C + primeHarmonic X + Real.log X + |c|,
    by have := Real.log_nonneg hX1; linarith [hH0 X, abs_nonneg c], ?_⟩
  intro x hx
  by_cases hsmall : x ≤ X
  · have hxPos : 0 < x := zero_lt_one.trans_le hx
    have hlog := Real.log_le_log hxPos hsmall
    have hLog0 := Real.log_nonneg hx
    have hAbs := (abs_sub (primeHarmonic x - Real.log x) c).trans
      (add_le_add (abs_sub (primeHarmonic x) (Real.log x)) le_rfl)
    unfold primeError
    rw [abs_of_nonneg (hH0 x), abs_of_nonneg hLog0] at hAbs
    linarith [hHmono hsmall]
  · have hlarge : X ≤ x := le_of_lt (lt_of_not_ge hsmall)
    have hLog1 : 1 ≤ Real.log x := by
      have hE : Real.exp 1 ≤ x := (le_max_left _ _).trans hlarge
      simpa using Real.log_le_log (Real.exp_pos 1) hE
    have hDecay : (Real.log x)^(-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_one]
      exact inv_le_one_of_one_le₀ hLog1
    have hP' := (hT x ((le_max_right _ _).trans hlarge)).trans
      (mul_le_of_le_one_right hC.le hDecay)
    linarith [hH0 X, Real.log_nonneg hX1, abs_nonneg c]

set_option maxHeartbeats 13000000 in
private theorem tail_error_bound {c x E M : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hBound : ∀ y ≥ 1, |primeError c y| ≤ E)
    (hx : 0 < x) (hLog : 16 ≤ Real.log x) (L U : ℕ)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hU : U ≤ ⌊x⌋₊)
    (hFirst : Real.log (x/(L : ℝ)) ≤ Real.sqrt (Real.log x) + Real.log 2)
    (hP : ∀ d ∈ Icc L U, |mobiusHarmonic (d : ℝ)| ≤ M) :
    |∑ d ∈ Ioc L U, (μ d : ℝ)/(d : ℝ) * primeError c (x/d)| ≤
      M * ((4*E+4) * Real.sqrt (Real.log x)) := by
  have hL0 : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  have hU0 : 0 < (U : ℝ) := by exact_mod_cast (show 0 < U from hL.trans hLU)
  have hUx : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hx.le)
  have hEnd1 : 1 ≤ x/(U : ℝ) := (one_le_div hU0).mpr hUx
  have hFirst1 : 1 ≤ x/(L : ℝ) := (one_le_div hL0).mpr ((Nat.cast_le.mpr hLU).trans hUx)
  have hEnd0 := Real.log_nonneg hEnd1
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hLast := hBound _ hEnd1
  have hStart := hBound _ hFirst1
  have hDrop : primeHarmonic (x/(L : ℝ)) - primeHarmonic (x/(U : ℝ)) ≤
      Real.log (x/(L : ℝ)) - Real.log (x/(U : ℝ)) + 2*E := by
    have h₁ := (abs_le.mp hStart).2
    have h₂ := (abs_le.mp hLast).1
    unfold primeError at h₁ h₂
    linarith
  have hs : 1 ≤ Real.sqrt (Real.log x) := (Real.le_sqrt (by norm_num) (by linarith)).mpr
    (by linarith)
  refine (B13HarmonicTail.harmonic_error_tail hL hLU hU hM hP).trans ?_
  apply mul_le_mul_of_nonneg_left _ hM
  have hEs : 4*E ≤ 4*E*Real.sqrt (Real.log x) :=
    le_mul_of_one_le_right (by positivity) hs
  nlinarith

set_option maxHeartbeats 13000000 in
private theorem head_error_bound {c x B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hx : 0 < x) (hxLog : 16 ≤ Real.log x) (L : ℕ) (hL : 1 ≤ L) (hLx : L ≤ ⌊x⌋₊)
    (hLog : ∀ d : ℕ, 1 ≤ d → d ≤ L → Real.sqrt (Real.log x) ≤ Real.log (x/(d : ℝ)))
    (hErr : ∀ d ∈ Ioc 0 L, |primeError c (x/(d : ℝ))| ≤
      C * (Real.log (x/(d : ℝ)))^(-B)) :
    |∑ d ∈ Ioc 0 L, (μ d : ℝ)/(d : ℝ) * primeError c (x/d)| ≤
      (2*C) * (Real.log x)^(1-B/2) := by
  have hLog0 : 0 < Real.log x := by linarith
  have hS : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hLog0
  have hLR : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  have hHarmonic : (∑ d ∈ Ioc 0 L, (d : ℝ)⁻¹) ≤ 2 * Real.log x := by
    have hFilt : Ioc 0 L = Icc 1 L := by ext d; simp; omega
    rw [hFilt, ← show (harmonic L : ℝ) = ∑ d ∈ Icc 1 L, (d : ℝ)⁻¹ by simp [harmonic_eq_sum_Icc]]
    have h := harmonic_le_one_add_log L
    have hl := Real.log_le_log hLR ((Nat.cast_le.mpr hLx).trans (Nat.floor_le hx.le))
    linarith
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Ioc 0 L, (d : ℝ)⁻¹ * (C * (Real.sqrt (Real.log x))^(-B)) := by
      apply sum_le_sum
      intro d hd
      have hdR : 0 < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
      rw [abs_mul, abs_div, abs_of_pos hdR]
      have hMu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      have hLeft : |(μ d : ℝ)| / (d : ℝ) ≤ (d : ℝ)⁻¹ := by
        simpa [one_div] using div_le_div_of_nonneg_right hMu hdR.le
      have hPow := Real.rpow_le_rpow_of_nonpos hS
        (hLog d (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2) (neg_nonpos.mpr hB.le)
      exact mul_le_mul hLeft ((hErr d hd).trans (mul_le_mul_of_nonneg_left hPow hC))
        (abs_nonneg _) (by positivity)
    _ ≤ (2 * Real.log x) * (C * (Real.sqrt (Real.log x))^(-B)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hHarmonic (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLog0.le, show (1/2 : ℝ) * -B = -B/2 by ring]
      rw [show (1 : ℝ) - B/2 = 1 + (-B/2) by ring, Real.rpow_add hLog0, Real.rpow_one]
      ring

private def Saved (s : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
  |mobiusHarmonic x| ≤ C * (Real.log x)^(-s)

set_option maxHeartbeats 13000000 in
private theorem improve_saving {c s : ℝ} (hs : 0 ≤ s)
    (hP : ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |primeError c x| ≤ C * (Real.log x)^(-B)) (hSaved : Saved s) : Saved (s+1/2) := by
  obtain ⟨D, hD, hInd⟩ := hSaved
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hInd
  obtain ⟨E, hE, hGlobal⟩ := error_bounded hP
  obtain ⟨C, hC, hDeep⟩ := hP (2*s+1) (by linarith)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hDeep
  let T := max 1 X₀
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hExp : Tendsto (fun x : ℝ => Real.exp (Real.sqrt (Real.log x))) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp Real.tendsto_log_atTop)
  let K := 2*C + (D*(2:ℝ)^s)*(4*E+4)
  refine ⟨2*K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 16,
    Real.tendsto_log_atTop.eventually_ge_atTop (2*|c|),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.log T),
    hExp.eventually (eventually_ge_atTop X), eventually_ge_atTop (2 : ℝ)]
    with x hx16 hxC hxT hxX hx2
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := by linarith
  let L := bootstrapCutoff x
  let U := ⌊x⌋₊
  have hc := bootstrap_cutoff_bounds hx0 hx16
  change 1 ≤ L ∧ L ≤ U ∧ Real.log x / 2 ≤ Real.log (L : ℝ) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ L → Real.sqrt (Real.log x) ≤ Real.log (x/(d : ℝ))) ∧
    Real.log (x/(L : ℝ)) ≤ Real.sqrt (Real.log x) + Real.log 2 at hc
  obtain ⟨hL, hLU, hlogL, hRatios, hFirst⟩ := hc
  have hBoundP (d : ℕ) (hd : d ∈ Icc L U) : |mobiusHarmonic (d : ℝ)| ≤
      (D*(2:ℝ)^s) * (Real.log x)^(-s) := by
    have hLd := (mem_Icc.mp hd).1
    have hL0 : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
    have hd0 : 0 < (d : ℝ) := hL0.trans_le (Nat.cast_le.mpr hLd)
    have hlogd := hlogL.trans (Real.log_le_log hL0 (Nat.cast_le.mpr hLd))
    have hdT := (Real.log_le_log_iff hT hd0).mp (show Real.log T ≤ Real.log (d : ℝ) by linarith)
    have hPow := Real.rpow_le_rpow_of_nonpos (show 0 < Real.log x/2 by positivity)
      hlogd (neg_nonpos.mpr hs)
    calc
      _ ≤ D * (Real.log (d : ℝ))^(-s) := hX₀ _ ((le_max_right _ _).trans hdT)
      _ ≤ D * (Real.log x/2)^(-s) := mul_le_mul_of_nonneg_left hPow hD.le
      _ = _ := by
        rw [Real.div_rpow hlog.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul]
        ring
  have hBoundE (d : ℕ) (hd : d ∈ Ioc 0 L) : |primeError c (x/(d : ℝ))| ≤
      C * (Real.log (x/(d : ℝ)))^(-(2*s+1)) := by
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
    apply hX
    refine hxX.trans ?_
    have h := Real.exp_le_exp.mpr (hRatios d (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2)
    simpa only [Real.exp_log (div_pos hx0 hd0)] using h
  have hHead := head_error_bound (B := 2*s+1) (by linarith) hC.le hx0 hx16 L hL hLU hRatios hBoundE
  rw [show 1-(2*s+1)/2 = 1/2-s by ring] at hHead
  have hTail := tail_error_bound hE.le (show 0 ≤ (D*(2:ℝ)^s)*(Real.log x)^(-s) by positivity)
    hGlobal hx0 hx16 L U hL hLU le_rfl hFirst hBoundP
  have hTail' : |∑ d ∈ Ioc L U, (μ d : ℝ)/(d : ℝ) * primeError c (x/d)| ≤
      ((D*(2:ℝ)^s)*(4*E+4)) * (Real.log x)^(1/2-s) := by
    convert hTail using 1
    rw [Real.sqrt_eq_rpow, show (1/2-s : ℝ) = -s+1/2 by ring, Real.rpow_add hlog]
    ring
  have hSum : |∑ d ∈ Ioc 0 U, (μ d : ℝ)/(d : ℝ) * primeError c (x/d)| ≤
      K * (Real.log x)^(1/2-s) := by
    rw [← sum_Ioc_consecutive _ (Nat.zero_le L) hLU]
    refine (abs_add_le _ _).trans ?_
    simpa only [K, add_mul] using add_le_add hHead hTail'
  have hlogc : 0 < Real.log x+c := by linarith [neg_abs_le c]
  have hMag := congrArg abs (mobiusHarmonic_primeError (show 1 ≤ x by linarith) c)
  rw [abs_mul, abs_of_pos hlogc, abs_neg] at hMag
  have hTwice : Real.log x * |mobiusHarmonic x| ≤ 2*K*(Real.log x)^(1/2-s) := by
    calc
      _ ≤ (2*(Real.log x+c)) * |mobiusHarmonic x| :=
        mul_le_mul_of_nonneg_right (by linarith [neg_abs_le c]) (abs_nonneg _)
      _ = 2*|(∑ d ∈ Ioc 0 U, (μ d : ℝ)/(d : ℝ) * primeError c (x/d))| := by
        rw [mul_assoc, hMag]
      _ ≤ _ := by linarith
  have hX := (le_div_iff₀ hlog).mpr (show |mobiusHarmonic x| * Real.log x ≤
      2*K*(Real.log x)^(1/2-s) by linarith)
  convert hX using 1
  rw [show 2*K*(Real.log x)^(1/2-s)/Real.log x =
      (2*K)*((Real.log x)^(1/2-s) / (Real.log x)^ (1:ℝ)) by rw [Real.rpow_one]; ring,
    ← Real.rpow_sub hlog]
  congr 2
  ring

 
set_option maxHeartbeats 13000000 in
theorem mobiusHarmonic_log_saving (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |mobiusHarmonic x| ≤ C * (Real.log x)^(-A) := by
  obtain ⟨c, hP⟩ := B13PrimeHarmonicSaving.primeError_log_saving
  have hn : ∀ k : ℕ, Saved ((k : ℝ)/2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨2, by norm_num, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simpa using mobiusHarmonic_abs_le_two hx
    | succ k ih =>
      have h := improve_saving (show 0 ≤ (k:ℝ)/2 by positivity) hP ih
      convert h using 1
      push_cast
      ring
  let k := ⌈2*A⌉₊
  obtain ⟨C, hC, h⟩ := hn k
  have hk := Nat.le_ceil (2*A)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hx1
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
    (show -((k : ℝ)/2) ≤ -A by linarith)) hC.le)

end
end B13MobiusHarmonicSaving
end

section
open Finset Filter ArithmeticFunction B13HarmonicPrimeError B13MobiusCoprimePrefix
open B13SmoothEulerBound B13MobiusHarmonicSaving OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

namespace B13CoprimeHarmonicSaving

noncomputable section

set_option maxHeartbeats 13000000 in
theorem small_division_floor : ∀ᶠ X : ℕ in atTop, ∀ b : ℕ,
    1 ≤ b → b ≤ ⌊(X : ℝ)^(1/2:ℝ)⌋₊ → (X : ℝ)^(1/3:ℝ) ≤ (X/b : ℕ) := by
  have hR : Tendsto (fun X : ℕ => (X : ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hR.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with X hX hX₁ b hb hB
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX₁
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from hb)
  have hBr : (b : ℝ) ≤ (X : ℝ)^(1/2:ℝ) := (Nat.le_floor_iff (by positivity)).mp hB
  have hDiv : (X : ℝ)^(1/2:ℝ) ≤ (X : ℝ)/(b : ℝ) := by
    rw [le_div_iff₀ hb0]
    calc
      _ ≤ (X : ℝ)^(1/2:ℝ)*(X : ℝ)^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hBr (by positivity)
      _ = _ := by rw [← Real.rpow_add (by linarith : 0 < (X : ℝ))]; norm_num
  have hBig : 2 * (X : ℝ)^(1/3:ℝ) ≤ (X : ℝ)^(1/2:ℝ) := by
    rw [show (1/2:ℝ) = 1/6+1/3 by norm_num, Real.rpow_add (by linarith : 0 < (X : ℝ))]
    exact mul_le_mul_of_nonneg_right hX (by positivity)
  have h := Nat.lt_floor_add_one ((X : ℝ)/(b : ℝ))
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
  have hOne := Real.one_le_rpow hXr (show (0:ℝ) ≤ 1/3 by norm_num)
  linarith

set_option maxHeartbeats 13000000 in
private theorem harmonic_smooth_uniform (K : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ N Y : ℕ, N ≠ 0 → (N : ℝ) ≤ (X : ℝ)^K →
      (∑ b ∈ Ioc 0 Y with smoothSupport N b, (b : ℝ)⁻¹) ≤
        (Real.exp (2*(1+(Real.log 2)⁻¹))*(K+1)^2) * (Real.log X)^2 := by
  have hT := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with X hLog hX N Y hN hNX
  change 1 ≤ Real.log (X : ℝ) at hLog
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hn0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have hLogN : Real.log (N : ℝ) ≤ K * Real.log (X : ℝ) := by
    have h := Real.log_le_log hn0 hNX
    rwa [Real.log_rpow hx0] at h
  refine (smooth_harmonic_bound hN).trans ?_
  calc
    _ ≤ Real.exp (2*(1+(Real.log 2)⁻¹))*((K+1)*Real.log (X:ℝ))^2 := by
      have h := pow_le_pow_left₀ (show 0 ≤ 1+Real.log (N:ℝ) by linarith [Real.log_nonneg hn1])
        (show 1+Real.log (N:ℝ) ≤ (K+1)*Real.log (X:ℝ) by linarith) 2
      exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = _ := by ring

 
set_option maxHeartbeats 13000000 in
theorem coprime_harmonic_log_saving {A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, N ≠ 0 → (N : ℝ) ≤ (X : ℝ)^K →
      |∑ d ∈ Ioc 0 X with d.Coprime N, (μ d : ℝ)/(d : ℝ)| ≤ C*(Real.log X)^(-A) := by
  obtain ⟨D, hD, hQ⟩ := mobiusHarmonic_log_saving (A+2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hQ
  have hPowT : Tendsto (fun X : ℕ => (X : ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hLogT := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCompare := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_rpow_le_rpow A (by norm_num : (0:ℝ) < 1/16))
  let C₀ := (Real.exp (2*(1+(Real.log 2)⁻¹))*(K+1)^2)
  let C₁ := D*(3:ℝ)^(A+2)
  refine ⟨C₀*C₁+2, by dsimp [C₀,C₁]; positivity, ?_⟩
  filter_upwards [small_division_floor, hPowT.eventually_ge_atTop T, hLogT.eventually_ge_atTop 1,
    harmonic_smooth_uniform K, smooth_rankin_eventually hK (by norm_num : (0:ℝ) < 1/16),
    hCompare, eventually_ge_atTop (1 : ℕ)] with X hDiv hXT hLog hSmooth hRank hCmp hX N hN hNX
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hlog : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog
  let L := ⌊(X : ℝ)^(1/2:ℝ)⌋₊
  have hLX : L ≤ X := by
    exact Nat.floor_le_of_le (by
      exact (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ X by exact_mod_cast hX)
        (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have hPoint (b : ℕ) (hb : 0 < b) (hbL : b ≤ L) :
      |mobiusHarmonic (X/b : ℕ)| ≤ C₁*(Real.log X)^(-(A+2)) := by
    have hBig := hDiv b hb hbL
    have hZ : T ≤ (X/b : ℕ) := hXT.trans hBig
    have hLogB : Real.log (X:ℝ)/3 ≤ Real.log ((X/b : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity : 0 < (X:ℝ)^(1/3:ℝ)) hBig
      rw [Real.log_rpow hx0] at h
      linarith
    have hPow := Real.rpow_le_rpow_of_nonpos (show (0:ℝ) < Real.log X/3 by positivity)
      hLogB (show -(A+2) ≤ 0 by linarith)
    calc
      _ ≤ D*(Real.log ((X/b : ℕ) : ℝ))^(-(A+2)) := hT _ hZ
      _ ≤ D*(Real.log (X:ℝ)/3)^(-(A+2)) := mul_le_mul_of_nonneg_left hPow hD.le
      _ = _ := by
        rw [Real.div_rpow hlog.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
          div_inv_eq_mul]
        unfold C₁
        ring
  rw [coprime_harmonic_prefix]
  simp_rw [← show ∀ b : ℕ, mobiusHarmonic (X/b : ℕ) = ∑ d ∈ Ioc 0 (X/b), (μ d : ℝ)/(d : ℝ) by
    intro b; simp [mobiusHarmonic]]
  let S := (Ioc 0 X).filter (smoothSupport N)
  change |∑ b ∈ S, (b : ℝ)⁻¹*mobiusHarmonic (X/b : ℕ)| ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun b => b ≤ L)]
  have hHead : |∑ b ∈ S with b ≤ L, (b : ℝ)⁻¹*mobiusHarmonic (X/b : ℕ)| ≤
      C₀*C₁*(Real.log X)^(-A) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ b ∈ S with b ≤ L, (b : ℝ)⁻¹ * (C₁*(Real.log X)^(-(A+2))) := by
        apply sum_le_sum
        intro b hb
        have hMem := (mem_filter.mp (mem_filter.mp hb).1).1
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_left (hPoint b (mem_Ioc.mp hMem).1 (mem_filter.mp hb).2)
          (by positivity)
      _ ≤ (C₀*(Real.log X)^2)*(C₁*(Real.log X)^(-(A+2))) := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by dsimp [C₁]; positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans
          (hSmooth N X hN hNX)
      _ = _ := by
        rw [← Real.rpow_two (Real.log X), mul_mul_mul_comm, ← Real.rpow_add hlog]
        congr 2
        ring
  have hTail : |∑ b ∈ S with ¬b ≤ L, (b : ℝ)⁻¹*mobiusHarmonic (X/b : ℕ)| ≤
      2*(Real.log X)^(-A) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ b ∈ S with ¬b ≤ L, 2*((X : ℝ)^(-(1/8:ℝ))*(b : ℝ)^(-(3/4:ℝ))) := by
        apply sum_le_sum
        intro b hb
        have hBX := mem_Ioc.mp ((mem_filter.mp (mem_filter.mp hb).1).1)
        have hb0 : (0:ℝ) < b := Nat.cast_pos.mpr hBX.1
        have hLocal : (1:ℝ) ≤ (X/b : ℕ) := by exact_mod_cast Nat.div_pos hBX.2 hBX.1
        have hLarge : (X:ℝ)^(1/2:ℝ) < b := Nat.lt_of_floor_lt (lt_of_not_ge (mem_filter.mp hb).2)
        have hPower := Real.rpow_le_rpow_of_nonpos (show (0:ℝ) < (X:ℝ)^(1/2:ℝ) by positivity)
          hLarge.le (by norm_num : -(1/4:ℝ) ≤ 0)
        rw [← Real.rpow_mul hx0.le] at hPower
        have h1 : (b : ℝ)⁻¹ ≤ (X : ℝ)^(-(1/8:ℝ)) *(b : ℝ)^(-(3/4:ℝ)) := by
          nth_rw 1 [← Real.rpow_one (b:ℝ)]
          rw [← Real.rpow_neg hb0.le,
            show -(1:ℝ) = -(1/4)+ -(3/4) by norm_num, Real.rpow_add hb0]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          convert hPower using 1
          norm_num
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)⁻¹)]
        calc
          _ ≤ (b:ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left (mobiusHarmonic_abs_le_two hLocal) (by positivity)
          _ ≤ _ := by linarith
      _ ≤ 2*((X : ℝ)^(-(1/8:ℝ))*(X : ℝ)^(1/16:ℝ)) := by
        simp_rw [← mul_assoc, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans
          (hRank N X hN hNX)
      _ ≤ _ := by
        rw [← Real.rpow_add hx0, show -(1/8:ℝ)+1/16= -(1/16) by norm_num,
          Real.rpow_neg hx0.le, Real.rpow_neg hlog.le]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hCmp) (by norm_num)
  exact (abs_add_le _ _).trans (by simpa only [add_mul] using add_le_add hHead hTail)

end
end B13CoprimeHarmonicSaving
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

namespace B13TotientMobiusConvolution

noncomputable section

private def restrictCoprime (N : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime N then f n else 0, by simp⟩

set_option maxHeartbeats 13000000 in
private theorem restrict_mul (N : ℕ) (f g : ArithmeticFunction ℝ) :
    restrictCoprime N (f*g) = restrictCoprime N f * restrictCoprime N g := by
  ext n
  change (if n.Coprime N then (f*g) n else 0) = (restrictCoprime N f*restrictCoprime N g) n
  simp only [ArithmeticFunction.mul_apply]
  split_ifs with hn
  · apply sum_congr rfl
    intro p hp
    have hpN : p.1.Coprime N ∧ p.2.Coprime N := Nat.coprime_mul_iff_left.mp
      ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm ▸ hn)
    change f p.1 * g p.2 = (if p.1.Coprime N then f p.1 else 0) *
      (if p.2.Coprime N then g p.2 else 0)
    rw [ite_eq_left hpN.1, ite_eq_left hpN.2]
  · symm
    apply sum_eq_zero
    intro p hp
    have hPair : ¬(p.1.Coprime N ∧ p.2.Coprime N) := by
      intro h
      exact hn ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ h.1.mul_left h.2)
    by_cases h₁ : p.1.Coprime N
    · have h₂ : ¬p.2.Coprime N := fun h₂ => hPair ⟨h₁,h₂⟩
      simp [restrictCoprime, h₂]
    · simp [restrictCoprime, h₁]

set_option maxHeartbeats 13000000 in
private theorem restrict_one (N : ℕ) : restrictCoprime N (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [restrictCoprime, ArithmeticFunction.one_apply, hn]

private def naturalWeight : ArithmeticFunction ℝ := ArithmeticFunction.id

private def totientWeight : ArithmeticFunction ℝ :=
  ⟨(fun n => (n.totient : ℝ)), by simp⟩

private def mobiusOverNatural (N : ℕ) : ArithmeticFunction ℝ :=
  restrictCoprime N ((μ : ArithmeticFunction ℝ).pdiv naturalWeight)

private def oneOverNatural (N : ℕ) : ArithmeticFunction ℝ :=
  restrictCoprime N ((ζ : ArithmeticFunction ℝ).pdiv naturalWeight)

private def mobiusOverTotient (N : ℕ) : ArithmeticFunction ℝ :=
  restrictCoprime N ((μ : ArithmeticFunction ℝ).pdiv totientWeight)

def correction (N : ℕ) : ArithmeticFunction ℝ := mobiusOverTotient N * oneOverNatural N

set_option maxHeartbeats 13000000 in
private theorem scale_convolution (f g : ArithmeticFunction ℝ) :
    (f*g).pdiv naturalWeight = f.pdiv naturalWeight * g.pdiv naturalWeight := by
  ext n
  simp only [pdiv_apply, ArithmeticFunction.mul_apply, sum_div]
  apply sum_congr rfl
  intro p hp
  change f p.1*g p.2 / (n : ℝ) = f p.1 / (p.1 : ℝ) * (g p.2 / (p.2 : ℝ))
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, div_mul_div_comm]

set_option maxHeartbeats 13000000 in
private theorem scale_one : (1 : ArithmeticFunction ℝ).pdiv naturalWeight = 1 := by
  ext n
  change (1 : ArithmeticFunction ℝ) n / (n : ℝ) = (1 : ArithmeticFunction ℝ) n
  by_cases hn : n = 1 <;> simp [hn]

set_option maxHeartbeats 13000000 in
private theorem inverse_pair (N : ℕ) : mobiusOverNatural N * oneOverNatural N = 1 := by
  unfold mobiusOverNatural oneOverNatural
  rw [← restrict_mul, ← scale_convolution, coe_moebius_mul_coe_zeta, scale_one, restrict_one]

set_option maxHeartbeats 13000000 in
theorem correction_convolution (N : ℕ) :
    mobiusOverNatural N * correction N = mobiusOverTotient N := by
  unfold correction
  calc
    _ = mobiusOverTotient N * (mobiusOverNatural N * oneOverNatural N) := by ac_rfl
    _ = _ := by rw [inverse_pair, mul_one]

 
set_option maxHeartbeats 13000000 in
theorem totient_harmonic_prefix (N X : ℕ) :
    (∑ d ∈ Ioc 0 X with d.Coprime N, (μ d : ℝ) / (d.totient : ℝ)) =
      ∑ h ∈ Ioc 0 X, correction N h *
        ∑ d ∈ Ioc 0 (X/h) with d.Coprime N, (μ d : ℝ) / (d : ℝ) := by
  have hTot (d : ℕ) : mobiusOverTotient N d = if d.Coprime N then (μ d : ℝ) / d.totient else 0 := rfl
  have hNat (d : ℕ) : mobiusOverNatural N d = if d.Coprime N then (μ d : ℝ) / d else 0 := rfl
  simp only [sum_filter, ← hTot, ← hNat, ← correction_convolution]
  rw [mul_comm (mobiusOverNatural N) (correction N), ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]

private def ratio : ArithmeticFunction ℝ :=
  ⟨(fun n => (μ n : ℝ) * ((n : ℝ) / (n.totient : ℝ))), by simp⟩

set_option maxHeartbeats 13000000 in
private theorem correction_via_ratio (N : ℕ) :
    correction N = restrictCoprime N ((ratio * ζ).pdiv naturalWeight) := by
  unfold correction mobiusOverTotient oneOverNatural
  rw [← restrict_mul, scale_convolution]
  congr 2
  ext n
  change (μ n : ℝ) / (n.totient : ℝ) = ((μ n : ℝ) * ((n : ℝ) / (n.totient : ℝ))) / (n : ℝ)
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hφ : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
    field_simp

set_option maxHeartbeats 13000000 in
private theorem ratio_prime_pow_succ_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ratio (p^(k+2)) = 0 := by
  change (μ (p^(k+2)) : ℝ) * (((p^(k+2) : ℕ) : ℝ) / ((p^(k+2)).totient : ℝ)) = 0
  rw [moebius_apply_prime_pow hp (by omega)]
  simp [show k+2 ≠ 1 by omega]

 
set_option maxHeartbeats 13000000 in
theorem correction_prime_pow {N p k : ℕ} (hp : p.Prime) (hN : ¬p ∣ N) :
    correction N (p^(k+1)) = -(1 / ((p : ℝ)^(k+1) * ((p : ℝ)-1))) := by
  rw [correction_via_ratio]
  have hcop : (p^(k+1)).Coprime N := (hp.coprime_iff_not_dvd.mpr hN).pow_left _
  change (if (p^(k+1)).Coprime N then _ else 0) = _
  rw [ite_eq_left hcop]
  change (ratio * ζ) (p^(k+1)) / (((p^(k+1) : ℕ) : ℝ)) = _
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hTail : (∑ i ∈ range k, ratio (p^(i+1+1))) = 0 :=
    sum_eq_zero (fun i _ => ratio_prime_pow_succ_succ hp i)
  rw [hTail]
  have hRatioOne : ratio 1 = 1 := by simp [ratio]
  have hRatioPrime : ratio p = -((p : ℝ)/((p : ℝ)-1)) := by
    change (μ p : ℝ) * ((p : ℝ) / (p.totient : ℝ)) = _
    rw [moebius_apply_prime hp, Int.cast_neg, Int.cast_one, neg_one_mul, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  simp only [pow_zero, zero_add, pow_one, hRatioOne, hRatioPrime, Nat.cast_pow]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  field_simp
  ring

set_option maxHeartbeats 13000000 in
private theorem restricted_multiplicative (N : ℕ) {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) : (restrictCoprime N f).IsMultiplicative := by
  refine ⟨by simp [restrictCoprime, hf.map_one], ?_⟩
  intro a b hab
  change (if (a*b).Coprime N then f (a*b) else 0) =
    (if a.Coprime N then f a else 0)*(if b.Coprime N then f b else 0)
  simp only [Nat.coprime_mul_iff_left, hf.map_mul_of_coprime hab]
  by_cases ha : a.Coprime N
  · by_cases hb : b.Coprime N
    · rw [ite_eq_left ⟨ha,hb⟩, ite_eq_left ha, ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb, mul_zero]
  · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha, zero_mul]

set_option maxHeartbeats 13000000 in
private theorem correction_mul (N : ℕ) : (correction N).IsMultiplicative := by
  have hn : naturalWeight.IsMultiplicative := isMultiplicative_id.natCast
  have hTot : totientWeight.IsMultiplicative := by
    refine ⟨by simp [totientWeight], ?_⟩
    intro a b hab
    change ((a*b).totient : ℝ) = (a.totient : ℝ)*(b.totient : ℝ)
    rw [Nat.totient_mul hab, Nat.cast_mul]
  exact (restricted_multiplicative N (isMultiplicative_moebius.intCast.pdiv hTot)).mul
    (restricted_multiplicative N (isMultiplicative_zeta.natCast.pdiv hn))

private def moment (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨(fun n => |correction N n| * (n : ℝ)^(1/4:ℝ)), by simp⟩

set_option maxHeartbeats 13000000 in
private theorem moment_mul (N : ℕ) : (moment N).IsMultiplicative := by
  refine ⟨by simp [moment, (correction_mul N).map_one], ?_⟩
  intro a b hab
  change |correction N (a*b)| * ((a*b : ℕ) : ℝ)^(1/4:ℝ) =
    (|correction N a| * (a:ℝ)^(1/4:ℝ)) * (|correction N b| * (b:ℝ)^(1/4:ℝ))
  rw [(correction_mul N).map_mul_of_coprime hab, abs_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), mul_mul_mul_comm]

set_option maxHeartbeats 13000000 in
private theorem moment_prime_power_le {N p i : ℕ} (hp : p.Prime) :
    moment N (p^(i+1)) ≤ 2*(p : ℝ)^(-(7/4 : ℝ))*((p : ℝ)^(-(3/4 : ℝ)))^i := by
  change |correction N (p^(i+1))| * ((p^(i+1):ℕ):ℝ)^(1/4:ℝ) ≤ _
  by_cases hN : p ∣ N
  · have hc : ¬(p^(i+1)).Coprime N := by
      intro hcp
      have hpD : p ∣ p^(i+1) := dvd_pow_self _ (by omega)
      exact (hp.coprime_iff_not_dvd.mp (hcp.coprime_dvd_left hpD)) hN
    rw [correction_via_ratio]
    change |if (p^(i+1)).Coprime N then _ else 0| * ((p^(i+1):ℕ):ℝ)^(1/4:ℝ) ≤ _
    rw [ite_eq_right hc, abs_zero, zero_mul]
    positivity
  · have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp1 : 0 < (p : ℝ)-1 := by linarith
    have hCoef : ((p : ℝ)-1)⁻¹ ≤ 2*(p:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hp1 hp0]
      linarith
    rw [correction_prime_pow hp hN, abs_neg, abs_of_nonneg (by positivity), Nat.cast_pow]
    have hEq : 1 / ((p:ℝ)^(i+1)*((p:ℝ)-1)) * ((p:ℝ)^(i+1))^(1/4:ℝ) =
        ((p:ℝ)-1)⁻¹ * ((p:ℝ)^(-(3/4:ℝ)))^(i+1) := by
      simp only [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      rw [one_div, mul_inv_rev, mul_assoc, ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
      congr 2
      ring
    rw [hEq, pow_succ', ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ (2*(p : ℝ)⁻¹)*(p : ℝ)^(-(3/4:ℝ)) := mul_le_mul_of_nonneg_right hCoef (by positivity)
      _ = _ := by
        rw [mul_assoc]
        nth_rw 1 [← Real.rpow_one (p:ℝ)]
        rw [← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
        norm_num

 
set_option maxHeartbeats 13000000 in
theorem correction_moment_uniform : ∃ C : ℝ, 0 < C ∧ ∀ N X : ℕ,
    (∑ d ∈ Ioc 0 X, |correction N d| * (d:ℝ)^(1/4:ℝ)) ≤ C := by
  let r := (2:ℝ)^(-(3/4:ℝ))
  let C₀ := 2*(1-r)⁻¹
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₀ : 0 < C₀ := mul_pos (by norm_num) (inv_pos.mpr (by linarith))
  let B := ∑' n : ℕ, (n:ℝ)^(-(7/4:ℝ))
  have hS : Summable (fun n : ℕ => (n:ℝ)^(-(7/4:ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨Real.exp (C₀*B), Real.exp_pos _, ?_⟩
  intro N X
  let F := moment N * (ζ : ArithmeticFunction ℝ)
  have hDiv (t : ℕ) : F t = ∑ d ∈ t.divisors, moment N d := coe_mul_zeta_apply
  change (∑ d ∈ Ioc 0 X, moment N d) ≤ _
  have hFact : (∑ d ∈ Ioc 0 X, moment N d) ≤ F X.factorial := by
    rw [hDiv]
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; dsimp [moment]; positivity)
    intro d hd
    obtain ⟨hd0, hdX⟩ := mem_Ioc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd0 hdX, Nat.factorial_ne_zero X⟩
  have hF : F.IsMultiplicative := (moment_mul N).mul isMultiplicative_zeta.natCast
  have hPrimes : F X.factorial ≤ Real.exp (C₀ * ∑ p ∈ X.factorial.primeFactors, (p:ℝ)^(-(7/4:ℝ))) := by
    rw [hF.multiplicative_factorization F (Nat.factorial_ne_zero X),
      Nat.prod_factorization_eq_prod_primeFactors, mul_sum, Real.exp_sum]
    refine prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
    · rw [hDiv]
      exact sum_nonneg (by intros; dsimp [moment]; positivity)
    · have hpP := Nat.prime_of_mem_primeFactors hp
      let k := X.factorial.factorization p
      let t := (p:ℝ)^(-(3/4:ℝ))
      have ht : t ≤ r := Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast hpP.two_le) (by norm_num)
      have ht1 : t < 1 := ht.trans_lt hr
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      have hGeom : (∑ i ∈ range k, t^i) ≤ (1-r)⁻¹ := by
        have h₁ : (∑ i ∈ range k, t^i) ≤ (1-t)⁻¹ := by
          rw [← one_div, le_div_iff₀ (by linarith : 0 < 1-t), geom_sum_mul_neg]
          linarith [pow_nonneg ht0 k]
        exact h₁.trans (inv_anti₀ (by linarith) (by linarith))
      rw [hDiv, Nat.sum_divisors_prime_pow hpP, sum_range_succ', pow_zero, (moment_mul N).map_one]
      have h := sum_le_sum (s := range k) (fun i _ => moment_prime_power_le (N := N) (i := i) hpP)
      rw [← mul_sum] at h
      have hMg : (∑ i ∈ range k, moment N (p^(i+1))) ≤ C₀*(p:ℝ)^(-(7/4:ℝ)) := by
        have hz := mul_le_mul_of_nonneg_left hGeom (show 0 ≤ 2*(p:ℝ)^(-(7/4:ℝ)) by positivity)
        unfold C₀
        linarith only [h, hz, show 2*(p:ℝ)^(-(7/4:ℝ))*(1-r)⁻¹ =
          (2*(1-r)⁻¹)*(p:ℝ)^(-(7/4:ℝ)) by ring]
      linarith [Real.add_one_le_exp (C₀*(p:ℝ)^(-(7/4:ℝ)))]
  exact hFact.trans (hPrimes.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ (by intros; positivity)) hC₀.le)))

end
end B13TotientMobiusConvolution
end

section
open Finset Filter ArithmeticFunction B13CoprimeHarmonicSaving B13TotientMobiusConvolution
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

namespace B13TotientHarmonicSaving

noncomputable section

private def prefixNatural (N X : ℕ) : ℝ := ∑ d ∈ Ioc 0 X with d.Coprime N, (μ d : ℝ)/(d : ℝ)

set_option maxHeartbeats 13000000 in
private theorem prefixNat_abs_bound (N X Y : ℕ) (hYX : Y ≤ X) :
    |prefixNatural N Y| ≤ 1 + Real.log X := by
  unfold prefixNatural
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Ioc 0 Y with d.Coprime N, (d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      have hPos : (0:ℝ) < d := Nat.cast_pos.mpr (mem_Ioc.mp (mem_filter.mp hd).1).1
      rw [abs_div, abs_of_pos hPos, ← one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := d))) hPos.le
    _ ≤ ∑ d ∈ Icc 1 X, (d : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,
        (mem_Ioc.mp (mem_filter.mp hd).1).2.trans hYX⟩
    _ = (harmonic X : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_le_one_add_log _

 
set_option maxHeartbeats 13000000 in
theorem coprime_totient_log_saving {A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, N ≠ 0 → (N : ℝ) ≤ (X : ℝ)^K →
      |∑ d ∈ Ioc 0 X with d.Coprime N, (μ d : ℝ)/(d.totient : ℝ)| ≤ C*(Real.log X)^(-A) := by
  obtain ⟨C, hC, hMoment⟩ := correction_moment_uniform
  obtain ⟨D, hD, hSave⟩ := coprime_harmonic_log_saving hA (show 0 ≤ 3*K by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hSave
  have hPowT : Tendsto (fun X : ℕ => (X : ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hLogT := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCompare := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_rpow_le_rpow (A+1) (by norm_num : (0:ℝ) < 1/8))
  let D₀ := D*(3:ℝ)^A
  refine ⟨C*D₀+2*C, by dsimp [D₀]; positivity, ?_⟩
  filter_upwards [small_division_floor, hPowT.eventually_ge_atTop (T : ℝ), hLogT.eventually_ge_atTop 1,
    hCompare, eventually_ge_atTop (1 : ℕ)] with X hDiv hXT hLog hCmp hX N hN hNX
  have hLog : 1 ≤ Real.log (X : ℝ) := hLog
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hlog : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog
  let L := ⌊(X : ℝ)^(1/2:ℝ)⌋₊
  have hPoint (b : ℕ) (hb : 0 < b) (hbL : b ≤ L) :
      |prefixNatural N (X/b)| ≤ D₀*(Real.log X)^(-A) := by
    have hBig := hDiv b hb hbL
    have hZ : T ≤ X/b := Nat.cast_le.mp (hXT.trans hBig)
    have hNX' : (N : ℝ) ≤ ((X/b : ℕ) : ℝ)^(3*K) := by
      refine hNX.trans ?_
      have h := Real.rpow_le_rpow (show 0 ≤ (X:ℝ)^(1/3:ℝ) by positivity) hBig
        (show 0 ≤ 3*K by positivity)
      rw [← Real.rpow_mul hx0.le, show (1/3:ℝ)*(3*K)=K by ring] at h
      exact h
    have hLogB : Real.log (X:ℝ)/3 ≤ Real.log ((X/b : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity : 0 < (X:ℝ)^(1/3:ℝ)) hBig
      rw [Real.log_rpow hx0] at h
      linarith
    have hPow := Real.rpow_le_rpow_of_nonpos (show (0:ℝ) < Real.log X/3 by positivity)
      hLogB (neg_nonpos.mpr hA.le)
    calc
      _ ≤ D*(Real.log ((X/b : ℕ) : ℝ))^(-A) := hT (X/b) hZ N hN hNX'
      _ ≤ D*(Real.log (X:ℝ)/3)^(-A) := mul_le_mul_of_nonneg_left hPow hD.le
      _ = _ := by
        rw [Real.div_rpow hlog.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
          div_inv_eq_mul]
        unfold D₀
        ring
  let S := Ioc 0 X
  let f (b : ℕ) := correction N b * prefixNatural N (X/b)
  rw [totient_harmonic_prefix]
  change |∑ b ∈ S, f b| ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun b => b ≤ L)]
  have hHead : |∑ b ∈ S with b ≤ L, f b| ≤ C*D₀*(Real.log X)^(-A) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ b ∈ S with b ≤ L,
          (|correction N b| * (b:ℝ)^(1/4:ℝ)) * (D₀*(Real.log X)^(-A)) := by
        apply sum_le_sum
        intro b hb
        have hb0 := (mem_Ioc.mp (mem_filter.mp hb).1).1
        have hb1 : (1 : ℝ) ≤ b := Nat.cast_le.mpr hb0
        unfold f
        rw [abs_mul]
        refine mul_le_mul ?_ (hPoint b hb0 (mem_filter.mp hb).2) (abs_nonneg _) (by positivity)
        exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hb1 (by norm_num))
      _ ≤ C*D₀*(Real.log X)^(-A) := by
        rw [← sum_mul, mul_assoc C D₀]
        apply mul_le_mul_of_nonneg_right _ (by dsimp [D₀]; positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans
          (hMoment N X)
  have hTail : |∑ b ∈ S with ¬b ≤ L, f b| ≤ 2*C*(Real.log X)^(-A) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ b ∈ S with ¬b ≤ L, (|correction N b| * (b:ℝ)^(1/4:ℝ)) *
          ((X:ℝ)^(-(1/8:ℝ)) * (2*Real.log X)) := by
        apply sum_le_sum
        intro b hb
        have hLarge : (X:ℝ)^(1/2:ℝ) < b := Nat.lt_of_floor_lt (lt_of_not_ge (mem_filter.mp hb).2)
        have hB : 1 ≤ (b:ℝ)^(1/4:ℝ) * (X:ℝ)^(-(1/8:ℝ)) := by
          have hPow := Real.rpow_le_rpow (show 0 ≤ (X:ℝ)^(1/2:ℝ) by positivity) hLarge.le
            (show (0:ℝ) ≤ 1/4 by norm_num)
          rw [← Real.rpow_mul hx0.le, show (1/2:ℝ)*(1/4)=1/8 by norm_num] at hPow
          rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact hPow
        have hF := (prefixNat_abs_bound N X (X/b) (Nat.div_le_self _ _)).trans
          (show 1+Real.log X ≤ 2*Real.log X by linarith)
        unfold f
        rw [abs_mul]
        have h := mul_le_mul (le_mul_of_one_le_right (abs_nonneg (correction N b)) hB)
          hF (abs_nonneg _) (by positivity)
        convert h using 1
        ring
      _ ≤ C * ((X:ℝ)^(-(1/8:ℝ)) * (2*Real.log X)) := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans
          (hMoment N X)
      _ ≤ _ := by
        have hI := inv_anti₀ (show 0 < (Real.log (X:ℝ))^(A+1) by positivity) hCmp
        rw [← Real.rpow_neg hx0.le, ← Real.rpow_neg hlog.le] at hI
        have h' := mul_le_mul_of_nonneg_right hI (show 0 ≤ 2*C*Real.log (X:ℝ) by positivity)
        have hEq : (Real.log (X:ℝ))^(-(A+1))*(2*C*Real.log X) = 2*C*(Real.log X)^(-A) := by
          rw [mul_comm, mul_assoc]
          nth_rw 1 [← Real.rpow_one (Real.log X)]
          rw [← Real.rpow_add hlog]
          congr 2
          ring
        rw [hEq] at h'
        simpa only [mul_left_comm, mul_assoc, mul_comm] using h'
  exact (abs_add_le _ _).trans (by simpa only [add_mul] using add_le_add hHead hTail)

 
set_option maxHeartbeats 13000000 in
theorem frozen_small_gcd_log_saving {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a g : ℕ,
      0 < a → a ≤ ⌊(n : ℝ)^(1/4:ℝ)⌋₊ → 0 < g → g ≤ ⌊(n : ℝ)^(1/32:ℝ)⌋₊ →
      |∑ q ∈ Ioc 0 (⌊(n : ℝ)^(1/16:ℝ)⌋₊/g) with q.Coprime (a*n),
        (μ q : ℝ)/(q.totient : ℝ)| ≤ C*(Real.log n)^(-A) := by
  obtain ⟨C, hC, hP⟩ := coprime_totient_log_saving hA (show (0:ℝ) ≤ 80 by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hP
  have hRate : Tendsto (fun n : ℕ => (n : ℝ)^(1/64:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).comp tendsto_natCast_atTop_atTop
  refine ⟨C*(64:ℝ)^A, by positivity, ?_⟩
  filter_upwards [hRate.eventually_ge_atTop (max 2 (X : ℝ)), eventually_ge_atTop (2 : ℕ)]
    with n hR hn a g ha haU hg hgU
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  let U := ⌊(n : ℝ)^(1/16:ℝ)⌋₊
  have hLower : (n : ℝ)^(1/64:ℝ) ≤ (U/g : ℕ) := by
    have hGr : (g : ℝ) ≤ (n : ℝ)^(1/32:ℝ) := (Nat.le_floor_iff (by positivity)).mp hgU
    have hDiv : (n : ℝ)^(1/32:ℝ) ≤ (n : ℝ)^(1/16:ℝ)/(g : ℝ) := by
      rw [le_div_iff₀ hg0]
      calc
        _ ≤ (n : ℝ)^(1/32:ℝ)*(n : ℝ)^(1/32:ℝ) := mul_le_mul_of_nonneg_left hGr (by positivity)
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    have hBig : 2*(n : ℝ)^(1/64:ℝ) ≤ (n : ℝ)^(1/32:ℝ) := by
      rw [show (1/32:ℝ)=1/64+1/64 by norm_num, Real.rpow_add hn0]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hR) (by positivity)
    have hFloor := Nat.lt_floor_add_one ((n : ℝ)^(1/16:ℝ)/(g : ℝ))
    rw [Nat.floor_div_natCast] at hFloor
    change (n : ℝ)^(1/16:ℝ)/(g : ℝ) < ((U/g : ℕ) : ℝ)+1 at hFloor
    linarith [(le_max_left _ _).trans hR]
  have hXA : X ≤ U/g := Nat.cast_le.mp (((le_max_right _ _).trans hR).trans hLower)
  have hN : ((a*n : ℕ) : ℝ) ≤ ((U/g : ℕ) : ℝ)^ (80 : ℝ) := by
    have hA' : (a : ℝ) ≤ (n : ℝ)^(1/4:ℝ) := (Nat.le_floor_iff (by positivity)).mp haU
    have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ)^(1/64:ℝ)) hLower (by norm_num : (0:ℝ) ≤ 80)
    rw [← Real.rpow_mul hn0.le, show (1/64:ℝ)*80=5/4 by norm_num] at hPow
    push_cast
    calc
      _ ≤ (n : ℝ)^(1/4:ℝ)*(n : ℝ) := mul_le_mul_of_nonneg_right hA' hn0.le
      _ = (n : ℝ)^(1/4:ℝ)*(n : ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ)^(5/4:ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      _ ≤ _ := hPow
  have hLog := Real.log_pos hn1
  have hLogLower : Real.log (n : ℝ)/64 ≤ Real.log ((U/g : ℕ) : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < (n : ℝ)^(1/64:ℝ)) hLower
    rw [Real.log_rpow hn0] at h
    linarith
  have hPow := Real.rpow_le_rpow_of_nonpos (show (0:ℝ) < Real.log n/64 by positivity)
    hLogLower (neg_nonpos.mpr hA.le)
  refine (hX _ hXA _ (mul_ne_zero ha.ne' (show n ≠ 0 by omega)) hN).trans ?_
  calc
    _ ≤ C*(Real.log (n : ℝ)/64)^(-A) := mul_le_mul_of_nonneg_left hPow hC.le
    _ = _ := by
      rw [Real.div_rpow hLog.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 64),
        div_inv_eq_mul]
      ring
end
end B13TotientHarmonicSaving
end

section
open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open B13DensityRightMean B13DivisorHarmonicEnvelope B13TotientHarmonicSaving
open scoped ArithmeticFunction.Moebius Classical

namespace B13PrimitiveMeanSaving

noncomputable section

def primitiveMean (n a U : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U with d.gcd n ∣ a ∧ (a/d.gcd n).Coprime (d/d.gcd n),
    (μ d : ℝ)/((d/d.gcd n).totient : ℝ)

private def totientPrefix (N X : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 X with q.Coprime N, (μ q : ℝ)/(q.totient : ℝ)

set_option maxHeartbeats 13000000 in
private theorem totientPrefix_crude (N X U : ℕ) (hX : X ≤ U) :
    |totientPrefix N X| ≤ (harmonic U : ℝ)^2 := by
  unfold totientPrefix
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 X with q.Coprime N, (1 : ℝ)/(q.totient : ℝ) := by
      apply sum_le_sum
      intro q _
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (q.totient : ℝ))]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := q))) (by positivity)
    _ ≤ (∑ q ∈ Icc 1 U, (1 : ℝ)/(q.totient : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (Icc_subset_Icc_right hX)) ?_
      intros
      positivity
    _ ≤ _ := sum_totient_reciprocal_le U

set_option maxHeartbeats 13000000 in
private theorem gcd_sort {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    (a.gcd n).divisors = n.divisors.filter (fun g => g ∣ a) := by
  ext g
  have hG := (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hn)).ne'
  constructor
  · intro hg
    have hd := (Nat.mem_divisors.mp hg).1
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans (Nat.gcd_dvd_right _ _), hn⟩,
      hd.trans (Nat.gcd_dvd_left _ _)⟩
  · intro hg
    obtain ⟨hgn, hga⟩ := mem_filter.mp hg
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hga (Nat.mem_divisors.mp hgn).1,hG⟩

set_option maxHeartbeats 13000000 in
private theorem swap_left_harmonic (n X : ℕ) (hn : n ≠ 0) (w : ℕ → ℝ) :
    (∑ a ∈ Ioc 0 X, ((a.divisors.card : ℝ)/(a:ℝ)) * ∑ g ∈ (a.gcd n).divisors, w g) =
      ∑ g ∈ n.divisors, w g * ∑ a ∈ Ioc 0 X with g ∣ a, (a.divisors.card : ℝ)/(a:ℝ) := by
  simp_rw [gcd_sort hn, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro a _
  by_cases h : g ∣ a <;> simp [h, mul_comm]

 
set_option maxHeartbeats 13000000 in
theorem primitive_mean_weighted_saving {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ a ∈ Ioc 0 ⌊(n:ℝ)^(1/4:ℝ)⌋₊,
        ((a.divisors.card : ℝ)/(a:ℝ)) * |primitiveMean n a ⌊(n:ℝ)^(1/16:ℝ)⌋₊|) ≤
        C*(Real.log n)^(-A) := by
  obtain ⟨D, hD, hSmall⟩ := frozen_small_gcd_log_saving (A := A+6) (by linarith)
  obtain ⟨E, hE, hDiv⟩ := divisor_harmonic_total
  let C := 4*D*E+16
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hLogT := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCompare := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_rpow_le_rpow (A+4) (by norm_num : (0:ℝ) < 1/256))
  filter_upwards [hSmall, hDiv, divisor_harmonic_tail, hLogT.eventually_ge_atTop 1,
    hCompare, eventually_ge_atTop (1 : ℕ)] with n hSmallN hDivN hTail hnLog hCmp hn
  change 1 ≤ Real.log (n:ℝ) at hnLog
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hnLog
  have hN : n ≠ 0 := by omega
  let X := ⌊(n:ℝ)^(1/4:ℝ)⌋₊
  let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
  let H := ⌊(n:ℝ)^(1/32:ℝ)⌋₊
  let L := Real.log (n:ℝ)
  let w (g : ℕ) := if g ≤ H then D*L^(-(A+6)) else (2*L)^2
  have hCut (s : ℝ) (hs : s ≤ 1) : ⌊(n:ℝ)^s⌋₊ ≤ n :=
    Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs).trans_eq (Real.rpow_one _))
  have hHarm (Y : ℕ) (hY : Y ≤ n) : (harmonic Y:ℝ)^2 ≤ (2*L)^2 :=
    pow_le_pow_left₀ (harmonic_real_nonneg _) (harmonic_le_twice_log hY hnLog) 2
  have hw (g : ℕ) : 0 ≤ w g := by dsimp [w]; split <;> positivity
  have hpoint {a g : ℕ} (ha : a ∈ Ioc 0 X) (hg : g ∈ (a.gcd n).divisors) :
      |totientPrefix (a*n) (U/g)| ≤ w g := by
    by_cases hLow : g ≤ H
    · rw [show w g = D*L^(-(A+6)) from ite_eq_left hLow]
      have h := hSmallN a g (mem_Ioc.mp ha).1 (mem_Ioc.mp ha).2 (Nat.pos_of_mem_divisors hg) hLow
      have hI : Ioc 0 (U/g) = Icc 1 (U/g) := by ext q; simp; omega
      change |∑ q ∈ Ioc 0 (U/g) with q.Coprime (a*n), (μ q : ℝ)/(q.totient : ℝ)| ≤ D*L^(-(A+6)) at h
      rw [hI] at h
      exact h
    · rw [show w g = (2*L)^2 from ite_eq_right hLow]
      exact (totientPrefix_crude _ _ _ (Nat.div_le_self _ _)).trans (hHarm U (hCut _ (by norm_num)))
  have hSumW : (∑ g ∈ n.divisors, w g * ((g.divisors.card : ℝ)/(g:ℝ))) ≤
      D*L^(-(A+6))*(E*L^4) + (2*L)^2*(n:ℝ)^(-(1/256:ℝ)) := by
    rw [← sum_filter_add_sum_filter_not n.divisors (fun g => g ≤ H)]
    refine add_le_add ?_ ?_
    · rw [show (∑ g ∈ n.divisors with g ≤ H, w g * ((g.divisors.card : ℝ)/(g:ℝ))) =
          D*L^(-(A+6)) * ∑ g ∈ n.divisors with g ≤ H, (g.divisors.card : ℝ)/(g:ℝ) by
          rw [mul_sum]; apply sum_congr rfl; intro g hg; simp [w,(mem_filter.mp hg).2]]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans hDivN
    · rw [show (∑ g ∈ n.divisors with ¬g ≤ H, w g * ((g.divisors.card : ℝ)/(g:ℝ))) =
          (2*L)^2 * ∑ g ∈ n.divisors with H < g, (g.divisors.card : ℝ)/(g:ℝ) by
          rw [mul_sum]; simp [not_le]; apply sum_congr rfl; intro g hg
          have h := (mem_filter.mp hg).2
          simp [w, not_le_of_gt h]]
      exact mul_le_mul_of_nonneg_left hTail (by positivity)
  have hBound : (∑ a ∈ Ioc 0 X,
      ((a.divisors.card : ℝ)/(a:ℝ)) * |primitiveMean n a U|) ≤
        (∑ g ∈ n.divisors, w g * ((g.divisors.card : ℝ)/(g:ℝ))) * (2*L)^2 := by
    calc
      _ ≤ ∑ a ∈ Ioc 0 X, ((a.divisors.card : ℝ)/(a:ℝ)) * ∑ g ∈ (a.gcd n).divisors, w g := by
        apply sum_le_sum
        intro a ha
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [primitiveMean, right_mean_eq n a U (Nat.pos_of_ne_zero hN)]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        apply sum_le_sum
        intro g hg
        rw [abs_mul]
        have hmu : |(μ g : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := g))
        exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans (hpoint ha hg)
      _ = ∑ g ∈ n.divisors, w g * ∑ a ∈ Ioc 0 X with g ∣ a, (a.divisors.card : ℝ)/(a:ℝ) :=
        swap_left_harmonic n X hN w
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro g hg
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hw g)
        refine (left_divisor_harmonic_multiple (Nat.pos_of_mem_divisors hg)).trans ?_
        exact mul_le_mul_of_nonneg_left (hHarm X (hCut _ (by norm_num))) (by positivity)
  have hSmallEq : (D*L^(-(A+6))*(E*L^4)) * (2*L)^2 = (4*D*E)*L^(-A) := by
    have hpow : L^(-(A+6))*L^4*L^2 = L^(-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlog, ← Real.rpow_natCast, ← Real.rpow_add hlog]
      congr 2
      push_cast
      ring
    calc
      _ = (4*D*E)*(L^(-(A+6))*L^4*L^2) := by ring
      _ = _ := by rw [hpow]
  have hBigBound : ((2*L)^2*(n:ℝ)^(-(1/256:ℝ))) * (2*L)^2 ≤ 16*L^(-A) := by
    have hI := inv_anti₀ (show 0 < L^(A+4) by dsimp [L]; positivity) hCmp
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_neg hlog.le] at hI
    have hpow : L^(-(A+4))*L^4 = L^(-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlog]
      congr 2
      push_cast
      ring
    calc
      _ = 16*((n:ℝ)^(-(1/256:ℝ))*L^4) := by ring
      _ ≤ 16*(L^(-(A+4))*L^4) := by gcongr
      _ = _ := by rw [hpow]
  refine hBound.trans ((mul_le_mul_of_nonneg_right hSumW (by positivity)).trans ?_)
  rw [add_mul, hSmallEq]
  simpa only [C, add_mul] using add_le_add le_rfl hBigBound

end
end B13PrimitiveMeanSaving
end

section
open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport B13ResonantMobiusSwitch B13OriginalUpperPrefix
open B13ResonantAnalyticClosure B13MiddleQuadratureScale
open B13DensityExactBox B13DensityPrimeClass B13PrimitiveMeanSaving B13DivisorHarmonicEnvelope
open scoped Classical ArithmeticFunction.Moebius

namespace B13UpperDensitySaving

noncomputable section

set_option maxHeartbeats 13000000 in
private theorem noneligible_prime_count_eq_zero {a d n L U : ℕ} (hd : 0 < d)
    (hIneligible : ¬(d.gcd n ∣ a ∧ (a/d.gcd n).Coprime (d/d.gcd n)))
    (hRange : ∀ p ∈ Ioc L U, d < p ∧ a*p ≤ n) : conditionalPrimeCount a d n L U = 0 := by
  unfold conditionalPrimeCount
  apply sum_eq_zero
  intro p hp
  obtain ⟨hpI, hpP, hpD⟩ := mem_filter.mp hp
  have h := (B13DensityFinite.divisor_prime_class hd hpP (hRange p hpI).1 (hRange p hpI).2).mp hpD
  exact False.elim (hIneligible ⟨h.1, h.2.1⟩)

set_option maxHeartbeats 13000000 in
private theorem all_prime_window_error {n a d L U : ℕ}
    (hL : L = trim n/a) (hU : U = (n-trim n-1)/a) (hU1 : 1 ≤ U)
    (hRange : ∀ p ∈ Ioc L U, cutoffU n < p) :
    |allPrimeWindow n a d - conditionalPrimeCount a d n L U| ≤
      2*Real.sqrt (U:ℝ)*Real.log (U:ℝ) := by
  let S := (Ioc L U).filter (fun p => d ∣ n-a*p)
  have hEq : allPrimeWindow n a d = ∑ p ∈ S, vonMangoldt p := by
    unfold allPrimeWindow
    rw [← hL, ← hU]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hRange p h.1,h.2⟩⟩
  have hPrime : conditionalPrimeCount a d n L U = ∑ p ∈ S with p.Prime, vonMangoldt p := by
    unfold conditionalPrimeCount
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [S, mem_filter]
    constructor
    · exact fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩
    · exact fun h => ⟨h.1.1,h.2,h.1.2⟩
  rw [hEq, hPrime, ← sum_filter_add_sum_filter_not S Nat.Prime, add_sub_cancel_left]
  rw [abs_of_nonneg (sum_nonneg (by intros; positivity))]
  apply le_trans _ (Chebyshev.psi_sub_theta_le (Nat.cast_le.mpr hU1))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro p hp
  obtain ⟨hpS, hpP⟩ := mem_filter.mp hp
  have hpI := mem_Ioc.mp (mem_filter.mp hpS).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt hpI.1,hpI.2⟩,hpP⟩

set_option maxHeartbeats 13000000 in
private theorem sharp_mobius_norm_le_divisors {a U : ℕ} (ha : a ≠ 0) :
    ‖mobiusPrefix a U‖ ≤ (a.divisors.card : ℝ) := by
  unfold mobiusPrefix
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 U with d ∣ a, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      exact_mod_cast (abs_moebius_le_one (n := d))
    _ ≤ ∑ d ∈ a.divisors, (1:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,ha⟩
    _ = _ := by simp

set_option maxHeartbeats 13000000 in
private theorem right_prime_harmonic_norm {n : ℕ} (hL : 1 ≤ Real.log (n:ℝ)) :
    ‖primeHarmonicRight n‖ ≤ 2*(Real.log (n:ℝ))^2 := by
  unfold primeHarmonicRight
  refine (norm_sum_le _ _).trans ?_
  have hSubset : selectedPrimes n ⊆ Icc 1 n := by
    unfold selectedPrimes
    intro b hb
    obtain ⟨hbI, hbP, hbn⟩ := mem_filter.mp hb
    have hUpper := (mem_Ioc.mp hbI).2
    have hn1 : (1:ℝ) ≤ n := by
      by_contra! h
      have hn' : n < 1 := by exact_mod_cast h
      have hn0 : n = 0 := by omega
      simp [hn0] at hL
      linarith
    have hN : rootCut n ≤ n := by
      unfold rootCut
      exact Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
    exact mem_Icc.mpr ⟨hbP.pos,hUpper.trans hN⟩
  calc
    _ ≤ ∑ b ∈ selectedPrimes n, Real.log (n:ℝ)/(b:ℝ) := by
      apply sum_le_sum
      intro b hb
      have ⟨hb0,hbn⟩ := mem_Icc.mp (hSubset hb)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr hb0) (Nat.cast_le.mpr hbn))) (by positivity)
    _ ≤ ∑ b ∈ Icc 1 n, Real.log (n:ℝ)/(b:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSubset (by intros; positivity)
    _ = Real.log (n:ℝ)*(harmonic n:ℝ) := by
      simp only [div_eq_mul_inv, ← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := by
      have h := harmonic_le_twice_log (le_refl n) hL
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ Real.log (n:ℝ) by linarith)]

private def weightedPrimeWindow (n a : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (cutoffU n), (μ d : ℝ) * allPrimeWindow n a d

set_option maxHeartbeats 13000000 in
private theorem weighted_window_at_fixed_a {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 0 < a → a ≤ lowCut n →
      |weightedPrimeWindow n a| ≤ ((n:ℝ)/(a:ℝ)) *
        (|primitiveMean n a (cutoffU n)|+C*(a.divisors.card:ℝ)*(Real.log (n:ℝ))^(-B)) +
        4*(cutoffU n:ℝ)*Real.sqrt ((n:ℝ)/(a:ℝ))*Real.log (n:ℝ) := by
  obtain ⟨C, hC, hFix⟩ := fixed_left_error hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hFix,B13DensityBV.fixed_left_lower_endpoint,eventually_trim_ordered,
    eventually_ge_atTop (1:ℕ)] with n hFixN hLower hTrim hn a ha haX
  let L := trim n/a
  let U := (n-trim n-1)/a
  let D := cutoffU n
  let W := Icc 1 D
  let S := W.filter (fun d => d.gcd n ∣ a ∧ (a/d.gcd n).Coprime (d/d.gcd n))
  let R := 2*Real.sqrt (U:ℝ)*Real.log (U:ℝ)
  have hL : (n:ℝ)^(1/2:ℝ) ≤ (L:ℝ) := hLower a ha haX
  have hLU : L ≤ U := Nat.div_le_div_right (by omega)
  have hn1 : (1:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hL1 : 1 ≤ L := by exact_mod_cast (Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/2)).trans hL
  have hU1 := hL1.trans hLU
  have hR : 0 ≤ R := mul_nonneg (by positivity) (Real.log_nonneg (Nat.cast_le.mpr hU1))
  have hRange (p : ℕ) (hp : p ∈ Ioc L U) : D < p ∧ a*p ≤ n := by
    obtain ⟨hpL,hpU⟩ := mem_Ioc.mp hp
    have hr : (n:ℝ)^(1/16:ℝ) ≤ (n:ℝ)^(1/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hPD : D < p := (Nat.floor_lt (by positivity)).mpr (hr.trans_lt (hL.trans_lt (Nat.cast_lt.mpr hpL)))
    have hpE := (Nat.le_div_iff_mul_le ha).mp hpU
    exact ⟨hPD,by rw [mul_comm]; exact hpE.trans (by omega)⟩
  have hO : (U:ℝ) ≤ (n:ℝ)/(a:ℝ) := by
    calc
      _ ≤ ((n-trim n-1:ℕ):ℝ)/(a:ℝ) := Nat.cast_div_le
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  have hUn : U ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hRangeD {d : ℕ} (hd : d ∈ W) (p : ℕ) (hp : p ∈ Ioc L U) : d < p ∧ a*p ≤ n :=
    ⟨(mem_Icc.mp hd).2.trans_lt (hRange p hp).1,(hRange p hp).2⟩
  have hEqPrime : (∑ d ∈ W, (μ d : ℝ)*conditionalPrimeCount a d n L U) =
      ∑ d ∈ S, (μ d : ℝ)*conditionalPrimeCount a d n L U := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hmiss
    have hNo : ¬(d.gcd n ∣ a ∧ (a/d.gcd n).Coprime (d/d.gcd n)) :=
      fun h => hmiss (mem_filter.mpr ⟨hd,h⟩)
    rw [noneligible_prime_count_eq_zero (mem_Icc.mp hd).1 hNo (hRangeD hd), mul_zero]
  have hPower : |weightedPrimeWindow n a - (∑ d ∈ S, (μ d : ℝ)*conditionalPrimeCount a d n L U)| ≤
      (D:ℝ)*R := by
    rw [← hEqPrime, weightedPrimeWindow, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ W, R := by
        apply sum_le_sum
        intro d _
        rw [← mul_sub, abs_mul]
        have hMu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) hMu).trans
          (all_prime_window_error rfl rfl hU1 (fun p hp => (hRange p hp).1))
      _ = _ := by simp [W, sum_const, nsmul_eq_mul]
  have hBV := hFixN a L U ha.ne' hL hLU hU1 hRange
  change |∑ d ∈ S, (μ d : ℝ)*(conditionalPrimeCount a d n L U - ((U:ℝ)-L)/((d/d.gcd n).totient:ℝ))| ≤
    C*(a.divisors.card:ℝ)*(U:ℝ)*(Real.log (n:ℝ))^(-B)+(D:ℝ)*R at hBV
  have hBV' : |(∑ d ∈ S, (μ d : ℝ)*conditionalPrimeCount a d n L U) -
      ((U:ℝ)-L)*primitiveMean n a D| ≤ C*(a.divisors.card:ℝ)*(U:ℝ)*(Real.log (n:ℝ))^(-B)+(D:ℝ)*R := by
    rw [primitiveMean, mul_sum, ← sum_sub_distrib]
    convert hBV using 2
    apply sum_congr rfl
    intro d _
    ring
  have hErr := (abs_sub_le (weightedPrimeWindow n a) (∑ d ∈ S, (μ d : ℝ)*conditionalPrimeCount a d n L U)
      (((U:ℝ)-L)*primitiveMean n a D)).trans (add_le_add hPower hBV')
  have hLen : 0 ≤ (U:ℝ)-L := sub_nonneg.mpr (Nat.cast_le.mpr hLU)
  have hLenN : (U:ℝ)-L ≤ (n:ℝ)/(a:ℝ) := (sub_le_self _ (Nat.cast_nonneg _)).trans hO
  have hR' : R ≤ 2*Real.sqrt ((n:ℝ)/(a:ℝ))*Real.log (n:ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hO) (by norm_num))
      (Real.log_le_log (Nat.cast_pos.mpr hU1) (Nat.cast_le.mpr hUn))
      (Real.log_nonneg (Nat.cast_le.mpr hU1)) (by positivity)
  have hBVscale : C*(a.divisors.card:ℝ)*(U:ℝ)*(Real.log (n:ℝ))^(-B) ≤
      ((n:ℝ)/(a:ℝ))*(C*(a.divisors.card:ℝ)*(Real.log (n:ℝ))^(-B)) := by
    have h := mul_le_mul_of_nonneg_right hO (show 0 ≤ C*(a.divisors.card:ℝ)*(Real.log (n:ℝ))^(-B) by positivity)
    convert h using 1
    ring
  have hMain : |((U:ℝ)-L)*primitiveMean n a D| ≤
      ((n:ℝ)/(a:ℝ)) * |primitiveMean n a D| := by
    rw [abs_mul, abs_of_nonneg hLen]
    exact mul_le_mul_of_nonneg_right hLenN (abs_nonneg _)
  have hTriangle : |weightedPrimeWindow n a| ≤
      |weightedPrimeWindow n a - ((U:ℝ)-L)*primitiveMean n a D| +
      |((U:ℝ)-L)*primitiveMean n a D| := by
    simpa only [sub_add_cancel] using
      abs_add_le (weightedPrimeWindow n a-((U:ℝ)-L)*primitiveMean n a D) (((U:ℝ)-L)*primitiveMean n a D)
  have hFull := hTriangle.trans (add_le_add hErr hMain)
  have hPow' := mul_le_mul_of_nonneg_left hR' (show 0 ≤ (D:ℝ) by positivity)
  rw [mul_add]
  exact hFull.trans (by linarith [hBVscale,hPow'])

set_option maxHeartbeats 13000000 in
private theorem power_envelope {n : ℕ} (hn : 1 ≤ n) :
    (∑ a ∈ Ioc 0 (lowCut n), (a.divisors.card:ℝ)*Real.sqrt ((n:ℝ)/(a:ℝ))) ≤ (n:ℝ)^(7/8:ℝ) := by
  let X := lowCut n
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hX : (X:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ a ∈ Ioc 0 X, Real.sqrt (n:ℝ)*Real.sqrt (X:ℝ) := by
      apply sum_le_sum
      intro a ha
      have ha0 : (0:ℝ) < a := Nat.cast_pos.mpr (mem_Ioc.mp ha).1
      have haX : (a:ℝ) ≤ X := Nat.cast_le.mpr (mem_Ioc.mp ha).2
      have hCard : (a.divisors.card:ℝ) ≤ a := Nat.cast_le.mpr (Nat.card_divisors_le_self a)
      refine (mul_le_mul_of_nonneg_right hCard (Real.sqrt_nonneg _)).trans ?_
      calc
        _ = Real.sqrt ((a:ℝ)^2)*Real.sqrt ((n:ℝ)/(a:ℝ)) := by rw [Real.sqrt_sq ha0.le]
        _ = Real.sqrt ((a:ℝ)^2*((n:ℝ)/(a:ℝ))) := (Real.sqrt_mul (sq_nonneg (a:ℝ)) _).symm
        _ = Real.sqrt ((n:ℝ)*(a:ℝ)) := by congr 1; field_simp
        _ = Real.sqrt (n:ℝ)*Real.sqrt (a:ℝ) := Real.sqrt_mul hn0.le _
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt haX) (Real.sqrt_nonneg _)
    _ = (X:ℝ)*(Real.sqrt (n:ℝ)*Real.sqrt (X:ℝ)) := by simp [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ)^(1/4:ℝ)*(Real.sqrt (n:ℝ)*Real.sqrt ((n:ℝ)^(1/4:ℝ))) :=
      mul_le_mul hX (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX) (Real.sqrt_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le,
        ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 2
      norm_num

 
set_option maxHeartbeats 13000000 in
theorem upperConditional_log_saving : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ‖upperConditional n (lowCoefficients n)‖ ≤ K*(n:ℝ)*(Real.log (n:ℝ))^(-2:ℝ) := by
  obtain ⟨C, hC, hFixed⟩ := weighted_window_at_fixed_a (B := 8) (by norm_num)
  obtain ⟨D, hD, hMean⟩ := primitive_mean_weighted_saving (A := 4) (by norm_num)
  let E := D+16*C
  refine ⟨2*E+8,by dsimp [E]; positivity,?_⟩
  have hLogT := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCompare := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_rpow_le_rpow 5 (by norm_num : (0:ℝ) < 1/16))
  filter_upwards [hFixed,hMean,eventually_trim_ordered,hLogT.eventually_ge_atTop 1,hCompare,
    eventually_ge_atTop (1:ℕ)] with n hFixedN hMeanN hTrim hLog hCmp hn
  change 1 ≤ Real.log (n:ℝ) at hLog
  have hlog : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hLog
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ) ≤ n := Nat.cast_le.mpr hn
  let X := lowCut n
  let U := cutoffU n
  let l := Real.log (n:ℝ)
  let S := Ioc U X
  let M (a : ℕ) := primitiveMean n a U
  have hU : 1 ≤ U := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hXn : X ≤ n := Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn1
    (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hXH : (harmonic X:ℝ)^4 ≤ (2*l)^4 :=
    pow_le_pow_left₀ (harmonic_real_nonneg _) (harmonic_le_twice_log hXn hLog) 4
  have hM' : (∑ a ∈ S, ((a.divisors.card:ℝ)/(a:ℝ))*|M a|) ≤ D*l^(-4:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (fun a ha => mem_Ioc.mpr ⟨
      (Nat.zero_le U).trans_lt (mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2⟩) (by intros; positivity)).trans hMeanN
  have hSq : (∑ a ∈ S, (a.divisors.card:ℝ)^2/(a:ℝ)) ≤ (2*l)^4 := by
    refine (sum_le_sum_of_subset_of_nonneg (fun a ha => mem_Ioc.mpr ⟨
      (Nat.zero_le U).trans_lt (mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2⟩) (by intros; positivity)).trans ?_
    exact (divisor_square_harmonic X).trans hXH
  have hPow : (∑ a ∈ S, (a.divisors.card:ℝ)*Real.sqrt ((n:ℝ)/(a:ℝ))) ≤ (n:ℝ)^(7/8:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (fun a ha => mem_Ioc.mpr ⟨
      (Nat.zero_le U).trans_lt (mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2⟩) (by intros; positivity)).trans
      (power_envelope hn)
  have hSumReal (a : ℕ) : (∑ d ∈ Icc 1 (cutoffU n), (μ d:ℂ)*(allPrimeWindow n a d:ℂ)) =
      ((weightedPrimeWindow n a):ℂ) := by
    simp [weightedPrimeWindow, Complex.ofReal_sum]
  rw [upperConditional_exact_box n hU (by omega), norm_mul, norm_neg]
  simp_rw [hSumReal]
  have hNorm : ‖∑ a ∈ S, mobiusPrefix a U*(weightedPrimeWindow n a:ℂ)‖ ≤
      E*(n:ℝ)*l^(-4:ℝ)+4*(n:ℝ)^(15/16:ℝ)*l := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a ∈ S, (a.divisors.card:ℝ)*(((n:ℝ)/(a:ℝ)) *
          (|M a|+C*(a.divisors.card:ℝ)*l^(-8:ℝ)) +
          4*(U:ℝ)*Real.sqrt ((n:ℝ)/(a:ℝ))*l) := by
        apply sum_le_sum
        intro a ha
        have ha0 : 0 < a := (Nat.zero_le U).trans_lt (mem_Ioc.mp ha).1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (sharp_mobius_norm_le_divisors ha0.ne')
          (hFixedN a ha0 (mem_Ioc.mp ha).2) (abs_nonneg _) (by positivity)
      _ = (n:ℝ)*(∑ a ∈ S, ((a.divisors.card:ℝ)/(a:ℝ))*|M a|) +
          ((n:ℝ)*C*l^(-8:ℝ))*(∑ a ∈ S, (a.divisors.card:ℝ)^2/(a:ℝ)) +
          (4*(U:ℝ)*l)*(∑ a ∈ S, (a.divisors.card:ℝ)*Real.sqrt ((n:ℝ)/(a:ℝ))) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro a _
        ring
      _ ≤ (n:ℝ)*(D*l^(-4:ℝ)) + ((n:ℝ)*C*l^(-8:ℝ))*((2*l)^4) +
          (4*(U:ℝ)*l)*(n:ℝ)^(7/8:ℝ) :=
        show _ from add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hSq (by positivity)))
          (mul_le_mul_of_nonneg_left hPow (by dsimp [l]; positivity))
      _ ≤ _ := by
        have hUcl : (U:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
        have hTail : (4*(U:ℝ)*l)*(n:ℝ)^(7/8:ℝ) ≤ 4*(n:ℝ)^(15/16:ℝ)*l := by
          calc
            _ ≤ (4*(n:ℝ)^(1/16:ℝ)*l)*(n:ℝ)^(7/8:ℝ) := by gcongr
            _ = 4*((n:ℝ)^(1/16:ℝ)*(n:ℝ)^(7/8:ℝ))*l := by ring
            _ = _ := by rw [← Real.rpow_add hn0]; norm_num
        have hExp : l^(-8:ℝ)*l^4 = l^(-4:ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hlog]
          norm_num <;> rfl
        have hE : (n:ℝ)*(D*l^(-4:ℝ)) + ((n:ℝ)*C*l^(-8:ℝ))*((2*l)^4) = E*(n:ℝ)*l^(-4:ℝ) := by
          unfold E
          rw [show ((n:ℝ)*C*l^(-8:ℝ))*((2*l)^4) = 16*(n:ℝ)*C*(l^(-8:ℝ)*l^4) by ring, hExp]
          ring
        rw [hE]
        exact add_le_add le_rfl hTail
  change ‖primeHarmonicRight n‖ * ‖∑ a ∈ S, mobiusPrefix a U*(weightedPrimeWindow n a:ℂ)‖ ≤ _
  have hRight := right_prime_harmonic_norm hLog
  have hP := mul_le_mul hRight hNorm (norm_nonneg _) (by positivity)
  refine hP.trans ?_
  have hQuarter : (n:ℝ)^(15/16:ℝ)*l^5 ≤ n := by
    have hCmp' : l^5 ≤ (n:ℝ)^(1/16:ℝ) := by
      rw [← Real.rpow_natCast]
      exact hCmp
    refine (mul_le_mul_of_nonneg_left hCmp' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn0]; norm_num
  have hTail : (n:ℝ)^(15/16:ℝ)*l^3 ≤ (n:ℝ)*l^(-2:ℝ) := by
    rw [Real.rpow_neg hlog.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hlog _)]
    convert hQuarter using 1
    ring
  have hExp : l^2*l^(-4:ℝ) = l^(-2:ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hlog]
    norm_num <;> rfl
  calc
    _ = 2*E*(n:ℝ)*(l^2*l^(-4:ℝ)) + 8*((n:ℝ)^(15/16:ℝ)*l^3) := by ring
    _ ≤ (2*E+8)*(n:ℝ)*l^(-2:ℝ) := by rw [hExp]; linarith

set_option maxHeartbeats 13000000 in
theorem upperConditional_sublinear :
    SublinearOnEven (fun n => upperConditional n (lowCoefficients n)) := by
  obtain ⟨K, hK, h⟩ := upperConditional_log_saving
  intro ε hε
  have hLT := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hLT.eventually_ge_atTop (max 1 (Real.sqrt (K/ε)))] with n hN hL _
  change max 1 (Real.sqrt (K/ε)) ≤ Real.log (n:ℝ) at hL
  have hL0 := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hSmall : K*(Real.log (n:ℝ))^(-2:ℝ) ≤ ε := by
    have hS := pow_le_pow_left₀ (Real.sqrt_nonneg (K/ε)) ((le_max_right _ _).trans hL) 2
    rw [Real.sq_sqrt (by positivity)] at hS
    rw [Real.rpow_neg hL0.le, Real.rpow_two, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hL0 _)]
    linarith [(div_le_iff₀ hε).mp hS]
  refine (Complex.abs_re_le_norm _).trans (hN.trans ?_)
  convert mul_le_mul_of_nonneg_left hSmall (show 0 ≤ (n:ℝ) by positivity) using 1
  all_goals ring

end
end B13UpperDensitySaving
end

open Finset Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport B13ResonantAnalyticClosure
open B13ResonantMobiusSwitch B13OriginalUpperPrefix B13UnexpandedHit B13UpperDensitySaving
open scoped Classical ArithmeticFunction.Moebius

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem Conjectures.Cuts.Taskc11b4a2e856ae765caab9b39 :
(have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x1 x3 (63 / 64 : ℝ); have x4 : ℕ → ℕ → ℂ := fun (x4 x5 : ℕ) => ∑ x6 ∈ Finset.Icc (1 : ℕ) (x2 x4) with x6 ∣ x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x6) : ℂ); have x5 : ℕ → ℕ → ℂ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x6.divisors with x2 x5 < x7 ∧ x7 ≤ x1 x5 (1 / 4 : ℝ) ∧ x2 x5 < x6 / x7, x4 x5 x7 * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x6 / x7)) : ℂ); have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Ioc (x1 x6 (111 / 256 : ℝ)) (x1 x6 (1 / 2 : ℝ)) | Nat.Prime x7 ∧ ¬x7 ∣ x6}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |((∑ x13 ∈ Finset.Ioo (x3 x10) (x10 - x3 x10), x5 x10 x13 * x4 x10 (x10 - x13)) * ∑ x13 ∈ x6 x10, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13) : ℂ) / (↑x13 : ℂ)).re| ≤ x7 * (↑x10 : ℝ)) := by
  have cutoffU_eq (n : ℕ) : cutoffU n = ⌊(n : ℝ)^(1/16 : ℝ)⌋₊ := rfl
  have hUlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ cutoffU n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
  have density_eq (n : ℕ) (hU : 1 ≤ cutoffU n) :
      upperConditional n (lowCoefficients n) =
        -((∑ m ∈ centralIndices n,
          (∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m/a,
            mobiusPrefix a (cutoffU n) * (vonMangoldt (m/a) : ℂ)) *
              mobiusPrefix (n-m) (cutoffU n)) *
          ∑ b ∈ selectedPrimes n, (vonMangoldt b : ℂ)/(b : ℂ)) := by
    unfold upperConditional
    simp_rw [lowCoefficients_eq_neg n _ hU, neg_mul, sum_neg_distrib]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul]
    ring

  dsimp only
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (upperConditional_sublinear ε hε)
  obtain ⟨N',hN'⟩ := eventually_atTop.mp hUlarge
  refine ⟨max N N', fun n hn he => ?_⟩
  have h := hN n ((le_max_left _ _).trans hn) he
  have hu := hN' n ((le_max_right _ _).trans hn)
  simpa only [density_eq n hu, Complex.neg_re, abs_neg, centralIndices, trim, selectedPrimes, rootCut, cofactorCap, cutoffU_eq,
      lowCut, mobiusPrefix] using h
