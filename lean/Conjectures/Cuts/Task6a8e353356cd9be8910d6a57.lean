import Mathlib
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ReflectedLowerTailDensity

open Finset Real Filter Topology MeasureTheory Asymptotics
open scoped Interval
open GoldbachMertensSource

namespace ExplicitReciprocalTail
noncomputable section

def primeSum (x : ℝ) := ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1:ℝ)/p
def strictSum (x : ℝ) := ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p
def mertensConstant := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))

-- Uniform in the starting point. The last endpoint of the Abel integral
-- disappears with a favorable sign already on each finite interval.
theorem transfer (a c : ℝ) (ha : 2≤a) (hl : 1≤log a) (hc : 0<c)
    (hθ : ∀ t ≥ a, |Chebyshev.theta t-t|≤c*t/log t) :
    |E₂p a| ≤ c/log a + 3*c/(2*(log a)^2) := by
  have hlim : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hlim' := (hlim.sub_const (E₂p a)).abs
  rw [zero_sub,abs_neg] at hlim'
  apply le_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop a] with b hab
  let E := fun t : ℝ => c*t/log t
  have pos (t : ℝ) (ht : t∈Set.Icc a b) : 0<t ∧ 0<log t ∧ 1≤log t := by
    have h := hl.trans (log_le_log (by linarith) ht.1)
    exact ⟨by linarith [ht.1],by linarith,h⟩
  have hE : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    obtain ⟨hp,hL,_⟩ := pos t ht
    exact ((continuousAt_const.mul continuousAt_id).div (continuousAt_log hp.ne') hL.ne').continuousWithinAt
  have hinc := Conjectures.Goldbach.MertensAbelBridge a b E ha hab hE (fun t ht => by
    have eq : Ioc 0 ⌊t⌋₊=Icc 1 ⌊t⌋₊ := by ext p;simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
    simpa only [Chebyshev.theta,eq] using hθ t ht.1)
  let F := fun t : ℝ => E t*(log t+1)/(t^2*(log t)^2)
  let G := fun t : ℝ => -(c/log t)-c/(2*(log t)^2)
  have hint : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    obtain ⟨hp,hL,_⟩ := pos t ht
    exact (((hE t ht).mul ((continuousAt_log hp.ne').add_const 1).continuousWithinAt).div
      (((continuousAt_id.pow 2).mul ((continuousAt_log hp.ne').pow 2)).continuousWithinAt)
      (mul_ne_zero (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hL.ne')))
  have hder (t : ℝ) (ht : t∈Set.uIcc a b) : HasDerivAt G (F t) t := by
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨hp,hL,_⟩ := pos t ht
    have hlog := hasDerivAt_log hp.ne'
    have h1 := ((hasDerivAt_const t c).div hlog hL.ne').neg
    have h2 := (hasDerivAt_const t c).div ((hasDerivAt_const t (2:ℝ)).mul (hlog.pow 2))
      (mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 hL.ne'))
    convert h1.sub h2 using 1
    dsimp [F,E]
    field_simp
    ring
  have hi : (∫ t in a..b,F t)=G b-G a := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have he (t : ℝ) (ht : t∈Set.Icc a b) : E t/(t*log t) = c/(log t)^2 := by
    obtain ⟨hp,hL,_⟩ := pos t ht
    dsimp [E]
    field_simp
  have hsum : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1:ℝ)/p)=primeSum b-primeSum a := by
    unfold primeSum
    have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime = (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [←filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hdis := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [eq,sum_union hdis];ring
  change _ ≤ E b/(b*log b)+E a/(a*log a)+(∫ t in a..b,F t) at hinc
  rw [hi,he a ⟨le_rfl,hab⟩,he b ⟨hab,le_rfl⟩,hsum] at hinc
  change |E₂p b-E₂p a| ≤ _
  have hid : E₂p b-E₂p a=(primeSum b-primeSum a)-(log (log b)-log (log a)) := by
    unfold E₂p primeSum;ring
  rw [hid]
  apply hinc.trans
  dsimp [G]
  obtain ⟨_,hLb,h1⟩ := pos b ⟨hab,le_rfl⟩
  have hLa : 0<log a := by linarith
  have hnon : c/(2*(log b)^2) ≤ c/log b := by
    apply div_le_div_of_nonneg_left hc.le hLb
    nlinarith only [mul_le_mul_of_nonneg_left h1 hLb.le,hLb]
  linear_combination hnon

theorem constant_eq : mertensConstant=M := by
  let g : ℕ→ℝ := fun p => log (1-1/(p:ℝ))+1/(p:ℝ)
  have hid : (∑' p : Nat.Primes, g p.val) = ∑' n : ℕ, M_eq_summand n := by
    change (∑' p : {n : ℕ // n∈{k : ℕ | k.Prime}}, g p.val) = _
    rw [tsum_subtype (s:={k : ℕ | k.Prime}) g]
    apply tsum_congr
    intro n
    by_cases h : n.Prime <;> simp [Set.indicator,g,M_eq_summand,h]
  rw [mertensConstant,show (∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) =
    ∑' p : Nat.Primes, g p.val from rfl,hid,tsum_M_eq_summand_eq,γ.eq_eulerMascheroni]
  ring

theorem strict_endpoints (x : ℝ) (hx : 0<x) :
    strictSum x ≤ primeSum x ∧ primeSum x ≤ strictSum x+1/x := by
  classical
  let A := (range ⌈x⌉₊).filter Nat.Prime
  let B := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hAB : A⊆B := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    have hpx : (p:ℝ)<x := Nat.lt_ceil.mp (mem_range.mp h)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.pos,(Nat.le_floor_iff hx.le).mpr hpx.le⟩,hh⟩
  have hr (p : ℕ) (hp : p∈B \ A) : (p:ℝ)=x := by
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hp
    obtain ⟨hI,hh⟩ := mem_filter.mp hb
    refine le_antisymm ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hI).2) ?_
    by_contra! hl
    exact ha (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl),hh⟩)
  have hc : (B \ A).card≤1 := by
    rw [card_le_one]
    intro p hp q hq
    exact_mod_cast (hr p hp).trans (hr q hq).symm
  have hsum := sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) hAB
  have hnon : 0≤∑ p ∈ B \ A, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
  have hmax : (∑ p ∈ B \ A, 1/(p:ℝ)) ≤ 1/x := by
    rw [sum_congr rfl (fun (p : ℕ) hp => show 1/(p:ℝ)=1/x by rw [hr p hp]),sum_const,nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show ((B \ A).card:ℝ)≤1 by exact_mod_cast hc) (by positivity : 0≤1/x)
  change (∑ p∈A, 1/(p:ℝ)) ≤ (∑ p∈B, 1/(p:ℝ)) ∧
    (∑ p∈B, 1/(p:ℝ)) ≤ (∑ p∈A, 1/(p:ℝ))+1/x
  constructor <;> linarith only [hsum,hnon,hmax]

theorem strict_transfer (a c : ℝ) (ha : 2≤a) (hl : 1≤log a) (hc : 0<c)
    (hθ : ∀ t ≥ a, |Chebyshev.theta t-t|≤c*t/log t) :
    |strictSum a-log (log a)-mertensConstant| ≤ c/log a+3*c/(2*(log a)^2)+1/a := by
  have h := transfer a c ha hl hc hθ
  obtain ⟨h₁,h₂⟩ := strict_endpoints a (by linarith)
  change |primeSum a-log (log a)-M|≤_ at h
  rw [constant_eq]
  apply abs_le.mpr
  have hp : 0≤1/a := by positivity
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,h₁,h₂,hp]
end
end ExplicitReciprocalTail

theorem Conjectures.Cuts.Task6a8e353356cd9be8910d6a57 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 x3 : ℝ), (2 : ℝ) ≤ x2 → (1 : ℝ) ≤ Real.log x2 → (0 : ℝ) < x3 → (∀ x7 ≥ x2, |Chebyshev.theta x7 - x7| ≤ x3 * x7 / Real.log x7) → |∑ x8 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x8, (1 : ℝ) / (↑x8 : ℝ) - Real.log (Real.log x2) - x1| ≤ x3 / Real.log x2 + (3 : ℝ) * x3 / ((2 : ℝ) * Real.log x2 ^ (2 : ℕ)) + (1 : ℝ) / x2) := by
  exact ExplicitReciprocalTail.strict_transfer
