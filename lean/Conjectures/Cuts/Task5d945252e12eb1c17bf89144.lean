import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

-- Vaughan conversion adapted from zerofancy, PR 4220,
-- a8f9c87999b5982282898bd4b0e256b900de1d28 (Apache-2.0).

namespace Conjectures.Cuts.Task5d945252e12eb1c17bf89144

/- Goldbach binary shifts. The Vaughan estimate with a common rational
   approximation at every shorter length is adapted from PR 4220,
   BinaryShiftExceptionUnion (Apache-2.0). The Chebyshev-weight bound is
   adapted from ThreeQuartersExceptionalDirichletWindows (Apache-2.0). -/
namespace GoldbachShiftRich.WideCore
open Finset Filter MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Topology
noncomputable section

def wave (z : ℝ) := Complex.exp (((2*Real.pi*z : ℝ) : ℂ)*Complex.I)
def scale (n P : ℕ) : ℝ := (n : ℝ)/Real.sqrt P+(n : ℝ)^(4/5 : ℝ)

def primeLog (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

theorem primeLog_energy (n : ℕ) :
    (∑ k ∈ range (n+1),(primeLog k)^2) ≤ Real.log 4*(n:ℝ)*Real.log n := by
  have mass : (∑ k ∈ range (n+1),primeLog k) = Chebyshev.theta n := by
    unfold primeLog
    rw [←Finset.sum_filter,Chebyshev.theta_eq_sum_primesLE_log]
    congr 1
  calc
    _ ≤ ∑ k ∈ range (n+1),Real.log n*primeLog k := by
      refine sum_le_sum fun k hk => ?_
      have hn : k≤n := by have := mem_range.mp hk;omega
      by_cases hp : k.Prime
      · have hk0 : 0 < (k:ℝ) := by exact_mod_cast hp.pos
        have hu := Real.log_le_log hk0 (by exact_mod_cast hn : (k:ℝ)≤n)
        have h0 := Real.log_natCast_nonneg k
        simpa [primeLog,hp,pow_two] using mul_le_mul_of_nonneg_right hu h0
      · simp [primeLog,hp]
    _ ≤ _ := by
      rw [← mul_sum,mass]
      have := mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)) (Real.log_natCast_nonneg n)
      linarith only [this]

def windowConstant : ℝ := 7*(1+4*Real.pi)*Real.log 4


def series (n : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ range (n+1), (u k : ℂ)*wave ((k : ℝ)*t)

def arcs (n P : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
  |t-(a : ℝ)/q| ≤ (P : ℝ)/((q : ℝ)*n)}


private theorem vaughan_denominator_terms {x q P T : ℝ} (hx : 0 < x) (hT : 0 < T)
    (hP : 0 < P) (hTsize : T ≤ Real.sqrt P) (hlow : P ≤ q) (hhigh : q ≤ x/P) :
    x / Real.sqrt q ≤ x/T ∧ Real.sqrt (x*q) ≤ x/T := by
  have hq := hP.trans_le hlow
  have hT2 : T^2 ≤ P := (Real.le_sqrt (by positivity) hP.le).mp hTsize
  constructor
  · exact div_le_div_of_nonneg_left hx.le hT (hTsize.trans (Real.sqrt_le_sqrt hlow))
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hprod := (le_div_iff₀ hP).mp hhigh
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hq.le) hx.le,
      mul_le_mul_of_nonneg_left hprod hx.le]

private theorem minor_approximant (Q n : ℕ) (t : ℝ) (hQ : 1 ≤ Q) (hQn : Q ≤ n)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hminor : t ∉ {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ (Q:ℝ)/(q*n)}) :
    ∃ q a : ℕ, Q < q ∧ q ≤ n / Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ 1 / ((q:ℝ)*((n/Q : ℕ)+1 : ℝ)) := by
  let B := n / Q
  have hB : 0 < B := Nat.div_pos hQn hQ
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hQB : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := (mul_le_mul_of_nonneg_right hs hdpos.le)
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht1 : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = s.num := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcast'] at hs
  refine ⟨s.den, s.num.natAbs, ?_, hd, hle, s.reduced, hs⟩
  by_contra! hsmall
  apply hminor
  refine ⟨s.den, s.num.natAbs, s.pos, hsmall, hle, s.reduced, hs.trans ?_⟩
  have hbound : (n : ℝ) < Q * ((B : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hQ
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbound.le hdpos.le]

private theorem mangoldt_pointwise_bridge (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
    let e := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I)
    ‖∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ ≤
      2 * Real.sqrt n * Real.log n := by
  intro w e
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul,e,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,w,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private theorem prime_mass (Y : ℕ) (t : ℝ) :
    ‖series Y primeLog t‖ ≤ 2*(Y : ℝ) := by
  have hnon (k : ℕ) : |primeLog k| = primeLog k := abs_of_nonneg (by
    by_cases hk : k.Prime <;> simp [primeLog,hk,Real.log_natCast_nonneg])
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num1
    linarith [Real.log_two_lt_d9]
  calc
  _ ≤ ∑ k ∈ range (Y+1), ‖(primeLog k : ℂ)*wave ((k : ℝ)*t)‖ := norm_sum_le _ _
  _ = Chebyshev.theta Y := by
    simp only [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, hnon]
    unfold primeLog
    rw [← Finset.sum_filter, Chebyshev.theta_eq_sum_primesLE_log]
    congr 1
  _ ≤ _ := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Y)).trans
    (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg Y))

private theorem prime_approx (Y q : ℕ) (t : ℝ) (hY : 1 ≤ Y)
    (h : ‖OAI.Problem337.Vaughan.weightedSum (Ioc 0 Y)
      (fun k => OAI.Problem337.VaughanBilinear.phase (t*k)) ArithmeticFunction.vonMangoldt‖ ≤
      16200*(Real.log Y)^4*OAI.Problem337.Vaughan.approximationEnvelope Y q) :
    ‖series Y primeLog t‖ ≤ 16200*(Real.log Y)^4*OAI.Problem337.Vaughan.approximationEnvelope Y q
      + 2*Real.sqrt Y*Real.log Y := by
  have heq : series Y ArithmeticFunction.vonMangoldt t =
      OAI.Problem337.Vaughan.weightedSum (Ioc 0 Y)
        (fun k => OAI.Problem337.VaughanBilinear.phase (t*k)) ArithmeticFunction.vonMangoldt := by
    dsimp [series,wave,OAI.Problem337.Vaughan.weightedSum,OAI.Problem337.VaughanBilinear.phase]
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le Y)]
    simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,zero_add,Real.fourierChar_apply]
    apply Finset.sum_congr rfl
    intro k _; rw [mul_comm t (k : ℝ)]
  have herr : ‖series Y ArithmeticFunction.vonMangoldt t-series Y primeLog t‖ ≤
      2*Real.sqrt Y*Real.log Y := by
    simpa only [series, wave, primeLog, ← sum_sub_distrib, ← sub_mul,
      ← Complex.ofReal_sub] using mangoldt_pointwise_bridge Y hY t
  have htr := norm_sub_le (series Y ArithmeticFunction.vonMangoldt t)
    (series Y ArithmeticFunction.vonMangoldt t-series Y primeLog t)
  rw [sub_sub_cancel] at htr
  exact htr.trans (add_le_add (heq ▸ h) herr)


/-- One reduced approximation controls all initial segment lengths, including those
shorter than its denominator. This permits the lower cutoff in Pintz's sum. -/
theorem prefix_bound : ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, 1 ≤ P → P ≤ n →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcs n P → ∀ Y ≤ n,
    ‖series Y primeLog t‖ ≤ 50000*(Real.log n)^4*scale n P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop ((max N 1)^2),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hn hL
  intro P hP hPn t ht' hminor Y hYn
  have hpr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsr : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.2 hpr
  have hs1 : 1 ≤ Real.sqrt (P : ℝ) := (Real.le_sqrt (by norm_num) hpr.le).2 (by exact_mod_cast hP)
  have hsP : Real.sqrt (P : ℝ) ≤ P := by
    nlinarith only [Real.sq_sqrt hpr.le, mul_nonneg (sub_nonneg.mpr hs1) hsr.le]
  have hns := Real.sqrt_le_sqrt (by exact_mod_cast hPn : (P : ℝ) ≤ n)
  have hroot : Real.sqrt (n : ℝ) ≤ (n : ℝ)/Real.sqrt P := by
    apply (le_div_iff₀ hsr).2
    exact (mul_le_mul_of_nonneg_left hns (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hnr.le)
  have hNn : (N : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg N) hnr.le).2
    exact_mod_cast (Nat.pow_le_pow_left (le_max_left N 1) 2).trans hn
  obtain ⟨q,a,hPq,hqB,_,hcop,happ⟩ := minor_approximant P n t hP hPn ht' hminor
  have hq : 0 < q := by omega
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hhigh : (q : ℝ) ≤ (n : ℝ)/P := (le_div_iff₀ hpr).2
    (by exact_mod_cast (Nat.le_div_iff_mul_le hP).1 hqB)
  have hcut : (n : ℝ)/Real.sqrt P ≤ scale n P := le_add_of_nonneg_right (Real.rpow_nonneg hnr.le _)
  have hB := div_le_div_of_nonneg_left hnr.le hsr hsP
  have hscale : 0 ≤ scale n P := by dsimp [scale]; positivity
  have hL' : 1 ≤ Real.log (n : ℝ) := hL
  have hl4 : 1 ≤ (Real.log n)^4 := one_le_pow₀ hL'
  by_cases hsmall : Y ≤ q ∨ Y ≤ N
  · have hY : (Y : ℝ) ≤ scale n P := hsmall.elim
      (fun h => (Nat.cast_le.mpr h).trans (hhigh.trans (hB.trans hcut)))
      (fun h => (Nat.cast_le.mpr h).trans (hNn.trans (hroot.trans hcut)))
    exact (prime_mass Y t).trans ((mul_le_mul_of_nonneg_left hY (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hl4]) hscale))
  push Not at hsmall
  have happrox : |t-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply happ.trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hqB) hqr.le
  have hval := hN Y hsmall.2.le t (a:ℤ) q hq hcop.isCoprime (by simpa using happrox) hsmall.1.le
  have hYp : 0 < Y := by omega
  have hYr : (0 : ℝ) < Y := Nat.cast_pos.mpr hYp
  have hYn' : (Y : ℝ) ≤ n := by exact_mod_cast hYn
  obtain ⟨hu,hv⟩ := vaughan_denominator_terms hnr hsr hpr le_rfl (by exact_mod_cast hPq.le) hhigh
  have hen : OAI.Problem337.Vaughan.approximationEnvelope Y q ≤ 2*scale n P := by
    dsimp [OAI.Problem337.Vaughan.approximationEnvelope,scale]
    have h₁ := (div_le_div_of_nonneg_right hYn' (Real.sqrt_nonneg _)).trans hu
    have h₂ := Real.rpow_le_rpow hYr.le hYn' (by norm_num : (0 : ℝ) ≤ 4/5)
    have h₃ := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hYn' hqr.le)).trans hv
    linarith only [h₁,h₂,h₃,Real.rpow_nonneg hnr.le (4/5)]
  have hlY := Real.log_le_log hYr hYn'
  have hlog4 := pow_le_pow_left₀ (Real.log_natCast_nonneg Y) hlY 4
  have ham := mul_le_mul (mul_le_mul_of_nonneg_left hlog4 (by norm_num : (0:ℝ)≤16200))
    hen (OAI.Problem337.Vaughan.approximationEnvelope_nonneg _ _ hYr.le) (by positivity)
  have hlogpow : Real.log (n : ℝ) ≤ (Real.log n)^4 := by
    simpa using pow_le_pow_right₀ hL' (by decide : 1 ≤ 4)
  have hres := mul_le_mul (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hYn').trans (hroot.trans hcut)) (by norm_num : (0:ℝ)≤2))
    (hlY.trans hlogpow) (Real.log_natCast_nonneg Y) (by positivity)
  apply (prime_approx Y q t hYp hval).trans
  nlinarith only [add_le_add ham hres, mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) 4) hscale]


end
end GoldbachShiftRich.WideCore

namespace GoldbachShiftRich

/-- On the wider arcs, the square of the Vaughan envelope loses at most x^(17/10). -/
theorem wide_vaughan_scale {x p : ℝ} (hx : 1 ≤ x) (hp : x^(3/10:ℝ) ≤ p) :
    (x / Real.sqrt p + x^(4/5:ℝ))^2 ≤ 4*x*x^(7/10:ℝ) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hp' := (Real.rpow_pos_of_pos hx' (3/10:ℝ)).trans_le hp
  have hdiv : x / p ≤ x^(7/10:ℝ) := by
    apply (div_le_iff₀ hp').2
    calc
      x = x^(7/10:ℝ)*x^(3/10:ℝ) := by rw [← Real.rpow_add hx']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hu : (x/Real.sqrt p)^2 = x*(x/p) := by
    rw [div_pow,Real.sq_sqrt hp'.le]
    ring
  have hv : (x^(4/5:ℝ))^2 = x*x^(3/5:ℝ) := by
    rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_one_add' hx'.le (by norm_num)]
    norm_num
  have hb : x^(3/5:ℝ) ≤ x^(7/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  nlinarith only [sq_nonneg (x / Real.sqrt p - x^(4/5:ℝ)),hu,hv,
    mul_le_mul_of_nonneg_left hdiv hx'.le,mul_le_mul_of_nonneg_left hb hx'.le]

end GoldbachShiftRich

namespace GoldbachShiftRich

open Finset Filter MeasureTheory
open WideCore (series scale)
open WideCore (primeLog primeLog_energy)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical Topology

noncomputable section

def tailWeight (Y k : ℕ) : ℝ := if Y < k then primeLog k else 0

def tailIntegrand (X Y m : ℕ) (t : ℝ) : ℂ :=
  (series X (tailWeight Y) t)^2 * WideCore.wave (-(m:ℝ)*t)

def wideMinor (X Y P m : ℕ) : ℂ :=
  intervalIntegral ((WideCore.arcs X P)ᶜ.indicator (tailIntegrand X Y m)) 0 1 volume

private theorem series_eq_tail (X Y : ℕ) (t : ℝ) :
    series X (tailWeight Y) t = ∑ k ∈ Ioc Y X, (primeLog k:ℂ) *
        WideCore.wave ((k:ℝ)*t) := by
  have hs : (range (X+1)).filter (fun k => Y<k) = Ioc Y X := by
    ext k
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  rw [← hs,Finset.sum_filter]
  unfold series
  apply sum_congr rfl
  intro k _
  by_cases hk : Y<k <;> simp [tailWeight,hk]

private theorem tail_energy (X Y : ℕ) :
    (∑ k ∈ range (X+1), (tailWeight Y k)^2) ≤ Real.log 4 * (X:ℝ) * Real.log X := by
  refine (sum_le_sum (g := fun k => (primeLog k)^2) fun k _ => ?_).trans (primeLog_energy X)
  by_cases h : Y<k <;> simp [tailWeight,h,sq_nonneg]

/-- The prime frequency estimate holds uniformly in the chosen denominator
    cutoff. The threshold and implied constant are common to all choices. -/
theorem wide_minor_moment :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ Y < X, ∀ P : ℕ,
      (X:ℝ)^(3/10:ℝ) ≤ P → P ≤ X → ∀ M : ℕ,
      (∑ m ∈ range M, ‖wideMinor X Y P m‖^2) ≤
        D * (Real.log X)^9 * (X:ℝ)^(27/10:ℝ) := by
  refine ⟨4*100000^2*Real.log 4,by positivity,?_⟩
  filter_upwards [WideCore.prefix_bound,eventually_ge_atTop (1:ℕ)]
    with X hN hX Y hY P hP hPn M
  let x : ℝ := X
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hP1 : 1 ≤ P := by
    have hr : (1:ℝ) ≤ P := (Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤3/10)).trans hP
    exact_mod_cast hr
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  let U := 100000*(Real.log x)^4*scale X P
  have hU : 0 ≤ U := by dsimp [U,scale]; positivity
  have hsup (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hout : t ∉ WideCore.arcs X P) :
      ‖series X (tailWeight Y) t‖ ≤ U := by
    rw [series_eq_tail]
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sub _ (by omega : Y+1 ≤ X+1)]
    change ‖series X primeLog t - series Y primeLog t‖ ≤ U
    refine (norm_sub_le _ _).trans ((add_le_add (hN P hP1 hPn t ht hout X le_rfl)
      (hN P hP1 hPn t ht hout Y hY.le)).trans_eq ?_)
    dsimp [U,x]
    ring
  have hmoment := WindowBessel.minorFourthMoment X M (tailWeight Y)
    (WideCore.arcs X P) U (GoldbachEstermann.measurable_block_arcs P X) hU hsup
  have hbase : (∑ m ∈ range M, ‖wideMinor X Y P m‖^2) ≤
      U^2*(Real.log 4*x*Real.log x) :=
    hmoment.trans (mul_le_mul_of_nonneg_left (tail_energy X Y) (sq_nonneg _))
  have hb : (scale X P)^2 ≤ 4*x*x^(7/10:ℝ) := wide_vaughan_scale hx1 hP
  have hunit : x^2*x^(7/10:ℝ) = x^(27/10:ℝ) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx0]
    norm_num
  refine hbase.trans ?_
  change _ ≤ (4*100000^2*Real.log 4)*(Real.log x)^9*x^(27/10:ℝ)
  calc
    _ = (100000^2*Real.log 4*(Real.log x)^9*x)*(scale X P)^2 := by dsimp [U]; ring
    _ ≤ (100000^2*Real.log 4*(Real.log x)^9*x)*(4*x*x^(7/10:ℝ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (4*100000^2*Real.log 4)*(Real.log x)^9*(x^2*x^(7/10:ℝ)) := by ring
    _ = _ := by rw [hunit]

/-- Counts the large minor coefficients on any finite interval of frequencies. -/
theorem wide_minor_exception_count {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ Y < X, ∀ P : ℕ,
      (X:ℝ)^(3/10:ℝ) ≤ P → P ≤ X → ∀ M : ℕ,
      (((range M).filter (fun m => a*(X:ℝ) ≤ ‖wideMinor X Y P m‖)).card:ℝ) ≤
        D * (Real.log X)^9 * (X:ℝ)^(7/10:ℝ) := by
  obtain ⟨D,hD,h⟩ := wide_minor_moment
  refine ⟨D/a^2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with X h hX Y hY P hlo hhi M
  let x : ℝ := X
  let B := (range M).filter (fun m => a*x ≤ ‖wideMinor X Y P m‖)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx2 : x^(27/10:ℝ) = x^(7/10:ℝ)*x^2 := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    norm_num
  change (B.card:ℝ) ≤ D/a^2*(Real.log x)^9*x^(7/10:ℝ)
  apply le_of_mul_le_mul_right (a := (a*x)^2) _ (sq_pos_of_pos (mul_pos ha hx))
  calc
    _ = ∑ _m ∈ B, (a*x)^2 := by simp
    _ ≤ ∑ m ∈ B, ‖wideMinor X Y P m‖^2 := sum_le_sum fun m hm =>
      pow_le_pow_left₀ (by positivity) (mem_filter.mp hm).2 2
    _ ≤ ∑ m ∈ range M, ‖wideMinor X Y P m‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
    _ ≤ D*(Real.log x)^9*x^(27/10:ℝ) := h Y hY P hlo hhi M
    _ = _ := by rw [hx2]; field_simp

end
end GoldbachShiftRich

end Conjectures.Cuts.Task5d945252e12eb1c17bf89144

theorem Conjectures.Cuts.Task5d945252e12eb1c17bf89144 : (
have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 < x3 then if Nat.Prime x3 then Real.log (↑x3 : ℝ) else (0 : ℝ) else (0 : ℝ); have x3 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x3 x4 x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x2 x4 x7) : ℂ) * x1 ((↑x7 : ℝ) * x6)) ^ (2 : ℕ) * x1 (-(↑x5 : ℝ) * x6); have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑x5 : ℝ) / ((↑x7 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℕ → ℕ → ℕ → ℂ := fun (x5 x6 x7 x8 : ℕ) => intervalIntegral ((x4 x5 x7)ᶜ.indicator (x3 x5 x6 x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∀ (x6 : ℝ), (0 : ℝ) < x6 → ∃ (x8 : ℝ), (0 : ℝ) < x8 ∧ ∀ᶠ (x9 : ℕ) in Filter.atTop, ∀ x10 < x9, ∀ (x12 : ℕ), (↑x9 : ℝ) ^ (3 / 10 : ℝ) ≤ (↑x12 : ℝ) → x12 ≤ x9 → ∀ (x15 : ℕ), (↑{x16 ∈ Finset.range x15 | x6 * (↑x9 : ℝ) ≤ ‖x5 x9 x10 x12 x16‖}.card : ℝ) ≤ x8 * Real.log (↑x9 : ℝ) ^ (9 : ℕ) * (↑x9 : ℝ) ^ (7 / 10 : ℝ)
) := by
  classical
  exact fun a ha => Conjectures.Cuts.Task5d945252e12eb1c17bf89144.GoldbachShiftRich.wide_minor_exception_count (a := a) ha
