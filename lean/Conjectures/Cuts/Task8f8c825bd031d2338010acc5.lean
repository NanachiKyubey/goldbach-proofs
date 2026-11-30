import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GoldbachDirect8f8c825bd031d2338010acc5

theorem psi_mod_normal (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl

namespace PsiLog

def scale : ℕ := 2^40
def upDiv (a b : ℕ) : ℕ := (a+b-1)/b
def upMul (a b : ℕ) : ℕ := upDiv (a*b) scale
def oddPower (z z2 : ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => upMul (oddPower z z2 n) z2
def ratioUpper (a b : ℕ) : ℕ :=
  let z := upDiv (scale*a) b
  let z2 := upMul z z
  2 * (Finset.range 14).sum (fun j => upDiv (oddPower z z2 j) (2*j+1)) + 1
def logUpper (p : ℕ) : ℕ :=
  let k := Nat.log2 p
  let t := 2^k
  k * ratioUpper 1 3 + ratioUpper (p-t) (p+t)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

theorem upDiv_bound (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ upDiv a b := by
  have hn : a ≤ b * upDiv a b :=
    (ceilDiv_le_iff_le_mul hb).mp (show a ⌈/⌉ b ≤ upDiv a b from le_rfl)
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast (show a ≤ upDiv a b * b by simpa [Nat.mul_comm] using hn)

theorem upMul_bound (a b : ℕ) :
    ((a : ℝ) / scale) * ((b : ℝ) / scale) ≤ (upMul a b : ℝ) / scale := by
  have h := div_le_div_of_nonneg_right (upDiv_bound (a*b) scale (by norm_num [scale])) scale_pos.le
  simpa only [upMul, Nat.cast_mul, div_div, mul_div_mul_comm] using h

theorem oddPower_bound (z z2 : ℕ) (x : ℝ) (_hx : 0 ≤ x)
    (h1 : x ≤ (z:ℝ)/scale) (h2 : x^2 ≤ (z2:ℝ)/scale) (j : ℕ) :
    x^(2*j+1) ≤ (oddPower z z2 j : ℝ)/scale := by
  induction j with
  | zero => simpa [oddPower] using h1
  | succ j ih =>
    calc
      _ = x^(2*j+1)*x^2 := by rw [← pow_add]; congr 1
      _ ≤ ((oddPower z z2 j:ℝ)/scale)*((z2:ℝ)/scale) :=
        mul_le_mul ih h2 (sq_nonneg x) (by positivity)
      _ ≤ _ := upMul_bound _ _

theorem ratioUpper_bound (a b : ℕ) (hb : 0 < b) (hab : 3*a ≤ b) :
    Real.log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ≤ (ratioUpper a b : ℝ)/scale := by
  let x : ℝ := (a:ℝ)/b
  let z := upDiv (scale*a) b
  let z2 := upMul z z
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx3 : x ≤ 1/3 := by
    dsimp [x]
    apply (div_le_iff₀ hbR).mpr
    have h : (3:ℝ)*a ≤ b := by exact_mod_cast hab
    linarith
  have hx1 : x<1 := by linarith
  have hz : x ≤ (z:ℝ)/scale := by
    have h := upDiv_bound (scale*a) b hb
    rw [Nat.cast_mul] at h
    apply (le_div_iff₀ scale_pos).mpr
    dsimp [x,z]
    convert h using 1; ring
  have hz2 : x^2 ≤ (z2:ℝ)/scale := by
    calc
      _ ≤ ((z:ℝ)/scale)^2 := pow_le_pow_left₀ hx hz 2
      _ ≤ _ := by simpa [pow_two,z2] using upMul_bound z z
  have hterm (j : ℕ) :
      x^(2*j+1)/(2*j+1) ≤ (upDiv (oddPower z z2 j) (2*j+1):ℝ)/scale := by
    have hj : (0:ℝ) < 2*j+1 := by positivity
    calc
      _ ≤ ((oddPower z z2 j:ℝ)/scale)/(2*j+1) :=
        div_le_div_of_nonneg_right (oddPower_bound z z2 x hx hz hz2 j) hj.le
      _ = ((oddPower z z2 j:ℝ)/(2*j+1))/scale := by ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right
          (upDiv_bound (oddPower z z2 j) (2*j+1) (by omega)) scale_pos.le
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range 14) => hterm j)
  have htail : 2*x^29/(1-x^2) ≤ 1/(scale:ℝ) := by
    have hx2 := pow_le_pow_left₀ hx hx3 2
    have hxp := pow_le_pow_left₀ hx hx3 29
    calc
      _ ≤ 2*(1/3:ℝ)^29/(1-(1/3:ℝ)^2) := by
        apply div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by linarith)
      _ ≤ _ := by norm_num [scale]
  have hl := Real.log_div_le_sum_range_add hx hx1 14
  norm_num only at hl
  simp only [div_eq_mul_inv] at hsum
  rw [← Finset.sum_mul] at hsum
  have hsum' : (∑ j ∈ Finset.range 14, x^(2*j+1)/(2*j+1)) ≤
      (∑ j ∈ Finset.range 14, (upDiv (oddPower z z2 j) (2*j+1):ℝ))/(scale:ℝ) := by
    simpa only [div_eq_mul_inv] using hsum
  have htail' : 2*(x^29/(1-x^2)) ≤ 1/(scale:ℝ) := by
    simpa only [mul_div_assoc] using htail
  have hcast : (ratioUpper a b : ℝ) =
      2*(∑ j ∈ Finset.range 14, (upDiv (oddPower z z2 j) (2*j+1):ℝ))+1 := by
    simp only [ratioUpper,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sum]; rfl
  rw [hcast]
  change Real.log ((1+x)/(1-x)) ≤ _
  conv_rhs => rw [add_div, mul_div_assoc]
  linarith only [hl, hsum', htail']

theorem logUpper_bound (p : ℕ) (hp : 0 < p) :
    Real.log (p:ℝ) ≤ (logUpper p : ℝ)/scale := by
  let k := Nat.log2 p
  let t : ℕ := 2^k
  have ht : 0<t := by dsimp [t]; positivity
  have htp : t ≤ p := Nat.log2_self_le hp.ne'
  have hpt : p < 2*t := by simpa [t,k,pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=p)
  have hratio := ratioUpper_bound (p-t) (p+t) (by omega) (by omega)
  have htwo := ratioUpper_bound 1 3 (by norm_num) (by norm_num)
  norm_num at htwo
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hid : (1+((p-t:ℕ):ℝ)/(p+t))/(1-((p-t:ℕ):ℝ)/(p+t)) = (p:ℝ)/t := by
    rw [Nat.cast_sub htp]
    have hs : (0:ℝ) < (p:ℝ)+t := by positivity
    have hd : 1-((p:ℝ)-t)/((p:ℝ)+t) ≠ 0 := by
      apply ne_of_gt
      apply sub_pos.mpr
      apply (div_lt_one hs).mpr
      linarith
    apply (div_eq_div_iff hd htR.ne').mpr
    field_simp [hs.ne']; ring
  simp only [Nat.cast_add] at hratio
  rw [hid,Real.log_div hpR.ne' htR.ne'] at hratio
  have htlog : Real.log (t:ℝ) = k*Real.log 2 := by simp [t,Real.log_pow]
  rw [htlog] at hratio
  have hmul := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α:=ℝ) k)
  have hcast : (logUpper p:ℝ) = k*(ratioUpper 1 3:ℝ)+(ratioUpper (p-t) (p+t):ℝ) := by
    simp only [logUpper,Nat.cast_add,Nat.cast_mul]; rfl
  rw [hcast]
  conv_rhs => rw [add_div, mul_div_assoc]
  linarith only [hratio, hmul]

end PsiLog

namespace PsiFastLog

def logUpper (n : ℕ) : ℕ :=
  let k := Nat.log2 n
  if k < 10 then PsiLog.logUpper n else
    let d := 2 ^ (k - 10)
    let m := n / d
    (k - 10) * PsiLog.logUpper 2 + PsiLog.logUpper m +
      PsiLog.upDiv (PsiLog.scale * (n - d * m)) (d * m)

theorem block_bound (n e : ℕ) (hn : 0 < n) (hdn : 2 ^ e ≤ n) :
    Real.log (n : ℝ) ≤
      ((e * PsiLog.logUpper 2 + PsiLog.logUpper (n / 2 ^ e) +
        PsiLog.upDiv (PsiLog.scale * (n - 2 ^ e * (n / 2 ^ e)))
          (2 ^ e * (n / 2 ^ e)) : ℕ) : ℝ) / PsiLog.scale := by
  let d := 2 ^ e
  let m := n / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : 0 < m := Nat.div_pos hdn hd
  have hb : 0 < d * m := Nat.mul_pos hd hm
  have hbn : d * m ≤ n := by dsimp [m]; exact Nat.mul_div_le n d
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbR : (0 : ℝ) < (d : ℝ) * m := mul_pos hdR hmR
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnR hbR)
  rw [Real.log_div hnR.ne' hbR.ne', Real.log_mul hdR.ne' hmR.ne'] at hlog
  have hdlog : Real.log (d : ℝ) = e * Real.log 2 := by
    simp [d, Real.log_pow]
  rw [hdlog] at hlog
  have htwo := mul_le_mul_of_nonneg_left (PsiLog.logUpper_bound 2 (by decide))
    (Nat.cast_nonneg (α := ℝ) e)
  have hmant := PsiLog.logUpper_bound m hm
  have hrem := PsiLog.upDiv_bound (PsiLog.scale * (n - d * m)) (d * m) hb
  have hrem' : (n : ℝ) / ((d : ℝ) * m) - 1 ≤
      (PsiLog.upDiv (PsiLog.scale * (n - d * m)) (d * m) : ℝ) / PsiLog.scale := by
    apply (le_div_iff₀ PsiLog.scale_pos).mpr
    simp only [Nat.cast_mul, Nat.cast_sub hbn] at hrem
    calc
      ((n : ℝ) / ((d : ℝ) * m) - 1) * PsiLog.scale =
          (PsiLog.scale : ℝ) * ((n : ℝ) - (d : ℝ) * m) / ((d : ℝ) * m) := by
            field_simp
      _ ≤ _ := hrem
  change Real.log (n : ℝ) ≤
    ((e * PsiLog.logUpper 2 + PsiLog.logUpper m +
      PsiLog.upDiv (PsiLog.scale * (n - d * m)) (d * m) : ℕ) : ℝ) / PsiLog.scale
  push_cast
  rw [add_div, add_div, mul_div_assoc]
  linarith

theorem logUpper_bound (n : ℕ) (hn : 0 < n) :
    Real.log (n : ℝ) ≤ (logUpper n : ℝ) / PsiLog.scale := by
  unfold logUpper
  dsimp only
  split_ifs with hk
  · exact PsiLog.logUpper_bound n hn
  · exact block_bound n (Nat.log2 n - 10) hn
      ((Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.sub_le _ _)).trans
        (Nat.log2_self_le hn.ne'))

theorem power_split (k : ℕ) (hk : 10 ≤ k) :
    2 ^ k = 1024 * 2 ^ (k - 10) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  rw [pow_add]
  norm_num

theorem mantissa_eq (n k : ℕ) (hk : 10 ≤ k) :
    n / 2 ^ (k - 10) = (1024 * n) / 2 ^ k := by
  rw [power_split k hk, Nat.mul_div_mul_left _ _ (by decide : 0 < 1024)]

theorem mantissa_bounds (n : ℕ) (hn : 0 < n) (hk : 10 ≤ Nat.log2 n) :
    1024 ≤ n / 2 ^ (Nat.log2 n - 10) ∧
      n / 2 ^ (Nat.log2 n - 10) < 2048 := by
  have hd : 0 < 2 ^ (Nat.log2 n - 10) := by positivity
  constructor
  · apply (Nat.le_div_iff_mul_le hd).mpr
    rw [← power_split _ hk]
    exact Nat.log2_self_le hn.ne'
  · apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.lt_log2_self (n := n)
    rw [pow_succ, power_split _ hk] at h
    nlinarith

theorem correction_eq (n k : ℕ) (hk : 10 ≤ k) :
    let d := 2 ^ (k - 10)
    let m := n / d
    ((n - d * m : ℕ) : ℝ) / ((d * m : ℕ) : ℝ) =
      ((1024 * n - 2 ^ k * m : ℕ) : ℝ) / ((2 ^ k * m : ℕ) : ℝ) := by
  dsimp only
  rw [power_split k hk, Nat.mul_assoc, ← Nat.mul_sub_left_distrib]
  push_cast
  ring

end PsiFastLog

namespace PsiPrimeGrid
open Finset

def primeCount (a b : ℕ) : ℕ := ((Ioc a b).filter Nat.Prime).card

theorem theta_step (a b count : ℕ) (hab : a ≤ b)
    (hc : primeCount a b ≤ count) :
    Chebyshev.theta (b : ℝ) ≤ Chebyshev.theta (a : ℝ) +
      (count * PsiFastLog.logUpper b : ℕ) / (PsiLog.scale : ℝ) := by
  have hsplit : Chebyshev.theta (a : ℝ) +
      (∑ n ∈ Ioc a b, if n.Prime then Real.log n else 0) = Chebyshev.theta (b : ℝ) := by
    simp only [Chebyshev.theta, Nat.floor_natCast, sum_filter]
    exact sum_Ioc_consecutive (fun n : ℕ => if n.Prime then Real.log n else 0)
      (Nat.zero_le a) hab
  rw [← hsplit]
  refine add_le_add le_rfl ?_
  rw [← sum_filter]
  have hpoint : ∀ n ∈ (Ioc a b).filter Nat.Prime,
      Real.log (n : ℝ) ≤ (PsiFastLog.logUpper b : ℝ) / PsiLog.scale := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    have hnb := (mem_Ioc.mp hn).2
    exact (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnb)).trans
      (PsiFastLog.logUpper_bound b (hp.pos.trans_le hnb))
  have hsum := sum_le_sum hpoint
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hcard : (((Ioc a b).filter Nat.Prime).card : ℝ) ≤ count := by exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ (PsiFastLog.logUpper b : ℝ) / PsiLog.scale)
  exact hsum.trans (by simpa [Nat.cast_mul, mul_div_assoc] using hmul)

end PsiPrimeGrid

namespace PsiPowers
open Finset

def primeSum (w : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ n ∈ Ioc a b, if n.Prime then w n else 0

def properSum (w : ℕ → ℕ) (a b B K : ℕ) : ℕ :=
  ∑ p ∈ (Icc 2 B).filter Nat.Prime,
    ∑ k ∈ Icc 2 K, if a < p^k ∧ p^k ≤ b then w p else 0

theorem base_exponent_bounds {p k b B K : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpow : p^k ≤ b) (hB : b < (B+1)^2) (hK : b < 2^(K+1)) :
    p ≤ B ∧ k ≤ K := by
  constructor
  · by_contra! h
    have h1 : (B+1)^2 ≤ p^2 := Nat.pow_le_pow_left h 2
    have h2 : p^2 ≤ p^k := Nat.pow_le_pow_right hp.pos hk
    omega
  · by_contra! h
    have h1 : 2^(K+1) ≤ 2^k := Nat.pow_le_pow_right (by omega) h
    have h2 : 2^k ≤ p^k := Nat.pow_le_pow_left hp.two_le k
    omega

theorem properSum_eq (w : ℕ → ℕ) (a b B K : ℕ)
    (hB : b < (B+1)^2) (hK : b < 2^(K+1)) :
    properSum w a b B K =
      ∑ n ∈ (Ioc a b).filter (fun n => IsPrimePow n ∧ ¬ n.Prime), w n.minFac := by
  classical
  let pairs := (((Icc 2 B).filter Nat.Prime) ×ˢ Icc 2 K).filter
    (fun t : ℕ × ℕ => a < t.1^t.2 ∧ t.1^t.2 ≤ b)
  have hpairs : properSum w a b B K = ∑ t ∈ pairs, w t.1 := by
    simp only [properSum,pairs,sum_filter,sum_product]
  rw [hpairs]
  apply sum_bij (fun t _ => t.1^t.2)
  · rintro ⟨p,k⟩ ht
    obtain ⟨hpair,hab⟩ := mem_filter.mp ht
    obtain ⟨hp,hk⟩ := mem_product.mp hpair
    obtain ⟨hpI,hp⟩ := mem_filter.mp hp
    have hk2 := (mem_Icc.mp hk).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr hab, ?_, Nat.Prime.not_prime_pow hk2⟩
    exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,by omega,rfl⟩
  · rintro ⟨p,k⟩ ht ⟨q,l⟩ hu heq
    obtain ⟨hp,hk⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨hq,hl⟩ := mem_product.mp (mem_filter.mp hu).1
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hqP : q.Prime := (mem_filter.mp hq).2
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    have hl0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
    have hpq : p=q := by
      have h := congrArg Nat.minFac heq
      simpa only [hpP.pow_minFac hk0,hqP.pow_minFac hl0] using h
    subst q
    exact Prod.ext rfl (Nat.pow_right_injective hpP.two_le heq)
  · intro n hn
    obtain ⟨hnI,hnpow,hnprime⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hnpow
    have hk2 : 2 ≤ k := by
      by_contra! h
      have he : k=1 := by omega
      simp [he,hp] at hnprime
    have bounds := base_exponent_bounds hp hk2 (mem_Ioc.mp hnI).2 hB hK
    refine ⟨(p,k),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,bounds.1⟩,hp⟩,
       mem_Icc.mpr ⟨hk2,bounds.2⟩⟩,mem_Ioc.mp hnI⟩
  · rintro ⟨p,k⟩ ht
    obtain ⟨hp,hk⟩ := mem_product.mp (mem_filter.mp ht).1
    rw [(mem_filter.mp hp).2.pow_minFac (by have := (mem_Icc.mp hk).1; omega)]

theorem interval_decomposition (w : ℕ → ℕ) (a b B K : ℕ)
    (hB : b < (B+1)^2) (hK : b < 2^(K+1)) :
    (∑ n ∈ Ioc a b, if IsPrimePow n then w n.minFac else 0) =
      primeSum w a b + properSum w a b B K := by
  classical
  rw [properSum_eq w a b B K hB hK]
  simp only [primeSum,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · simp [hp,hp.prime.isPrimePow]
  · by_cases hpp : IsPrimePow n <;> simp [hp,hpp]


def powerCountFrom (p a b u : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (if a < u ∧ u ≤ b then 1 else 0) + powerCountFrom p a b (u*p) m

theorem powerCountFrom_eq (p a b u m : ℕ) :
    powerCountFrom p a b u m =
      ∑ j ∈ range m, if a < u*p^j ∧ u*p^j ≤ b then 1 else 0 := by
  induction m generalizing u with
  | zero => simp [powerCountFrom]
  | succ m ih =>
    rw [powerCountFrom,ih,sum_range_succ']
    simp only [pow_zero,mul_one,pow_succ]
    rw [Nat.add_comm (if a < u ∧ u ≤ b then 1 else 0)]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [show u*(p^j*p) = u*p*p^j by ring]

def powerCount (p a b K : ℕ) : ℕ := powerCountFrom p a b (p*p) (K-1)

theorem powerCount_eq (p a b K : ℕ) :
    powerCount p a b K = ∑ k ∈ Icc 2 K, if a < p^k ∧ p^k ≤ b then 1 else 0 := by
  rw [powerCount,powerCountFrom_eq]
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  have hlen : K+1-2 = K-1 := by omega
  rw [hlen]
  apply sum_congr rfl
  intro j hj
  congr 2 <;> simp [pow_add,pow_two]

def properTotal (w : ℕ → ℕ) (a b B K : ℕ) : ℕ :=
  ∑ p ∈ (Icc 2 B).filter Nat.Prime, powerCount p a b K * w p

theorem properTotal_eq (w : ℕ → ℕ) (a b B K : ℕ) :
    properTotal w a b B K = properSum w a b B K := by
  unfold properTotal properSum
  apply sum_congr rfl
  intro p hp
  rw [powerCount_eq,sum_mul]
  apply sum_congr rfl
  intro k hk
  split_ifs <;> simp

theorem global_decomposition (w : ℕ → ℕ) (a b : ℕ) (hb : b ≤ 1000000000) :
    (∑ n ∈ Ioc a b, if IsPrimePow n then w n.minFac else 0) =
      primeSum w a b + properTotal w a b 31623 29 := by
  rw [properTotal_eq]
  apply interval_decomposition <;> norm_num at * <;> omega

def powerValues (p u : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => u :: powerValues p (u*p) m

def eventWeight (w : ℕ → ℕ) (a b : ℕ) (e : ℕ × ℕ) : ℕ :=
  if a < e.1 ∧ e.1 ≤ b then w e.2 else 0

def baseList (B : ℕ) : List ℕ :=
  (List.range (B+1)).filter (fun p => decide (2 ≤ p ∧ p.Prime))

theorem baseList_nodup (B : ℕ) : (baseList B).Nodup :=
  List.nodup_range.filter _

theorem baseList_toFinset (B : ℕ) : (baseList B).toFinset = (Icc 2 B).filter Nat.Prime := by
  ext p
  simp [baseList,and_left_comm,and_comm]

def rawEvents (B K : ℕ) : List (ℕ × ℕ) :=
  (baseList B).flatMap fun p =>
    (powerValues p (p*p) (K-1)).map (fun u => (u,p))

def properEvents (B K N : ℕ) : List (ℕ × ℕ) :=
  (rawEvents B K).filter (fun e => decide (e.1 ≤ N))

theorem sum_powerValues (p a b u m W : ℕ) :
    ((powerValues p u m).map (fun v => if a < v ∧ v ≤ b then W else 0)).sum =
      powerCountFrom p a b u m * W := by
  induction m generalizing u with
  | zero => simp [powerValues,powerCountFrom]
  | succ m ih =>
    simp only [powerValues,List.map_cons,List.sum_cons,powerCountFrom,ih,add_mul]
    split_ifs <;> simp

theorem sum_base_events (ps : List ℕ) (w : ℕ → ℕ) (a b K : ℕ) :
    ((ps.flatMap fun p => (powerValues p (p*p) (K-1)).map (fun u => (u,p))).map
      (eventWeight w a b)).sum =
      (ps.map (fun p => powerCount p a b K * w p)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [ih,List.map_map]
    congr 1
    simpa only [Function.comp_def,eventWeight,powerCount] using
      sum_powerValues p a b (p*p) (K-1) (w p)

theorem sum_filter_events (es : List (ℕ × ℕ)) (w : ℕ → ℕ) (a b N : ℕ) (hb : b ≤ N) :
    ((es.filter (fun e => decide (e.1 ≤ N))).map (eventWeight w a b)).sum =
      (es.map (eventWeight w a b)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.1 ≤ N
    · simp [h,ih]
    · have hz : eventWeight w a b e = 0 := by
        apply ite_eq_right
        omega
      simp [h,ih,hz]


theorem properTotal_eq_events (w : ℕ → ℕ) (a b B K N : ℕ) (hb : b ≤ N) :
    properTotal w a b B K = ((properEvents B K N).map (eventWeight w a b)).sum := by
  rw [properEvents,sum_filter_events _ _ _ _ _ hb]
  rw [rawEvents,sum_base_events]
  unfold properTotal
  rw [← baseList_toFinset]
  exact List.sum_toFinset _ (baseList_nodup B)

end PsiPowers

namespace PsiMantissaData

def packed : ℕ := 0x79fc705a6ab079fa6ffa57b079f86f5a251079f66e79c27079f46d591f7079f26bf82c1079f06a56d89079ee687513f079ec6652cf1079ea63eff8f079e8614c81d079e65e6858f079e45b436eb079e257ddb27079e0543713d079de504f825079dc4c26edf079da47bd461079d843127a7079d63e267a9079d438f935f079d2338a9bb079d02dda9c3079ce27e9263079cc21b6299079ca1b41953079c8148b58d079c60d9363f079c40659a55079c1fede0cb079bff72089b079bdef210b1079bbe6df7ff079b9de5bd83079b7d596023079b5cc8dedd079b3c343899079b1b9b6c4f079afafe78f1079ada5d5d6f079ab9b818bb079a990ea9bd079a78610f71079a57af48c1079a36f9548f079a163f31e10799f580df970799d4be5ca30799b3f7a7f10799932cc06d0799725da5070799518a54a1079930b2ce3707990fd710a90798eef71ae30798ce12ebd10798ad2a825f07988c3ddd7107986b4cfbf507984a57dcd30798295e7eed07980860e1390797e75f02930797c658e1e30797a54e7e110797843fd6070797632ce8a507974215b4d5079720fa39790796ffda75770796deb667b50796bd8e0f0d07969c616a7107967b3078b5079659fb38c5079638c1a98707961783c9cf0795f64198870795d4fb148b0795b3b03cbf0795926110010795710d8d2f07954fb5b32f07952e5980d307950cf8f5030794eb940e990794ca2acc730794a8bd2d6b0794874b305f079465d4d42d0794445a17b1079422daf9bd0794015779310793dfcf94e90793be434bbd07939cb29c8907937b1d861d07935984075b079337e61f1307931643cc1d0792f49d0d530792d2f1e18d0792b142479d07928f8e3e5907926dd5c49707924c18d92707922a577ae707920891a8a10791e6c7612d0791c4f8a3570791a3256dfd0791814dbfe707915f7197e707913d90f4d107911babd5750790f9c238a30790d7d41d270790b5e181d1079093ea656f079071eec6cf07904feea4c507902de9fe1507900be0d18f078fe9d31dff078fc7c0e231078fa5aa1cef078f838ecd03078f616ef135078f3f4a8857078f1d219129078efaf40a77078ed8c1f30b078eb68b49ab078e94500d1b078e72103c25078e4fcbd58d078e2d82d81f078e0b35429b078de8e313c3078dc68c4a5d078da430e52f078d81d0e2fd078d5f6c4283078d3d03028d078d1a9521d9078cf8229f21078cd5ab792d078cb32faebd078c90af3e8d078c6e2a2761078c4ba067f5078c2911ff07078c067eeb51078be3e72b97078bc14abe8f078b9ea9a2f9078b7c03d793078b59595b11078b36aa2c37078b13f649b7078af13db24d078ace8064b3078aabbe5f9f078a88f7a1cb078a662c29eb078a435bf6b7078a208706ef0789fdad593d0789daceec5d0789b7ebbefd07899503cfdd078972171d9f07894f25a70907892c2f6abb07890934677d0788e6349bed0788c33006c50788a026a6b507887d187a6b07885a058097078836edb7eb078813d11f130787f0afb4bd0787cd8977970787aa5e66490787872e7f85078763f9c1f7078740c02c4507871d81bd1b0786fa3e73290786d6f64d0f0786b3a9497d07869057671507866d00a487078649a5007707862644798b078602df0e630785df74bdad0785bc05860f078598916625078575185c990785519a680907852e17872307850a8fb87b0784e702fab90784c3714c8307849fdaac7107847c3f192b0784589e9147078434f913690784114e9e2f0783ed9f30390783c9eac81f0783a631647d0783827303f707835eafa51907833ae7468d07831719e6e70782f34784c10782cf701eb70782ab93b35b078287b24143078263cbc70f07823fe0435307821befb49f0781f7fa198d0781d3ff70b50781afffb8a307818bfaeff5078167f11531078143e226f507811fce23cd0780fbb50a490780d796d9010780b3738e7907808f4b294707806b1da7f9078046eb0923078022b34b49077ffe766d01077fda346cc5077fb5ed4939077f91a100d9077f6d4f9237077f48f8fbcf077f249d3c3b077f003c51ff077edbd63b99077eb76af79d077e92fa848b077e6e84e0e9077e4a0a0b3f077e258a020d077e0104c3e1077ddc7a4f33077db7eaa287077d9355bc67077d6ebb9b4f077d4a1c3dc1077d2577a23f077d00cdc747077cdc1eab59077cb76a4cf1077c92b0aa8d077c6df1c2ad077c492d93cb077c24641c67077bff955af1077bdac14df1077bb5e7f3d1077b91094b1d077b6c255243077b473c07b9077b224d69fd077afd59777d077ad8602eb3077ab3618e13077a8e5d9419077a69543f2d077a44458dc9077a1f317e5d0779fa180f5b0779d4f93f3d0779afd50c6307798aab75490779657c78550779404813fd07791b0e46a70778f5cf0ecf0778d08a6ad10778ab405921077885f0d8290778609be64b07783b418201077815e1a9a70777f07c5ba10777cb1196670777a5a158550777802b9fd107775ab06b430777352fb90f07770fa987970776ea1dd5410776c48ca06d07769ef5e78507767959a8dd077653b7e2dd07762e1093e107760863ba4b0775e2b154790775bcf960c90775973bdd9307757178c93907754bb02215077525e1e6810775000e14d10774da34ab690774b455a89d07748e710abd07746886d02f07744296f73d07741ca17e410773f6a6638f0773d0a5a5770773aa9f425107738493386d07735e8186230773386a29bf0773124d218f0772ec2a6be90772c602071307729fd3f15f077279a0291f07725366ac9907722d277a17077206e28fed0771e097ec610771ba478db5077193f1723b07716d95983507714733fdf1077120cca1af0770fa5f81b90770d3ec9c510770ad73efb5077086f57a35077060713a0b077039e72d790770135752c3076fecc1a825076fc6262be3076f9f84dc37076f78ddb75d076f5230bb9b076f2b7de721076f04c53835076ede06ad0d076eb74243e1076e9077faef076e69a7d063076e42d1c285076e1bf5cf7d076df513f58b076dce2c32df076da73e85a9076d804aec27076d59516481076d3251ece9076d0b4c8397076ce44126b5076cbd2fd473076c96188b03076c6efb488b076c47d80b3f076c20aed141076bf97f98c5076bd24a5ff5076bab0f24f5076b83cde5ed076b5c86a10b076b3539546f076b0de5fe41076ae68c9ca7076abf2d2dc3076a97c7afb9076a705c20a7076a48ea7eb9076a2172c8090769f9f4fab70769d27114e10769aae714a307698356f82107695bc0bd710769342462b107690c81e5f90768e4d945670768bd2a7f1507689575910f07686dba7979076845f9365f07681e31c5e30767f66426090767ce9054f30767a6b650a907677ed61741076756efa6cb07672f02fd5b0767071018f70766df16f7b70766b717979b07668f11f6c107666706132107663ef3ead3076616db7bd70765eebcc4410765c697c20b07659e6c73470765763ad5f107654e02e817076525c4a7b50764fd8012d30764d53527710764ace3e38f0764848c452f07645c2e4a4f076433c9f0ed07640b5f36fd0763e2ee1a910763ba769995076391f8b2010763697461d3076340e9a709076318587f950762efc0e9670762c722e28307629e7e68cd076275d37a4907624d2214db0762246a36790761fbabdd1f0761d2e706ad0761aa1bb11707618149da4d07615871803d07612f92a0cd076106ad39e90760ddc1497d0760b4cecd7307608bd5c3ad076062d62a13076039cffe8f076010c33f03075fe7afe953075fbe95fb5f075f9575730f075f6c4e4e3d075f43208acd075f19ec2695075ef0b11f81075ec76f735f075e9e272015075e74d82373075e4b827b5b075e2226259f075df8c32025075dcf5968ad075da5e8fd1b075d7c71db3f075d52f400e9075d296f6bf1075cffe41a25075cd6520953075cacb9374d075c8319a1dd075c597346d3075c2fc623fb075c0612371d075bdc577e01075bb295f675075b88cd9e37075b5efe7317075b352872d7075b0b4b9b37075ae167ea01075ab77d5ced075a8d8bf1c3075a6393a641075a39947825075a0f8e652d0759e5816b130759bb6d879107599152b86b07596730fb4d07593d084df5075912d8ae1b0758e8a2196f0758be648dab07589420087d075869d4879d07583f8208b707581528897d0757eac8079b0757c06080c3075795f1f29b07576b7c5ad7075740ffb71b0757167c050d0756ebf1425f0756c15f6cab075696c6819f07566c267edb0756417f6207075616d128bd0755ec1bd0a50755c15f57590755969bba7907556bd0f7a1075540ff0c7107551625f6810754eb45b3630754c05e40bd0754956f9c2107546a79c32107543f7cb353075414786a4b0753e96ce59f0753be5a22d9075393401f890753681ed94507533cf64d95075311c67a030752e68f5c1d0752bb50f1690752900b3775075264be2bc707523969cbdf07520e0e15490751e2ab05810751b7409a0d07518bced06d07516055a61f075134d5189f0751094d25730750ddbdca0f0750b22703eb07508688d08707505ae32d5b07502f3617d3075003818d6b074fd7c58b9b074fac020fd3074f8037177f074f5464a015074f288aa701074efca929ad074ed0c02589074ea4cf9801074e78d77e79074e4cd7d65d074e20d09d11074df4c1cffd074dc8ab6c83074d9c8d7005074d7067d7e5074d443aa183074d1805ca3f074cebc94f71074cbf852e7d074c933964b5074c66e5ef73074c3a8acc19074c0e27f7ed074be1bd7051074bb54b3293074b88d13c03074b5c4f89f5074b2fc619bb074b0334e899074ad69bf3e7074aa9fb38eb074a7d52b4ed074a50a26533074a23ea470d0749f72a57b30749ca62947907499d92fa95074970bb874d074943dc37dd074916f509890748ea05f98b0748bd0f051b0748901029730748630963d3074835fab167074808e40f6f0747dbc57b170747ae9ef19507478170701907475439f3d1074726fb79ed0746f9b4ff9b0746cc6681ff07469f0ffe4d074671b171a50746444ad92f074616dc32110745e965796f0745bbe6ac6507458e5fc81f074560d0c9b107453339ae3f0745059a72db0744d7f314a90744aa4390bd07447c8be43507444ecc0c1d07442104058d0743f333cd990743c55b61510743977abdbf07436991dff707433ba0c50307430da769f10742dfa5cbc10742b19be77d07428389ba330742556f40e10742274c78850741f9215e2d0741caedeec707419cb2276107416e6e04e507414021845d074111cca2b90740e36f5cf90740b509b0090740869b98df074058251471074029a61fa9073ffb1eb77b073fcc8ed8d3073f9df68099073f6f55abb7073f40ac5719073f11fa7fa7073ee3402241073eb47d3bc9073e85b1c923073e56ddc72d073e280132c5073df91c08c9073dca2e460f073d9b37e777073d6c38e9cd073d3d3149ed073d0e2104ad073cdf0816d5073cafe67d43073c80bc34b7073c51893a05073c224d89f9073bf3092153073bc3bbfce1073b94661967073b650773ab073b35a0086b073b062fd465073ad6b6d45b073aa7350505073a77aa6323073a4816eb69073a187a9a8f0739e8d56d450739b927604b073989707047073959b099eb073929e7d9e50738fa162ce30738ca3b8f8707389a57fe8107386a6b767307383a75f40507380a7773d50737da6ff2830737aa5f6cb307377a45defd07374a2345fb073719f79e450736e9c2e4750736b985151f0736893e2cd7073658ee28290736289503ab0735f832bbe50735c7c74d6307359752b4af073566d4ee4d0735364df6c9073505bdcaa30734d52466590734a481c66d073473d5e75f07344320c5a5073412625db70733e19aac110733b0c9ad2907337fef5d7507334f0bb95707331e1ebd4d0732ed2865bf0732bc28af1b07328b1f95c307325a0d161f073228f12c9f0731f7cbd5990731c69d0d7307319564d08b073164231b39073132d7e9e50731018338d50730d025046d07309ebd48f907306d4c02cf07303bd12e3b07300a4cc791072fd8becb17072fa727351b072f758601dd072f43db2da7072f1226b4b9072ee0689355072eaea0c5bd072e7ccf482b072e4af416d3072e190f2df7072de72089c1072db5282675072d83260033072d511a1335072d1f045b9f072cece4d5a3072cbabb7d69072c88884f0f072c564b46bf072c2404609f072bf1b398c5072bbf58eb4f072b8cf4545f072b5a85d003072b280d5a59072af58aef73072ac2fe8b5f072a90682a2b072a5dc7c7ef072a2b1d60a70729f868f0610729c5aa7323072992e1e4f10729600f41c507292d3285ab0728fa4bac930728c75ab2770728945f93550728615a4b1b07282e4ad5c50727fb312f370727c80d5369072794df3e41072761a6eba307272e64577f0726fb177db10726c7c05a1f0726945ee8a9072660f3252707262d7d0b710725f9fc97630725c671c4d1072592dc8f8f07255f3cf36907252b92ec270724f7de759f0724c41f8b930724905629cb07245c824c07072428a3ee0d0723f4bb0b950723c0c7a05b07238cc9a81d072358c11e87072324adff530722f09046310722bc67eecf07228834f4d9072253f753f707221faf07cf0721eb5c0c050721b6fe5c3907218295f40b07214e22cf13072119a4e8f10720e51c3d330720b088c76f07207bea8337072047416c190720128d7d9f071fddceb34f071fa90508b5071f7430794b071f3f510097071f0a669a15071ed5714141071ea070f191071e6b65a679071e364f5b6b071e012e0bd9071dcc01b329071d96ca4ccf071d6187d429071d2c3a449b071cf6e1998b071cc17dce51071c8c0ede4d071c5694c4d3071c210f7d3d071beb7f02d7071bb5e350f9071b803c62e7071b4a8a33ef071b14ccbf55071adf040061071aa92ff24b071a73509059071a3d65d5c1071a076fbdbb0719d16e437d07199b61623907196549151b07192f2557510718f8f624010718c2bb764f07188c75495d07185623984d07181fc65e3b0717e95d963d0717b2e93b6d07177c6948d7071745ddb98f07170f4688a10716d8a3b1150716a1f52ded07166b3afa330716347510e50715fda36cf90715c6c6096d07158fdce139071558e7ef47071521e72e8d0714eada99f90714b3c22c6d07147c9de0d30714456db20b07140e319af50713d6e9966f07139f959f4907136835b061071330c9c4830712f951d67f0712c1cde11f07128a3ddf2b071252a1cb6507121af9a0910711e34559690711ab84f0a9071173b8610307113bdfa52f071103fab7d90710cc0993af0710940c335507105c029173071023eca8ab070febca7399070fb39becd9070f7b610eff070f4319d49d070f0ac6384b070ed2663487070e99f9c3e7070e6180e0e5070e28fb8609070df069adcf070db7cb52ad070d7f206f1b070d4668fd8d070d0da4f871070cd4d45a33070c9bf71d37070c630d3bdf070c2a16b093070bf11375a7070bb8038577070b7ee6da55070b45bd6e95070b0c873c83070ad3443e67070a99f46e85070a6097c71f070a272e42730709edb7dabb0709b4348a2d07097aa44af907094107174d0709075ce9550708cda5bb35070893e1871107085a10470507082031f52b0707e6468b990707ac4e046307077248599907073835853b0706fe15815b0706c3e847f3070689add30507064f661c87070615111e6f0705daaed2b10705a03f3339070565c239ef07052b37e0b90704f0a021790704b5faf60907047b4858410704408841f7070405baacfb0703cadf931707038ff6ee0f07035500b7ad070319fce9ad0702deeb7dc70702a3cc6db30702689fb31f07022d6547bd0701f21d25330701b6c7452507017b63a13707013ff232ff07010472f4190700c8e5de1507008d4aea81070051a212e7070015eb50c906ffda269daf06ff9e53f30d06ff62734a5f06ff26849d1906feea87e4a306feae7d1a6f06fe726437d706fe363d364706fdfa080f1506fdbdc4bb9506fd8173351d06fd451374fd06fd08a5747b06fccc292cd506fc8f9e975106fc5305ad2d06fc165e679706fbd9a8bfc506fb9ce4aedd06fb60122e0d06fb2331366f06fae641c12906faa943c74d06fa6c3741ef06fa2f1c2a2506f9f1f278ed06f9b4ba275506f977732e5906f93a1d86ef06f8fcb92a1306f8bf4610b306f881c433b906f844338c0d06f80694128b06f7c8e5c01706f78b288d7f06f74d5c739f06f70f816b3706f6d1976d1706f6939e71ff06f6559672ab06f6177f67cf06f5d9594a1f06f59b24124d06f55cdfb8f906f51e8c36c706f4e029845506f4a1b79a3706f46336710106f424a6014106f3e606437906f3a757303106f36898bfdd06f329caeaf906f2eaeda9f506f2ac00f53706f26d04c52b06f22df9122d06f1eeddd49b06f1afb304c706f170789afd06f1312e8f8906f0f1d4dab106f0b26b74af06f072f255bd06f03369760d06eff3d0cdcb06efb428551d06ef7470042306ef34a7d2f706eef4cfb9b506eeb4e7b06106ee74efaef3

def val (i : ℕ) := (packed >>> (48*i)) &&& 0xffffffffffff
def agrees (i : ℕ) := decide (val i = PsiLog.logUpper (1024+i))
def run (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => agrees i && run (i+1) n
theorem run_sound (n i : ℕ) (h : run i n = true) : ∀ j, i ≤ j → j < i+n → agrees j = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [run,Bool.and_eq_true] at h
    intro j hj hb
    by_cases he : i = j
    · exact he ▸ h.1
    · exact ih _ h.2 _ (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem all_ok : run 0 1024 = true := by decide +kernel
theorem val_eq (i : Fin 1024) : val i.val = PsiLog.logUpper (1024+i.val) :=
  of_decide_eq_true (run_sound 1024 0 all_ok i.val (Nat.zero_le _) i.isLt)
end PsiMantissaData

namespace PsiQuickLog

theorem log_two_eq : PsiLog.logUpper 2 = 762123384806 := by
  decide +kernel

def weight (n : ℕ) : ℕ :=
  let k := Nat.log2 n
  if k < 10 then PsiLog.logUpper n else
    let d := 2 ^ (k - 10)
    let m := n / d
    (k - 10) * 762123384806 + PsiMantissaData.val (m - 1024) +
      PsiLog.upDiv (PsiLog.scale * (n - d * m)) (d * m)

theorem weight_eq (n : ℕ) : weight n = PsiFastLog.logUpper n := by
  unfold weight PsiFastLog.logUpper
  dsimp only
  by_cases hk : Nat.log2 n < 10
  · simp [hk]
  · simp only [if_neg hk]
    have hk' : 10 ≤ Nat.log2 n := Nat.le_of_not_lt hk
    have hn : 0 < n := by
      apply Nat.pos_of_ne_zero
      intro h
      subst h
      simp at hk'
    obtain ⟨h1, h2⟩ := PsiFastLog.mantissa_bounds n hn hk'
    have hv : PsiMantissaData.val (n / 2 ^ (Nat.log2 n - 10) - 1024) =
        PsiLog.logUpper (1024 + (n / 2 ^ (Nat.log2 n - 10) - 1024)) :=
      PsiMantissaData.val_eq ⟨n / 2 ^ (Nat.log2 n - 10) - 1024, by omega⟩
    have e : 1024 + (n / 2 ^ (Nat.log2 n - 10) - 1024) =
        n / 2 ^ (Nat.log2 n - 10) := by omega
    rw [e] at hv
    rw [hv, log_two_eq]

end PsiQuickLog

namespace PsiProperBound
open Finset

theorem quickWeight_bound (p : Nat) (hp : 0 < p) :
    Real.log (p : Real) ≤ (PsiQuickLog.weight p : Real) / PsiLog.scale := by
  rw [PsiQuickLog.weight_eq p]
  exact PsiFastLog.logUpper_bound p hp

theorem psi_sub_theta (b : ℕ) (hb : b ≤ 1000000000) :
    Chebyshev.psi (b : ℝ) - Chebyshev.theta (b : ℝ) ≤
      (PsiPowers.properTotal PsiQuickLog.weight 0 b 31623 29 : ℝ) / PsiLog.scale := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    PsiPowers.properTotal_eq, PsiPowers.properSum_eq]
  · rw [Nat.cast_sum, Finset.sum_div, sum_filter, sum_filter]
    apply sum_le_sum
    intro n hn
    rw [ArithmeticFunction.vonMangoldt_apply]
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hpp : IsPrimePow n
      · simpa [hpp,hp] using PsiProperBound.quickWeight_bound n.minFac (Nat.minFac_pos n)
      · simp [hpp,hp]
  · norm_num at * <;> omega
  · norm_num at * <;> omega

def prefixWeight (es : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
  (es.map (fun e => if 0 < e.1 ∧ e.1 ≤ n then e.2 else 0)).sum

theorem prefixWeight_mono (es : List (ℕ × ℕ)) {a b : ℕ} (hab : a ≤ b) :
    prefixWeight es a ≤ prefixWeight es b := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    change (if 0 < e.1 ∧ e.1 ≤ a then e.2 else 0) + prefixWeight es a ≤
      (if 0 < e.1 ∧ e.1 ≤ b then e.2 else 0) + prefixWeight es b
    apply Nat.add_le_add _ ih
    split_ifs <;> omega

def weigh (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.map fun e => (e.1, PsiQuickLog.weight e.2)

theorem prefixWeight_weigh (es : List (ℕ × ℕ)) (b : ℕ) :
    prefixWeight (weigh es) b = (es.map (PsiPowers.eventWeight PsiQuickLog.weight 0 b)).sum := by
  simp only [prefixWeight,weigh,List.map_map]
  rfl

theorem of_events {es : List (ℕ × ℕ)} (b : ℕ) (hb : b ≤ 1000000000)
    (events : weigh (PsiPowers.properEvents 31623 29 1000000000) = es) :
    Chebyshev.psi (b : ℝ) - Chebyshev.theta (b : ℝ) ≤
      (prefixWeight es b : ℝ) / PsiLog.scale := by
  have h := psi_sub_theta b hb
  rwa [← events, prefixWeight_weigh,
    ← PsiPowers.properTotal_eq_events PsiQuickLog.weight 0 b 31623 29 1000000000 hb]

end PsiProperBound

namespace PsiPowerParts

def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
  71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173]

private theorem includes_small : ∀ j : Fin 178, j.val.Prime → j.val ∈ small := by
  set_option maxRecDepth 4096 in decide +kernel

def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && small.all (fun d => decide (d ≤ 1 ∨ d = p ∨ Nat.mod p d ≠ 0))

theorem trial_correct (p : ℕ) (hp : p ≤ 31623) :
    trial p = true ↔ 2 ≤ p ∧ p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2,ha⟩
    refine ⟨h2,?_⟩
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hlt : p.minFac < 178 := by
      by_contra! hc
      have h := Nat.pow_le_pow_left hc 2
      norm_num at h
      omega
    have hprime := Nat.minFac_prime (by omega : p ≠ 1)
    have hmem := includes_small ⟨p.minFac,hlt⟩ hprime
    have h : p.minFac ≤ 1 ∨ p.minFac = p ∨ Nat.mod p p.minFac ≠ 0 := ha p.minFac hmem
    have hgt := hprime.two_le
    have hne := (Nat.not_prime_iff_minFac_lt h2).mp hn
    rcases h with h | h | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · rintro ⟨h2,hp⟩
    refine ⟨h2,?_⟩
    intro d _
    by_cases hd : Nat.mod p d = 0
    · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
    · exact Or.inr (Or.inr hd)

def powerValuesCutoff (p u cap : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 =>
    if u ≤ cap then u :: powerValuesCutoff p (u * p) cap m else []

private theorem step_le (p u : Nat) (hp : 1 ≤ p) : u ≤ u * p := by
  simpa only [Nat.mul_one] using (Nat.mul_le_mul_left u hp)

private theorem filter_above (p u cap m : Nat) (hp : 1 ≤ p)
    (hu : ¬ u ≤ cap) :
    (PsiPowers.powerValues p u m).filter (fun x => decide (x ≤ cap)) = [] := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    have hnext : ¬ u * p ≤ cap :=
      fun h => hu (Nat.le_trans (step_le p u hp) h)
    simp [PsiPowers.powerValues, hu, ih (u * p) hnext]

theorem powerValuesCutoff_eq_filter (p u cap m : Nat) (hp : 1 ≤ p) :
    powerValuesCutoff p u cap m =
      (PsiPowers.powerValues p u m).filter (fun x => decide (x ≤ cap)) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    by_cases hu : u ≤ cap
    · simp [powerValuesCutoff, PsiPowers.powerValues, hu, ih]
    · have hnext : ¬ u * p ≤ cap :=
        fun h => hu (Nat.le_trans (step_le p u hp) h)
      simp [powerValuesCutoff, PsiPowers.powerValues, hu,
        filter_above p (u * p) cap m hp hnext]

def eventsOfSpec (bases : List ℕ) : List (ℕ × ℕ) :=
  PsiProperBound.weigh (((bases.flatMap fun p =>
    (PsiPowers.powerValues p (p*p) 28).map (fun u => (u,p))).filter
      fun e => decide (e.1 ≤ 1000000000)))


private theorem zeroBase (cap m : Nat) :
    powerValuesCutoff 0 0 cap m =
      (PsiPowers.powerValues 0 0 m).filter (fun x => decide (x ≤ cap)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [powerValuesCutoff, PsiPowers.powerValues, ih]

def eventsOf (bases : List ℕ) : List (ℕ × ℕ) :=
  PsiProperBound.weigh (bases.flatMap fun p =>
    (powerValuesCutoff p (p*p) 1000000000 28).map fun u => (u,p))

theorem eventsOf_eq_spec (bases : List ℕ) : eventsOf bases = eventsOfSpec bases := by
  unfold eventsOf eventsOfSpec
  rw [List.filter_flatMap]
  apply congrArg PsiProperBound.weigh
  apply congrArg (fun f => bases.flatMap f)
  funext p
  rw [List.filter_map]
  apply congrArg (List.map (fun u => (u,p)))
  change powerValuesCutoff p (p*p) 1000000000 28 =
    (PsiPowers.powerValues p (p*p) 28).filter (fun u => decide (u ≤ 1000000000))
  cases p with
  | zero => exact zeroBase _ _
  | succ p => exact powerValuesCutoff_eq_filter _ _ _ _ (by omega)

def segment (s n : ℕ) : List (ℕ × ℕ) :=
  eventsOf ((List.range' s n).filter trial)

theorem segment_append (s n m : ℕ) :
    segment s (n+m) = segment s n ++ segment (s+n) m := by
  simp only [segment, ← List.range'_append_1, List.filter_append, eventsOf,
    List.flatMap_append, PsiProperBound.weigh, List.map_append]

theorem global_eq : PsiProperBound.weigh (PsiPowers.properEvents 31623 29 1000000000)
    = segment 0 31624 := by
  unfold PsiPowers.properEvents PsiPowers.rawEvents PsiPowers.baseList segment
  rw [List.range_eq_range', eventsOf_eq_spec]
  apply congrArg eventsOfSpec
  apply List.filter_congr
  intro p hp
  have hb := (List.mem_range'_1.mp hp).2
  have ht := trial_correct p (by omega)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using ht.symm

theorem combine {s n m : ℕ} {xs ys : List (ℕ × ℕ)}
    (first : segment s n = xs) (second : segment (s+n) m = ys) :
    segment s (n+m) = xs ++ ys := by rw [segment_append, first, second]

end PsiPowerParts

namespace PsiPowerData

def dL0 : List (ℕ × ℕ) := [(4,762123384806),(8,762123384806),(16,762123384806),(32,762123384806),(64,762123384806),(128,762123384806),(256,762123384806),(512,762123384806),(1024,762123384806),(2048,762123384806),(4096,762123384806),(8192,762123384806),(16384,762123384806),(32768,762123384806),(65536,762123384806),(131072,762123384806),(262144,762123384806),(524288,762123384806),(1048576,762123384806),(2097152,762123384806),(4194304,762123384806),(8388608,762123384806),(16777216,762123384806),(33554432,762123384806),(67108864,762123384806),(134217728,762123384806),(268435456,762123384806),(536870912,762123384806),(9,1207936985850),(27,1207936985850),(81,1207936985850),(243,1207936985850),(729,1207936985850),(2187,1207936985850),(6561,1207936985850),(19683,1207936985850),(59049,1207936985850),(177147,1207936985850),(531441,1207936985850),(1594323,1207936985850),(4782969,1207936985850),(14348907,1207936985850),(43046721,1207936985850),(129140163,1207936985850),(387420489,1207936985850),(25,1769595698969),(125,1769595698969),(625,1769595698969),(3125,1769595698969),(15625,1769595698969),(78125,1769595698969),(390625,1769595698969),(1953125,1769595698969),(9765625,1769595698969),(48828125,1769595698969),(244140625,1769595698969),(49,2139550835551),(343,2139550835551),(2401,2139550835551),(16807,2139550835551),(117649,2139550835551),(823543,2139550835551),(5764801,2139550835551),(40353607,2139550835551),(282475249,2139550835551),(121,2636513734712),(1331,2636513734712),(14641,2636513734712),(161051,2636513734712),(1771561,2636513734712),(19487171,2636513734712),(214358881,2636513734712),(169,2820191643264),(2197,2820191643264),(28561,2820191643264),(371293,2820191643264),(4826809,2820191643264),(62748517,2820191643264),(815730721,2820191643264),(289,3115151015863),(4913,3115151015863),(83521,3115151015863),(1419857,3115151015863),(24137569,3115151015863),(410338673,3115151015863),(361,3237444894971),(6859,3237444894971),(130321,3237444894971),(2476099,3237444894971),(47045881,3237444894971),(893871739,3237444894971),(529,3447512349335),(12167,3447512349335),(279841,3447512349335),(6436343,3447512349335),(148035889,3447512349335),(841,3702380919327),(24389,3702380919327),(707281,3702380919327),(20511149,3702380919327),(594823321,3702380919327),(961,3775708861061),(29791,3775708861061),(923521,3775708861061),(28629151,3775708861061),(887503681,3775708861061),(1369,3970246232016),(50653,3970246232016),(1874161,3970246232016),(69343957,3970246232016),(1681,4083115668040),(68921,4083115668040),(2825761,4083115668040),(115856201,4083115668040),(1849,4135483261718),(79507,4135483261718),(3418801,4135483261718),(147008443,4135483261718),(2209,4233282056854),(103823,4233282056854),(4879681,4233282056854),(229345007,4233282056854),(2809,4365382124734),(148877,4365382124734),(7890481,4365382124734),(418195493,4365382124734),(3481,4483299832382),(205379,4483299832382),(12117361,4483299832382),(714924299,4483299832382),(3721,4519953614096),(226981,4519953614096),(13845841,4519953614096),(844596301,4519953614096),(4489,4623108426385),(300763,4623108426385),(20151121,4623108426385),(5041,4686866090433),(357911,4686866090433),(25411681,4686866090433),(5329,4717410044183),(389017,4717410044183),(28398241,4717410044183),(6241,4804258720883),(493039,4804258720883),(38950081,4804258720883),(6889,4858566629697),(571787,4858566629697),(47458321,4858566629697),(7921,4935307881517),(704969,4935307881517),(62742241,4935307881517),(9409,5029947914715),(912673,5029947914715),(88529281,5029947914715),(10201,5074378671989),(1030301,5074378671989),(104060401,5074378671989),(10609,5095938414283),(1092727,5095938414283),(112550881,5095938414283),(11449,5137829638233),(1225043,5137829638233),(131079601,5137829638233),(11881,5158191546585),(1295029,5158191546585),(141158161,5158191546585),(12769,5197817875821),(1442897,5197817875821),(163047361,5197817875821),(16129,5326240028817),(2048383,5326240028817),(260144641,5326240028817),(17161,5360336144722),(2248091,5360336144722),(294499921,5360336144722),(18769,5409576236544),(2571353,5409576236544),(352275361,5409576236544),(19321,5425511466592),(2685619,5425511466592),(373301041,5425511466592),(22201,5501897148312),(3307949,5501897148312),(492884401,5501897148312),(22801,5516557520544),(3442951,5516557520544),(519885601,5516557520544),(24649,5559401056032),(3869893,5559401056032),(607573201,5559401056032),(26569,5600637574928),(4330747,5600637574928),(705911761,5600637574928),(27889,5627293707796),(4657463,5627293707796),(777796321,5627293707796),(29929,5666104029624),(5177717,5666104029624),(895745041,5666104029624),(32041,5703591011438),(5735339,5703591011438),(32761,5715807932990),(5929741,5715807932990),(36481,5774935706548),(6967871,5774935706548),(37249,5786389056236),(7189057,5786389056236),(38809,5808943931812),(7645373,5808943931812),(39601,5820050204302),(7880599,5820050204302),(44521,5884430248116),(9393931,5884430248116),(49729,5945248236254),(11089567,5945248236254),(51529,5964795624478),(11697083,5964795624478),(52441,5974440525162),(12008989,5974440525162),(54289,5993480163304),(12649337,5993480163304),(57121,6021435354590),(13651919,6021435354590),(58081,6030598004512),(13997521,6030598004512),(63001,6075299755456),(15813251,6075299755456)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL0 : PsiPowerParts.segment 0 256 = dL0 := by decide +kernel

def dL1 : List (ℕ × ℕ) := [(66049,6101273678937),(16974593,6101273678937),(69169,6126648150319),(18191447,6126648150319),(72361,6151450216101),(19465109,6151450216101),(73441,6159594783921),(19902511,6159594783921),(76729,6183672643049),(21253933,6183672643049),(78961,6199436520637),(22188041,6199436520637),(80089,6207234508129),(22665187,6207234508129),(85849,6245415831567),(25153757,6245415831567),(94249,6296735689153),(28934443,6296735689153),(96721,6310969048143),(30080231,6310969048143),(97969,6318017223739),(30664297,6318017223739),(100489,6331979463773),(31855013,6331979463773),(109561,6379496619633),(36264691,6379496619633),(113569,6399248856719),(38272753,6399248856719),(120409,6431400610363),(41781923,6431400610363),(121801,6437719660101),(42508549,6437719660101),(124609,6450249842751),(43986977,6450249842751),(128881,6468781376273),(46268279,6468781376273),(134689,6493014018337),(49430863,6493014018337),(139129,6510844327359),(51895117,6510844327359),(143641,6528390098003),(54439939,6528390098003),(146689,6539933633199),(56181887,6539933633199),(151321,6557024831649),(58863869,6557024831649),(157609,6579407520661),(62570773,6579407520661),(160801,6590430285939),(64481201,6590430285939),(167281,6612149740375),(68417929,6612149740375),(175561,6638709283641),(73560059,6638709283641),(177241,6643945063189),(74618461,6643945063189),(185761,6669756380589),(80062991,6669756380589),(187489,6674846721287),(81182737,6674846721287),(192721,6689977854047),(84604519,6689977854047),(196249,6699950817001),(86938307,6699950817001),(201601,6714742676341),(90518849,6714742676341),(208849,6734160604909),(95443993,6734160604909),(212521,6743742466225),(97972181,6743742466225),(214369,6748502264257),(99252847,6748502264257),(218089,6757960487117),(101847563,6757960487117),(229441,6785856570177),(109902239,6785856570177),(237169,6804068359251),(115501303,6804068359251),(241081,6813062369545),(118370771,6813062369545),(249001,6830832641239),(124251499,6830832641239),(253009,6839611223827),(127263527,6839611223827),(259081,6852649063877),(131872229,6852649063877)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL1 : PsiPowerParts.segment 256 256 = dL1 := by decide +kernel

def dL2 : List (ℕ × ℕ) := [(271441,6878269911568),(141420761,6878269911568),(273529,6882482604948),(143055667,6882482604948),(292681,6919687675756),(158340421,6919687675756),(299209,6931814765178),(163667323,6931814765178),(310249,6951733998870),(172808693,6951733998870),(316969,6963514593294),(178453547,6963514593294),(323761,6975170302740),(184220009,6975170302740),(326041,6979028242234),(186169411,6979028242234),(332929,6990521499788),(192100033,6990521499788),(344569,7009413916958),(202262003,7009413916958),(351649,7020595487504),(208527857,7020595487504),(358801,7031664489992),(214921799,7031664489992),(361201,7035329532146),(217081801,7035329532146),(368449,7046251922902),(223648543,7046251922902),(375769,7057066878568),(230346397,7057066878568),(380689,7064218198918),(234885113,7064218198918),(383161,7067776492080),(237176659,7067776492080),(398161,7088887763888),(251239591,7088887763888),(410881,7106176038738),(263374721,7106176038738),(413449,7109601311378),(265847707,7109601311378),(418609,7116420009994),(270840023,7116420009994),(426409,7126569420164),(278445077,7126569420164),(434281,7136625999060),(286191179,7136625999060),(436921,7139957855026),(288804781,7139957855026),(452929,7159739707258),(304821217,7159739707258),(458329,7166255350784),(310288733,7166255350784),(466489,7175956986912),(318611987,7175956986912),(477481,7188760760454),(329939371,7188760760454),(491401,7204558613084),(344472101,7204558613084),(502681,7217035474658),(356400829,7217035474658),(516961,7232435048908),(371694959,7232435048908),(528529,7244601276802),(384240583,7244601276802),(537289,7253638409550),(393832837,7253638409550),(546121,7262601869198),(403583419,7262601869198),(552049,7268537169054),(410172407,7268537169054),(564001,7280312506530),(423564751,7280312506530),(573049,7289061982096),(433798093,7289061982096),(579121,7294856523194),(440711081,7294856523194)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL2 : PsiPowerParts.segment 512 256 = dL2 := by decide +kernel

def dL3 : List (ℕ × ℕ) := [(591361,7306354788794),(454756609,7306354788794),(597529,7312059142070),(461889917,7312059142070),(619369,7331794495992),(487443403,7331794495992),(635209,7345677403002),(506261573,7345677403002),(654481,7362108766748),(529475129,7362108766748),(657721,7364823611656),(533411731,7364823611656),(674041,7378298187494),(553387661,7378298187494),(677329,7380973399588),(557441767,7380973399588),(683929,7386304375500),(565609283,7386304375500),(687241,7388960201980),(569722789,7388960201980),(703921,7402143952592),(590589719,7402143952592),(727609,7420339595722),(620650477,7420339595722),(734449,7425483519156),(629422793,7425483519156),(737881,7428046484484),(633839779,7428046484484),(744769,7433154561628),(642735647,7433154561628),(769129,7450848234012),(674526133,7450848234012),(776161,7455851708528),(683797841,7455851708528),(779689,7458344933238),(688465387,7458344933238),(786769,7463314485784),(697864103,7463314485784),(822649,7487830810908),(746142643,7487830810908),(829921,7492669153704),(756058031,7492669153704),(844561,7502282431364),(776151559,7502282431364),(863041,7514182024004),(801765089,7514182024004),(877969,7523609834198),(822656953,7523609834198),(885481,7528293596882),(833237621,7528293596882),(896809,7535282041778),(849278123,7535282041778),(908209,7542226348824),(865523177,7542226348824),(935089,7558261177580),(904231063,7558261177580),(942841,7562799931714),(915498611,7562799931714),(954529,7569573125380),(932574833,7569573125380),(966289,7576304850250),(949862087,7576304850250),(982081,7585216847394),(973242271,7585216847394),(994009,7591853758660),(991026973,7591853758660),(1018081,7605008591078),(1026169,7609358791126),(1038361,7615851988906),(1042441,7618007894748)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL3 : PsiPowerParts.segment 768 256 = dL3 := by decide +kernel

def dL4 : List (ℕ × ℕ) := [(1062961,7628724467213),(1067089,7630855304367),(1079521,7637223150125),(1100401,7647754951223),(1104601,7649849259719),(1125721,7660261379455),(1129969,7662332023435),(1142761,7668520660569),(1181569,7686880279445),(1190281,7690918894191),(1194649,7692932652313),(1203409,7696949137609),(1216609,7702946488631),(1229881,7708911304135),(1247689,7716814386697),(1261129,7722704641647),(1274641,7728563509657),(1324801,7749782813663),(1329409,7751691688499),(1352569,7761186666571),(1371241,7768724050863),(1394761,7778073695871),(1408969,7783645557259),(1423249,7789189325113),(1442401,7796537801103),(1471369,7807469241213),(1481089,7811089035851),(1495729,7816496480983),(1510441,7821877462171),(1515361,7823665286351),(1530169,7829011382593),(1560001,7839626219283),(1585081,7848394301063),(1630729,7864002772401),(1635841,7865723448227)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL4 : PsiPowerParts.segment 1024 256 = dL4 := by decide +kernel

def dL5 : List (ℕ × ℕ) := [(1646089,7869156742597),(1661521,7874286666181),(1666681,7875991335715),(1682209,7881089544051),(1692601,7884475263823),(1697809,7886164222111),(1708249,7889534375331),(1739761,7899583294887),(1745041,7901249221915),(1760929,7906231911533),(1852321,7934048421371),(1868689,7938884990579),(1885129,7943700377671),(1907161,7950088262757),(1957201,7964326741805),(1985281,7972158054313),(2024929,7983029020541),(2036329,7986115370999),(2042041,7987655303505),(2053489,7990728713269),(2070721,7995322779679),(2093809,8001418493851),(2105401,8004453724565),(2111209,8005968203631),(2128681,8010499164553),(2163841,8019505453499),(2193361,8026954747761),(2199289,8028438569347),(2211169,8031400218621),(2217121,8032878057053),(2229049,8035827788205),(2247001,8040237600107),(2283121,8049004516681),(2319529,8057702083147),(2343961,8063462471585)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL5 : PsiPowerParts.segment 1280 256 = dL5 := by decide +kernel

def dL6 : List (ℕ × ℕ) := [(2380849,8072046861015),(2399401,8076314052509),(2411809,8079149674011),(2430481,8083389441325),(2455489,8089017152279),(2468041,8091820242717),(2493241,8097405075689),(2505889,8100186890277),(2550409,8109868187279),(2563201,8112618686845),(2582449,8116731578029),(2588881,8118099129977),(2601769,8120829141635),(2621161,8124911491477),(2627641,8126268913405),(2647129,8130331153107),(2679769,8137068377793),(2745649,8150420231331),(2765569,8154394374073),(2778889,8157035844719),(2785561,8158354204141),(2866249,8174052435745),(2879809,8176647154659),(2886601,8177942221507),(2920681,8184394773051),(2961841,8192088180259),(2968729,8193365197393),(3003289,8199728129665),(3031081,8204792095453),(3052009,8208574822671),(3073009,8212344580519),(3094081,8216101457615),(3157729,8227295677213),(3179089,8231001899693),(3193369,8233465792327),(3200521,8234695671233)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL6 : PsiPowerParts.segment 1536 256 = dL6 := by decide +kernel

def dL7 : List (ℕ × ℕ) := [(3243601,8242046194175),(3279721,8248134313977),(3323329,8255395837087),(3352561,8260210345613),(3411409,8269776575641),(3463321,8278079291895),(3485689,8281618495467),(3500641,8283971651269),(3508129,8285146343293),(3523129,8287491968989),(3530641,8288662907997),(3568321,8294498970679),(3613801,8301461600557),(3636649,8304926450991),(3659569,8308380417061),(3728761,8318677687591),(3736489,8319815898485),(3798601,8328879415059),(3806401,8330007119389),(3892729,8342336125125),(3916441,8345674725753),(3948169,8350110482157),(3972049,8353425595107),(3988009,8355630130439),(3996001,8356730742769),(4012009,8358928667791),(4044121,8363311380633),(4068289,8366586988699),(4108729,8372024742751),(4116841,8373109073831),(4157521,8378514746609)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL7 : PsiPowerParts.segment 1792 256 = dL7 := by decide +kernel

def dL8 : List (ℕ × ℕ) := [(4214809,8386038446488),(4255969,8391381077833),(4280761,8394574239912),(4330561,8400932877617),(4338889,8401989084589),(4355569,8404098459576),(4363921,8405151631472),(4405801,8410402412115),(4456321,8416670427452),(4464769,8417711631490),(4532641,8426005957543),(4541161,8427038362674),(4566769,8430129774416),(4583881,8432185897292),(4592449,8433212518642),(4635409,8438331295995),(4669921,8442409228871),(4748041,8451529652177),(4853209,8463573713073),(4870849,8465568292126),(4897369,8468553392791),(4932841,8472520961928),(5004169,8480413406089),(5013121,8481395990074),(5031049,8483358527694),(5067001,8487273125190),(5139289,8495060755175),(5148361,8496030342022),(5166529,8497966954437),(5202961,8501829976120),(5230369,8504718361539),(5257849,8507599179127),(5276209,8509515539384)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL8 : PsiPowerParts.segment 2048 256 = dL8 := by decide +kernel

def dL9 : List (ℕ × ℕ) := [(5331481,8515244660919),(5340721,8516196618919),(5442889,8526614117747),(5470921,8529438206865),(5480281,8530377960280),(5508409,8533192410863),(5527201,8535064716856),(5555449,8537867211394),(5621641,8544378719442),(5650129,8547157604069),(5669161,8549006299643),(5678689,8549929483099),(5707321,8552694391768),(5726449,8554533809071),(5755201,8557287178046),(5812921,8562773317181),(5841889,8565506155638),(5870929,8568232218453),(5938969,8574566869797),(5958481,8576370086997),(5987809,8579069379946),(6046681,8584448166598),(6086089,8588019461486),(6115729,8590690340809),(6135529,8592467329393),(6265009,8603948276160),(6355441,8611826974750),(6405961,8616179757370),(6446521,8619649618895),(6466849,8621380451924),(6497401,8623971603459),(6507601,8624833965430),(6538249,8627417000586)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL9 : PsiPowerParts.segment 2304 256 = dL9 := by decide +kernel

def dL10 : List (ℕ × ℕ) := [(6651241,8636836548904),(6713281,8641940673178),(6723649,8642789061698),(6806881,8649552706031),(6848689,8652918989464),(6869641,8654598274200),(6932689,8659620794398),(7006609,8665451550706),(7059649,8669597526475),(7070281,8670424848919),(7091569,8672077628593),(7134241,8675375753217),(7166329,8677842870502),(7198489,8680304464388),(7219969,8681942470607),(7230721,8682760559542),(7252249,8684394913581),(7284601,8686841898587),(7327849,8690096096973),(7349521,8691719591513),(7360369,8692530440721),(7392961,8694959406684),(7447441,8698995796970),(7458361,8699801299924),(7513081,8703819986713),(7557001,8707024394027),(7579009,8708623102391),(7656289,8714200346508),(7711729,8718166842455),(7778521,8722907826385),(7789681,8723696006699),(7823209,8726057163266),(7845601,8727628455406),(7856809,8728413260212)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL10 : PsiPowerParts.segment 2560 256 = dL10 := by decide +kernel

def dL11 : List (ℕ × ℕ) := [(7946761,8734671613579),(8025889,8740118603083),(8048569,8741669942305),(8082649,8743992854771),(8128201,8747082457065),(8162449,8749393974716),(8185321,8750932291153),(8288641,8757828204662),(8334769,8760879227070),(8392609,8764681137829),(8427409,8766955990015),(8462281,8769226145323),(8508889,8772245746258),(8567329,8776008622957),(8637721,8780507142016),(8720209,8785732257420),(8743849,8787220598088),(8779369,8789449338384),(8814961,8791673570100),(8826841,8792413981915),(8994001,8802727733288),(9006001,8803460740989),(9066121,8807118467273),(9114361,8810035912452),(9138529,8811491737235),(9223369,8816571997464),(9247681,8818019199392),(9296401,8820907901243),(9369721,8825226773613),(9406489,8827379864728)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL11 : PsiPowerParts.segment 2816 256 = dL11 := by decide +kernel

def dL12 : List (ℕ × ℕ) := [(9480241,8831673439375),(9504889,8833100913137),(9541921,8835238654922),(9665881,8842334591224),(9728161,8845865459752),(9740641,8846570274849),(9840769,8852192589509),(10004569,8861267974191),(10029889,8862657562395),(10042561,8863351698470),(10118761,8867507337505),(10156969,8869579281937),(10182481,8870958412277),(10259209,8875085454421),(10297681,8877143180888),(10349089,8879880839373),(10374841,8881247116680),(10426441,8883974588519),(10569001,8891440436188),(10582009,8892116642558),(10608049,8893467808962),(10621081,8894142770018),(10699441,8898183858274),(10883401,8907555702754),(10896601,8908222073395),(10936249,8910218765577),(10975969,8912211838380),(11015761,8914201304896),(11042329,8915525618848)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL12 : PsiPowerParts.segment 3072 256 = dL12 := by decide +kernel

def dL13 : List (ℕ × ℕ) := [(11082241,8917509103805),(11095561,8918169471110),(11175649,8922123367593),(11202409,8923438179742),(11282881,8927373208804),(11296321,8928027679971),(11363641,8931294205043),(11377129,8931946347131),(11485321,8937149605739),(11498881,8937798285125),(11607649,8942973988861),(11648569,8944908613759),(11785489,8951332888734),(11895601,8956445418888),(11950849,8958992796883),(11978521,8960264276107),(11992369,8960899464762),(12020089,8962168742293),(12033961,8962802832007),(12187081,8969753790159),(12243001,8972270555866),(12327121,8976034935706),(12369289,8977912303617),(12439729,8981034144273),(12453841,8981657450149),(12482089,8982903002857),(12524521,8984768690310),(12538681,8985389883289),(12581209,8987251359253),(12652249,8990346832971),(12666481,8990964883326),(12752041,8994665907434),(12823561,8997740606143),(12837889,8998354515451)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL13 : PsiPowerParts.segment 3328 256 = dL13 := by decide +kernel

def dL14 : List (ℕ × ℕ) := [(12909649,9001418930877),(13010449,9005694814484),(13053769,9007522257916),(13082689,9008738868329),(13126129,9010561263562),(13184161,9012986434757),(13227769,9014801809209),(13271449,9016614191288),(13388281,9021432655510),(13476241,9025032696534),(13490929,9025631559047),(13520329,9026828306424),(13623481,9031006694096),(13667809,9032792582220),(13697401,9033981564812),(13756681,9036355679737),(13830961,9039316132652),(13890529,9041678769175),(13935289,9043447420841),(13980121,9045213232060),(14145121,9051663718317),(14190289,9053416393849),(14205361,9053999998722),(14280841,9056913385562),(14386849,9060979201532),(14417209,9062138107092),(14462809,9063874178322),(14600041,9069066005375),(14615329,9069641364649),(14691889,9072513653515)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL14 : PsiPowerParts.segment 3584 256 = dL14 := by decide +kernel

def dL15 : List (ℕ × ℕ) := [(14799409,9076522293826),(14830201,9077664940385),(14845609,9078235818671),(14922769,9081085772456),(15031129,9085063337968),(15062161,9086197147357),(15124321,9088461264616),(15264649,9093538546084),(15295921,9094663653939),(15342889,9096349159976),(15358561,9096910421629),(15389929,9098032086157),(15437041,9099712440364),(15452761,9100271988245),(15547249,9103623308766),(15578809,9104738149472),(15737089,9110295460055),(15912121,9116376233294),(16008001,9119678898780),(16024009,9120228379830),(16056049,9121326518805),(16104169,9122971673567),(16152361,9124614370425),(16168441,9125161391113),(16216729,9126800822173),(16394401,9132791241727),(16410601,9133334210410),(16459249,9134961509516),(16589329,9139289235884),(16638241,9140907751726),(16736281,9144137653368),(16752649,9144675049058)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL15 : PsiPowerParts.segment 3840 256 = dL15 := by decide +kernel

def dL16 : List (ℕ × ℕ) := [(16801801,9146285924031),(16900321,9149500087727),(17032129,9153771075546),(17048641,9154303526154),(17081689,9155368170695),(17131321,9156963464087),(17247409,9160675984835),(17280649,9161734479802),(17297281,9162263599931),(17447329,9167011723264),(17648401,9173311162212),(17732521,9175925561900),(17783089,9177490826318),(17799961,9178012416274),(17884441,9180615180492),(17901361,9181135290060),(17986081,9183730681704),(18003049,9184249319264),(18088009,9186837379978),(18139081,9188387686246),(18156121,9188903646159),(18241441,9191481271636),(18258529,9191995782905),(18344089,9194566177338),(18395521,9196105151175),(18464209,9198154090166),(18722929,9205804019207),(18809569,9208341900548),(18826921,9208849055358),(18913801,9211379926617)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL16 : PsiPowerParts.segment 4096 256 = dL16 := by decide +kernel

def dL17 : List (ℕ × ℕ) := [(18983449,9213400623845),(19035769,9214913944670),(19123129,9217430911319),(19280881,9221947624378),(19333609,9223448777582),(19439281,9226445404203),(19545241,9229433885966),(19562929,9229931402540),(19722481,9234396708980),(19775809,9235881420887),(19811401,9236869967707),(19864849,9238350901857),(19918369,9239830286648),(20079361,9244255654858),(20097289,9244746508263),(20187049,9247196182325),(20313049,9250617104480),(20367169,9252079652815),(20403289,9253053749515),(20421361,9253540690005),(20457529,9254513493554),(20675209,9260332309231),(20693401,9260815610640),(20802721,9263712239955),(20857489,9265157909036),(21003889,9269003197866),(21077281,9270920811008),(21132409,9272356620954),(21187609,9273790974464)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL17 : PsiPowerParts.segment 4352 256 = dL17 := by decide +kernel

def dL18 : List (ℕ × ℕ) := [(21353641,9278082014195),(21501769,9281882446846),(21520321,9282356783182),(21557449,9283304433460),(21613201,9284724175525),(21631801,9285197287241),(21687649,9286614589190),(21743569,9288030471987),(21836929,9290385693689),(21893041,9291796731027),(22005481,9294612983179),(22118209,9297422040306),(22287841,9301622017950),(22306729,9302087912708),(22363441,9303483625300),(22401289,9304413248335),(22572001,9308587047782),(22648081,9310436909316),(22877089,9315967893233),(22915369,9316887024903),(22934521,9317346110828),(22972849,9318264091744),(23030401,9319639818821),(23049601,9320097757512),(23164969,9322842535090),(23203489,9323755940399),(23338561,9326947085261),(23629321,9333753634734)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL18 : PsiPowerParts.segment 4608 256 = dL18 := by decide +kernel

def dL19 : List (ℕ × ℕ) := [(23726641,9336013400961),(23785129,9337366738273),(23902321,9340068795538),(24039409,9343213009008),(24098281,9344557520212),(24196561,9346795211215),(24314761,9349474224646),(24334489,9349919912061),(24373969,9350811106907),(24433249,9352146726402),(24512401,9353924792239),(24571849,9355256278042),(24671089,9357472320948),(24690961,9357914780041),(24730729,9358799520853),(24870169,9361890696300),(24930049,9363212577483),(24990001,9364533224060),(25030009,9365412657208),(25090081,9366730314005),(25110121,9367169416093),(25210441,9369361250258),(25230529,9369799302700),(25391521,9373296061717),(25512601,9375911352316),(25593481,9377651429811),(25775929,9381556393845),(25816561,9382422321500),(25877569,9383720105736),(25999801,9386310748003),(26020201,9386741759721),(26081449,9388034457931),(26142769,9389325300958),(26204161,9390614966644)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL19 : PsiPowerParts.segment 4864 256 = dL19 := by decide +kernel

def dL20 : List (ℕ × ℕ) := [(26491609,9396612705081),(26553409,9397893523444),(26697889,9400876861114),(26739241,9401727711423),(26822041,9403427439312),(26925721,9405548247285),(27008809,9407242084070),(27133681,9409777956626),(27321529,9413570993970),(27363361,9414412081226),(27384289,9414832222965),(27426169,9415672346475),(27678121,9420699651500),(27804529,9423204710311),(27867841,9424455260649),(27888961,9424871584368),(28058209,9428197770568),(28121809,9429442657324),(28185481,9430685823502),(28334329,9433581609232),(28440889,9435645102372),(28590409,9438527872633),(28633201,9439350090867)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL20 : PsiPowerParts.segment 5120 256 = dL20 := by decide +kernel

def dL21 : List (ℕ × ℕ) := [(28955161,9445497054849),(29019769,9446722516743),(29084449,9447946311303),(29149201,9449169047594),(29235649,9450797049056),(29300569,9452016319985),(29343889,9452828516950),(29365561,9453234540446),(29495761,9455666640146),(29560969,9456880526658),(29604481,9457689139742),(29626249,9458093371958),(29691601,9459304584060),(29931841,9463735003586),(29997529,9464940020988),(30019441,9465341595724),(30063289,9466144012327),(30261001,9469747512375),(30283009,9470147334785),(30327049,9470946253118),(30459361,9473339530974),(30481441,9473737760241),(30547729,9474932160335),(30591961,9475727610762),(30880249,9480883915977),(30946969,9482070581621),(31013761,9483255683770),(31058329,9484045137468),(31147561,9485622346410),(31259281,9487590822133),(31618129,9493865917103)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL21 : PsiPowerParts.segment 5376 256 = dL21 := by decide +kernel

def dL22 : List (ℕ × ℕ) := [(31798321,9496990085615),(31820881,9497379844932),(31888609,9498548847267),(31933801,9499327400189),(31956409,9499716332283),(32001649,9500494059346),(32024281,9500882854122),(32137561,9502823945290),(32296489,9505536056566),(32364721,9506696150708),(32410249,9507468958043),(32501401,9509012945094),(32615521,9510940019883),(32684089,9512094429945),(32913169,9515934180985),(32959081,9516700524698),(32982049,9517083629795),(33051001,9518231611591),(33396841,9523954405121),(33443089,9524715181025),(33535681,9526235155461),(33651601,9528132042624),(33721249,9529268815143),(33790969,9530404152808),(33884041,9531916288643),(33953929,9533049156961),(34093921,9535311138909),(34140649,9536064099963),(34210801,9537192446954),(34234201,9537568476922),(34304449,9538695282101),(34351321,9539445930092),(34421689,9540571069916),(34445161,9540945690387),(34562641,9542817645887),(34586161,9543191502083)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL22 : PsiPowerParts.segment 5632 256 = dL22 := by decide +kernel

def dL23 : List (ℕ × ℕ) := [(34774609,9546178799821),(34845409,9547297073611),(35081929,9551016039932),(35129329,9551758326098),(35271721,9553982182606),(35438209,9556570885518),(35772361,9561730325974),(35844169,9562832900321),(36084049,9566499775002),(36132121,9567231684730),(36348841,9570519141578),(36445369,9571977138274),(36517849,9573069488948),(36566209,9573797039914),(36638809,9574887344364),(36808489,9577427590867),(36881329,9578514303280),(36954241,9579600181120),(37075921,9581407280704),(37100281,9581768486889),(37222201,9583572029421),(37368769,9585732524494),(37466641,9587170499656),(37589161,9588965445085),(37613689,9589323942354),(37736449,9591115378371)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL23 : PsiPowerParts.segment 5888 256 = dL23 := by decide +kernel

def dL24 : List (ℕ × ℕ) := [(37834801,9592546335286),(37982569,9594689284870),(38105929,9596471775739),(38402809,9600738277194),(38427601,9601093187338),(38477209,9601802435141),(38576521,9603219559708),(38651089,9604281091920),(38700841,9604988287056),(38800441,9606401314202),(39025009,9609574114145),(39150049,9611332657535),(39225169,9612386614797),(39300361,9613439338552),(39325441,9613790171873),(39400729,9614841553443),(39526369,9616591922400),(39677401,9618688560016),(39702601,9619037500401),(39828721,9620781207207),(39904489,9621825928840),(39980329,9622869879128),(40056241,9623912619203),(40157569,9625301549244),(40233649,9626342205968),(40360609,9628074156802),(40436881,9629112193598),(40462321,9629457843124),(40538689,9630494574900),(40615129,9631530113129),(40691641,9632564893505),(40819321,9634287078311),(40921609,9635662972879)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL24 : PsiPowerParts.segment 6144 256 = dL24 := by decide +kernel

def dL25 : List (ℕ × ℕ) := [(41229241,9639780356127),(41306329,9640807403844),(41589601,9644564563339),(41615401,9644905602926),(41847961,9647969153769),(41899729,9648648808623),(42003361,9650006859254),(42133081,9651702171573),(42523441,9656772065038),(42627841,9658120125410),(42863209,9661147334439),(42915601,9661818894333),(42941809,9662154418034),(43072969,9663831116451),(43151761,9664835746240),(43178041,9665170554896),(43256929,9666173962263),(43309561,9666842459991),(43546801,9669845781258),(43652449,9671177916998),(43811161,9673173099277),(44049769,9676159000789),(44262409,9678806434069)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL25 : PsiPowerParts.segment 6400 256 = dL25 := by decide +kernel

def dL26 : List (ℕ × ℕ) := [(44342281,9679797679661),(44368921,9680127764080),(44528929,9682106786548),(44609041,9683095062262),(44742721,9684739954344),(44769481,9685068755668),(44903401,9686710700093),(44930209,9687038912519),(45010681,9688022570915),(45144961,9689660308861),(45333289,9691948817977),(45387169,9692601831572),(45711121,9696511789535),(45738169,9696837088833),(45954841,9699435256133),(45981961,9699759500074),(46117681,9701379860465),(46144849,9701703531707),(46280809,9703321031625),(46553329,9706548720467),(46607929,9707193122778),(46635241,9707515087996),(46689889,9708158924408),(46799281,9709445467316),(47018449,9712014045748),(47100769,9712975811200),(47183161,9713936549406),(47210641,9714256733340),(47375689,9716175322893),(47596201,9718728245636),(47706649,9720002487610),(47761921,9720639055246)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL26 : PsiPowerParts.segment 6656 256 = dL26 := by decide +kernel

def dL27 : List (ℕ × ℕ) := [(47844889,9721593124230),(48260809,9726351640064),(48288601,9726668046177),(48427681,9728249258410),(48455521,9728565119150),(48539089,9729512520276),(48594841,9730143607349),(48678529,9731089468896),(48762289,9732034698121),(48874081,9733293620744),(48958009,9734236777775),(49014001,9734865159907),(49182169,9736748154414),(49266361,9737688533082),(49378729,9738941002450),(49547521,9740817035483),(49603849,9741441669170),(49801249,9743625008477),(49970761,9745493073382),(50112241,9747047461157),(50452609,9750768840303),(50537881,9751697133323),(50708641,9753551545468),(50794129,9754477666645),(50822641,9754786084945),(51136801,9758174024570),(51251281,9759403387587)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL27 : PsiPowerParts.segment 6912 256 = dL27 := by decide +kernel

def dL28 : List (ℕ × ℕ) := [(51509329,9762164353529),(51652969,9763695365742),(51739249,9764612814622),(51940849,9766750839257),(51998521,9767360916360),(52027369,9767665743435),(52113961,9768580055991),(52258441,9770101997818),(52374169,9771318103691),(52461049,9772229385092),(52519009,9772836430757),(52606009,9773746287661),(53042089,9778284812427),(53246209,9780396275038),(53392249,9781902125437),(53421481,9782202949319),(53597041,9784006659806),(53743561,9785507576766),(53772889,9785807416225),(54007801,9788203846227),(54037201,9788503114498),(54302161,9791192057354),(54656449,9794767223570),(54922921,9797441070067),(55011889,9798330802457)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL28 : PsiPowerParts.segment 7168 256 = dL28 := by decide +kernel

def dL29 : List (ℕ × ℕ) := [(55249489,9800700121321),(55517401,9803359595718),(55606849,9804244554020),(55636681,9804539487396),(55905529,9807189544685),(55965361,9807777597439),(56055169,9808659165788),(56085121,9808952760258),(56235001,9810420027954),(56355049,9811592371345),(56505289,9813055967076),(56595529,9813933314775),(56685841,9814809807573),(56806369,9815977482304),(56866681,9816560854971),(56957209,9817435411288),(56987401,9817726672557),(57138481,9819182285406),(57168721,9819473084476),(57350329,9821216726881),(57410929,9821797327086),(57501889,9822667729471),(57592921,9823537290432),(57623281,9823827093180),(57805609,9825563849821),(57866449,9826142159607),(58079641,9828163776080),(58354321,9830757720190),(58415449,9831333305315),(58507201,9832196043213),(58813561,9835067207162),(58874929,9835640541348)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL29 : PsiPowerParts.segment 7424 256 = dL29 := by decide +kernel

def dL30 : List (ℕ × ℕ) := [(58997761,9836786313610),(59089969,9837644934413),(59151481,9838216926342),(59274601,9839360018281),(59336209,9839931118909),(59552089,9841927564430),(59644729,9842782180955),(59706529,9843351507292),(59923081,9845341757705),(60109009,9847044886909),(60171049,9847612010902),(60202081,9847895536334),(60668521,9852138502757),(60730849,9852703006229),(61105489,9856083954264),(61199329,9856927641255),(61293241,9857770537664),(61481281,9859454537902),(61669609,9861135962891),(61889689,9863094452135),(61984129,9863932636433),(62047129,9864491118532),(62078641,9864770324126),(62141689,9865328380969),(62425801,9867836067069),(62520649,9868670786991),(62710561,9870338187493),(62837329,9871448384705),(62932489,9872280227661)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL30 : PsiPowerParts.segment 7680 256 = dL30 := by decide +kernel

def dL31 : List (ℕ × ℕ) := [(62995969,9872834486836),(63186601,9874495589921),(63218401,9874772266224),(63409369,9876430446466),(63888049,9880564920460),(64144081,9882763669569),(64176121,9883038272873),(64272289,9883861397470),(64625521,9886874578480),(64850809,9888787655609),(64947481,9889606624801),(65108761,9890970038880),(65302561,9892603988327),(65399569,9893420120672),(65431921,9893691940534),(65496649,9894235513213),(65626201,9895321853040),(65788321,9896678337090),(65885689,9897491318016),(65983129,9898303831745),(66373609,9901547629485),(66601921,9903435368724),(66699889,9904243503046),(66765241,9904781885464),(66896041,9905857860087),(67092481,9907469850328)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL31 : PsiPowerParts.segment 7936 256 = dL31 := by decide +kernel

def dL32 : List (ℕ × ℕ) := [(67387681,9909883347815),(67551961,9911221995551),(67584841,9911489646873),(67749361,9912826471326),(67782289,9913093212480),(67848169,9913627474690),(67947049,9914427960109),(68277169,9917092797363),(68376361,9917890700574),(68442529,9918422250472),(68674369,9920281713211),(68740681,9920811980847),(68773849,9921077307012),(68840209,9921607319530),(69072721,9923461406989),(69172489,9924254704705),(69372241,9925839776525),(69772609,9929003461563),(69939769,9930319044632),(70040161,9931107538964),(70174129,9932158069668),(70341769,9933469885674),(70375321,9933732173753),(70879561,9937657010527),(70946929,9938179592099),(71048041,9938962347672),(71081761,9939223390319),(71284249,9940786923174),(71351809,9941308018732)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL32 : PsiPowerParts.segment 8192 256 = dL32 := by decide +kernel

def dL33 : List (ℕ × ℕ) := [(71588521,9943128647474),(71690089,9943907951376),(72267001,9948314419358),(72471169,9949865211308),(72607441,9950897980304),(72709729,9951672284267),(72880369,9952960612612),(72914521,9953218230144),(72982849,9953733465208),(73324969,9956304219284),(73496329,9957587615942),(73633561,9958613159918),(73908409,9960661382664),(73942801,9960917321124),(74114881,9962194871499),(74356129,9963981805935),(74425129,9964491428212),(74459641,9964746416994),(74666881,9966274223612),(74770609,9967037773353),(75047569,9969070376416),(75151561,9969831459055),(75290329,9970845651462),(75359761,9971352221846),(75498721,9972365013269),(75568249,9972871234092),(75672601,9973629750202)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL33 : PsiPowerParts.segment 8448 256 = dL33 := by decide +kernel

def dL34 : List (ℕ × ℕ) := [(75811849,9974640446814),(75916369,9975397802082),(76020961,9976155041495),(76230361,9977666974238),(76335169,9978422248541),(76405081,9978925687931),(76510009,9979680040822),(76615009,9980433934158),(76755121,9981438398418),(77070841,9983695150606),(77141089,9984196295377),(77492809,9986696890157),(77563249,9987196668170),(77774761,9988693506752),(77810041,9988942942240),(77986561,9990188875755),(78092569,9990935487852),(78127921,9991184471463),(78304801,9992427362348),(78517321,9993917552133),(78552769,9994165860992),(78623689,9994661694208),(78978769,9997139188171),(79085449,9997881098264),(79619929,10001583880548),(79727041,10002322909972),(79798489,10002815522708),(79941481,10003799755768),(80120401,10005028974324)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL34 : PsiPowerParts.segment 8704 256 = dL34 := by decide +kernel

def dL35 : List (ℕ × ℕ) := [(80335369,10006501753015),(80442961,10007237485655),(80478841,10007482693422),(80982001,10010909381208),(81018001,10011153390926),(81126049,10011886398678),(81198121,10012374310902),(81234169,10012618429824),(81522841,10014568566753),(81739681,10016028741398),(81775849,10016271996183),(81884401,10017001222712),(82065481,10018215669667),(82210489,10019186219444),(82646281,10022092739054),(82864609,10023543388381),(82973881,10024267703798),(83302129,10026438427188),(83411689,10027160839018),(83484769,10027642130804),(83740801,10029325863312),(83850649,10030046381536),(83923921,10030526412570),(84143929,10031965878017),(84290761,10032924371094),(84400969,10033642588654),(84621601,10035078086498),(84695209,10035555822870),(84805681,10036272376382)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL35 : PsiPowerParts.segment 8960 256 = dL35 := by decide +kernel

def dL36 : List (ℕ × ℕ) := [(85026841,10037704342989),(85137529,10038419446439),(85359121,10039848724171),(85396081,10040086404236),(85692049,10041988468269),(86062729,10044361583904),(86136961,10044835408984),(86174089,10045072372697),(86359849,10046256272682),(86694721,10048384054587),(86843761,10049328347508),(86918329,10049799936741),(87179569,10051449743084),(87254281,10051920827757),(87291649,10052156370094),(87403801,10052862089506),(87815641,10055446311909),(87928129,10056150024327),(88190881,10057790686750),(88303609,10058492800958),(88416409,10059194517146),(88604569,10060363315079),(88717561,10061063839055),(88755241,10061297380182),(88943761,10062463995319),(88981489,10062696843293),(89056969,10063163133212),(89094721,10063396278171),(89510521,10065955839937),(89548369,10066188393158),(89624089,10066652811462)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL36 : PsiPowerParts.segment 9216 256 = dL36 := by decide +kernel

def dL37 : List (ℕ × ℕ) := [(89737729,10067349390657),(89851441,10068045871840),(90079081,10069436680067),(90193009,10070131498496),(90459121,10071751441745),(90649441,10072906584498),(90878089,10074291650657),(90992521,10074983360552),(91145209,10075905092994),(91221601,10076365910943),(91910569,10080502200218),(92179201,10082106609857),(92409769,10083480141006),(92525161,10084166097044),(92602129,10084623464609),(92717641,10085308660428),(92756161,10085537154116),(92987449,10086906029570),(93103201,10087589899927),(93334921,10088956601837),(93644329,10090776043907),(93683041,10091003403631),(93876721,10092138511714),(94031809,10093045980344),(94458961,10095537943735),(94497841,10095763901060)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL37 : PsiPowerParts.segment 9472 256 = dL37 := by decide +kernel

def dL38 : List (ℕ × ℕ) := [(94731289,10097120485495),(94848121,10097797988018),(94926049,10098249718350),(95043001,10098926479272),(95394289,10100954821249),(95433361,10101179669585),(95667961,10102529591850),(95785369,10103203771019),(95863681,10103653285176),(96098809,10104999808622),(96255721,10105896728444),(96373489,10106568892831),(96609241,10107912218041),(96687889,10108359446495),(96805921,10109030425926),(97042201,10110370385416),(97160449,10111039821492),(97199881,10111262936676),(97436641,10112600632444),(97673689,10113936251402),(97752769,10114381397810),(98029801,10115937070372),(98148649,10116603082079),(98465929,10118377382459),(98585041,10119041962992),(98624761,10119263460097),(98823481,10120370142996),(98982601,10121254616729),(99341089,10123242218041),(99460729,10123903776970)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL38 : PsiPowerParts.segment 9728 256 = dL38 := by decide +kernel

def dL39 : List (ℕ × ℕ) := [(100140049,10127645993177),(100180081,10127865455956),(100741369,10130937156936),(100781521,10131156357819),(101223721,10133563118233),(101344489,10134218542928),(101384761,10134437046829),(101586241,10135528611696),(101828281,10136836688496),(101868649,10137054672562),(101989801,10137708020117),(102070609,10138143642790),(102232321,10139013939540),(102677689,10141403581063),(102799321,10142054350633),(102839881,10142271302415),(103042801,10143355120194),(103205281,10144221303291),(103286569,10144653925955),(103408561,10145302818027),(103571329,10146167468905),(103652761,10146599666872),(103897249,10147894733463),(104264521,10149834710401),(104509729,10151126311842)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL39 : PsiPowerParts.segment 9984 256 = dL39 := by decide +kernel

def dL40 : List (ℕ × ℕ) := [(104919049,10153275054375),(105001009,10153704551104),(105124009,10154348041725),(105247081,10154991197977),(105411289,10155848266353),(105493441,10156276758804),(105534529,10156490587793),(105863521,10158201723816),(106110601,10159483454938),(106151809,10159697035285),(106357969,10160763445079),(106523041,10161616027556),(106729561,10162680868027),(106770889,10162893786623),(106853569,10163319211734),(106977649,10163957473128),(107267449,10165444611634),(107516161,10166717685585),(107972881,10169048302521),(108139201,10169894487173),(108722329,10172850813107),(108764041,10173061770825),(108847489,10173483281732),(109265209,10175589142211),(109348849,10176009685797),(109390681,10176219997891),(109474369,10176640622079),(109767529,10178110717424),(109977169,10179159789507)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL40 : PsiPowerParts.segment 10240 256 = dL40 := by decide +kernel

def dL41 : List (ℕ × ℕ) := [(110229001,10180417012383),(110271001,10180626522983),(110523169,10181882150933),(110859841,10183554253326),(110901961,10183763127116),(111492481,10186682844813),(111661489,10187515571271),(112126921,10189802204636),(112296409,10190632572942),(112381201,10191047404570),(112508449,10191669769642),(112635769,10192291430602),(112933129,10193740802899),(113018161,10194154775650),(113188321,10194981864476),(113443801,10196221138285),(113571649,10196840310115),(113699569,10197459404500),(113784889,10197871592170),(114211969,10199931374410),(114297481,10200342637034),(114682681,10202192359810),(114725521,10202397799203),(114982729,10203628748503),(115111441,10204243764306),(115197289,10204653723898),(115326121,10205268128609)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL41 : PsiPowerParts.segment 10496 256 = dL41 := by decide +kernel

def dL42 : List (ℕ × ℕ) := [(115627009,10206700545776),(116014441,10208539574015),(116229961,10209559983473),(116402521,10210375569151),(116618401,10211394314500),(117310561,10214647609276),(117440569,10215256419378),(117657409,10216270654011),(117787609,10216878566493),(117917881,10217486180545),(117961321,10217688743483),(118091689,10218295910153),(118439689,10219913582602),(118570321,10220519559591),(118613881,10220721527193),(118875409,10221932517154),(119006281,10222537308710),(119617969,10225355685563),(119661721,10225556766695),(119880601,10226561510832),(120055849,10227364586846),(120406729,10228968981330),(120538441,10229569953179),(120714169,10230370835702),(120846049,10230971078588),(121066009,10231970852783)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL42 : PsiPowerParts.segment 10752 256 = dL42 := by decide +kernel

def dL43 : List (ℕ × ℕ) := [(121594729,10234366521199),(122036209,10236359112269),(122257249,10237353748993),(122301481,10237552647623),(122522761,10238546493527),(122567041,10238745248340),(122832889,10239936198108),(122921569,10240333133713),(123054649,10240927892678),(123498769,10242908352652),(123587689,10243304145175),(123632161,10243502041436),(123899161,10244687853496),(124300201,10246464514277),(124523281,10247450375668),(124567921,10247647208669),(124791241,10248631940047),(124835929,10248828843992),(124925329,10249222299446),(125372809,10251188100489),(125731369,10252758130433),(126315121,10255304761759),(126405049,10255695837951),(126585001,10256477921423),(126720049,10257064084451),(126810121,10257454813530)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL43 : PsiPowerParts.segment 11008 256 = dL43 := by decide +kernel

def dL44 : List (ℕ × ℕ) := [(127080529,10258625752346),(127215841,10259211014036),(127396369,10259990601913),(127667401,10261158775887),(127938721,10262326054504),(128074489,10262909040234),(128165041,10263297491490),(128346241,10264074188471),(128845201,10266207485443),(128890609,10266400992875),(129254161,10267949464734),(129572689,10269302794844),(129800449,10270268091275),(129937201,10270847187989),(130210921,10272003891880),(130484929,10273159717901),(130804969,10274506349993),(130942249,10275082949608),(131033809,10275467394233),(131492089,10277386597527),(131583841,10277770237314),(131859289,10278919685778),(131997121,10279494009879),(132043081,10279685429034),(132181009,10280259353423),(132319009,10280833211267),(132687361,10282361504406)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL44 : PsiPowerParts.segment 11264 256 = dL44 := by decide +kernel

def dL45 : List (ℕ × ℕ) := [(132871729,10283124855103),(133379401,10285221241972),(133425601,10285411732552),(134073241,10288073594268),(134258569,10288832991036),(134397649,10289402161879),(134490409,10289781565477),(134954689,10291676034200),(135047641,10292054653907),(135326689,10293189340753),(135885649,10295455402432),(136352329,10297340322924),(136445761,10297716803421),(136632721,10298469571356),(136866601,10299409839252),(136913401,10299597854236),(137288089,10301100304106),(137334961,10301288062240),(137616361,10302413201748),(137898049,10303537510617)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL45 : PsiPowerParts.segment 11520 256 = dL45 := by decide +kernel

def dL46 : List (ℕ × ℕ) := [(138697729,10306716181438),(138744841,10306902919146),(138839089,10307276394563),(138980521,10307836037150),(139263601,10308954563659),(139405249,10309513637368),(139546969,10310072142854),(139736041,10310816501983),(139877929,10311374377881),(139972561,10311746337159),(140019889,10311932002378),(140161921,10312489564055),(140730769,10314716235127),(140825689,10315086752667),(141300769,10316938405978),(141538609,10317862800043),(141681409,10318417362061),(141824281,10318971364988),(142157929,10320263109201),(142253329,10320632072834),(142396489,10321184961444),(142539721,10321737603171),(142587481,10321921837693),(142874209,10323026134540),(143017681,10323578098209),(143256961,10324496930336),(143304841,10324680672252),(143544361,10325598829450),(143688169,10326149257906),(144168049,10327982388508),(144264121,10328348465031)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL46 : PsiPowerParts.segment 11776 256 = dL46 := by decide +kernel

def dL47 : List (ℕ × ℕ) := [(144889369,10330726046712),(144985681,10331091272193),(145033849,10331273915321),(145178401,10331821541455),(145709041,10333827465850),(145757329,10334009443588),(146337409,10336193000684),(146434201,10336556595799),(146579449,10337101567870),(146627881,10337283245271),(146724769,10337646300021),(146870161,10338190972227),(147452449,10340366248702),(147598201,10340909306571),(147792649,10341633086035),(147889921,10341994707912),(147938569,10342175548640),(148766809,10345244853895),(148913209,10345785538131),(149108521,10346506115899),(149499529,10347945856259),(149793121,10349024572622),(149842081,10349204055081),(150087001,10350101938127),(150136009,10350281479542),(150381169,10351178542002),(150528361,10351716287930),(150724729,10352432990600),(150822961,10352791079289)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL47 : PsiPowerParts.segment 12032 256 = dL47 := by decide +kernel

def dL48 : List (ℕ × ℕ) := [(151019521,10353507081999),(151314601,10354580299823),(151856329,10356544931455),(152004241,10357080118271),(152349649,10358328116222),(152448409,10358684233101),(153091129,10360997179849),(153190129,10361352491317),(153239641,10361530175807),(153536881,10362595651393),(153784801,10363482468484),(153983281,10364191544928),(154082569,10364545997420),(154281241,10365254388487),(154579489,10366316034671),(154678969,10366669802891),(155027401,10367906740806),(155176849,10368436427362),(155575729,10369847754149),(155725441,10370376704579),(155925169,10371081350140),(156025081,10371433362589),(156175009,10371961353428),(156325009,10372489287949),(156525121,10373192581350),(156675289,10373719672047),(156925729,10374597820020),(157226521,10375650431688),(157276681,10375825848349)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL48 : PsiPowerParts.segment 12288 256 = dL48 := by decide +kernel

def dL49 : List (ℕ × ℕ) := [(157427209,10376351706727),(157577809,10376877341720),(157979761,10378277882147),(158180929,10378977483933),(158331889,10379502060092),(158482921,10380026135970),(158785201,10381073622379),(159037321,10381945863019),(159087769,10382120277934),(159239161,10382643135538),(159693769,10384210438953),(159794881,10384558330537),(159946609,10385080250613),(160098409,10385601675462),(160250281,10386122880718),(160554241,10387164797490),(161010721,10388725454181),(161213809,10389418441915),(161366209,10389938059886),(161620369,10390803108444),(161823841,10391494788337),(162282121,10393049506138),(162384049,10393394830142),(162741049,10394602055630),(162894169,10395119013266),(163353961,10396668645246),(163609681,10397528659891),(163814401,10398216123018)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL49 : PsiPowerParts.segment 12544 256 = dL49 := by decide +kernel

def dL50 : List (ℕ × ℕ) := [(164070481,10399074686956),(164378041,10400104352940),(164429329,10400275937152),(164583241,10400790208066),(164891281,10401818109186),(165199609,10402845210224),(166126321,10405920450352),(166229449,10406261701633),(166384201,10406773208042),(166590649,10407454917170),(166693921,10407795745325),(166848889,10408306512377),(166900561,10408476820869),(167003929,10408817068725),(167469481,10410347527357),(167780209,10411366537158),(167935681,10411875884731),(168143089,10412554438361),(168298729,10413063000438),(168454441,10413571353629),(168558289,10413910290629),(169026001,10415433472347),(169078009,10415602627982),(169182049,10415940939252),(169234081,10416109834765),(169859089,10418136429219),(169963369,10418473909767),(170119849,10418979768221),(170276401,10419485419953)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL50 : PsiPowerParts.segment 12800 256 = dL50 := by decide +kernel

def dL51 : List (ℕ × ℕ) := [(170641969,10420664585441),(171426649,10423186710105),(171583801,10423690405675),(171688609,10424026236961),(171845881,10424529522535),(172160641,10425535480057),(172318129,10426038305497),(172843609,10427712093870),(172948801,10428046698747),(173159281,10428715348752),(173264569,10429049394313),(173475241,10429717435081),(173633329,10430218174097),(173791489,10430718862452),(173896969,10431052300191),(174689089,10433550787454),(174741961,10433717178439),(175006441,10434548680352),(175324081,10435545517680),(175536001,10436209624381),(175801081,10437039219099),(176013289,10437702424473),(176650681,10439689643756),(176810209,10440185863007),(177129481,10441177754449)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL51 : PsiPowerParts.segment 13056 256 = dL51 := by decide +kernel

def dL52 : List (ℕ × ℕ) := [(177235969,10441508086842),(177608929,10442663878476),(177715561,10442993715275),(177875569,10443488446020),(177928921,10443653339786),(178676689,10445959037381),(179051161,10447109940143),(179479609,10448423868423),(179533201,10448588072669),(179854921,10449572220116),(180015889,10450064000471),(180123241,10450391821469),(180660481,10452029022880),(180929401,10452846771186),(181090849,10453337089507),(181252369,10453827359257),(181413961,10454317192005),(181629529,10454970060120),(181899169,10455785673089),(182223001,10456763402822),(182601169,10457903106512),(182871529,10458716499165),(183250369,10459854181247),(183683809,10461152976968),(184063489,10462288309522)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL52 : PsiPowerParts.segment 13312 256 = dL52 := by decide +kernel

def dL53 : List (ℕ × ℕ) := [(184334929,10463098298443),(184715281,10464231624856),(184878409,10464716846065),(185313769,10466009913738),(185477161,10466494374876),(185695129,10467140054449),(185858689,10467624041754),(186295201,10468913697052),(186841561,10470523712528),(187115041,10471327872276),(187169761,10471488478465),(187333969,10471970720407),(187443481,10472291886178),(187498249,10472452539543),(187607809,10472773611634),(187936681,10473736546961),(187991521,10473897012756),(188265841,10474698499349),(188320729,10474858778012),(188485441,10475339380456),(189090001,10477100019443),(189255049,10477579596904),(189310081,10477739502609),(189420169,10478058988594),(189915961,10479496096449),(190136521,10480134188008),(190412401,10480931351412),(190633249,10481568610779)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL53 : PsiPowerParts.segment 13568 256 = dL53 := by decide +kernel

def dL54 : List (ℕ × ℕ) := [(191241241,10483319102927),(191296561,10483478175789),(191573281,10484272712273),(192071881,10485701703549),(192460129,10486811817962),(192571129,10487128862838),(192626641,10487287385275),(192737689,10487604110329),(193237801,10489028803959),(193293409,10489187052610),(193404649,10489503231194),(193571569,10489977476587),(193794241,10490609516052),(194072761,10491399077477),(194128489,10491556962547),(194965369,10493921798193),(195077089,10494236844505),(195916009,10496595906926),(195972001,10496753069823),(196252081,10497538076230),(196308121,10497695059615),(196812841,10499106745643),(196925089,10499420130678),(197430601,10500829582666),(197599249,10501298969078),(197993041,10502393610692)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL54 : PsiPowerParts.segment 13824 256 = dL54 := by decide +kernel

def dL55 : List (ℕ × ℕ) := [(198274561,10503174602404),(198330889,10503330783033),(198443569,10503643144291),(199007449,10505202956453),(200024449,10508005362980),(200194201,10508471652755),(200307409,10508782380860),(200477281,10509248538984),(200873929,10510335100397),(200987329,10510645302516),(201554809,10512195395226),(201838849,10512969655506),(202236841,10514052547876),(202863049,10515752143169),(203034001,10516215203743),(203091001,10516369542826),(203946961,10518681687208),(204289849,10519605258526),(204575809,10520374319815),(205091041,10521757031140),(205148329,10521910594216),(205262929,10522217720369)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL55 : PsiPowerParts.segment 14080 256 = dL55 := by decide +kernel

def dL56 : List (ℕ × ℕ) := [(205664281,10523291547632),(205836409,10523751423246),(206468161,10525436125399),(206985769,10526812639336),(207043321,10526965519150),(207388801,10527882033386),(207561649,10528340163231),(207676921,10528645286328),(207907561,10529255490478),(208022929,10529560571396),(208253761,10530170267879),(208426969,10530627255125),(208715809,10531388647527),(208773601,10531540723619),(209120521,10532453560190),(209641441,10533821363990),(209931121,10534580359590),(210337009,10535642375578),(210801361,10536854709930),(211208089,10537914344527),(211324369,10538216865206),(211498849,10538670708751),(211673401,10539124177805),(211731601,10539275375774),(211906249,10539728595605),(212022721,10540030617690),(212080969,10540181649507),(212897281,10542293732962)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL56 : PsiPowerParts.segment 14336 256 = dL56 := by decide +kernel

def dL57 : List (ℕ × ℕ) := [(212955649,10542444309541),(213773641,10544552013851),(213949129,10545003085207),(214007641,10545153456053),(214124689,10545453992175),(214300321,10545904858070),(214710409,10546955811210),(214827649,10547255855258),(215179561,10548155742035),(215590489,10549204567534),(216060601,10550402048101),(216472369,10551448754510),(216590089,10551747697313),(216766729,10552195827168),(217002361,10552793103790),(217179169,10553240828179),(217297081,10553539284104),(217474009,10553986684564),(217651009,10554433923309),(217828081,10554881121639),(218064289,10555476941681),(218182441,10555774629804),(218418841,10556369966042),(218537089,10556667614020),(218951209,10557708335352),(219424969,10558896595110),(219662041,10559490243775),(219839929,10559935229988),(219958561,10560231914183),(220314649,10561121086880)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL57 : PsiPowerParts.segment 14592 256 = dL57 := by decide +kernel

def dL58 : List (ℕ × ℕ) := [(220552201,10561713536056),(221027689,10562897477576),(221087161,10563045420476),(221384641,10563784697240),(221622769,10564375713253),(221741881,10564671002928),(221920609,10565113917814),(222695929,10567031262146),(222875041,10567473227505),(223173721,10568209494481),(223412809,10568798137516),(223532401,10569092439344),(223711849,10569533537763),(224070961,10570415263172),(224490289,10571443236286),(225390169,10573642494449),(225510289,10573935346079),(225930961,10574960034553),(226592809,10576568090550),(226833721,10577152276790),(227195329,10578027916498),(227315929,10578319718947),(227496889,10578757151688),(227738281,10579340176338),(228040201,10580068561263)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL58 : PsiPowerParts.segment 14848 256 = dL58 := by decide +kernel

def dL59 : List (ℕ × ℕ) := [(228221449,10580505298993),(228644641,10581523750259),(228947161,10582250671277),(229128769,10582686562580),(229189321,10582831846886),(229492201,10583557923024),(229855921,10584428478516),(230219929,10585298460043),(230644969,10586312464189),(230827249,10586746748591),(231009601,10587180994889),(231557089,10588482249047),(231861529,10589204585500),(232044289,10589637729348),(232288081,10590215014454),(232837081,10591512817712),(232959169,10591801100781),(233142361,10592233185404),(233203441,10592377251393),(233386729,10592809109735),(233692369,10593528647688),(233753521,10593672374522),(234059401,10594391310317),(234304249,10594966105646),(234487969,10595396986271),(234671761,10595827829386),(234978241,10596545226436),(235039561,10596688690897),(235591801,10597978898449),(235898881,10598695061986)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL59 : PsiPowerParts.segment 15104 256 = dL59 := by decide +kernel

def dL60 : List (ℕ × ℕ) := [(235960321,10598838115628),(236329129,10599696773694),(236452129,10599982769646),(236636689,10600411819449),(236882881,10600983476782),(237190801,10601697519420),(237560569,10602553948072),(237992329,10603552170638),(238362721,10604407193284),(238486249,10604691930082),(238733401,10605261367054),(239042521,10605972785615),(239228089,10606399357022),(239413729,10606825781412),(240033049,10608246119008),(240157009,10608529900512),(240591121,10609522861378),(241087729,10610656451433),(241522681,10611647330241),(241833601,10612354648162),(242082481,10612920131378),(242393761,10613626467733),(242767561,10614473657907),(242829889,10614614838137),(243391201,10615884047736),(243578449,10616306936824)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL60 : PsiPowerParts.segment 15360 256 = dL60 := by decide +kernel

def dL61 : List (ℕ × ℕ) := [(243953161,10617151920439),(244265641,10617855688944),(244640881,10618699519786),(244703449,10618840122296),(244828609,10619121327316),(244891201,10619261750097),(245266921,10620104610697),(245454889,10620525736047),(245580241,10620806510211),(245831041,10621367664370),(245956489,10621648044623),(247338529,10624728588320),(247464361,10625008113207),(247527289,10625147929030),(247653169,10625427382950),(247716121,10625567127692),(248031001,10626265531839),(248409121,10627102935944),(248598289,10627521531741),(248787529,10627939808948),(249229369,10628915259199),(249355681,10629193898740),(249545209,10629611540430),(249734809,10630029041218),(249924481,10630446401166),(250177489,10631002658248),(250367329,10631419771916),(251507881,10633918417324)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL61 : PsiPowerParts.segment 15616 256 = dL61 := by decide +kernel

def dL62 : List (ℕ × ℕ) := [(252079129,10635165692640),(252206161,10635442612789),(252396769,10635858045394),(252460321,10635996348588),(252841801,10636826481954),(253032649,10637241252837),(253223569,10637655884716),(253414561,10638070481860),(253541929,10638346636870),(253987969,10639312919814),(254689681,10640829781672),(255072841,10641656136841),(255136729,10641793851223),(255712081,10643032246591),(256032001,10643719509962),(256224049,10644131826823),(257057089,10645916199964),(257827249,10647560842147),(257955721,10647834761337),(258019969,10647971720932),(258148489,10648245401371),(258212761,10648382292759),(258341329,10648655905164),(258791569,10649613293491),(258920281,10649886565813),(259113409,10650296457475),(259306609,10650706315189),(259564321,10651252418839),(260080129,10652343813103)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL62 : PsiPowerParts.segment 15872 256 = dL62 := by decide +kernel

def dL63 : List (ℕ × ℕ) := [(260467321,10653161563970),(260531881,10653297844539),(261889489,10656155184275),(262018969,10656426836206),(262083721,10656562712581),(262213249,10656834297475),(262991089,10658462701291),(263185729,10658869526017),(263380441,10659276049815),(263445361,10659411591189),(264030001,10660630161608),(264160009,10660900843939),(264615289,10661847499631),(264810529,10662252957487),(265722601,10664143246804),(266309761,10665356736572),(266766889,10666299548825),(266962921,10666703352121),(267289801,10667376116094),(267682321,10668182801044),(267747769,10668317215668),(267944161,10668720295278),(268337161,10669526093486)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL63 : PsiPowerParts.segment 16128 256 = dL63 := by decide +kernel

def dL64 : List (ℕ × ℕ) := [(269320921,10671538082489),(269517889,10671939754573),(269649241,10672207666763),(269846329,10672609535048),(270043489,10673010816206),(270503809,10673947595830),(270635401,10674214530992),(270701209,10674348226472),(271491529,10675951207824),(271623361,10676217755222),(271821169,10676618062854),(272019049,10677018370485),(272877361,10678750061687),(273207841,10679415367770),(273803209,10680612095120),(274001809,10681010854172),(274266721,10681541954831),(274465489,10681940328609),(274664329,10682338702388),(275659609,10684327112524),(275792449,10684592182830),(276191161,10685386180590),(276590161,10686179669462),(276656689,10686311949494)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL64 : PsiPowerParts.segment 16384 256 = dL64 := by decide +kernel

def dL65 : List (ℕ × ℕ) := [(277189201,10687369108455),(277255801,10687501261295),(277455649,10687897148385),(277588921,10688161200169),(277988929,10688952785191),(278589481,10690139182179),(278656249,10690270954905),(278856601,10690666273084),(278990209,10690929818536),(279859441,10692639710233),(280261081,10693428015960),(280462009,10693822200339),(280864081,10694609627715),(280998169,10694872166308),(281803369,10696445018980),(282609721,10698016061669),(283013329,10698800492889),(283215241,10699192801986),(283282561,10699323571685),(283686649,10700107008815),(284630641,10701933192163),(284900641,10702454782119),(285035689,10702714897146),(285238321,10703105718814)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL65 : PsiPowerParts.segment 16640 256 = dL65 := by decide +kernel

def dL66 : List (ℕ × ℕ) := [(285643801,10703886560122),(285711409,10704016710646),(286320241,10705187018584),(286523329,10705577100760),(286658761,10705836479443),(286861969,10706226192921),(287065249,10706615906400),(287743369,10707912621621),(288286441,10708949224457),(288354361,10709078761642),(288558169,10709467373198),(288762049,10709855435717),(289374121,10711019502857),(289714441,10711665970183),(289918729,10712053182089),(289986841,10712182354037),(290123089,10712440697935),(290395681,10712956839780),(290600209,10713343991761),(290804809,10713731143743),(291623929,10715277210567),(292170649,10716306896596),(292375801,10716692961072),(292649449,10717207051459),(292991689,10717849890343),(293197129,10718234932660),(293676769,10719133526153)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL66 : PsiPowerParts.segment 16896 256 = dL66 := by decide +kernel

def dL67 : List (ℕ × ℕ) := [(294431281,10720544232756),(294705889,10721057064672),(295255489,10722081354268),(295461721,10722464844394),(295530481,10722592813624),(295943209,10723359974133),(296080849,10723615674512),(296149681,10723743524701),(296907361,10725148510206),(297183121,10725658546045),(297804049,10726806054605),(298978681,10728970270724),(299047849,10729097529014),(299255401,10729478656265),(299878489,10730622157441),(300017041,10730876203566),(300224929,10731257272753),(300432889,10731637579425),(300710281,10732145202522),(301057201,10732778853214),(301334881,10733286008024),(301960129,10734425120472),(302168689,10734804786090),(302307769,10735057896501),(302377321,10735184451707),(302516449,10735437038059),(302794801,10735942793178)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL67 : PsiPowerParts.segment 17152 256 = dL67 := by decide +kernel

def dL68 : List (ℕ × ℕ) := [(303351889,10736953315471),(303421561,10737079638039),(303839761,10737836703310),(304258249,10738593305758),(304467601,10738971578107),(305096089,10740105297067),(305235841,10740357247486),(305445529,10740734423118),(305655289,10741112002661),(305865121,10741489063886),(305935081,10741614808583),(306145009,10741992042673),(306565081,10742745763598),(306915361,10743373912380),(307616521,10744628030941),(308037601,10745380433971),(308669761,10746507095868),(308810329,10746757440045),(309021241,10747132956312),(309091561,10747258128401),(309654409,10748258309060),(309724801,10748383367253),(310076881,10749007691718),(310570129,10749881451981),(310711129,10750131114022),(311769649,10752000748881),(311840281,10752125353553)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL68 : PsiPowerParts.segment 17408 256 = dL68 := by decide +kernel

def dL69 : List (ℕ × ℕ) := [(312193561,10752747643144),(312617761,10753494086863),(312688489,10753618466007),(313537849,10755109947236),(313750369,10755482242006),(314317441,10756474973072),(314601169,10756971142579),(314956009,10757590739149),(315027001,10757714669675),(315453121,10758457750276),(316235089,10759818921927),(316448521,10760190044213),(316519681,10760313751642),(317089249,10761302131590),(317801929,10762535984327),(318158569,10763152855752),(318229921,10763276230037),(318658201,10764015424442),(319086769,10764754177738),(319730161,10765861619109),(320087881,10766476228321),(320517409,10767213825567),(320732281,10767581909970),(320803921,10767704732985)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL69 : PsiPowerParts.segment 17664 256 = dL69 := by decide +kernel

def dL70 : List (ℕ × ℕ) := [(321162241,10768318354443),(321233929,10768441067794),(321449041,10768809207848),(321807721,10769422172403),(322453849,10770524896953),(322525681,10770647391564),(322956841,10771381759171),(323172529,10771748915770),(323316361,10771993686835),(323532169,10772360244445),(323604121,10772482521094),(324468169,10773948699505),(325477681,10775656339872),(325549849,10775778291029),(325694209,10776022193342),(325766401,10776143657861),(326127481,10776752873081),(326199721,10776874716125),(326777929,10777848327179),(327211921,10778577822078),(327501409,10779063847592),(328298161,10780399760724),(328370641,10780521173227),(328588129,10780885410737),(328733161,10781127646236),(328805689,10781248951579),(329168449,10781855478293),(329386201,10782218698883),(330112561,10783429774820)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL70 : PsiPowerParts.segment 17920 256 = dL70 := by decide +kernel

def dL71 : List (ℕ × ℕ) := [(330548761,10784155631363),(330912481,10784760556334),(331203601,10785243698132),(331640521,10785968385320),(331859089,10786330702420),(332077729,10786693019521),(332296441,10787054647278),(332442289,10787295979945),(333099001,10788380971266),(333172009,10788501531751),(333318049,10788742177119),(333756361,10789464906059),(334414369,10790547786361),(334487521,10790667661768),(334926601,10791389126091),(335146249,10791749280034),(335292721,10791989557924),(335365969,10792109696870),(335952241,10793069916448),(336392281,10793789439626),(336832609,10794508544661),(337346689,10795347317699),(337493641,10795586392946),(337787641,10796065274317),(338449609,10797141663230),(338596801,10797380427342),(339038569,10798097500143),(339554329,10798933098538)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL71 : PsiPowerParts.segment 18176 256 = dL71 := by decide +kernel

def dL72 : List (ℕ × ℕ) := [(339775489,10799290856883),(339996721,10799648770824),(340144249,10799887380119),(340439401,10800364029484),(340660849,10800721633006),(340808521,10800960035354),(341547361,10802150291660),(341991049,10802864260249),(342361009,10803458461930),(342879289,10804290036679),(343027441,10804527614818),(343101529,10804646403888),(343694521,10805595741805),(343768681,10805714428294),(344213809,10806425676668),(345327889,10808202087781),(345476569,10808438847390),(345699649,10808793528244),(346592689,10810211998823),(347337769,10811392694962),(348232921,10812807463905),(348606241,10813396824769),(348905041,10813867555811)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL72 : PsiPowerParts.segment 18432 256 = dL72 := by decide +kernel

def dL73 : List (ℕ × ℕ) := [(349353481,10814573628133),(349727401,10815161979817),(350176369,10815867146122),(350400961,10816219855156),(350850361,10816924318484),(351300049,10817628381153),(351525001,10817980487780),(351825049,10818449312231),(352425529,10819386812143),(352951369,10820206444420),(353176849,10820557651286),(353327209,10820791789197),(353552809,10821142447969),(354907921,10823245609142),(355661881,10824412372968),(356039161,10824995086819),(357172201,10826741797695),(357625921,10827440048094),(357701569,10827555979997),(357852889,10827788533217),(357928561,10827904809828)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL73 : PsiPowerParts.segment 18688 256 = dL73 := by decide +kernel

def dL74 : List (ℕ × ℕ) := [(358988809,10829530815561),(359443681,10830227296744),(359974729,10831038829458),(360202441,10831386238203),(361038001,10832660137166),(361342081,10833122845745),(361494169,10833354224454),(362178961,10834394698790),(362407369,10834741474955),(362940601,10835549696439),(363626761,10836588132381),(363779329,10836818492519),(364008241,10837164395926),(364084561,10837279697061),(364313569,10837625600467),(365612641,10839582098624),(366301321,10840616674707),(366377881,10840731590220),(366990649,10841650290195),(367220569,10841994748725),(367910761,10843027117859),(367987489,10843141841527)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL74 : PsiPowerParts.segment 18944 256 = dL74 := by decide +kernel

def dL75 : List (ℕ × ℕ) := [(368908849,10844516325816),(369062521,10844745390738),(369139369,10844859923199),(369369961,10845202995973),(369831361,10845889618555),(370062169,10846232310904),(370524001,10846917934436),(370909081,10847489168656),(371217289,10847945634034),(371448529,10848288089898),(372065521,10849200500210),(372528601,10849884228705),(372837481,10850340079297),(373223761,10850909184298),(373764889,10851705649104),(375313129,10853978400821),(375545641,10854318642579),(375623161,10854432134696),(375855769,10854772611046),(376010881,10854999595280),(376476409,10855679658294),(377019889,10856472652895),(377175241,10856699262876),(377252929,10856812567866),(377408329,10857038664419),(377486041,10857151876078),(377641489,10857378299395),(377952481,10857830726626),(378185809,10858170082066)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL75 : PsiPowerParts.segment 19200 256 = dL75 := by decide +kernel

def dL76 : List (ℕ × ℕ) := [(378574849,10858735255753),(378808369,10859074332119),(379041961,10859413408484),(379119841,10859526433939),(379353529,10859864906533),(379587289,10860203704282),(379821121,10860542084693),(380289001,10861219123873),(380523049,10861557134237),(381459961,10862909223735),(381850681,10863471898314),(381928849,10863584460930),(382319809,10864146859397),(382554481,10864484270903),(383024041,10865158588016),(383258929,10865495723634),(383493889,10865832859252),(384042409,10866618544897),(384277609,10866954900832),(384512881,10867291486024),(386554921,10870203484305),(387341761,10871321146359),(387577969,10871656363318),(387971809,10872214649683),(388050601,10872326297899),(388444681,10872884538977)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL76 : PsiPowerParts.segment 19456 256 = dL76 := by decide +kernel

def dL77 : List (ℕ × ℕ) := [(388760089,10873330542686),(389154529,10873888330646),(389628121,10874556816577),(390102001,10875224941697),(390181009,10875336318483),(390418081,10875670448840),(390576169,10875892706305),(391129729,10876671307252),(391762849,10877560475154),(392079601,10878004901842),(392554969,10878670958423),(392792761,10879004009198),(393665281,10880223672600),(393744649,10880334510466),(394141609,10880888699795),(394459321,10881331470626),(394697689,10881663716283),(395572321,10882880434930),(395651881,10882991005287),(396527569,10884206523610),(396766561,10884537968031),(397085329,10884979228279),(397483969,10885530793164),(397962601,10886192617980),(398441521,10886853690829),(398521369,10886963906510)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL77 : PsiPowerParts.segment 19712 256 = dL77 := by decide +kernel

def dL78 : List (ℕ × ℕ) := [(398920729,10887514410778),(399160441,10887844792878),(399640081,10888504895687),(399720049,10888614934881),(399880009,10888835013269),(400440121,10889604451239),(400840441,10890153635670),(400920529,10890263498942),(401160841,10890593088759),(401882209,10891580848988),(402042601,10891799918083),(402523969,10892458045554),(402845041,10892896141080),(403567921,10893881802646),(404050201,10894538314467),(404291449,10894866592223),(404532769,10895194478146),(404693689,10895413155876),(404935129,10895741172472),(405176641,10896068797859),(405740449,10896833561511),(405901609,10897051588048),(405982201,10897160753221),(406465921,10897815354297),(406949929,10898469825504),(407111329,10898687593220),(407353489,10899014569319),(408080401,10899994763425),(408807961,10900974095185)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL78 : PsiPowerParts.segment 19968 256 = dL78 := by decide +kernel

def dL79 : List (ℕ × ℕ) := [(409293361,10901626366050),(409374289,10901735099399),(410022001,10902604235485),(410508121,10903255561932),(410832361,10903689808231),(411562369,10904665876947),(411968209,10905207529146),(413024329,10906614981288),(413186929,10906831420585),(413430889,10907156079530),(413756281,10907588404587),(414000409,10907912808097),(414244609,10908236828965),(414407449,10908452927949),(414488881,10908560977441),(414896161,10909100842860),(415711321,10910179938073),(415874449,10910395697811),(416119201,10910719337419),(416445649,10911150222219),(416608921,10911365812734),(417425761,10912442793711),(417834481,10912980630569),(417916249,10913088257001),(419307529,10914915465323),(419389441,10915022923457)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL79 : PsiPowerParts.segment 20224 256 = dL79 := by decide +kernel

def dL80 : List (ℕ × ℕ) := [(419553289,10915237377907),(420537049,10916525071711),(420619081,10916632362073),(421111441,10917275392791),(421604089,10917918089603),(422014849,10918453705166),(422261401,10918774532124),(422343601,10918881571807),(422836969,10919523351678),(424071649,10921126283962),(424318801,10921446654483),(424813321,10922086939425),(425473129,10922940142124),(425968321,10923579888998),(426050881,10923686141450),(426959569,10924857482482),(427703761,10925814915687),(428200249,10926452642232),(428779849,10927196252749),(429194089,10927727315165),(429276961,10927833527649),(429774361,10928470023295)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL80 : PsiPowerParts.segment 20480 256 = dL80 := by decide +kernel

def dL81 : List (ℕ × ℕ) := [(430272049,10929106191829),(430438009,10929318288979),(430521001,10929424337554),(430687009,10929636066681),(430936081,10929953967113),(431434441,10930589318880),(431517529,10930695204052),(432182521,10931541755512),(432931249,10932493377959),(433014481,10932599100231),(434680801,10934710500765),(435014449,10935132416202),(435682129,10935975559435),(435932641,10936291753346),(436266769,10936712739412),(436684609,10937238962476),(436768201,10937344199041),(436935409,10937554672170),(437688241,10938501116767),(438023041,10938921379098),(438441721,10939446757360),(438776809,10939866618397),(439279681,10940496590682),(439447369,10940706140539),(440202361,10941649857369),(440286289,10941754692574)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL81 : PsiPowerParts.segment 20736 256 = dL81 := by decide +kernel

def dL82 : List (ℕ × ℕ) := [(441042001,10942697530139),(441462121,10943220867755),(441546169,10943325543271),(441714289,10943534894305),(441798361,10943639569822),(441966529,10943848920855),(442302961,10944267025376),(443481481,10945729856580),(443565721,10945834293474),(443818489,10946147604159),(444745921,10947295062298),(445252201,10947920732799),(445505449,10948233133149),(446096641,10948962173351),(446857321,10949898823539),(447026449,10950106906739),(447280201,10950419031539),(447618649,10950834686305),(447872569,10951146575004),(448126561,10951458110009),(448550041,10951977531602),(448888969,10952392637252),(449058481,10952600248964),(449143249,10952704054820),(449906521,10953637563180),(450330841,10954155692193),(450585529,10954466640051),(451435009,10955502234594)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL82 : PsiPowerParts.segment 20992 256 = dL82 := by decide +kernel

def dL83 : List (ℕ × ℕ) := [(452370361,10956639880365),(452710729,10957053541624),(452966089,10957363359828),(454243969,10958912103722),(454414489,10959118468517),(454499761,10959221650915),(454670329,10959428015710),(455438281,10960355844445),(455694409,10960664734247),(456976129,10962208838170),(457061641,10962311711638),(457232689,10962517458574),(457574881,10962928952447),(457831609,10963237072643),(458002801,10963442665692),(458259649,10963751055266),(458773561,10964367104464),(459373489,10965085490194),(460832089,10966828353654),(461433361,10967545133706),(461691169,10967852374287),(461863081,10968056781850),(461949049,10968159119120),(462207001,10968466130930),(462379009,10968670805470)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL83 : PsiPowerParts.segment 21248 256 = dL83 := by decide +kernel

def dL84 : List (ℕ × ℕ) := [(462981289,10969386366775),(463153441,10969590546817),(463239529,10969692731913),(463497841,10969999287199),(464704249,10971428284846),(464790481,10971530318219),(464962969,10971734384965),(465221761,10972040144394),(465566929,10972447975116),(465998569,10972957347754),(466084921,10973059229855),(466516801,10973568640357),(466603201,10973670182774),(467035321,10974179215935),(467121769,10974281022567),(467294689,10974484296651),(468592609,10976009400398),(468679201,10976110718252),(469198921,10976720203633),(469718929,10977329051247),(470152489,10977836168526),(470933401,10978748560898),(471454369,10979356361678),(472062529,10980065331961),(472497169,10980571105290),(472584121,10980672312178),(473106001,10981278994894),(473367049,10981582392142)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL84 : PsiPowerParts.segment 21504 256 = dL84 := by decide +kernel

def dL85 : List (ℕ × ℕ) := [(473802289,10982087496435),(474063529,10982390670597),(474673369,10983097371502),(475196401,10983702718159),(475370809,10983904537474),(475981489,10984610275705),(476156041,10984811946950),(476941921,10985718617324),(477029281,10985819046769),(477466201,10986322486159),(477815881,10986724832193),(477990769,10986926060529),(478340641,10987328517201),(478778161,10987830962350),(479303449,10988433727960),(480091921,10989337381126),(480881041,10990240301333),(481231969,10990641253597),(481495249,10990941995289),(482285521,10991843599231),(482988529,10992644372315),(483604081,10993344534270),(483868009,10993644619321),(484132009,10993944304185),(484572169,10994444082198)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL85 : PsiPowerParts.segment 21760 256 = dL85 := by decide +kernel

def dL86 : List (ℕ × ℕ) := [(485188729,10995143081250),(485364961,10995342847170),(485629369,10995642024493),(485717521,10995741834917),(486246601,10996340299016),(486775969,10996938726970),(486952489,10997137805089),(487217329,10997436802087),(487482241,10997735799085),(488012281,10998333106908),(488100649,10998432700353),(488807881,10999228690611),(488896321,10999328211939),(489427129,10999924655717),(489692641,11000222680003),(489869689,11000421434816),(490489609,11001116681667),(490755409,11001414598473),(490932649,11001613209678),(491021281,11001712515280),(491553241,11002307667667),(492351721,11003200020940),(492529249,11003398023759),(494128441,11005180159654),(494929009,11006070158871),(495463081,11006663029510),(495997441,11007255864679)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL86 : PsiPowerParts.segment 22016 256 = dL86 := by decide +kernel

def dL87 : List (ℕ × ℕ) := [(496086529,11007354351062),(496264729,11007551820822),(496353841,11007650555703),(496532089,11007848025464),(496888681,11008242575079),(497423809,11008834559085),(497602249,11009031497745),(499209649,11010804550839),(499477801,11011099906756),(500282689,11011985163993),(500372161,11012083228744),(500909161,11012673095497),(501356881,11013164124015),(501625609,11013458846575),(502163281,11014047695164),(503239489,11015224552432),(503598481,11015616674981),(503867809,11015910766893),(504137209,11016204404568),(504855961,11016987637099),(505395361,11017574669459),(505485289,11017672490778),(506295001,11018552430356),(506745121,11019041189081)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL87 : PsiPowerParts.segment 22272 256 = dL87 := by decide +kernel

def dL88 : List (ℕ × ℕ) := [(507645961,11020017386911),(508096681,11020505451377),(508186849,11020603064270),(508457401,11020895452575),(509269489,11021772826196),(509450041,11021967775066),(509540329,11022065249502),(511347769,11024011735637),(511619161,11024303538086),(511709641,11024400805569),(512433769,11025178223081),(512524321,11025275421775),(512705449,11025469441297),(513067801,11025857961307),(513883561,11026731411020),(514337041,11027216204267),(514881481,11027797785451),(515153809,11028088558977),(515244601,11028185483486),(515698681,11028669661987),(516062089,11029057086803),(516243841,11029250492203),(516516529,11029540856189),(517062121,11030121209482),(517153081,11030217929365),(517608001,11030701528779),(518427361,11031570851738),(518791729,11031957187517),(519065089,11032246939352)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL88 : PsiPowerParts.segment 22528 256 = dL88 := by decide +kernel

def dL89 : List (ℕ × ℕ) := [(519247369,11032439734140),(520159249,11033404387289),(520341721,11033597284066),(520615489,11033886324804),(522259609,11035619760486),(522533881,11035908497783),(522625321,11036004743549),(523082641,11036485467178),(523357129,11036774002420),(524455801,11037926731459),(524730649,11038214863437),(525372241,11038886601230),(526105969,11039653847253),(526381249,11039941577093),(527207521,11040803629899),(527299369,11040899406173),(527758729,11041378287544),(528678049,11042334916742),(529138009,11042813131612),(529506121,11043195337632),(529782289,11043482067020),(529966441,11043673219946),(530242729,11043959583970),(530334841,11044055094014),(530795521,11044532644234)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL89 : PsiPowerParts.segment 22784 256 = dL89 := by decide +kernel

def dL90 : List (ℕ × ℕ) := [(530887681,11044627855744),(531440809,11045200518050),(531625249,11045391107373),(531717481,11045486484856),(531901969,11045677239823),(532271041,11046058749756),(532732561,11046535074899),(533009569,11046821008922),(533563801,11047392249423),(534395689,11048248764399),(535043161,11048914393906),(535598449,11049484581291),(536339281,11050244470074),(536709889,11050624398073),(536987929,11050908917640),(537729721,11051667823034),(538100809,11052047226633),(538286401,11052236634008),(538379209,11052331419493),(538657681,11052615775949),(539493529,11053468224674),(540609001,11054603627529),(541446361,11055454512650),(541911841,11055927136286),(542470681,11056493667422),(542563849,11056588127183)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL90 : PsiPowerParts.segment 23040 256 = dL90 := by decide +kernel

def dL91 : List (ℕ × ℕ) := [(542750209,11056776754702),(543402721,11057437518902),(543869041,11057908942583),(544148929,11058191932878),(544428889,11058474502576),(544708921,11058757298777),(545549449,11059605008916),(546110161,11060169665170),(546203641,11060263801440),(547513201,11061580227804),(548355889,11062425748993),(549011761,11063082870313),(549761809,11063833422182),(550324681,11064395960067),(550981729,11065051929372),(552109009,11066175631865),(552673081,11066736957135),(553707961,11067765507298),(553990369,11068045708887),(554084521,11068139141214),(554555401,11068606302851)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL91 : PsiPowerParts.segment 23296 256 = dL91 := by decide +kernel

def dL92 : List (ℕ × ℕ) := [(554932249,11068979619525),(555120721,11069166357234),(555214969,11069259726088),(555403489,11069446463796),(556063561,11070099380158),(556629649,11070658674849),(556912801,11070938401349),(557101609,11071124537941),(557384881,11071404074795),(558046129,11072055853927),(558235129,11072242085571),(558329641,11072335201393),(558518689,11072521149287),(559937569,11073916216875),(560221561,11074194777603),(560316241,11074287704549),(560600329,11074566485388),(561073969,11075030649150),(561168721,11075123513307),(562590961,11076515034010),(563635081,11077534504524),(563730049,11077627180824),(563920009,11077812189893),(564205009,11078090031443),(564585121,11078460206139),(564870289,11078737860591),(565155529,11079015515042),(565916521,11079755272893),(566487601,11080309679359)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL92 : PsiPowerParts.segment 23552 256 = dL92 := by decide +kernel

def dL93 : List (ℕ × ℕ) := [(567058969,11080863837574),(567344761,11081140932238),(567725929,11081510050562),(567916561,11081694656276),(568011889,11081786959132),(569156449,11082893540555),(569729161,11083446614815),(569920129,11083630694824),(570206641,11083907046607),(570588769,11084275515651),(570875449,11084551466334),(571162201,11084827633018),(571640281,11085287510263),(571735921,11085379504208),(572022889,11085655486042),(572597041,11086206926612),(573937849,11087492690286),(574608841,11088135020262),(574896529,11088410265162),(575088361,11088593761762),(575664049,11089143731253),(576048001,11089510204516),(576336049,11089785082423),(576912361,11090334502448),(577104529,11090517632299),(577392841,11090792327077),(578065849,11091432702360),(578354401,11091706940233),(578931721,11092255598730)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL93 : PsiPowerParts.segment 23808 256 = dL93 := by decide +kernel

def dL94 : List (ℕ × ℕ) := [(579413041,11092712358094),(579701929,11092986504942),(579990889,11093260317781),(580376281,11093625604036),(580665409,11093899295798),(580954609,11094173078574),(581147449,11094355600425),(581243881,11094446861350),(581436769,11094629110639),(581822641,11094993912108),(582401689,11095540721153),(582594769,11095723000933),(583270801,11096360527124),(584140561,11097179729799),(584624041,11097634494311),(584720761,11097725453247),(585494809,11098452733658),(585785209,11098725429995),(586753729,11099633726827),(587044441,11099905852878),(587529121,11100359746384),(587917009,11100722411736),(588111001,11100903849298),(589566961,11102263135562),(591316489,11103892190677)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL94 : PsiPowerParts.segment 24064 256 = dL94 := by decide +kernel

def dL95 : List (ℕ × ℕ) := [(591900241,11104434563992),(592289569,11104795977884),(593360881,11105789502636),(593945641,11106330985753),(594043129,11106421228008),(594335641,11106691954771),(594920881,11107232964141),(595701649,11107953984889),(595994569,11108224356601),(596287561,11108494403437),(596385241,11108584468282),(597264721,11109394609472),(597460249,11109574621198),(598731961,11110743460835),(598927729,11110923237098),(599319361,11111282525196),(600201001,11112090666871),(600691081,11112539520409),(601083289,11112898222310),(601573729,11113346782863),(601868089,11113615538761),(602555209,11114242792396),(602751601,11114421982687),(603734041,11115317379594)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL95 : PsiPowerParts.segment 24320 256 = dL95 := by decide +kernel

def dL96 : List (ℕ × ℕ) := [(604815649,11116301293418),(605701321,11117105756016),(606292129,11117641928786),(606686161,11117998941761),(608066281,11119248097156),(608658241,11119783226112),(608954329,11120050414588),(609250489,11120317805548),(609645481,11120674009073),(609941809,11120941226740),(610534681,11121475287041),(611721289,11122542860434),(612513001,11123253914222),(613206169,11123875666227),(613404289,11124053350717),(614097961,11124674643772),(614692849,11125206865646),(614990401,11125473048255),(615486481,11125916199314),(616082041,11126447849419)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL96 : PsiPowerParts.segment 24576 256 = dL96 := by decide +kernel

def dL97 : List (ℕ × ℕ) := [(617075281,11127333495280),(617373409,11127599163360),(617572201,11127775961742),(617969881,11128129957758),(618865129,11128925850779),(619462321,11129456019615),(620358649,11130250946553),(620856889,11130692219638),(620956561,11130780491284),(621155929,11130957034577),(622153249,11131839099440),(622652209,11132279693372),(623351089,11132896378320),(623550841,11133072582106),(623850529,11133336633760),(623950441,11133424679214),(624450121,11133864906484),(625650169,11134920268593),(626550961,11135711242000),(626651089,11135799118569),(626851369,11135974871706),(627853249,11136852683049),(628655329,11137554545669),(629357569,11138168503980)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL97 : PsiPowerParts.segment 24832 256 = dL97 := by decide +kernel

def dL98 : List (ℕ × ℕ) := [(629859409,11138606570124),(630562321,11139219717848),(630863689,11139482507434),(631064641,11139657449369),(631366129,11139920071573),(632371609,11140794949506),(632673409,11141057154059),(633176569,11141494300858),(633478561,11141756338773),(633579241,11141843712551),(634183489,11142367955222),(634485721,11142629715691),(635997961,11143938436638),(636502441,11144374473927),(636906169,11144722944265),(637209049,11144984400740),(637411009,11145158705056),(637714009,11145419802491),(638118121,11145768190206),(640140601,11147507731120),(640241809,11147594662779),(640444249,11147768526098),(640545481,11147855457757),(641153041,11148376580588),(642064921,11149157949555),(642267649,11149331593210)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL98 : PsiPowerParts.segment 25088 256 = dL98 := by decide +kernel

def dL99 : List (ℕ × ℕ) := [(642571801,11149591702364),(642977449,11149938770428),(643484689,11150372194897),(643789129,11150632331717),(644702881,11151412113387),(645617281,11152191103725),(645718921,11152277652185),(646328929,11152796942941),(647142721,11153488704198),(647549809,11153834272126),(647855209,11154093590906),(648058849,11154266225565),(648364369,11154525381354),(648669961,11154784537143),(648771841,11154870922406),(651423529,11157113145138),(652138369,11157716082496),(652342681,11157888311761),(653364721,11158748999697),(654182929,11159437027561),(654285241,11159523034415),(654489889,11159695048124),(654796921,11159952719024)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL99 : PsiPowerParts.segment 25344 256 = dL99 := by decide +kernel

def dL100 : List (ℕ × ℕ) := [(655411201,11160468195636),(655513609,11160554094982),(655820881,11160811793020),(656435641,11161326840300),(657050689,11161841673270),(657358321,11162099049588),(657563449,11162270633799),(658281649,11162870723579),(658794889,11163299122473),(659102929,11163556177872),(659411041,11163813233272),(660130249,11164412468599),(660644209,11164840227389),(661364089,11165438930187),(662187289,11166122785812),(662599081,11166464673756),(662908009,11166720797499),(663526081,11167233310688),(663732169,11167403856574),(664144441,11167745319812),(665278849,11168683443106),(665588401,11168939222796),(665691601,11169024482693),(666620761,11169791319573),(667757281,11170727699733),(668067409,11170983004291),(668170801,11171068105810)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL100 : PsiPowerParts.segment 25600 256 = dL100 := by decide +kernel

def dL101 : List (ℕ × ℕ) := [(669101689,11171833519149),(669412129,11172088428990),(670240321,11172768162642),(670965409,11173362768745),(671483569,11173787041381),(671794561,11174041715168),(672416761,11174550564876),(672520489,11174635403737),(672831721,11174889632414),(673039249,11175059205459),(673454401,11175398351551),(674388961,11176160541828),(675012361,11176668634078),(675844009,11177345542853),(675948001,11177430172750),(676156009,11177599146062),(676884289,11178190956670),(677092441,11178360008274),(677508841,11178698111480),(678133681,11179204824655),(678758809,11179711330437),(680322889,11180976675462),(681157801,11181650938098),(681575449,11181988004814),(681784321,11182156538172)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL101 : PsiPowerParts.segment 25856 256 = dL101 := by decide +kernel

def dL102 : List (ℕ × ℕ) := [(681888769,11182240572454),(682202161,11182493217589),(683351881,11183419041552),(683979409,11183923584537),(684397921,11184259800865),(684921241,11184680103475),(685235329,11184932053780),(685549489,11185184081200),(685863721,11185436108621),(686597209,11186023685035),(686911681,11186275327798),(687855529,11187030205280),(688380169,11187449482137),(689010001,11187952179703),(689115001,11188035983943),(689640121,11188454673155),(689745169,11188538426326),(689955289,11188705932668),(691321849,11189793653066),(691532209,11189960955505),(692163481,11190462532043),(692584489,11190796933390),(692795041,11190963905329),(693742921,11191715571752),(694164409,11192049566779),(694691449,11192466730991)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL102 : PsiPowerParts.segment 26112 256 = dL102 := by decide +kernel

def dL103 : List (ℕ × ℕ) := [(695429641,11193050588862),(696273769,11193717490051),(696590449,11193967530597),(696907201,11194217571143),(697329649,11194550579646),(697857889,11194966834251),(698174929,11195216571901),(698597761,11195549555435),(698914969,11195798965499),(699549601,11196297911927),(700078681,11196713637739),(701137441,11197544511229),(701667121,11197959558883),(702091009,11198291511918),(702303001,11198457500992),(702939169,11198955242780),(704318521,11200033045336),(705274249,11200778570455),(705486721,11200944034749),(706124329,11201440802050),(707081281,11202185379730),(707400409,11202433290190)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL103 : PsiPowerParts.segment 26368 256 = dL103 := by decide +kernel

def dL104 : List (ℕ × ℕ) := [(708997129,11203672769411),(709316689,11203920555986),(709742881,11204250714815),(710062609,11204498352569),(711235561,11205405837379),(711875761,11205900394916),(711982489,11205982841798),(712195969,11206147735564),(712516249,11206394754887),(712836601,11206641947249),(712943401,11206724344703),(713477521,11207135961662),(713584369,11207218309747),(713798089,11207383005916),(714118729,11207629778927),(714439441,11207876675251),(714546361,11207958974025),(714867169,11208205648679),(716044081,11209110024452),(717007729,11209849409758),(717329089,11210095863351),(718293601,11210834390045),(718936969,11211326708684),(719366041,11211654602848),(720009889,11212146407652),(720331921,11212392273401),(720868801,11212801829826),(721513321,11213293268277),(721620769,11213375174685),(722480641,11214029864912)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL104 : PsiPowerParts.segment 26624 256 = dL104 := by decide +kernel

def dL105 : List (ℕ × ℕ) := [(722588161,11214111503236),(723125881,11214520547740),(723233449,11214602356641),(723771409,11215011036109),(724740241,11215746465001),(725063329,11215991599876),(726140809,11216807793894),(726356401,11216971023055),(726464209,11217052637636),(726787681,11217297481377),(727974361,11218194224900),(728298169,11218438778198),(728622049,11218683114016),(729594121,11219416073527),(729918289,11219660337070),(730674961,11220229923753),(731323849,11220717896734),(732189481,11221368230783),(732297721,11221449507515),(732622489,11221693337710),(732947329,11221936951705),(733163929,11222099409097),(733922281,11222667746045),(734572609,11223154830345),(734789449,11223316928171),(734897881,11223398060965),(735874129,11224127897079)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL105 : PsiPowerParts.segment 26880 256 = dL105 := by decide +kernel

def dL106 : List (ℕ × ℕ) := [(736742449,11224776217899),(738698041,11226233597159),(739350481,11226718889829),(739676809,11226961571913),(740438521,11227527378015),(741963121,11228658135403),(742072081,11228738886844),(742726009,11229223087242),(743053081,11229465199315),(743707441,11229949068217),(744034729,11230191038206),(744252961,11230352138616),(744362089,11230432747973),(745235401,11231077362911),(746874241,11232284992363),(747311569,11232606863449),(748624321,11233571676442),(748952689,11233812797413)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL106 : PsiPowerParts.segment 27136 256 = dL106 := by decide +kernel

def dL107 : List (ℕ × ℕ) := [(750595609,11235017416084),(751143649,11235418814897),(751253281,11235498883728),(752240329,11236220722316),(752459761,11236381094491),(752788969,11236621652752),(753447601,11237102371815),(753886849,11237422718947),(755095441,11238303387993),(755205361,11238383433977),(755535169,11238623571927),(756745081,11239503099579),(757735729,11240222326585),(757845841,11240302232953),(758396521,11240701509391),(758506681,11240781369329),(759057601,11241180669019),(760711561,11242377223674),(760821889,11242456990913),(762367321,11243572483451),(762698689,11243811299955),(763472161,11244368700113),(764356609,11245005198587)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL107 : PsiPowerParts.segment 27392 256 = dL107 := by decide +kernel

def dL108 : List (ℕ × ℕ) := [(764688409,11245243646654),(765794929,11246038619917),(766680721,11246674152765),(766791481,11246753597247),(767123809,11246991724127),(767345401,11247150521300),(769119289,11248419936278),(769341169,11248578550188),(769452121,11248657857143),(769674049,11248816471054),(770007001,11249054094597),(770118001,11249133355815),(770784169,11249608671832),(771006289,11249767102902),(771339529,11250004749508),(771672841,11250242145108),(772339681,11250717164532),(772450849,11250796129300),(772784401,11251033502277),(773006809,11251191750928),(773340481,11251428919001),(773785489,11251745234199),(774119329,11251982470597),(774341929,11252140378056),(775455409,11252930370619),(775678201,11253088346427),(777461689,11254350928352),(778019449,11254745120183),(778465801,11255060527994)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL108 : PsiPowerParts.segment 27648 256 = dL108 := by decide +kernel

def dL109 : List (ℕ × ℕ) := [(779358889,11255690868835),(779470561,11255769675575),(780699481,11256635601586),(780811249,11256714318054),(781034809,11256871750991),(781370209,11257107697601),(781817521,11257422383241),(782153089,11257658397471),(783048289,11258287251142),(783832009,11258837163905),(784056001,11258994124702),(785064361,11259700706882),(785512729,11260014673652),(785736961,11260171657037),(786858601,11260955722955),(787195249,11261190929379),(787868761,11261661051647),(788542561,11262130995345),(788879569,11262365933727),(789441409,11262757296980),(789553801,11262835565177),(790115881,11263226906160),(790228321,11263305174357),(790903129,11263774360310),(792478801,11264868468322)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL109 : PsiPowerParts.segment 27904 256 = dL109 := by decide +kernel

def dL110 : List (ℕ × ℕ) := [(793154569,11265337032367),(794168761,11266039556931),(794281489,11266117602901),(795296401,11266819640100),(795860521,11267209405110),(796311961,11267521234840),(796876441,11267910734709),(799588729,11269778733473),(799701841,11269856514432),(799928089,11270012076349),(800267521,11270245221220),(800720209,11270556169078),(801286249,11270944612176),(801399481,11271022305197),(801965761,11271410770300),(803665801,11272574893125),(803779201,11272652498406),(805821769,11274047620879),(806162449,11274280043010),(806730409,11274667173132),(807071281,11274899464321),(807184921,11274976894717)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL110 : PsiPowerParts.segment 28160 256 = dL110 := by decide +kernel

def dL111 : List (ℕ × ℕ) := [(808208041,11275673310471),(808435489,11275827888062),(808776721,11276059917809),(809231809,11276369290805),(810142369,11276987536510),(810939529,11277528178488),(811851049,11278145773108),(812193001,11278377173320),(812991169,11278917165202),(813219289,11279071417675),(814360369,11279842312328),(814588681,11279996478288),(814931209,11280227489552),(815045401,11280304529324),(815616481,11280689728184),(816302041,11281151556771),(816416329,11281228553383),(816759241,11281459306078),(817445281,11281921027086),(817788409,11282151607648),(818131609,11282382338963),(818360449,11282536159840),(819047161,11282997213798),(819161641,11283074081221),(819505129,11283304447143),(819734161,11283458096057),(820421449,11283918806715),(820765201,11284149151330),(821223649,11284456084533),(821452921,11284609561868),(821567569,11284686300536),(821911561,11284916516538)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL111 : PsiPowerParts.segment 28416 256 = dL111 := by decide +kernel

def dL112 : List (ℕ × ℕ) := [(822943969,11285606672050),(823517809,11285989787656),(823862209,11286219746864),(824321521,11286526038654),(825010729,11286985465931),(825355441,11287215168917),(826620001,11288056922899),(826735009,11288133256264),(827080081,11288362703599),(827770441,11288821364281),(828806521,11289509047228),(829036849,11289661842063),(829843249,11290196305627),(830188969,11290425370549),(830419489,11290577889689),(831572569,11291340740169),(831918649,11291569550857),(832841881,11292179310793),(833303689,11292483990076),(833534641,11292636361422),(833996641,11292941104112),(835267801,11293778260379),(835730281,11294082665592),(836424241,11294538915401),(836771329,11294767092967)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL112 : PsiPowerParts.segment 28672 256 = dL112 := by decide +kernel

def dL113 : List (ℕ × ℕ) := [(837118489,11294994997066),(838044601,11295602860852),(838739521,11296058522525),(839782441,11296741689993),(841522081,11297879346059),(841986289,11298182575962),(842218441,11298334190914),(842334529,11298409998389),(842566729,11298561383466),(842915089,11298788680522),(844425481,11299772841482),(844657969,11299924205968),(845471929,11300453710898),(846868201,11301360961088),(848149129,11302191760450),(848498641,11302418308176),(848615161,11302493824084),(848964769,11302720185169),(849547609,11303097557364),(849897409,11303323794241),(850713889,11303851825347),(851063929,11304077855403),(851414041,11304304030313)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL113 : PsiPowerParts.segment 28928 256 = dL113 := by decide +kernel

def dL114 : List (ℕ × ℕ) := [(852114481,11304756070106),(852698401,11305132635795),(853048849,11305358562842),(853165681,11305433871858),(853866841,11305885457844),(854451361,11306261796709),(855153049,11306713011945),(855621001,11307013691878),(856674361,11307690093455),(857728369,11308366084298),(858314209,11308741415955),(858665809,11308966602662),(859134721,11309266851605),(860072929,11309866878273),(860424889,11310091676004),(860776921,11310316617008),(861246409,11310616313454),(862185769,11311215604422),(863360689,11311964284556),(863595769,11312114000191),(863713321,11312188858009),(864301201,11312562841441),(864418801,11312637658508),(865006921,11313011519937),(865712929,11313460178109),(866066041,11313684242867),(866536969,11313983185670)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL114 : PsiPowerParts.segment 29184 256 = dL114 := by decide +kernel

def dL115 : List (ℕ × ℕ) := [(866890249,11314207169349),(867479209,11314580644766),(868657729,11315326905994),(869247289,11315699975900),(870309001,11316371076607),(871843729,11317339602185),(872079961,11317488587501),(872434369,11317711883850),(874207489,11318828204823),(874325761,11318902435590),(874562329,11319051179046),(875035561,11319348665958),(875390569,11319571559890),(876100801,11320017548922),(876811321,11320463156220),(877877641,11321131356701),(878114689,11321279678640),(878588881,11321576523032),(879893569,11322392384514),(880249561,11322614637591),(880368241,11322688768634),(881080489,11323133335066)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL115 : PsiPowerParts.segment 29440 256 = dL115 := by decide +kernel

def dL116 : List (ℕ × ℕ) := [(883100089,11324392045336),(883456729,11324614079187),(884527081,11325279762456),(885241009,11325723252900),(885598081,11325945047876),(885717121,11326018800641),(887384521,11327052870452),(888218809,11327569459059),(889172761,11328159582976),(890007889,11328675656992),(890246569,11328823123680),(891082201,11329338881474),(891798769,11329780748101),(892037689,11329928056733),(892396129,11330148842124),(892754641,11330369686720),(892874161,11330443301585),(895026889,11331767226705),(895266241,11331914121901),(895625329,11332134612200),(896822809,11332869206658)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL116 : PsiPowerParts.segment 29696 256 = dL116 := by decide +kernel

def dL117 : List (ℕ × ℕ) := [(897541681,11333309657237),(898980289,11334190225364),(899340121,11334410107952),(900660121,11335216475129),(900780169,11335289775904),(901740841,11335875771808),(902822209,11336534678246),(903543481,11336973643837),(904265041,11337412453787),(905347921,11338070425648),(905468281,11338143531474),(905829409,11338362674032),(906190609,11338581874915),(906551881,11338801075797),(906792769,11338947034980),(907154161,11339166119390),(907997689,11339677064236),(908238769,11339823042944),(908359321,11339896032298),(909685921,11340698256715),(910168561,11340989904362),(910892761,11341427124518),(911254969,11341645744274),(911858809,11342009859485),(912221209,11342228363386)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL117 : PsiPowerParts.segment 29952 256 = dL117 := by decide +kernel

def dL118 : List (ℕ × ℕ) := [(912704521,11342519489715),(913429729,11342956266050),(914518081,11343610775553),(915244009,11344047089691),(915607081,11344265035231),(916212361,11344628438069),(916333441,11344701118637),(917665849,11345499798383),(918514249,11346007813976),(918877969,11346225510312),(919241761,11346443206648),(919484329,11346588126898),(920576281,11347240622600),(920940409,11347458089299),(922154689,11348182538823),(923491321,11348978694971),(923612881,11349051069354),(924342409,11349485106122),(925802329,11350352780099),(926045761,11350497376578),(927141601,11351147414666)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL118 : PsiPowerParts.segment 30208 256 = dL118 := by decide +kernel

def dL119 : List (ℕ × ℕ) := [(928238089,11351797206316),(928359961,11351869390640),(929701081,11352663058205),(929823049,11352735204637),(930067009,11352879327143),(930799081,11353311978623),(931287289,11353600167134),(932019841,11354032421735),(932630521,11354392586707),(933485809,11354896496911),(933730249,11355040487433),(933852481,11355112482694),(934952929,11355759799372),(935931649,11356334989378),(938258161,11357699889042),(938625769,11357915310599),(938993449,11358130525896),(939361201,11358345834962),(940096921,11358776209588),(940710241,11359134870740),(941078329,11359349824180),(941814721,11359779824813),(942305809,11360066454539),(942674209,11360281426833),(942919849,11360424536295),(943288369,11360639396566)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL119 : PsiPowerParts.segment 30464 256 = dL119 := by decide +kernel

def dL120 : List (ℕ × ℕ) := [(944148529,11361140457404),(945993049,11362213416903),(946362169,11362427941804),(946977529,11362785241572),(947469961,11363071126031),(948824809,11363856602656),(949194481,11364070793233),(949687489,11364356213828),(950427241,11364784372562),(951043921,11365140893744),(951167281,11365212216502),(951784201,11365568626798),(951907609,11365639912562),(952277881,11365853769855),(952895161,11366209958447),(953018641,11366281207257),(953636161,11366637285156),(954377449,11367064556514),(955489921,11367705039426),(956726761,11368416089769),(957097969,11368629393887),(957345481,11368771596632),(957840601,11369055763132),(959202841,11369837124908)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL120 : PsiPowerParts.segment 30720 256 = dL120 := by decide +kernel

def dL121 : List (ℕ × ℕ) := [(959574529,11370050043437),(959946289,11370263017022),(961806169,11371327115487),(962178361,11371539869285),(963047089,11372035983909),(963419521,11372248627984),(964164601,11372673569007),(964909969,11373098364167),(965282761,11373310789134),(965904241,11373664557256),(966028561,11373735329117),(966650281,11374088988067),(968516641,11375149401164),(968641129,11375220063865),(969637321,11375785165733),(970135609,11376067671290),(970384801,11376208924069),(970509409,11376279387197),(970883281,11376491157541),(972005329,11377126160534),(972254761,11377267268290),(972379489,11377337822167),(972753721,11377549248477),(973003249,11377690283832),(974625961,11378606326697),(974875729,11378747217474),(975375361,11379028999029)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL121 : PsiPowerParts.segment 30976 256 = dL121 := by decide +kernel

def dL122 : List (ℕ × ℕ) := [(975750169,11379240100595),(976375009,11379592147095),(976500001,11379662394134),(976750009,11379803140630),(977125081,11380014260374),(977625289,11380295555259),(977875441,11380436229725),(978250729,11380647241425),(980128249,11381701328814),(980879761,11382122651389),(981005041,11382192880798),(981380929,11382403569025),(981756889,11382614024082),(982007569,11382754411164),(983261449,11383455970321),(984641641,11384227025183),(985143769,11384507369810),(985394881,11384647542123),(985520449,11384717467507),(985771609,11384857568377),(990297961,11387376175702),(990801529,11387655576313),(991053361,11387795321054)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL122 : PsiPowerParts.segment 31232 256 = dL122 := by decide +kernel

def dL123 : List (ℕ × ℕ) := [(991557121,11388074650745),(992943121,11388842590242),(993069169,11388912391640),(993321289,11389051994437),(994203961,11389540267598),(994834681,11389888867329),(994960849,11389958597899),(995213209,11390098059039),(996475489,11390794958072),(996854329,11391003814062),(997485889,11391352113488),(998623201,11391978452665),(999002449,11392187220696)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem hL123 : PsiPowerParts.segment 31488 136 = dL123 := by decide +kernel

def dN0x0 := dL0 ++ dL1
theorem hN0x0 : PsiPowerParts.segment 0 512 = dN0x0 :=
  PsiPowerParts.combine (s := 0) (n := 256) (m := 256) hL0 hL1

def dN0x1 := dL2 ++ dL3
theorem hN0x1 : PsiPowerParts.segment 512 512 = dN0x1 :=
  PsiPowerParts.combine (s := 512) (n := 256) (m := 256) hL2 hL3

def dN0x2 := dL4 ++ dL5
theorem hN0x2 : PsiPowerParts.segment 1024 512 = dN0x2 :=
  PsiPowerParts.combine (s := 1024) (n := 256) (m := 256) hL4 hL5

def dN0x3 := dL6 ++ dL7
theorem hN0x3 : PsiPowerParts.segment 1536 512 = dN0x3 :=
  PsiPowerParts.combine (s := 1536) (n := 256) (m := 256) hL6 hL7

def dN0x4 := dL8 ++ dL9
theorem hN0x4 : PsiPowerParts.segment 2048 512 = dN0x4 :=
  PsiPowerParts.combine (s := 2048) (n := 256) (m := 256) hL8 hL9

def dN0x5 := dL10 ++ dL11
theorem hN0x5 : PsiPowerParts.segment 2560 512 = dN0x5 :=
  PsiPowerParts.combine (s := 2560) (n := 256) (m := 256) hL10 hL11

def dN0x6 := dL12 ++ dL13
theorem hN0x6 : PsiPowerParts.segment 3072 512 = dN0x6 :=
  PsiPowerParts.combine (s := 3072) (n := 256) (m := 256) hL12 hL13

def dN0x7 := dL14 ++ dL15
theorem hN0x7 : PsiPowerParts.segment 3584 512 = dN0x7 :=
  PsiPowerParts.combine (s := 3584) (n := 256) (m := 256) hL14 hL15

def dN0x8 := dL16 ++ dL17
theorem hN0x8 : PsiPowerParts.segment 4096 512 = dN0x8 :=
  PsiPowerParts.combine (s := 4096) (n := 256) (m := 256) hL16 hL17

def dN0x9 := dL18 ++ dL19
theorem hN0x9 : PsiPowerParts.segment 4608 512 = dN0x9 :=
  PsiPowerParts.combine (s := 4608) (n := 256) (m := 256) hL18 hL19

def dN0x10 := dL20 ++ dL21
theorem hN0x10 : PsiPowerParts.segment 5120 512 = dN0x10 :=
  PsiPowerParts.combine (s := 5120) (n := 256) (m := 256) hL20 hL21

def dN0x11 := dL22 ++ dL23
theorem hN0x11 : PsiPowerParts.segment 5632 512 = dN0x11 :=
  PsiPowerParts.combine (s := 5632) (n := 256) (m := 256) hL22 hL23

def dN0x12 := dL24 ++ dL25
theorem hN0x12 : PsiPowerParts.segment 6144 512 = dN0x12 :=
  PsiPowerParts.combine (s := 6144) (n := 256) (m := 256) hL24 hL25

def dN0x13 := dL26 ++ dL27
theorem hN0x13 : PsiPowerParts.segment 6656 512 = dN0x13 :=
  PsiPowerParts.combine (s := 6656) (n := 256) (m := 256) hL26 hL27

def dN0x14 := dL28 ++ dL29
theorem hN0x14 : PsiPowerParts.segment 7168 512 = dN0x14 :=
  PsiPowerParts.combine (s := 7168) (n := 256) (m := 256) hL28 hL29

def dN0x15 := dL30 ++ dL31
theorem hN0x15 : PsiPowerParts.segment 7680 512 = dN0x15 :=
  PsiPowerParts.combine (s := 7680) (n := 256) (m := 256) hL30 hL31

def dN0x16 := dL32 ++ dL33
theorem hN0x16 : PsiPowerParts.segment 8192 512 = dN0x16 :=
  PsiPowerParts.combine (s := 8192) (n := 256) (m := 256) hL32 hL33

def dN0x17 := dL34 ++ dL35
theorem hN0x17 : PsiPowerParts.segment 8704 512 = dN0x17 :=
  PsiPowerParts.combine (s := 8704) (n := 256) (m := 256) hL34 hL35

def dN0x18 := dL36 ++ dL37
theorem hN0x18 : PsiPowerParts.segment 9216 512 = dN0x18 :=
  PsiPowerParts.combine (s := 9216) (n := 256) (m := 256) hL36 hL37

def dN0x19 := dL38 ++ dL39
theorem hN0x19 : PsiPowerParts.segment 9728 512 = dN0x19 :=
  PsiPowerParts.combine (s := 9728) (n := 256) (m := 256) hL38 hL39

def dN0x20 := dL40 ++ dL41
theorem hN0x20 : PsiPowerParts.segment 10240 512 = dN0x20 :=
  PsiPowerParts.combine (s := 10240) (n := 256) (m := 256) hL40 hL41

def dN0x21 := dL42 ++ dL43
theorem hN0x21 : PsiPowerParts.segment 10752 512 = dN0x21 :=
  PsiPowerParts.combine (s := 10752) (n := 256) (m := 256) hL42 hL43

def dN0x22 := dL44 ++ dL45
theorem hN0x22 : PsiPowerParts.segment 11264 512 = dN0x22 :=
  PsiPowerParts.combine (s := 11264) (n := 256) (m := 256) hL44 hL45

def dN0x23 := dL46 ++ dL47
theorem hN0x23 : PsiPowerParts.segment 11776 512 = dN0x23 :=
  PsiPowerParts.combine (s := 11776) (n := 256) (m := 256) hL46 hL47

def dN0x24 := dL48 ++ dL49
theorem hN0x24 : PsiPowerParts.segment 12288 512 = dN0x24 :=
  PsiPowerParts.combine (s := 12288) (n := 256) (m := 256) hL48 hL49

def dN0x25 := dL50 ++ dL51
theorem hN0x25 : PsiPowerParts.segment 12800 512 = dN0x25 :=
  PsiPowerParts.combine (s := 12800) (n := 256) (m := 256) hL50 hL51

def dN0x26 := dL52 ++ dL53
theorem hN0x26 : PsiPowerParts.segment 13312 512 = dN0x26 :=
  PsiPowerParts.combine (s := 13312) (n := 256) (m := 256) hL52 hL53

def dN0x27 := dL54 ++ dL55
theorem hN0x27 : PsiPowerParts.segment 13824 512 = dN0x27 :=
  PsiPowerParts.combine (s := 13824) (n := 256) (m := 256) hL54 hL55

def dN0x28 := dL56 ++ dL57
theorem hN0x28 : PsiPowerParts.segment 14336 512 = dN0x28 :=
  PsiPowerParts.combine (s := 14336) (n := 256) (m := 256) hL56 hL57

def dN0x29 := dL58 ++ dL59
theorem hN0x29 : PsiPowerParts.segment 14848 512 = dN0x29 :=
  PsiPowerParts.combine (s := 14848) (n := 256) (m := 256) hL58 hL59

def dN0x30 := dL60 ++ dL61
theorem hN0x30 : PsiPowerParts.segment 15360 512 = dN0x30 :=
  PsiPowerParts.combine (s := 15360) (n := 256) (m := 256) hL60 hL61

def dN0x31 := dL62 ++ dL63
theorem hN0x31 : PsiPowerParts.segment 15872 512 = dN0x31 :=
  PsiPowerParts.combine (s := 15872) (n := 256) (m := 256) hL62 hL63

def dN0x32 := dL64 ++ dL65
theorem hN0x32 : PsiPowerParts.segment 16384 512 = dN0x32 :=
  PsiPowerParts.combine (s := 16384) (n := 256) (m := 256) hL64 hL65

def dN0x33 := dL66 ++ dL67
theorem hN0x33 : PsiPowerParts.segment 16896 512 = dN0x33 :=
  PsiPowerParts.combine (s := 16896) (n := 256) (m := 256) hL66 hL67

def dN0x34 := dL68 ++ dL69
theorem hN0x34 : PsiPowerParts.segment 17408 512 = dN0x34 :=
  PsiPowerParts.combine (s := 17408) (n := 256) (m := 256) hL68 hL69

def dN0x35 := dL70 ++ dL71
theorem hN0x35 : PsiPowerParts.segment 17920 512 = dN0x35 :=
  PsiPowerParts.combine (s := 17920) (n := 256) (m := 256) hL70 hL71

def dN0x36 := dL72 ++ dL73
theorem hN0x36 : PsiPowerParts.segment 18432 512 = dN0x36 :=
  PsiPowerParts.combine (s := 18432) (n := 256) (m := 256) hL72 hL73

def dN0x37 := dL74 ++ dL75
theorem hN0x37 : PsiPowerParts.segment 18944 512 = dN0x37 :=
  PsiPowerParts.combine (s := 18944) (n := 256) (m := 256) hL74 hL75

def dN0x38 := dL76 ++ dL77
theorem hN0x38 : PsiPowerParts.segment 19456 512 = dN0x38 :=
  PsiPowerParts.combine (s := 19456) (n := 256) (m := 256) hL76 hL77

def dN0x39 := dL78 ++ dL79
theorem hN0x39 : PsiPowerParts.segment 19968 512 = dN0x39 :=
  PsiPowerParts.combine (s := 19968) (n := 256) (m := 256) hL78 hL79

def dN0x40 := dL80 ++ dL81
theorem hN0x40 : PsiPowerParts.segment 20480 512 = dN0x40 :=
  PsiPowerParts.combine (s := 20480) (n := 256) (m := 256) hL80 hL81

def dN0x41 := dL82 ++ dL83
theorem hN0x41 : PsiPowerParts.segment 20992 512 = dN0x41 :=
  PsiPowerParts.combine (s := 20992) (n := 256) (m := 256) hL82 hL83

def dN0x42 := dL84 ++ dL85
theorem hN0x42 : PsiPowerParts.segment 21504 512 = dN0x42 :=
  PsiPowerParts.combine (s := 21504) (n := 256) (m := 256) hL84 hL85

def dN0x43 := dL86 ++ dL87
theorem hN0x43 : PsiPowerParts.segment 22016 512 = dN0x43 :=
  PsiPowerParts.combine (s := 22016) (n := 256) (m := 256) hL86 hL87

def dN0x44 := dL88 ++ dL89
theorem hN0x44 : PsiPowerParts.segment 22528 512 = dN0x44 :=
  PsiPowerParts.combine (s := 22528) (n := 256) (m := 256) hL88 hL89

def dN0x45 := dL90 ++ dL91
theorem hN0x45 : PsiPowerParts.segment 23040 512 = dN0x45 :=
  PsiPowerParts.combine (s := 23040) (n := 256) (m := 256) hL90 hL91

def dN0x46 := dL92 ++ dL93
theorem hN0x46 : PsiPowerParts.segment 23552 512 = dN0x46 :=
  PsiPowerParts.combine (s := 23552) (n := 256) (m := 256) hL92 hL93

def dN0x47 := dL94 ++ dL95
theorem hN0x47 : PsiPowerParts.segment 24064 512 = dN0x47 :=
  PsiPowerParts.combine (s := 24064) (n := 256) (m := 256) hL94 hL95

def dN0x48 := dL96 ++ dL97
theorem hN0x48 : PsiPowerParts.segment 24576 512 = dN0x48 :=
  PsiPowerParts.combine (s := 24576) (n := 256) (m := 256) hL96 hL97

def dN0x49 := dL98 ++ dL99
theorem hN0x49 : PsiPowerParts.segment 25088 512 = dN0x49 :=
  PsiPowerParts.combine (s := 25088) (n := 256) (m := 256) hL98 hL99

def dN0x50 := dL100 ++ dL101
theorem hN0x50 : PsiPowerParts.segment 25600 512 = dN0x50 :=
  PsiPowerParts.combine (s := 25600) (n := 256) (m := 256) hL100 hL101

def dN0x51 := dL102 ++ dL103
theorem hN0x51 : PsiPowerParts.segment 26112 512 = dN0x51 :=
  PsiPowerParts.combine (s := 26112) (n := 256) (m := 256) hL102 hL103

def dN0x52 := dL104 ++ dL105
theorem hN0x52 : PsiPowerParts.segment 26624 512 = dN0x52 :=
  PsiPowerParts.combine (s := 26624) (n := 256) (m := 256) hL104 hL105

def dN0x53 := dL106 ++ dL107
theorem hN0x53 : PsiPowerParts.segment 27136 512 = dN0x53 :=
  PsiPowerParts.combine (s := 27136) (n := 256) (m := 256) hL106 hL107

def dN0x54 := dL108 ++ dL109
theorem hN0x54 : PsiPowerParts.segment 27648 512 = dN0x54 :=
  PsiPowerParts.combine (s := 27648) (n := 256) (m := 256) hL108 hL109

def dN0x55 := dL110 ++ dL111
theorem hN0x55 : PsiPowerParts.segment 28160 512 = dN0x55 :=
  PsiPowerParts.combine (s := 28160) (n := 256) (m := 256) hL110 hL111

def dN0x56 := dL112 ++ dL113
theorem hN0x56 : PsiPowerParts.segment 28672 512 = dN0x56 :=
  PsiPowerParts.combine (s := 28672) (n := 256) (m := 256) hL112 hL113

def dN0x57 := dL114 ++ dL115
theorem hN0x57 : PsiPowerParts.segment 29184 512 = dN0x57 :=
  PsiPowerParts.combine (s := 29184) (n := 256) (m := 256) hL114 hL115

def dN0x58 := dL116 ++ dL117
theorem hN0x58 : PsiPowerParts.segment 29696 512 = dN0x58 :=
  PsiPowerParts.combine (s := 29696) (n := 256) (m := 256) hL116 hL117

def dN0x59 := dL118 ++ dL119
theorem hN0x59 : PsiPowerParts.segment 30208 512 = dN0x59 :=
  PsiPowerParts.combine (s := 30208) (n := 256) (m := 256) hL118 hL119

def dN0x60 := dL120 ++ dL121
theorem hN0x60 : PsiPowerParts.segment 30720 512 = dN0x60 :=
  PsiPowerParts.combine (s := 30720) (n := 256) (m := 256) hL120 hL121

def dN0x61 := dL122 ++ dL123
theorem hN0x61 : PsiPowerParts.segment 31232 392 = dN0x61 :=
  PsiPowerParts.combine (s := 31232) (n := 256) (m := 136) hL122 hL123

def dN1x0 := dN0x0 ++ dN0x1
theorem hN1x0 : PsiPowerParts.segment 0 1024 = dN1x0 :=
  PsiPowerParts.combine (s := 0) (n := 512) (m := 512) hN0x0 hN0x1

def dN1x1 := dN0x2 ++ dN0x3
theorem hN1x1 : PsiPowerParts.segment 1024 1024 = dN1x1 :=
  PsiPowerParts.combine (s := 1024) (n := 512) (m := 512) hN0x2 hN0x3

def dN1x2 := dN0x4 ++ dN0x5
theorem hN1x2 : PsiPowerParts.segment 2048 1024 = dN1x2 :=
  PsiPowerParts.combine (s := 2048) (n := 512) (m := 512) hN0x4 hN0x5

def dN1x3 := dN0x6 ++ dN0x7
theorem hN1x3 : PsiPowerParts.segment 3072 1024 = dN1x3 :=
  PsiPowerParts.combine (s := 3072) (n := 512) (m := 512) hN0x6 hN0x7

def dN1x4 := dN0x8 ++ dN0x9
theorem hN1x4 : PsiPowerParts.segment 4096 1024 = dN1x4 :=
  PsiPowerParts.combine (s := 4096) (n := 512) (m := 512) hN0x8 hN0x9

def dN1x5 := dN0x10 ++ dN0x11
theorem hN1x5 : PsiPowerParts.segment 5120 1024 = dN1x5 :=
  PsiPowerParts.combine (s := 5120) (n := 512) (m := 512) hN0x10 hN0x11

def dN1x6 := dN0x12 ++ dN0x13
theorem hN1x6 : PsiPowerParts.segment 6144 1024 = dN1x6 :=
  PsiPowerParts.combine (s := 6144) (n := 512) (m := 512) hN0x12 hN0x13

def dN1x7 := dN0x14 ++ dN0x15
theorem hN1x7 : PsiPowerParts.segment 7168 1024 = dN1x7 :=
  PsiPowerParts.combine (s := 7168) (n := 512) (m := 512) hN0x14 hN0x15

def dN1x8 := dN0x16 ++ dN0x17
theorem hN1x8 : PsiPowerParts.segment 8192 1024 = dN1x8 :=
  PsiPowerParts.combine (s := 8192) (n := 512) (m := 512) hN0x16 hN0x17

def dN1x9 := dN0x18 ++ dN0x19
theorem hN1x9 : PsiPowerParts.segment 9216 1024 = dN1x9 :=
  PsiPowerParts.combine (s := 9216) (n := 512) (m := 512) hN0x18 hN0x19

def dN1x10 := dN0x20 ++ dN0x21
theorem hN1x10 : PsiPowerParts.segment 10240 1024 = dN1x10 :=
  PsiPowerParts.combine (s := 10240) (n := 512) (m := 512) hN0x20 hN0x21

def dN1x11 := dN0x22 ++ dN0x23
theorem hN1x11 : PsiPowerParts.segment 11264 1024 = dN1x11 :=
  PsiPowerParts.combine (s := 11264) (n := 512) (m := 512) hN0x22 hN0x23

def dN1x12 := dN0x24 ++ dN0x25
theorem hN1x12 : PsiPowerParts.segment 12288 1024 = dN1x12 :=
  PsiPowerParts.combine (s := 12288) (n := 512) (m := 512) hN0x24 hN0x25

def dN1x13 := dN0x26 ++ dN0x27
theorem hN1x13 : PsiPowerParts.segment 13312 1024 = dN1x13 :=
  PsiPowerParts.combine (s := 13312) (n := 512) (m := 512) hN0x26 hN0x27

def dN1x14 := dN0x28 ++ dN0x29
theorem hN1x14 : PsiPowerParts.segment 14336 1024 = dN1x14 :=
  PsiPowerParts.combine (s := 14336) (n := 512) (m := 512) hN0x28 hN0x29

def dN1x15 := dN0x30 ++ dN0x31
theorem hN1x15 : PsiPowerParts.segment 15360 1024 = dN1x15 :=
  PsiPowerParts.combine (s := 15360) (n := 512) (m := 512) hN0x30 hN0x31

def dN1x16 := dN0x32 ++ dN0x33
theorem hN1x16 : PsiPowerParts.segment 16384 1024 = dN1x16 :=
  PsiPowerParts.combine (s := 16384) (n := 512) (m := 512) hN0x32 hN0x33

def dN1x17 := dN0x34 ++ dN0x35
theorem hN1x17 : PsiPowerParts.segment 17408 1024 = dN1x17 :=
  PsiPowerParts.combine (s := 17408) (n := 512) (m := 512) hN0x34 hN0x35

def dN1x18 := dN0x36 ++ dN0x37
theorem hN1x18 : PsiPowerParts.segment 18432 1024 = dN1x18 :=
  PsiPowerParts.combine (s := 18432) (n := 512) (m := 512) hN0x36 hN0x37

def dN1x19 := dN0x38 ++ dN0x39
theorem hN1x19 : PsiPowerParts.segment 19456 1024 = dN1x19 :=
  PsiPowerParts.combine (s := 19456) (n := 512) (m := 512) hN0x38 hN0x39

def dN1x20 := dN0x40 ++ dN0x41
theorem hN1x20 : PsiPowerParts.segment 20480 1024 = dN1x20 :=
  PsiPowerParts.combine (s := 20480) (n := 512) (m := 512) hN0x40 hN0x41

def dN1x21 := dN0x42 ++ dN0x43
theorem hN1x21 : PsiPowerParts.segment 21504 1024 = dN1x21 :=
  PsiPowerParts.combine (s := 21504) (n := 512) (m := 512) hN0x42 hN0x43

def dN1x22 := dN0x44 ++ dN0x45
theorem hN1x22 : PsiPowerParts.segment 22528 1024 = dN1x22 :=
  PsiPowerParts.combine (s := 22528) (n := 512) (m := 512) hN0x44 hN0x45

def dN1x23 := dN0x46 ++ dN0x47
theorem hN1x23 : PsiPowerParts.segment 23552 1024 = dN1x23 :=
  PsiPowerParts.combine (s := 23552) (n := 512) (m := 512) hN0x46 hN0x47

def dN1x24 := dN0x48 ++ dN0x49
theorem hN1x24 : PsiPowerParts.segment 24576 1024 = dN1x24 :=
  PsiPowerParts.combine (s := 24576) (n := 512) (m := 512) hN0x48 hN0x49

def dN1x25 := dN0x50 ++ dN0x51
theorem hN1x25 : PsiPowerParts.segment 25600 1024 = dN1x25 :=
  PsiPowerParts.combine (s := 25600) (n := 512) (m := 512) hN0x50 hN0x51

def dN1x26 := dN0x52 ++ dN0x53
theorem hN1x26 : PsiPowerParts.segment 26624 1024 = dN1x26 :=
  PsiPowerParts.combine (s := 26624) (n := 512) (m := 512) hN0x52 hN0x53

def dN1x27 := dN0x54 ++ dN0x55
theorem hN1x27 : PsiPowerParts.segment 27648 1024 = dN1x27 :=
  PsiPowerParts.combine (s := 27648) (n := 512) (m := 512) hN0x54 hN0x55

def dN1x28 := dN0x56 ++ dN0x57
theorem hN1x28 : PsiPowerParts.segment 28672 1024 = dN1x28 :=
  PsiPowerParts.combine (s := 28672) (n := 512) (m := 512) hN0x56 hN0x57

def dN1x29 := dN0x58 ++ dN0x59
theorem hN1x29 : PsiPowerParts.segment 29696 1024 = dN1x29 :=
  PsiPowerParts.combine (s := 29696) (n := 512) (m := 512) hN0x58 hN0x59

def dN1x30 := dN0x60 ++ dN0x61
theorem hN1x30 : PsiPowerParts.segment 30720 904 = dN1x30 :=
  PsiPowerParts.combine (s := 30720) (n := 512) (m := 392) hN0x60 hN0x61

def dN2x0 := dN1x0 ++ dN1x1
theorem hN2x0 : PsiPowerParts.segment 0 2048 = dN2x0 :=
  PsiPowerParts.combine (s := 0) (n := 1024) (m := 1024) hN1x0 hN1x1

def dN2x1 := dN1x2 ++ dN1x3
theorem hN2x1 : PsiPowerParts.segment 2048 2048 = dN2x1 :=
  PsiPowerParts.combine (s := 2048) (n := 1024) (m := 1024) hN1x2 hN1x3

def dN2x2 := dN1x4 ++ dN1x5
theorem hN2x2 : PsiPowerParts.segment 4096 2048 = dN2x2 :=
  PsiPowerParts.combine (s := 4096) (n := 1024) (m := 1024) hN1x4 hN1x5

def dN2x3 := dN1x6 ++ dN1x7
theorem hN2x3 : PsiPowerParts.segment 6144 2048 = dN2x3 :=
  PsiPowerParts.combine (s := 6144) (n := 1024) (m := 1024) hN1x6 hN1x7

def dN2x4 := dN1x8 ++ dN1x9
theorem hN2x4 : PsiPowerParts.segment 8192 2048 = dN2x4 :=
  PsiPowerParts.combine (s := 8192) (n := 1024) (m := 1024) hN1x8 hN1x9

def dN2x5 := dN1x10 ++ dN1x11
theorem hN2x5 : PsiPowerParts.segment 10240 2048 = dN2x5 :=
  PsiPowerParts.combine (s := 10240) (n := 1024) (m := 1024) hN1x10 hN1x11

def dN2x6 := dN1x12 ++ dN1x13
theorem hN2x6 : PsiPowerParts.segment 12288 2048 = dN2x6 :=
  PsiPowerParts.combine (s := 12288) (n := 1024) (m := 1024) hN1x12 hN1x13

def dN2x7 := dN1x14 ++ dN1x15
theorem hN2x7 : PsiPowerParts.segment 14336 2048 = dN2x7 :=
  PsiPowerParts.combine (s := 14336) (n := 1024) (m := 1024) hN1x14 hN1x15

def dN2x8 := dN1x16 ++ dN1x17
theorem hN2x8 : PsiPowerParts.segment 16384 2048 = dN2x8 :=
  PsiPowerParts.combine (s := 16384) (n := 1024) (m := 1024) hN1x16 hN1x17

def dN2x9 := dN1x18 ++ dN1x19
theorem hN2x9 : PsiPowerParts.segment 18432 2048 = dN2x9 :=
  PsiPowerParts.combine (s := 18432) (n := 1024) (m := 1024) hN1x18 hN1x19

def dN2x10 := dN1x20 ++ dN1x21
theorem hN2x10 : PsiPowerParts.segment 20480 2048 = dN2x10 :=
  PsiPowerParts.combine (s := 20480) (n := 1024) (m := 1024) hN1x20 hN1x21

def dN2x11 := dN1x22 ++ dN1x23
theorem hN2x11 : PsiPowerParts.segment 22528 2048 = dN2x11 :=
  PsiPowerParts.combine (s := 22528) (n := 1024) (m := 1024) hN1x22 hN1x23

def dN2x12 := dN1x24 ++ dN1x25
theorem hN2x12 : PsiPowerParts.segment 24576 2048 = dN2x12 :=
  PsiPowerParts.combine (s := 24576) (n := 1024) (m := 1024) hN1x24 hN1x25

def dN2x13 := dN1x26 ++ dN1x27
theorem hN2x13 : PsiPowerParts.segment 26624 2048 = dN2x13 :=
  PsiPowerParts.combine (s := 26624) (n := 1024) (m := 1024) hN1x26 hN1x27

def dN2x14 := dN1x28 ++ dN1x29
theorem hN2x14 : PsiPowerParts.segment 28672 2048 = dN2x14 :=
  PsiPowerParts.combine (s := 28672) (n := 1024) (m := 1024) hN1x28 hN1x29

def dN3x0 := dN2x0 ++ dN2x1
theorem hN3x0 : PsiPowerParts.segment 0 4096 = dN3x0 :=
  PsiPowerParts.combine (s := 0) (n := 2048) (m := 2048) hN2x0 hN2x1

def dN3x1 := dN2x2 ++ dN2x3
theorem hN3x1 : PsiPowerParts.segment 4096 4096 = dN3x1 :=
  PsiPowerParts.combine (s := 4096) (n := 2048) (m := 2048) hN2x2 hN2x3

def dN3x2 := dN2x4 ++ dN2x5
theorem hN3x2 : PsiPowerParts.segment 8192 4096 = dN3x2 :=
  PsiPowerParts.combine (s := 8192) (n := 2048) (m := 2048) hN2x4 hN2x5

def dN3x3 := dN2x6 ++ dN2x7
theorem hN3x3 : PsiPowerParts.segment 12288 4096 = dN3x3 :=
  PsiPowerParts.combine (s := 12288) (n := 2048) (m := 2048) hN2x6 hN2x7

def dN3x4 := dN2x8 ++ dN2x9
theorem hN3x4 : PsiPowerParts.segment 16384 4096 = dN3x4 :=
  PsiPowerParts.combine (s := 16384) (n := 2048) (m := 2048) hN2x8 hN2x9

def dN3x5 := dN2x10 ++ dN2x11
theorem hN3x5 : PsiPowerParts.segment 20480 4096 = dN3x5 :=
  PsiPowerParts.combine (s := 20480) (n := 2048) (m := 2048) hN2x10 hN2x11

def dN3x6 := dN2x12 ++ dN2x13
theorem hN3x6 : PsiPowerParts.segment 24576 4096 = dN3x6 :=
  PsiPowerParts.combine (s := 24576) (n := 2048) (m := 2048) hN2x12 hN2x13

def dN3x7 := dN2x14 ++ dN1x30
theorem hN3x7 : PsiPowerParts.segment 28672 2952 = dN3x7 :=
  PsiPowerParts.combine (s := 28672) (n := 2048) (m := 904) hN2x14 hN1x30

def dN4x0 := dN3x0 ++ dN3x1
theorem hN4x0 : PsiPowerParts.segment 0 8192 = dN4x0 :=
  PsiPowerParts.combine (s := 0) (n := 4096) (m := 4096) hN3x0 hN3x1

def dN4x1 := dN3x2 ++ dN3x3
theorem hN4x1 : PsiPowerParts.segment 8192 8192 = dN4x1 :=
  PsiPowerParts.combine (s := 8192) (n := 4096) (m := 4096) hN3x2 hN3x3

def dN4x2 := dN3x4 ++ dN3x5
theorem hN4x2 : PsiPowerParts.segment 16384 8192 = dN4x2 :=
  PsiPowerParts.combine (s := 16384) (n := 4096) (m := 4096) hN3x4 hN3x5

def dN4x3 := dN3x6 ++ dN3x7
theorem hN4x3 : PsiPowerParts.segment 24576 7048 = dN4x3 :=
  PsiPowerParts.combine (s := 24576) (n := 4096) (m := 2952) hN3x6 hN3x7

def dN5x0 := dN4x0 ++ dN4x1
theorem hN5x0 : PsiPowerParts.segment 0 16384 = dN5x0 :=
  PsiPowerParts.combine (s := 0) (n := 8192) (m := 8192) hN4x0 hN4x1

def dN5x1 := dN4x2 ++ dN4x3
theorem hN5x1 : PsiPowerParts.segment 16384 15240 = dN5x1 :=
  PsiPowerParts.combine (s := 16384) (n := 8192) (m := 7048) hN4x2 hN4x3

def dN6x0 := dN5x0 ++ dN5x1
theorem hN6x0 : PsiPowerParts.segment 0 31624 = dN6x0 :=
  PsiPowerParts.combine (s := 0) (n := 16384) (m := 15240) hN5x0 hN5x1

def events := dN6x0
theorem events_eq : PsiProperBound.weigh (PsiPowers.properEvents 31623 29 1000000000) = events :=
  PsiPowerParts.global_eq.trans hN6x0

end PsiPowerData

namespace PsiPowerSweep

open PsiProperBound

abbrev Event := ℕ × ℕ
abbrev Bound := ℕ × ℕ

theorem prefixWeight_perm {xs ys : List Event} (h : xs.Perm ys) (t : ℕ) :
    prefixWeight xs t = prefixWeight ys t := by
  unfold prefixWeight
  exact (h.map (fun e => if 0 < e.1 ∧ e.1 ≤ t then e.2 else 0)).sum_eq

private theorem prefixWeight_cons (e : Event) (es : List Event) (t : ℕ) :
    prefixWeight (e :: es) t =
      (if 0 < e.1 ∧ e.1 ≤ t then e.2 else 0) + prefixWeight es t := by
  rfl

private theorem prefixWeight_zero_of_gt (es : List Event) (t : ℕ)
    (h : ∀ e ∈ es, t < e.1) : prefixWeight es t = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [prefixWeight_cons, ht, Nat.not_le_of_gt he]

private def charge (e : Event) : ℕ :=
  if 0 < e.1 then e.2 else 0

private theorem contribution_le (e : Event) (t : ℕ) :
    (if 0 < e.1 ∧ e.1 ≤ t then e.2 else 0) ≤ charge e := by
  unfold charge
  split_ifs <;> omega


def sweepFuel : ℕ → List Event → List Bound → ℕ → Bool
  | _, _, [], _ => true
  | 0, _, _ :: _, _ => false
  | k + 1, [], b :: bs, acc =>
      decide (acc ≤ b.2) && sweepFuel k [] bs acc
  | k + 1, e :: es, b :: bs, acc =>
      if e.1 ≤ b.1 then
        sweepFuel k es (b :: bs) (acc + charge e)
      else
        decide (acc ≤ b.2) && sweepFuel k (e :: es) bs acc

def sweep (sortedEs : List Event) (bounds : List Bound) (acc : ℕ) : Bool :=
  sweepFuel (sortedEs.length + bounds.length) sortedEs bounds acc


theorem sweepFuel_sound (k : ℕ) (es : List Event) (bs : List Bound) (acc : ℕ)
    (hs : es.Pairwise (fun a b => a.1 ≤ b.1))
    (ok : sweepFuel k es bs acc = true) :
    ∀ b ∈ bs, acc + prefixWeight es b.1 ≤ b.2 := by
  induction k generalizing es bs acc with
  | zero =>
    cases bs with
    | nil => simp
    | cons b bs => simp [sweepFuel] at ok
  | succ k ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      cases es with
      | nil =>
        simp only [sweepFuel, Bool.and_eq_true, decide_eq_true_eq] at ok
        intro q hq
        rcases List.mem_cons.mp hq with rfl | htail
        · simpa [prefixWeight] using ok.1
        · exact ih [] bs acc hs ok.2 q htail
      | cons e es =>
        obtain ⟨hmin, hsorted⟩ := List.pairwise_cons.mp hs
        by_cases he : e.1 ≤ b.1
        · simp only [sweepFuel, if_pos he] at ok
          intro q hq
          have h := ih es (b :: bs) (acc + charge e) hsorted ok q hq
          have hc := contribution_le e q.1
          rw [prefixWeight_cons]
          omega
        · simp only [sweepFuel, if_neg he, Bool.and_eq_true, decide_eq_true_eq] at ok
          intro q hq
          rcases List.mem_cons.mp hq with rfl | htail
          · have hz : prefixWeight (e :: es) q.1 = 0 := by
              apply prefixWeight_zero_of_gt
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have hle := hmin x hx
                omega
            simpa [hz] using ok.1
          · exact ih (e :: es) bs acc hs ok.2 q htail

end PsiPowerSweep

namespace PsiRadixSweep
open PsiPowerSweep PsiProperBound

def leKey (a b : Event) := decide (a.1 ≤ b.1)

def joinFuel : Nat → List Event → List Event → List Event
  | 0, as, bs => as ++ bs
  | _+1, [], bs => bs
  | _+1, as, [] => as
  | fuel+1, a::as, b::bs =>
    if leKey a b then a :: joinFuel fuel as (b::bs)
    else b :: joinFuel fuel (a::as) bs

def mergePairs (fuel : Nat) : List (List Event) → List (List Event)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rs => joinFuel fuel xs ys :: mergePairs fuel rs

def rounds (fuel : Nat) (rs : List (List Event)) : Nat → List Event
  | 0 => rs.flatten
  | n+1 => rounds (2*fuel) (mergePairs fuel rs) n

def shortSort (es : List Event) :=
  rounds 2 (es.map fun e => [e]) 9

def pairHead (es : List Event) :=
  joinFuel 3689 (shortSort (es.take 460)) (es.drop 460)


theorem joinFuel_perm (fuel : Nat) (xs ys : List Event) :
    (joinFuel fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => simp [joinFuel]
      | cons y ys =>
        simp only [joinFuel]
        split
        · exact (ih xs (y::ys)).cons x
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

theorem mergePairs_perm (fuel : Nat) : ∀ rs : List (List Event),
    (mergePairs fuel rs).flatten.Perm rs.flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | xs::ys::rs => by
    simpa only [mergePairs, List.flatten_cons, List.append_assoc] using
      (joinFuel_perm fuel xs ys).append (mergePairs_perm fuel rs)

theorem rounds_perm (fuel : Nat) (rs : List (List Event)) (n : Nat) :
    (rounds fuel rs n).Perm rs.flatten := by
  induction n generalizing fuel rs with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (ih _ _).trans (mergePairs_perm fuel rs)

theorem reorder_perm (es : List Event) : (pairHead es).Perm es := by
  have singletons (xs : List Event) : (xs.map (fun e => [e])).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  have h : (shortSort (es.take 460)).Perm (es.take 460) := by
    simpa only [shortSort, singletons] using rounds_perm 2 ((es.take 460).map (fun e => [e])) 9
  exact (joinFuel_perm _ _ _).trans (by simpa using h.append (List.Perm.refl (es.drop 460)))

def ordered (lo : ℕ) : List Event → Bool
  | [] => true
  | e :: es => decide (lo ≤ e.1) && ordered e.1 es

theorem ordered_sound (lo : ℕ) (es : List Event) (h : ordered lo es = true) :
    (∀ e ∈ es, lo ≤ e.1) ∧ es.Pairwise (fun a b => a.1 ≤ b.1) := by
  induction es generalizing lo with
  | nil => simp
  | cons e es ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hlo,ht⟩ := h
    obtain ⟨hl,hp⟩ := ih e.1 ht
    refine ⟨?_,List.pairwise_cons.mpr ⟨hl,hp⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · simpa only [h] using hlo
    · exact hlo.trans (hl x h)

def check (es : List Event) (bs : List Bound) :=
  let s := pairHead es
  ordered 0 s && sweep s bs 0

theorem sound {es : List Event} {bs : List Bound} (h : check es bs = true)
    {t u : ℕ} (hm : (t,u) ∈ bs) : prefixWeight es t ≤ u := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨ho,hs⟩ := h
  have hh := sweepFuel_sound _ _ bs 0 (ordered_sound 0 _ ho).2 hs (t,u) hm
  simpa only [Nat.zero_add, prefixWeight_perm (reorder_perm es) t] using hh

end PsiRadixSweep

namespace PsiPowerCaps

def packed : ℕ := 0x7f6969c1435e2e007f6969c1435e2e007f5f0d4dfd9b56007f54b0e729649d007f3ff878edf29f007f359c58a46da7007f1688892d657c007f0c2cb3acef2e007eed199f4857ef007ee2be21236b76007ebcc45c383c85007ebcc45c383c85007ebcc45c383c85007ebcc45c383c85007ebcc45c383c85007e93598c65c9dc007e88fef396f8bd007e7ea488bd84ac007e744a47b50210007e4ae1a7fab162007e4087a5b6f1b4007e4087a5b6f1b4007e2bd42b6b6c86007e0cc74e1d411f007dedbad1449a7f007dceaed250051f007dceaed250051f007db316a2300fe8007d940bb87890b9007d750172c5eeb2007d60501eaab613007d4b9f22f9f34e007d4b9f22f9f34e007d4146e6714dab007d223e8d9a7178007d0d8ea3f27382007cf8df12f12e4d007cee876e58ffe8007ce42fd66f2f09007cd9d87df238cb007cc529f30c9d72007cbad2e284e2b6007c9bce016840d6007c9bce016840d6007c91774162ee94007c7cca2729eb8e007c681d551a5b86007c491a7dd0ee27007c2a18194205ef007c18de21e22461007c04325fd82e30007bf9dcb406c421007be53193c46691007bdadc1b1296ca007bd086e254d70e007bc631c774ac38007ba732bb1f43b5007b928905784454007b7ddf987326cc007b693680f21e32007b548d9cc55c99007b548d9cc55c99007b4a3982753c57007b3fe58a6dd00b007b2b3debd4107c007b0fb413009096007b056081eed52f007af0b9a48023d2007ad1bfd4f68ff1007ad1bfd4f68ff1007abd19b8fb0395007ab2c6d3deff0b007a9e215fc2ea86007a93ceddbbb6bc007a7f2a11bb67d7007a74d7dd57cd90007a74d7dd57cd90007a6033d7e35235007a4b9035d1038b007a36ecc34f5c8b007a2c9b2ed3211c007a17f86965743a0079fc75069bacfe0079f223e2b7a4fd0079dd8202fe4e080079c8e06d0837f10079b43f1c88063900799f9e1e90cb0400799f9e1e90cb04007980ad5c8b112e007961bd2e7445970079387d938d4f4200792e2de11c29a700791cfe7d59bc7e007912aeff3a61980079085fa86123f80078f3c144e850df0078e972456b54af0078df2353097cdb0078d4d495240c460078ca85f17f59c40078a6736ed867260078a381a817a62b00788ee58662469a00786ffba4fe2d2c007865add3c5f76a00785112779b636a007846c4ecadd86a007839086b23ce7200782ebb222d5b3e00781a210feb23f90078058736ee133d0077fb3a7f54a06a0077f0edd4f725520077f0edd4f725520077d208f05c20a70077c7bcbd2f0ca50077b324c9c87edd0077a8d8e1c52cc0007794417bf5d24a00777faa73297e12007760c8453e77cf007760c8453e77cf007741e71427598f007741e71427598f0077379c47e0239000772307158eae2a00772307158eae2a007704282abfcc410076e8b7d01f12b90076d423de56db6c0076b5465383b4330076aafc8de6cda70076a0b2f4e9dae1007681d6c63eb5df0076778d7da5b09e007658b2405c9dd000764e695137e506007644208a5df97700762f8f5f3848a800762546ed8071430076066e15f6c7830075f1ddcf944a160075dd4de3020d020075c8be3e55f8fe0075ad5478ca408700758e7ddbe83ba1007584368e4d3561007584368e4d356100756b8c1c93128f007561452da0d48500754cb7d29ad5110075239d8d733cb50075239d8d733cb500751957532cb22c00750f11419e768f007504cb4b39135b0074e5f9fd7f80e10074d16ed81242ce0074d16ed81242ce0074abc62cfcab020074973bfca88c3000748cf7044df5e700746e28c37c7dbe0074599fa406af7300744f5b41d6b93a00743ad2c1d11a030074308e8d3196f000741c0695fbd9100073fd3b3c13d05a0073ec1fdf68b6d20073cd55931b25940073ae8bab6f8c4200739a056f9213e200737b3c7158dd5700735c73f36be85600733dac116530ae007330d8f35ebf76007307cf8bb224e20072fd8d6ea68f970072e90967226dbd0072d485c03370510072ca441f5d5bd30072c002a360f59e0072a13e8b9d62e800728cbc3e3ea36a00726df936a6f54d00726df936a6f54d00725977fe61d32200725977fe61d3220072486221cbf662007229a18a5e83ef007200a18f63342d007200a18f63342d007200a18f63342d0071ec229ef859200071d7a4022c6b460071c325d4f331ae0071b8e6ea89b2ff0071aea81c0dec9d0071aea81c0dec9d00718fecb0d7962200717b700ae1985500715cb596efbc2600714839be62bb7800714839be62bb7800712980c037def500711505e8e217d600710ac8a2abb9100070f64e6f475d680070cd5ab14e7cc00070cd5ab14e7cc00070aea4cfd011ac0070950dcc4bcc010070950dcc4bcc01007079c2f22a730700706f871a55eb3f007050d3de37398a007027e59e5db62d0070136edf247e15006ff4bd2f3e7ee0006fc195f7cd4194006fc195f7cd4194006fad20a4719761006f98ab7bac42e5006f8e710f892bd8006f79fca43e141f006f6fc29ba3f14e006f5b4edb1e3960006f46dbb28fd6a5006f46dbb28fd6a5006f326935336259006f13bddf7fde98006f0984f8e8e7dd006ef87bc0dc565e006ee40a7ded4c0c006ecf99bbd7a842006eb0f1318d464b006ea6b939a1cbbb006e92496b433476006e92496b433476006e7dda52cabb77006e73a3073ffb1e006e629c6965b697006e5865790549b8006e39c12e5e577d006e2553f0f590f1006e06b0a9ef1640006e06b0a9ef1640006df2449218b198006dddd8d5d6dd4c006dddd8d5d6dd4c006dd3a35d0a4821006dc96e0ae24a2a006daaceaa40f3d1006da099af2118d4006d77c692c1fb49006d635d5e2fa3ac006d5928f45e0003006d44c073304b1e006d305866822ba8006d26247606d4a4006cfd55c923c48a006cf3225bf1d186006ce8eefd5c549d006cca559ab55793006cb5efa54f243f006c975758a2132b006c82f239f8844e006c6e8d78228822006c645b3e555c05006c4ff73175a4f0006c45c55e7033ec006c2d4e596a303e006bfa572968720f006bdbc3737e4cd8006bbd3024b2ff62006bb2ff2e76f71f006b946d1f3b5ad5006b8a3c904bd752006b800c4b3d4784006b6bac0b0f22f0006b52343c53e54c006b4804865629f4006b3dd5109664d8006b29766a51852a006b15180e40f74a006b0ae91e1d5fdf006af68b8d22746d006ad136133e3d22006abcd948aba81d006aa87cbea85435006a9420b5d97d88006a7fc5157ad125006a6b69ec9354e6006a570f136234aa006a4ce1bfb53360006a2e5aa023ef0b006a090b7f5c97be0069feded066745e0069ea85db76f97d0069cc0118b169ec0069b7a8ebf9dc9800699c892b1256ff0069925d8a8923ca006969af7bd5d1a800695f8435b1372200695f8435b1372200694b2e5e6ff04e00692cae55d41f8600690e2ef889582500690404b32c3c470068f313c2ee75a70068d496088572f70068abef32d608cd0068a1c5b2846d6400688d732147105400688349fc1bf427006864cf2ed5323d00685aa68363942800683c2d23968bf500683204f218687100681db4c1fb15d30067ff3d179ca6a80067f5156f97399d0067e0c6806a69e90067cc78017e3fa10067b829ca11fe7d006799b52c56668c00678567e5319224006766f47f924aba00674881a439dee600673e5b8af4aed500672a0fc9486dc400671fea1184669200671fea1184669200670b9fb26dafb50066e30b8eb6a2360066cec1f87b2d130066ba78ce8b474d0066b0546a96176200669c0c0f22234c006676dd790df79e00666295ec6df53f00663a07d606042500663a07d606042500662fe4c2784327006607591a5e179f0065f313b364d4ba0065f313b364d4ba0065d80d97f3a8b50065b9a735138b7f0065a5634f325ff2006586fe53febc1a006572bb5e12a2b6006557b80434b35100654d97040eca2800652f34bac48595006525142dccea6400651af3dfbcdb700064f2734a2b3cf80064e8535a979cbc0064d413e489763b0064aef59801136e0064a4d650bb4acf00649ab7290f3e340064723bac5662580064681d185da28d006453e04a36c23c00643fa3d5ee241200642b67d60631a20064172c5535aea20064172c5535aea20063f8d4620cebbc0063da7d1e12e8d40063cb51d11da2300063c13534bcfbef0063acfc4680342d0063a2e00f4f9cc3006398c412c45ab90063848c8f19690e0063705570e7d83600635203715dfa40006347e86551b634006333b282c4f36700631f7d410046190063012e1a23de790062f713d47d19000062cb4de91481600062c13424711cb40062ad01272508800062a2e7d39852ab00629c2c616f23db006292136efbd69100627de236efe06700625f98fa4441de00624b68cb58e0190062373908cd44f300622d214558956c00620edae453c5f20061faac77bab1570061c8393c4148e00061a9f4dfb6eccf006195c7c481f8fc00617784da802a9400616358a45a0a2d0061451701debbb2006130eba0c41682006126d61eb3e514006112abd4b837a60060ea581c058b870060cc1a11811c0d0060b138b0534727006092fc3c680ff500607ed43dfc13e1006063f4f122f159006045ba886ea98d00601d6d8f3560110060135a9b76ec770060135a9b76ec77005ff522dfcae5d2005fd6ebae84ffbf005fb8b5b92ab124005f9ddb87ce586e005f7fa697550b33005f5761528b4a47005f392e0318e0a1005f1e5639171e82005f0a3500b295ba005f0024b8353a9e005ef61496d12b9b005ee1f4c3d4dc0c005ed7e517dfd60b005ecdd59e50712f005eb9b74dbc343d005ea599789b57d0005e876d69d3695b005e69423bee8b48005e5525c8f1d6cc005e4109e2c884b9005e36fc4cbc7817005e22e19735f9e5005e04b9de7d118a005de5e1ac74d1e9005ddbd503da583e005dc7bc1e4ad51d005db6fd30b4d5c6005d98d951a83c1d005d70aa73d2efc7005d3e7158c56173005d199da960d00f005d0f92aaed8f89005cf172996e8b29005cdd5dcafd60cf005cc94991330474005cbf3f997f55b1005ca122bf90b116005c8d0fd1f6b639005c8306cb16bdf5005c69f07ed7709a005c41ce18476eef005c37c5cf3b9824005c19ad78b0a588005bf18e1c162d09005bd3775982da32005bc96ffd1a33e6005ba153be1beb42005b833f669d8a86005b833f669d8a86005b652cab00e1fa005b471ad200591c005b3d1505c7937d005b225bb2591416005b044c1fa242fe005af0425f3c4279005adc38eac519e4005ac8303d113539005ab427f2dd2681005aa02012173f60005a8c18b24c5fe5005a781243369b67005a640c3df42708005a31fe105fe578005a27fb8378ef61005a1df92b9e48bb005a04f45988b5080059faf2ace4ce350059d2ecc36b400b0059b4e9383d702300598ce5c2a878f00059683912b5a283005954385d202f4100592c380966848b00590e38cf0a08030058fa39cbfaf9aa0058f03a8f0c162b0058d23db53787200058c83f0daa7e1a0058b4424e37339400589647fabf17910058784e61331ba500586453399796660058465b4a8c38a700582864704fb56100580a6e68f708170057f675956f79500057e27d6b008e000057ce85d7b1e8200057ba8eb75f8aa600579c9d3ef59035005774b18d102311005756c1a55034f6005742cca70f79bd00571ae45a95e35d0056ec56d2496aad0056ce6a2ccd4e9e0056ce6a2ccd4e9e0056ba785391e8bc00569295eba3dcbc005674accf6c007e00566ab4d4e4d6570056462872c49eff005632394257743000561453deadc23700560a5d17dc16550055f670183545010055ec79c08839d50055c4a184728d1700559ccaa3070eee00557eea63f6e56100556b004b7dc6850055610b6ddb9d6b0055432dcdb6a98600552f459456768f0054fd81eba7c2e30054e2f853c4d5f20054c51e9396d3000054a745cdc132970054896e21ef4dc000546b97325554df005457b33a1d6e78005451121c2a2ee800543d2f3f1839fa00541f5c125547ce0053f7991aa50d670053d9c7a7f175b20053c5e728fcc2880053b20748578e690053a817a417b17700538a49bb982bdb00536c7d1dae63ed005365de093d8b4b00533e2502a3f90400532a491bb07c6a0053166dae18a2b20052f8a59986cc130052e0d36d648f430052d6e6ad1dd0540052a548e097155400529b5ce78275e8005269c2255d30c900524bffc979edce00523829c7b8254100522454747ca50e0052070e188a61d50051f339c848ee220051df664e13c01a0051c1a9e9d6cd7d00519a057f59be1e00517262747ce2e1005157f67ca458da00513a3e3e7ab34d0051266eafbd42fa005108b81ab5373f0050d7347f85e13a0050b9803f3739a300509bcd26ae20c1005091e6f96aabe700507435a0ae4ed300504607526592360050323d77e8bff100501e741b29ba0d00500aab714fe018004fe31b2043b5fb004fc5702a968ba6004f9cc9b1d7e301004f92e6c739da70004f92e6c739da70004f788b9d4e1446004f5ae5d03efc5f004f3d40fafced33004f1f9d09aa8ab0004f0bdb4f4dc472004eda78b5e1eba7004eb2f7fd0ae613004e77b909e5880a004e5a1acdb4cdde004e3c7d33ccf9ee004e329e97bd821e004e19f2a6cd93d3004dffa281d807b4004de20954cd1a88004dc4713ee38631004d9cfd35a73be3004d894401418249004d6baf555722b5004d57f784cb3862004d4e1c2ff83e8f004d26af7ab9d3d0004d091f64789768004cf56ac5cd3ff1004ce1b6b8035e28004cce034ff0b8ae004cc429dd9a5c65004c92ed033fc526004c8284466d2c61004c6ed4097653c3004c6ed4097653c3004c47767f9a68fb004c2edd08328225004c1159167c0ecc004bf3d65fbc3265004bd654eb8138dc004bcc7f5df4f4fb004bb8d531e3bde2004ba52c0a6ece90004b94ca1e3ad6cf004b774e4699ab60004b50000d490c1d004b3c59be114eb8004b150f023160ed004af797ca7f6008004ada21cbe9dbcd004abcad1c57facb004a9f39bc69a08c004a77f7148bbf95004a64564fdd8354004a3d167c148b41004a15d87428bfd50049f86afde753ab0049de43a21af63e0049b70a7953926f004999a04f72a87f00497c379e0d904e004941696ef10ec00049379ced8e7b4f00492404a0db566c0048f3093b6d10370048df7278cba71c0048ae7b0ad5b2d500489ae5a77c764f00486d364d4ba74e004859a2e492070100483c470b66ceab004828b56b966b3c00480b5bbbe6392c0047f7cb68b165f20047d0ace692bcf30047c6e581634fa200479945de506594004768668040a9be00475ea0a5ab398b00474b1594f2327200471a3c7dd734790046f66b671966080046d91eab8804210046a84c2e9a093b0046813effc465ac004663f6a725de5300463ced0a9ebeea00462968f21c8030004615e6279449e60046026431fd1a8b0045d1a12fbab8480045b940dfc4d2e200459c022766c67e00457ec499bd3bb700457505c17287f000453a902b16552f004516d853bfbd280044efe2ee78f3b20044d2acb80b8d660044a53d98872bf200447e4e1140925000447492c12cc72100444bb48963e0dd004441fa13959d79004424cc19a5897f00441158c4ad3a0e0043e3f92dd8c5aa0043bd1715883e8a00439636ae464029004382c7576e3aaf004365a217a778cb0043487df4f272c500433511adf4ac99004317f0657b84ad0042eaa2a66c44470042c3cf81c2d4ae0042afb5dd1240ac00427f336757d31400426555e8d00a7200425ba369033b4300423e8cb3191d690042114f312e437f0041ea8a8ed7a7760041d729c2e5def90041bef184f7996200418e837bc9b9b600415e1794cc0c8400415468e2be60680041375e65c532d800411a55726a38500040f3a1b6f685940040b9974555ecfa0040a978dbc4cf9e0040962250a1fdca004065cbc94806f900403f226d94afa100400ed1186d1c52003ffb7f12055b11003fcb33ce1db871003fa2f6e0e6c44f003f7c58976bd933003f5f638505bc0a003f4270184d839e003f2f242de7a55e003efee95e2eff9d003ee1fae7d666a3003eab58a41c9d24003e8e6dabe8b605003e57d1abe50e93003e27a561dda67c003e011d55aa03ad003de438ed9169f6003db74a7cd03ece003d8cf050061c3a003d6671e847787a003d3ff5ced179eb003d231a6617fe06003d0fde983a8a76003cfca41f434ef4003cbc8fb729dcdb003ca9580dd6d235003c82ea01056934003c52e3f73dd7b2003c361575152ad0003bfc7c13e5e6f1003bbc805f8d98e7003ba94fbcfef294003b7a25f7af5f07003b53c9221470b1003b409bf5c2362a003af3ed46dc2099003ae0c2f4281455003ac4054e671c1b003a8dbf65ce96c1003a544bf97fb23c003a4ab9549e1165003a1adf6db6ecaa0039fe2b9aeb941d0039e17a2f81b4930039c7fa71b0e17f0039ab4c8df2e80400398511a208f8a900397b83b325000400394bc0de4ca60a00392f1ada58d61f003908ea9fd358cd0038f5d3f015cec30038c61f42e52e9200388ce3ea8cebc500386064249eab6f00384d536e41862000381dacbb9a6acc0037f790a9f9d2400037ab5e207e0384003791f9da43af1e00376be5de9ac6ed00373f7cdd4821f3003722f2b400014f0037066ab3575bb80036d6e0ce5f872d0036b0dc019c654500368ad9feaec0ed00365e86b000287a0036388b155dd6a400361c10ef3d18330035f61b3297cf5e0035d0291b14d9f10035a3e657b1759900356b037b9454bb0035580f41d75e2900353228cef813d50034f953cc6fa8a00034d3734ccb2e89003487b9dd9b90dc00347e43c3b6da6c00344ef817343b10003427916409816e003401c12f778f760033d2818b87ab9b0033a346fe119637003374104a256e5800334802cb7be14e00330f64622c28870032cd5cca2b593f0032a7a5758b7c9d0032788428ad6105003252d30f5ddf3b003236908ea2c0bf0031fe120039bd140031cf01d10601d50031b2c753af69c00031809da5ddbe6500314471eea90eff003128404307bf320030f946b192e8dd0030c410796edad000308bbd8f59d96d00305b41ac1f1076003022fabaefda63002feab91d4492da002fce9aa7216e59002f9fc2fcdffe4b002f7a4cee3a6da6002f5e37d660ceea002f3817fe241f30002f12ae3e5c5a9f002ecb018f43821c002ea0f46429bf6c002e7b9724fecac8002e5524cb87800b002e2041db909cfc002ddef4a7f40de4002dcc4eb585915a002d8e2bef281df0002d68e7d6750b39002d1e68bca35846002d0bcb8bde7928002cdd46e6793e2b002caec8252c8091002c70d1ee89ee39002c4ba7c2c3f3b3002c22cc50321cf8002bdba53ce03d8c002bb68ac554be9a002b7ee8eeb0ef2f002b4bef90a7446f002b26e300dad073002af26d24973b7a002abae77b0b668f002a9f28d3fcff00002a5e75194cf0db002a1dca9c1b46150029ef9f97ec230e0029b3a4982cdbb80029858631fd3b63002935a11518e7b3002910c757a57183

def val (i : ℕ) := (packed >>> (64*i)) &&& 0xffffffffffffffff
def point (i : ℕ) := min 1000000000 (100000000+1048576*i)
def idx (n : ℕ) := (n-100000000+1048575)/1048576
def extra (n : ℕ) := val (idx n)

end PsiPowerCaps

namespace PsiPowerResult
open PsiPowerCaps

def bounds : List (ℕ × ℕ) := (List.range 860).map fun j => (point j, val j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : PsiRadixSweep.check PsiPowerData.events bounds = true := by decide +kernel

theorem upper (n : ℕ) (ha : 100000000 ≤ n) (hb : n ≤ 1000000000) :
    Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤ (extra n : ℝ) / PsiLog.scale := by
  have hi : idx n < 860 := by unfold idx; omega
  have hpoint : n ≤ point (idx n) := by unfold point idx; omega
  have hmem : (point (idx n), val (idx n)) ∈ bounds :=
    List.mem_map.mpr ⟨idx n, List.mem_range.mpr hi, rfl⟩
  have hcap := (PsiProperBound.prefixWeight_mono PsiPowerData.events hpoint).trans
    (PsiRadixSweep.sound checked hmem)
  apply (PsiProperBound.of_events n hb PsiPowerData.events_eq).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcap) PsiLog.scale_pos.le

end PsiPowerResult

namespace PsiPackedCount


def bitCount (x off width : ℕ) : ℕ :=
  ∑ j ∈ Finset.range width, (x.testBit (off+j)).toNat

theorem bitCount_eq_card (x off width : ℕ) :
    bitCount x off width =
      ((Finset.range width).filter (fun j => x.testBit (off+j) = true)).card := by
  simp only [psi_mod_normal, bitCount, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases x.testBit (off+j) <;> rfl

theorem bitCount_shift (x off width : ℕ) :
    bitCount x off width = bitCount (x >>> off) 0 width := by
  simp [psi_mod_normal, bitCount, Nat.testBit_shiftRight]

theorem bitCount_add (x off a b : ℕ) :
    bitCount x off (a+b) = bitCount x off a + bitCount x (off+a) b := by
  simp only [psi_mod_normal, bitCount, Finset.sum_range_add]
  simp [psi_mod_normal, Nat.add_assoc]


def byteCount (x : ℕ) : ℕ :=
  let x := (Nat.mod (x) (256))
  let a := x - ((x >>> 1) &&& 85)
  let b := (a &&& 51) + ((a >>> 2) &&& 51)
  (b + (b >>> 4)) &&& 15

private theorem byteCount_checked :
    ∀ x : Fin 256, byteCount x = bitCount x 0 8 := by
  decide +kernel

theorem byteCount_correct (x : ℕ) : byteCount x = bitCount x 0 8 := by
  have h := byteCount_checked ⟨(Nat.mod (x) (256)), Nat.mod_lt _ (by decide)⟩
  change byteCount ((Nat.mod (x) (256))) = bitCount ((Nat.mod (x) (256))) 0 8 at h
  have hb : byteCount ((Nat.mod (x) (256))) = byteCount x := by simp [psi_mod_normal, byteCount]
  (try simp only [psi_mod_normal] at *); rw [hb] at h
  (try simp only [psi_mod_normal] at *); rw [h]
  unfold bitCount
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < 8 := Finset.mem_range.mp hj
  simp only [psi_mod_normal, Nat.zero_add]
  change (((Nat.mod (x) (2^8))).testBit j).toNat = (x.testBit j).toNat
  (try simp only [psi_mod_normal] at *); rw [Nat.testBit_mod_two_pow]
  simp [psi_mod_normal, hj']


def countBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => byteCount x + countBytes k (x >>> 8)

theorem countBytes_correct (k x : ℕ) :
    countBytes k x = bitCount x 0 (8*k) := by
  induction k generalizing x with
  | zero => simp [psi_mod_normal, countBytes, bitCount]
  | succ k ih =>
    (try simp only [psi_mod_normal] at *); rw [countBytes, ih, byteCount_correct,
      show 8*(k+1) = 8+8*k by ((try simp only [psi_mod_normal] at *); omega), bitCount_add]
    (try simp only [psi_mod_normal] at *); rw [show 0+8=8 by rfl, bitCount_shift x 8]

theorem countBytes_eq_card (x off k : ℕ) :
    countBytes k (x >>> off) =
      ((Finset.range (8*k)).filter (fun j => x.testBit (off+j) = true)).card := by
  (try simp only [psi_mod_normal] at *); rw [countBytes_correct, ← bitCount_shift, bitCount_eq_card]


theorem card_le_countBytes (x off k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (sound : ∀ j < 8*k, P j → x.testBit (off+j) = true) :
    ((Finset.range (8*k)).filter P).card ≤ countBytes k (x >>> off) := by
  (try simp only [psi_mod_normal] at *); rw [countBytes_eq_card]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,sound j (Finset.mem_range.mp hr) hp⟩

example : countBytes 8 81985529216486895 = 32 := by decide +kernel
example : countBytes 128 (2^1024-1) = 1024 := by decide +kernel

end PsiPackedCount

namespace PsiPackedCount

def slice (off width x : ℕ) := (Nat.mod ((x >>> off)) (2^width))

theorem slice_and (off width x mask : ℕ) :
    slice off width (x &&& mask) = slice off width x &&& slice off width mask := by
  simp only [psi_mod_normal, slice, Nat.shiftRight_eq_div_pow, Nat.and_div_two_pow,
    Nat.and_mod_two_pow]

theorem slice_add_of_no_carry (off width x y : ℕ)
    (hc : (Nat.mod (x) (2^off)) + (Nat.mod (y) (2^off)) < 2^off) :
    slice off width (x+y) = (Nat.mod ((slice off width x + slice off width y)) (2^width)) := by
  simp only [psi_mod_normal, slice, Nat.shiftRight_eq_div_pow]
  (try simp only [psi_mod_normal] at *); rw [Nat.add_div (by positivity), ite_eq_right (by ((try simp only [psi_mod_normal] at *); omega)), Nat.add_zero, Nat.add_mod]

def swarStep (width mask x : ℕ) := (x &&& mask) + ((x >>> width) &&& mask)


theorem swarStep_slice (off width mask x : ℕ) (hw : 1 ≤ width)
    (low : 2*((Nat.mod (mask) (2^off))) < 2^off)
    (digit : slice off (2*width) mask = 2^width-1) :
    slice off (2*width) (swarStep width mask x) =
      slice off width x + slice (off+width) width x := by
  have hb (z : ℕ) : (Nat.mod ((z &&& mask)) (2^off)) ≤ (Nat.mod (mask) (2^off)) := by
    (try simp only [psi_mod_normal] at *); rw [Nat.and_mod_two_pow]
    exact Nat.and_le_right
  have hc : (Nat.mod ((x &&& mask)) (2^off)) + (Nat.mod (((x >>> width) &&& mask)) (2^off)) < 2^off := by
    have h₁ := hb x
    have h₂ := hb (x >>> width)
    ((try simp only [psi_mod_normal] at *); omega)
  have lane (z : ℕ) : slice off (2*width) (z &&& mask) = slice off width z := by
    (try simp only [psi_mod_normal] at *); rw [slice_and, digit, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by ((try simp only [psi_mod_normal] at *); omega)))
  unfold swarStep
  (try simp only [psi_mod_normal] at *); rw [slice_add_of_no_carry _ _ _ _ hc, lane, lane]
  have shifted : slice off width (x >>> width) = slice (off+width) width x := by
    simp only [psi_mod_normal, slice, ← Nat.shiftRight_add]
    (try simp only [psi_mod_normal] at *); rw [Nat.add_comm width off]
  (try simp only [psi_mod_normal] at *); rw [shifted]
  apply Nat.mod_eq_of_lt
  have h₁ : slice off width x < 2^width := Nat.mod_lt _ (by positivity)
  have h₂ : slice (off+width) width x < 2^width := Nat.mod_lt _ (by positivity)
  have hbase : 2 ≤ 2^width := by
    exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) hw)
  have hp : 2^(2*width) = 2^width * 2^width := by (try simp only [psi_mod_normal] at *); rw [two_mul, pow_add]
  (try simp only [psi_mod_normal] at *); rw [hp]
  exact (Nat.add_lt_add h₁ h₂).trans_le (by
    calc
      2^width + 2^width = 2 * 2^width := by ((try simp only [psi_mod_normal] at *); omega)
      _ ≤ 2^width * 2^width := Nat.mul_le_mul_right _ hbase)

example (x : ℕ) : slice 8 8 (swarStep 4 3855 x) = slice 8 4 x + slice 12 4 x := by
  exact swarStep_slice 8 4 3855 x (by decide) (by decide) (by decide)

def CountLayer (lanes width original packed : ℕ) : Prop :=
  ∀ i < lanes, slice (width*i) width packed = bitCount original (width*i) width

def MaskOK (lanes width mask : ℕ) : Prop :=
  ∀ i : Fin lanes,
    2*((Nat.mod (mask) (2^(2*width*i.val)))) < 2^(2*width*i.val) ∧
    slice (2*width*i.val) (2*width) mask = 2^width-1

theorem countLayer_one (lanes x : ℕ) : CountLayer lanes 1 x x := by
  intro i _
  simp [psi_mod_normal, slice, bitCount, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

theorem countLayer_step (lanes width mask x y : ℕ) (hw : 1 ≤ width)
    (hm : MaskOK lanes width mask) (hy : CountLayer (2*lanes) width x y) :
    CountLayer lanes (2*width) x (swarStep width mask y) := by
  intro i hi
  obtain ⟨hl, hd⟩ := hm ⟨i, hi⟩
  (try simp only [psi_mod_normal] at *); rw [swarStep_slice _ _ _ _ hw hl hd]
  have h₀ := hy (2*i) (by ((try simp only [psi_mod_normal] at *); omega))
  have h₁ := hy (2*i+1) (by ((try simp only [psi_mod_normal] at *); omega))
  have he₀ : width*(2*i) = 2*width*i := by ring
  have he₁ : width*(2*i+1) = 2*width*i+width := by ring
  (try simp only [psi_mod_normal] at *); rw [he₀] at h₀
  (try simp only [psi_mod_normal] at *); rw [he₁] at h₁
  (try simp only [psi_mod_normal] at *); rw [h₀, h₁, show 2*width = width+width by ((try simp only [psi_mod_normal] at *); omega), bitCount_add]

theorem countLayer_finish (width x y : ℕ) (h : CountLayer 1 width x y) :
    (Nat.mod (y) (2^width)) = bitCount x 0 width := by
  have h₀ := h 0 (by decide)
  simpa [slice] using h₀

end PsiPackedCount



namespace PsiWheel

def repeatBits (period mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let old := repeatBits period mask k
    old ||| (old <<< (period <<< k))

theorem repeat_sound (period mask k j : ℕ) (h : (repeatBits period mask k).testBit j = true) :
    ∃ i t, mask.testBit i = true ∧ j = i + period*t := by
  induction k generalizing j with
  | zero => exact ⟨j,0,h,by simp⟩
  | succ k ih =>
    simp only [psi_mod_normal, repeatBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · exact ih _ h
    · obtain ⟨i,t,hit,he⟩ := ih _ h
      (try simp only [psi_mod_normal] at *); rw [Nat.shiftLeft_eq] at hle he
      exact ⟨i,t+2^k,hit,by (try simp only [psi_mod_normal] at *); rw [Nat.mul_add]; ((try simp only [psi_mod_normal] at *); omega)⟩

def countSlice (x off len : ℕ) :=
  PsiPackedCount.countBytes ((len+7)/8) ((Nat.mod ((x >>> off)) ((2^len))))


end PsiWheel



namespace PsiMacroCounts

open PsiPackedCount

def endpointLast (s step stopCell i : Nat) : Nat :=
  min 1000000000 (30 * min stopCell (s + i * step))

def primeCount (a c : Nat) : Nat :=
  ((Finset.Ioc a c).filter Nat.Prime).card

def clippedSlice (mask off len : Nat) : Nat :=
  (Nat.mod ((mask >>> off)) ((2 ^ len)))

end PsiMacroCounts

namespace PsiMacroScan


def Region (a b before after : ℕ) : Prop :=
  Chebyshev.theta (a : ℝ) ≤ (before : ℝ) / PsiLog.scale →
    Chebyshev.theta (b : ℝ) ≤ (after : ℝ) / PsiLog.scale ∧
    ∀ x : ℝ, (a : ℝ) < x → x ≤ (b : ℝ) → (10 : ℝ)^8 ≤ x →
      Chebyshev.psi x - x ≤ 0.94 * Real.sqrt x

theorem Region.of_le (a before after : ℕ) (h : before ≤ after) :
    Region a a before after := by
  intro hθ
  refine ⟨hθ.trans ?_, ?_⟩
  · have hF : (0 : ℝ) < PsiLog.scale := by exact_mod_cast PsiLog.scale_pos
    have h' : (before : ℝ) ≤ after := by exact_mod_cast h
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr hF.le)
  · intro x h₁ h₂ _
    exact (lt_irrefl _ (h₁.trans_le h₂)).elim

theorem Region.refl (a before : ℕ) : Region a a before before :=
  Region.of_le a before before le_rfl

theorem Region.join {a b c u v w : ℕ} (h₁ : Region a b u v) (h₂ : Region b c v w) :
    Region a c u w := by
  intro hθ
  obtain ⟨hθb, hx₁⟩ := h₁ hθ
  obtain ⟨hθc, hx₂⟩ := h₂ hθb
  refine ⟨hθc, ?_⟩
  intro x hax hxc hx8
  by_cases hxb : x ≤ (b : ℝ)
  · exact hx₁ x hax hxb hx8
  · exact hx₂ x (lt_of_not_ge hxb) hxc hx8


def requiredRoot (a z : ℕ) : ℕ :=
  (50*z - (PsiLog.scale*50)*a + (47*PsiLog.scale-1)) / (47*PsiLog.scale)

def curveOK (a z : ℕ) : Bool :=
  let u := requiredRoot a z
  decide (u*u ≤ a)

theorem curveOK_sound (a z : ℕ) (ok : curveOK a z = true) :
    50*z ≤ PsiLog.scale * (50*a + 47*a.sqrt) := by
  have h : requiredRoot a z ≤ a.sqrt :=
    Nat.le_sqrt.mpr (of_decide_eq_true ok)
  norm_num [requiredRoot,PsiLog.scale,Nat.mul_add,← Nat.mul_assoc] at h ⊢
  omega

theorem Region.step (extra : ℕ → ℕ)
    (hextra : ∀ n : ℕ, 100000000 ≤ n → n ≤ 1000000000 →
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤ (extra n : ℝ) / PsiLog.scale)
    (a b count acc : ℕ) (hab : a ≤ b) (hb : b ≤ 1000000000)
    (hc : PsiPrimeGrid.primeCount a b ≤ count)
    (hstep : b < 100000000 ∨
      50 * (acc + count * PsiFastLog.logUpper b + extra b) ≤
        PsiLog.scale * (50 * a + 47 * a.sqrt)) :
    Region a b acc (acc + count * PsiFastLog.logUpper b) := by
  intro hθ
  have hF : (0 : ℝ) < PsiLog.scale := by exact_mod_cast PsiLog.scale_pos
  have ht := PsiPrimeGrid.theta_step a b count hab hc
  have hθb : Chebyshev.theta (b : ℝ) ≤
      ((acc + count * PsiFastLog.logUpper b : ℕ) : ℝ) / PsiLog.scale := by
    rw [Nat.cast_add, add_div]
    linarith
  refine ⟨hθb, ?_⟩
  intro x hax hxb hx8
  have h8 : (10 : ℝ)^8 = 100000000 := by norm_num
  have hb8 : 100000000 ≤ b := by
    have h : (100000000 : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h
  rcases hstep with hlt | hle
  · omega
  have hcheck : 50 * (((acc + count * PsiFastLog.logUpper b : ℕ) : ℝ) + (extra b : ℝ)) ≤
      (PsiLog.scale : ℝ) * (50 * (a : ℝ) + 47 * (a.sqrt : ℝ)) := by
    exact_mod_cast hle
  have htotal : (((acc + count * PsiFastLog.logUpper b : ℕ) : ℝ) + (extra b : ℝ)) /
      PsiLog.scale ≤ (a : ℝ) + 47 / 50 * (a.sqrt : ℝ) := by
    apply (div_le_iff₀ hF).mpr
    nlinarith only [hcheck]
  have he := hextra b hb8 hb
  have hp := Chebyshev.psi_mono hxb
  have hs := (Real.nat_sqrt_le_real_sqrt (a := a)).trans (Real.sqrt_le_sqrt hax.le)
  rw [add_div] at htotal
  linarith

theorem target_of_region (after : ℕ) (h : Region 0 1000000000 0 after) :
    ∀ x : ℝ, (10 : ℝ)^8 ≤ x → x ≤ (10 : ℝ)^9 →
      Chebyshev.psi x - x ≤ 0.94 * Real.sqrt x := by
  intro x hx₀ hx₁
  have h0 : Chebyshev.theta ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) / PsiLog.scale := by
    simp [Chebyshev.theta]
  obtain ⟨_, hx⟩ := h h0
  have h8 : (10 : ℝ)^8 = 100000000 := by norm_num
  have h9 : (10 : ℝ)^9 = 1000000000 := by norm_num
  have c0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have c9 : ((1000000000 : ℕ) : ℝ) = 1000000000 := by norm_num
  exact hx x (by linarith) (by linarith) hx₀

end PsiMacroScan

namespace PsiRegionCert

def CurveBound (extra : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 100000000 ≤ n → n ≤ 1000000000 →
    Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤ (extra n : ℝ) / PsiLog.scale

def R (extra : ℕ → ℕ) (s stop before after : ℕ) : Prop :=
  CurveBound extra → PsiMacroScan.Region (min 1000000000 (30*s))
    (min 1000000000 (30*stop)) before after

theorem join {extra : ℕ → ℕ} {s m t u v w : ℕ}
    (l : R extra s m u v) (r : R extra m t v w) : R extra s t u w :=
  fun h => (l h).join (r h)

theorem first (extra : ℕ → ℕ) (after : ℕ)
    (ha : 11 * PsiFastLog.logUpper 30 = after) : R extra 0 1 0 after := by
  intro h
  have hcount : PsiPrimeGrid.primeCount 0 30 ≤ 11 := by decide +kernel
  have hr := PsiMacroScan.Region.step extra h 0 30 11 0 (by decide) (by decide)
    hcount (Or.inl (by decide))
  rw [show min 1000000000 (30*(0:ℕ)) = 0 by decide,
    show min 1000000000 (30*(1:ℕ)) = 30 by decide]
  simpa only [Nat.zero_add,ha] using hr

end PsiRegionCert



namespace PsiPackedCount

private theorem count_le_width (x off w : ℕ) : bitCount x off w ≤ w := by
  (try simp only [psi_mod_normal] at *); rw [bitCount_eq_card]
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_range w)

private theorem fold_lanes (n x off y : ℕ)
    (h : ∀ i < n, slice (16*i) 16 y = bitCount x (off+16*i) 16) :
    Nat.mod (Nat.mod y (65536^n)) 65535 = Nat.mod (bitCount x off (16*n)) 65535 := by
  induction n generalizing off y with
  | zero => simp [psi_mod_normal, bitCount, Nat.mod_one]
  | succ n ih =>
    have h0 := h 0 (by ((try simp only [psi_mod_normal] at *); omega))
    simp [psi_mod_normal, slice] at h0
    have ht := ih (off+16) (y >>> 16) (by
      intro i hi
      have hi' := h (i+1) (by ((try simp only [psi_mod_normal] at *); omega))
      simpa only [slice, ← Nat.shiftRight_add, Nat.mul_add, Nat.mul_one,
        Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using hi')
    (try simp only [psi_mod_normal] at *); rw [pow_succ', Nat.mod_mul, show 16*(n+1) = 16+16*n by ((try simp only [psi_mod_normal] at *); omega), bitCount_add]
    change Nat.mod y 65536 = bitCount x off 16 at h0
    (try simp only [psi_mod_normal] at *); rw [Nat.shiftRight_eq_div_pow] at ht
    change Nat.mod (Nat.mod (y/65536) (65536^n)) 65535 = _ at ht
    ((try simp only [psi_mod_normal] at *); omega)

def mask4096_1 : ℕ := 348129627137717502230584236905541460859988083015794593461411161094651302657185818949608937311665852780296702238146420945995857812728597869087745362617121759315318992181236666113453863378127906104809356670618648742125439613132570915224111561448195539165602636235267901357094682913372869704822659261199343002228979658960595928648968543396753646866526484477607823101008898814353008338657466622571405180564611853295097162106079304811498911362603957546498825033396347116336139020558364556111283517010990696089850256661205456470644338404598941945729363944552250407106164282122708516741999433470781594954198558164064872341268835304415203608577278460029202874034278090065899400771056339226002225065161693307212139790095125041594671635719711819994263504466537183931423702277044696861424294759930518283260984774511505688407756353798301995897667374321131895927626316146872002470981891639941016857214125718272107126877015300972045642236114285480243482633323967260488587824407950089084353299931998696933156400591541605906149955818553083392776356824373144388516935856073948857248791098961637606506772485667480308872303624716128359470643268174327285779659216034375361967667100804489063242224405497170377200973593912677812030081268236113467718063445

def mask4096_2 : ℕ := 208877776282630501338350542143324876515992849809476756076846696656790781594311491369765362386999511668178021342887852567597514687637158721452647217570273055589191395308741999668072318026876743662885614002371189245275263767879542549134466936868917323499361581741160740814256809748023721822893595556719605801337387795376357557189381126038052188119915890686564693860605339288611805003194479973542843108338767111977058297263647582886899346817562374527899295020037808269801683412335018733666770110206594417653910153996723273882386603042759365167437618366731350244263698569273625110045199660082468956972519134898438923404761301182649122165146367076017521724420566854039539640462633803535601335039097015984327283874057075024956802981431827091996558102679922310358854221366226818116854576855958310969956590864706903413044653812278981197538600424592679137556575789688123201482589134983964610114328475430963264276126209180583227385341668571288146089579994380356293152694644770053450611979959199218159893840354924963543689973491131850035665814094623886633110161513644369314349274659376982563904063491400488185323382174829677015682385960904596371467795529620625217180600260482693437945334643298302226320584156347606687218048760941668080630838067

def mask4096_4 : ℕ := 61434640083126618040691335924507316622350838179257869434366675487291406351268085696989812466764562255346476865555250755175739614010929035721366828697139133996820998620218235196491858243199042253789886471285643895669195225846924279157196157902622742205694582865047276710075532278830506418498116340211648765099231704522458105055700331187662408270563497260754321723707452731944648530351317639277306796570225621169723028606955171437323337299283051331735086770599355373471083356569123156960814738296057181662914751175506845259525471483164519166893417166685691248312852520374595620601529311788961457933093863205423212766106265053720330048572460904711035801300166721776335188371362883392823922070322651760096259962957963242634353818068184438822517089023506561870251241578302005328486640251752444402928409077854971592071957003611465058099588360174317393398992879320036235730173274995283708857155433950283313022390061523700949230982843697437690026347057170693027397851366108839250179994105646828870557011869095577512849992203274073539901710027830554892091223974601285092455669017463818401148253968058967113330406522008728534024231164971940109255233979300183887406058900141968658219216071558324184211936516572825496240602576747549435479658255

def mask4096_8 : ℕ := 4063769966588142049384251792671690204591300579950909651300519390209937385103336407972088762392986608330311699277973785361819351899555617148884187112262121704069871504061128398211523697020948320289603385260139868585121863188317948426740601884609286449403921823757991066425229761634702759200264504994544859948198206135726800723528815681674167084045056239038223615965084421957428112902616341897720683041610255096829927962327773986126446436139345807935783949806183040268515241485117095985734827046820903067196695603049090931563941693438898155008513976006446502806686742592872083853019448639736750135652123247051340922271620645576831170528139437276605481019855386265360693394214665438435823638892938054169791515059476167800716011311903250817053659585212496310483545162767058718226742740388293987742346125772507848502814276503482124465731525770285586333785521200158038939349983170894253115064756331341697748562766715575549170921044135628174048435408450979694419313125384631390089727236560296073149685610017995399682684309165989300304782375381787677686968122833548041135199896096828454550662713840476423838976306903301109254521127644058295164743103689117222124136191838184697236290557262612883780556111991198573681284995349059690284646655

def pop4096Mod (x : ℕ) : ℕ :=
  let a := swarStep 1 mask4096_1 x
  let b := swarStep 2 mask4096_2 a
  let c := swarStep 4 mask4096_4 b
  Nat.mod (swarStep 8 mask4096_8 c) 65535

set_option maxRecDepth 20000 in
private theorem masks : MaskOK 2048 1 mask4096_1 ∧ MaskOK 1024 2 mask4096_2 ∧
    MaskOK 512 4 mask4096_4 ∧ MaskOK 256 8 mask4096_8 := by
  unfold MaskOK
  decide +kernel

theorem pop4096Mod_correct (x : ℕ) : pop4096Mod x = bitCount x 0 4096 := by
  obtain ⟨ma, mb, mc, md⟩ := masks
  have ha := countLayer_step 2048 1 _ x _ (by decide) ma (countLayer_one 4096 x)
  have hb := countLayer_step 1024 2 _ x _ (by decide) mb ha
  have hc := countLayer_step 512 4 _ x _ (by decide) mc hb
  have hd := countLayer_step 256 8 _ x _ (by decide) md hc
  have hf := fold_lanes 256 x 0 _ (by simpa [CountLayer] using hd)
  have bound (t : ℕ) : swarStep 8 mask4096_8 t < 65536^256 := by
    unfold swarStep
    have h1 : t &&& mask4096_8 ≤ mask4096_8 := Nat.and_le_right
    have h2 : (t >>> 8) &&& mask4096_8 ≤ mask4096_8 := Nat.and_le_right
    exact (Nat.add_le_add h1 h2).trans_lt (by decide)
  (try simp only [psi_mod_normal] at *); rw [Nat.mod_eq_of_lt (bound _), Nat.mod_eq_of_lt (show bitCount x 0 (16*256) < 65535 from
    (count_le_width ..).trans_lt (by decide))] at hf
  exact hf


end PsiPackedCount

namespace PsiMacroCounts

open PsiPackedCount

theorem countSlice_le_pop4096Mod (mask off len : Nat) (hlen : len ≤ 4096) :
    PsiWheel.countSlice mask off len ≤ pop4096Mod (clippedSlice mask off len) := by
  let x := clippedSlice mask off len
  let n := 8 * ((len + 7) / 8)
  change countBytes ((len + 7) / 8) x ≤ pop4096Mod x
  (try simp only [psi_mod_normal] at *); rw [countBytes_correct, pop4096Mod_correct]
  change bitCount x 0 n ≤ bitCount x 0 4096
  have hn : n ≤ 4096 := by dsimp [n]; ((try simp only [psi_mod_normal] at *); omega)
  calc
    bitCount x 0 n ≤ bitCount x 0 n + bitCount x (0 + n) (4096 - n) :=
      Nat.le_add_right _ _
    _ = bitCount x 0 (n + (4096 - n)) := (bitCount_add ..).symm
    _ = bitCount x 0 4096 := by (try simp only [psi_mod_normal] at *); rw [show n + (4096 - n) = 4096 by ((try simp only [psi_mod_normal] at *); omega)]

end PsiMacroCounts
namespace PsiSixWheel

def residue (i : ℕ) : ℕ := if i = 0 then 1 else 5

def rank (r : ℕ) : ℕ := if r ≤ 1 then 0 else if r ≤ 5 then 1 else 2

def below (n : ℕ) := 2 * (n/6) + rank ((Nat.mod (n) (6)))
def value (j : ℕ) := 6 * (j/2) + residue ((Nat.mod (j) (2)))

private theorem residue_descr : ∀ r : Fin 6,
    (Nat.mod (r.val) (2)) ≠ 0 → (Nat.mod (r.val) (3)) ≠ 0 →
      rank r.val < 2 ∧ residue (rank r.val) = r.val := by decide +kernel

theorem value_below_prime {n : ℕ} (hp : n.Prime) (h3 : 3 < n) :
    value (below n) = n := by
  have hnd {d : ℕ} (hl : 2 ≤ d) (hh : d ≤ 3) : (Nat.mod (n) (d)) ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h | h <;> ((try simp only [psi_mod_normal] at *); omega)
  let r : Fin 6 := ⟨(Nat.mod (n) (6)), Nat.mod_lt _ (by decide)⟩
  have h₂ : (Nat.mod (r.val) (2)) ≠ 0 := by change (Nat.mod (((Nat.mod (n) (6)))) (2)) ≠ 0; (try simp only [psi_mod_normal] at *); rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]; exact hnd (by decide) (by decide)
  have h₃ : (Nat.mod (r.val) (3)) ≠ 0 := by change (Nat.mod (((Nat.mod (n) (6)))) (3)) ≠ 0; (try simp only [psi_mod_normal] at *); rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]; exact hnd (by decide) (by decide)
  obtain ⟨hlt, he⟩ := residue_descr r h₂ h₃
  change rank ((Nat.mod (n) (6))) < 2 at hlt
  change residue (rank ((Nat.mod (n) (6)))) = (Nat.mod (n) (6)) at he
  unfold value below
  have hd : (2*(n/6) + rank ((Nat.mod (n) (6))))/2 = n/6 := by ((try simp only [psi_mod_normal] at *); omega)
  have hm : (Nat.mod ((2*(n/6) + rank ((Nat.mod (n) (6))))) (2)) = rank ((Nat.mod (n) (6))) := by ((try simp only [psi_mod_normal] at *); omega)
  (try simp only [psi_mod_normal] at *); rw [hd,hm,he]
  ((try simp only [psi_mod_normal] at *); omega)

private theorem rank_mono_small : ∀ i j : Fin 6, i ≤ j → rank i.val ≤ rank j.val := by decide +kernel
private theorem rank_limit : ∀ i : Fin 6, rank i.val ≤ 2 := by decide +kernel
private theorem prime_advances : ∀ i : Fin 6, (Nat.mod (i.val) (2)) ≠ 0 → (Nat.mod (i.val) (3)) ≠ 0 →
    if i.val = 5 then rank i.val = 1 else rank (i.val+1) = rank i.val + 1 := by decide +kernel

theorem below_mono {n m : ℕ} (h : n ≤ m) : below n ≤ below m := by
  have hn := Nat.mod_lt n (by decide : 0 < 6)
  have hm := Nat.mod_lt m (by decide : 0 < 6)
  by_cases same : n/6 = m/6
  · have hmod : (Nat.mod (n) (6)) ≤ (Nat.mod (m) (6)) := by ((try simp only [psi_mod_normal] at *); omega)
    have hr := rank_mono_small ⟨_,hn⟩ ⟨_,hm⟩ hmod
    change rank ((Nat.mod (n) (6))) ≤ rank ((Nat.mod (m) (6))) at hr
    unfold below
    ((try simp only [psi_mod_normal] at *); omega)
  · have hr := rank_limit ⟨_, hn⟩
    change rank ((Nat.mod (n) (6))) ≤ 2 at hr
    unfold below
    ((try simp only [psi_mod_normal] at *); omega)

theorem below_lt_succ_prime {n : ℕ} (hp : n.Prime) (h3 : 3 < n) : below n < below (n+1) := by
  let r : Fin 6 := ⟨(Nat.mod (n) (6)), Nat.mod_lt _ (by decide)⟩
  have nd {d : ℕ} (hd : d ∣ 6) (h₂ : 2 ≤ d) (hl : d ≤ 3) : (Nat.mod (r.val) (d)) ≠ 0 := by
    change (Nat.mod (((Nat.mod (n) (6)))) (d)) ≠ 0
    (try simp only [psi_mod_normal] at *); rw [Nat.mod_mod_of_dvd _ hd]
    intro h
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h | h <;> ((try simp only [psi_mod_normal] at *); omega)
  have hh := prime_advances r (nd (by decide) (by decide) (by decide))
    (nd (by decide) (by decide) (by decide))
  change (if (Nat.mod (n) (6)) = 5 then rank ((Nat.mod (n) (6))) = 1 else rank ((Nat.mod (n) (6))+1) = rank ((Nat.mod (n) (6)))+1) at hh
  unfold below
  split at hh <;> rename_i h
  · have hn : (Nat.mod ((n+1)) (6)) = 0 := by ((try simp only [psi_mod_normal] at *); omega)
    (try simp only [psi_mod_normal] at *); rw [hn, show rank 0 = 0 by rfl]
    ((try simp only [psi_mod_normal] at *); omega)
  · have hn : (Nat.mod ((n+1)) (6)) = (Nat.mod (n) (6))+1 := by ((try simp only [psi_mod_normal] at *); omega)
    (try simp only [psi_mod_normal] at *); rw [hn,hh]
    ((try simp only [psi_mod_normal] at *); omega)

theorem value_add (i k : ℕ) : value (i+2*k) = value i+6*k := by
  unfold value
  have hd : (i+2*k)/2 = i/2+k := by ((try simp only [psi_mod_normal] at *); omega)
  have hm : (Nat.mod ((i+2*k)) (2)) = (Nat.mod (i) (2)) := by ((try simp only [psi_mod_normal] at *); omega)
  (try simp only [psi_mod_normal] at *); rw [hd,hm]
  ((try simp only [psi_mod_normal] at *); omega)



def ValidSeeds (seeds : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ seeds, ∀ i, e.2.testBit i = true → e.1 ∣ value i


def mkSeed (i j : ℕ) : ℕ := (1 <<< i) ||| (1 <<< j)

theorem mkSeed_sound {p i j k : ℕ} (hi : p ∣ value i) (hj : p ∣ value j)
    (hit : (mkSeed i j).testBit k = true) : p ∣ value k := by
  simp only [psi_mod_normal, mkSeed, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
  rcases hit with h | h
  · exact (show k = i by ((try simp only [psi_mod_normal] at *); omega)) ▸ hi
  · exact (show k = j by ((try simp only [psi_mod_normal] at *); omega)) ▸ hj

def pattern (w p seed : ℕ) :=
  let period := 2*p
  let n := (w+period-2)/period+1
  let k := n.log2
  let u := PsiWheel.repeatBits period seed k
  let gap := (n-(1 <<< k))*period
  if gap = 0 then u else u ||| (u <<< gap)

theorem pattern_sound {w p seed j : ℕ} (hit : (pattern w p seed).testBit j = true) :
    ∃ i t, seed.testBit i = true ∧ j = i + (2*p)*t := by
  let period := 2*p
  let n := (w+period-2)/period+1
  let k := n.log2
  let d := n-(1 <<< k)
  let u := PsiWheel.repeatBits period seed k
  change (if d*period = 0 then u else u ||| (u <<< (d*period))).testBit j = true at hit
  change ∃ i t, seed.testBit i = true ∧ j = i + period*t
  split at hit
  · exact PsiWheel.repeat_sound period seed k j hit
  · simp only [psi_mod_normal, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with h | ⟨hle,h⟩
    · exact PsiWheel.repeat_sound period seed k j h
    · obtain ⟨i,t,hi,he⟩ := PsiWheel.repeat_sound period seed k _ h
      refine ⟨i,t+d,hi,?_⟩
      (try simp only [psi_mod_normal] at *); rw [Nat.mul_add, Nat.mul_comm period d]
      ((try simp only [psi_mod_normal] at *); omega)

def marks (b w : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, seed) :: ps => (pattern w p seed >>> (2*((Nat.mod (b) (p))))) ||| marks b w ps

theorem marks_sound {b w j : ℕ} (ps : List (ℕ × ℕ)) (hs : ValidSeeds ps) (valid : ∀ e ∈ ps, 2 ≤ e.1 ∧ e.1 < 6*b+1)
    (hit : (marks b w ps).testBit j = true) : ¬ (value (2*b+j)).Prime := by
  induction ps with
  | nil => simp [psi_mod_normal, marks] at hit
  | cons e ps ih =>
    obtain ⟨p, seed⟩ := e
    simp only [psi_mod_normal, marks,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with hit | hit
    · obtain ⟨i,t,hi,he⟩ := pattern_sound hit
      have hbase := hs (p,seed) (by simp) i hi
      have hv : value (2*b+j) = value i + 6 * (p*(t+b/p)) := by
        have hd := Nat.mod_add_div b p
        (try simp only [psi_mod_normal] at *); rw [show 2*b+j = i+2*(p*(t+b/p)) by
          (try simp only [psi_mod_normal] at *); rw [Nat.mul_add]
          (try simp only [psi_mod_normal] at *); rw [Nat.mul_assoc] at he
          ((try simp only [psi_mod_normal] at *); omega), value_add]
      have hdiv : p ∣ value (2*b+j) := by
        (try simp only [psi_mod_normal] at *); rw [hv]
        exact Nat.dvd_add hbase ⟨6*(t+b/p), by ac_rfl⟩
      obtain ⟨hp, hlt⟩ := valid (p,seed) (by simp)
      have hpos : 0 < residue ((Nat.mod (j) (2))) := by unfold residue; split <;> decide
      have hn : 6*b < value (2*b+j) := by
        (try simp only [psi_mod_normal] at *); rw [Nat.add_comm, value_add]
        unfold value
        ((try simp only [psi_mod_normal] at *); omega)
      intro prime
      rcases prime.eq_one_or_self_of_dvd _ hdiv with h | h <;> ((try simp only [psi_mod_normal] at *); omega)
    · exact ih (fun q hq ↦ hs q (by simp [psi_mod_normal, hq])) (fun q hq ↦ valid q (by simp [psi_mod_normal, hq])) hit


def marksFold (b w : ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ) :=
  ps.foldl (fun a e ↦ a ||| (pattern w e.1 e.2 >>> (2*(Nat.mod b e.1)))) acc

theorem marksFold_eq (b w : ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ) :
    marksFold b w ps acc = acc ||| marks b w ps := by
  induction ps generalizing acc with
  | nil => simp [psi_mod_normal, marksFold, marks]
  | cons e ps ih =>
    obtain ⟨p, seed⟩ := e
    change marksFold b w ps (acc ||| (pattern w p seed >>> (2*(Nat.mod b p)))) = _
    (try simp only [psi_mod_normal] at *); rw [ih, marks, Nat.or_assoc]
    rfl

def keep (b w : ℕ) (ps : List (ℕ × ℕ)) := (2^w - 1) ^^^ marksFold b w ps 0

theorem keep_prime {b w j : ℕ} {ps : List (ℕ × ℕ)} (hj : j < w) (hs : ValidSeeds ps)
    (valid : ∀ e ∈ ps, 2 ≤ e.1 ∧ e.1 < 6*b+1) (hp : (value (2*b+j)).Prime) :
    (keep b w ps).testBit j = true := by
  have clear : (marks b w ps).testBit j = false := by
    cases h : (marks b w ps).testBit j with
    | false => rfl
    | true => exact False.elim (marks_sound _ hs valid h hp)
  simp [psi_mod_normal, keep, marksFold_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj, clear]


theorem count_upper {a c b w : ℕ} {ps : List (ℕ × ℕ)} (h₃ : 3 ≤ a)
    (h₀ : 2*b ≤ below (a+1)) (h₁ : below (c+1) ≤ 2*b+w)
    (hs : ValidSeeds ps) (valid : ∀ e ∈ ps, 2 ≤ e.1 ∧ e.1 < 6*b+1) :
    ((Finset.Ioc a c).filter Nat.Prime).card ≤
      PsiWheel.countSlice (keep b w ps) (below (a+1)-2*b) (below (c+1)-below (a+1)) := by
  let off := below (a+1)-2*b
  let len := below (c+1)-below (a+1)
  let bits := (Nat.mod ((keep b w ps >>> off)) (2^len))
  change _ ≤ PsiPackedCount.countBytes ((len+7)/8) bits
  have hc := PsiPackedCount.countBytes_eq_card bits 0 ((len+7)/8)
  simp only [psi_mod_normal, Nat.shiftRight_zero, Nat.zero_add] at hc
  (try simp only [psi_mod_normal] at *); rw [hc]
  apply Finset.card_le_card_of_injOn (fun p ↦ below p - below (a+1))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpc, hpr⟩
    rcases Finset.mem_Ioc.mp hpc with ⟨hlt,hle⟩
    have h3p : 3 < p := by ((try simp only [psi_mod_normal] at *); omega)
    have hlow := below_mono (Nat.succ_le_of_lt hlt)
    have hhigh := (below_lt_succ_prime hpr h3p).trans_le (below_mono (Nat.succ_le_succ hle))
    change below (a+1) ≤ below p at hlow
    change below p < below (c+1) at hhigh
    have hj : below p - below (a+1) < len := by dsimp [len]; ((try simp only [psi_mod_normal] at *); omega)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by change below p - below (a+1) < 8*((len+7)/8); ((try simp only [psi_mod_normal] at *); omega)), ?_⟩
    change bits.testBit (below p-below (a+1)) = true
    simp only [psi_mod_normal, bits, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    apply keep_prime (by dsimp [off]; ((try simp only [psi_mod_normal] at *); omega)) hs valid
    rwa [show 2*b+(off+(below p-below (a+1))) = below p by dsimp [off]; ((try simp only [psi_mod_normal] at *); omega),
      value_below_prime hpr h3p]
  · intro p hp q hq heq
    rcases Finset.mem_filter.mp hp with ⟨hpI,hp'⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI,hq'⟩
    have hp₀ := (Finset.mem_Ioc.mp hpI).1
    have hq₀ := (Finset.mem_Ioc.mp hqI).1
    have hpL := below_mono (Nat.succ_le_of_lt hp₀)
    have hqL := below_mono (Nat.succ_le_of_lt hq₀)
    change below (a+1) ≤ below p at hpL
    change below (a+1) ≤ below q at hqL
    change below p - below (a+1) = below q - below (a+1) at heq
    have hsame : below p = below q := by ((try simp only [psi_mod_normal] at *); omega)
    exact (value_below_prime hp' (by ((try simp only [psi_mod_normal] at *); omega))).symm.trans
      ((congrArg value hsame).trans (value_below_prime hq' (by ((try simp only [psi_mod_normal] at *); omega))))

end PsiSixWheel




namespace PsiSixCert
open PsiRegionCert

abbrev Pair := Nat × Nat
abbrev Data := Nat × Nat × Nat

def good (ts : List Pair) : Prop :=
  PsiSixWheel.ValidSeeds ts ∧ ∀ e ∈ ts, 2 ≤ e.1 ∧ e.1 ≤ 31623

def verify (es : List Data) : Bool := es.all fun e =>
  decide (2 ≤ e.1 ∧ e.1 ≤ 31623 ∧ Nat.mod (PsiSixWheel.value e.2.1) e.1 = 0 ∧
    Nat.mod (PsiSixWheel.value e.2.2) e.1 = 0)

def pairs (es : List Data) : List Pair :=
  es.map fun e => (e.1,PsiSixWheel.mkSeed e.2.1 e.2.2)

theorem good_pairs {es : List Data} (h : verify es = true) : good (pairs es) := by
  have cert (e : Data) (he : e ∈ es) := of_decide_eq_true (List.all_eq_true.mp h e he)
  constructor
  · intro t ht i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    have v := cert e he
    exact PsiSixWheel.mkSeed_sound (Nat.dvd_of_mod_eq_zero v.2.2.1)
      (Nat.dvd_of_mod_eq_zero v.2.2.2) hi
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact ⟨(cert e he).1,(cert e he).2.1⟩

theorem good_append {a b : List Pair} (ha : good a) (hb : good b) : good (a++b) := by
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim (ha.1 t) (hb.1 t)
  · intro t ht
    exact (List.mem_append.mp ht).elim (ha.2 t) (hb.2 t)

theorem good_take {a : List Pair} (ha : good a) (n : Nat) : good (a.take n) := by
  constructor
  · intro t ht
    exact ha.1 t (List.mem_of_mem_take ht)
  · intro t ht
    exact ha.2 t (List.mem_of_mem_take ht)

def select (ts : List Pair) (b : Nat) :=
  if 31623 ≤ 6*b then ts else ts.filter fun t => decide (t.1 < 6*b+1)

theorem select_valid {ts : List Pair} (h : good ts) (b : Nat) :
    PsiSixWheel.ValidSeeds (select ts b) ∧
    ∀ t ∈ select ts b, 2 ≤ t.1 ∧ t.1 < 6*b+1 := by
  unfold select
  split
  · rename_i hb
    refine ⟨h.1,fun t ht => ⟨(h.2 t ht).1,?_⟩⟩
    have := (h.2 t ht).2
    omega
  · refine ⟨fun t ht => h.1 t (List.mem_filter.mp ht).1,?_⟩
    intro t ht
    obtain ⟨hm,hl⟩ := List.mem_filter.mp ht
    exact ⟨(h.2 t hm).1,of_decide_eq_true hl⟩

end PsiSixCert

namespace PsiSixData
open PsiSixCert
def a0 : List Data := [(5,1,8),(7,2,11),(11,3,18),(13,4,21),(17,5,28),(19,6,31),(23,7,38),(29,9,48),(31,10,51),(37,12,61),(41,13,68),(43,14,71),(47,15,78),(53,17,88),(59,19,98),(61,20,101),(67,22,111),(71,23,118),(73,24,121),(79,26,131),(83,27,138),(89,29,148),(97,32,161),(101,33,168),(103,34,171),(107,35,178),(109,36,181),(113,37,188),(127,42,211),(131,43,218),(137,45,228),(139,46,231),(149,49,248),(151,50,251),(157,52,261),(163,54,271),(167,55,278),(173,57,288),(179,59,298),(181,60,301),(191,63,318),(193,64,321),(197,65,328),(199,66,331),(211,70,351),(223,74,371),(227,75,378),(229,76,381),(233,77,388),(239,79,398),(241,80,401),(251,83,418),(257,85,428),(263,87,438)]
def b0 := pairs a0
theorem v0 : good b0 := good_pairs (by decide +kernel)
def a1 : List Data := [(269,89,448),(271,90,451),(277,92,461),(281,93,468),(283,94,471),(293,97,488),(307,102,511),(311,103,518),(313,104,521),(317,105,528),(331,110,551),(337,112,561),(347,115,578),(349,116,581),(353,117,588),(359,119,598),(367,122,611),(373,124,621),(379,126,631),(383,127,638),(389,129,648),(397,132,661),(401,133,668),(409,136,681),(419,139,698),(421,140,701),(431,143,718),(433,144,721),(439,146,731),(443,147,738),(449,149,748),(457,152,761),(461,153,768),(463,154,771),(467,155,778),(479,159,798),(487,162,811),(491,163,818),(499,166,831),(503,167,838),(509,169,848),(521,173,868),(523,174,871),(541,180,901),(547,182,911),(557,185,928),(563,187,938),(569,189,948),(571,190,951),(577,192,961),(587,195,978),(593,197,988),(599,199,998),(601,200,1001)]
def b1 := pairs a1
theorem v1 : good b1 := good_pairs (by decide +kernel)
def a2 : List Data := [(607,202,1011),(613,204,1021),(617,205,1028),(619,206,1031),(631,210,1051),(641,213,1068),(643,214,1071),(647,215,1078),(653,217,1088),(659,219,1098),(661,220,1101),(673,224,1121),(677,225,1128),(683,227,1138),(691,230,1151),(701,233,1168),(709,236,1181),(719,239,1198),(727,242,1211),(733,244,1221),(739,246,1231),(743,247,1238),(751,250,1251),(757,252,1261),(761,253,1268),(769,256,1281),(773,257,1288),(787,262,1311),(797,265,1328),(809,269,1348),(811,270,1351),(821,273,1368),(823,274,1371),(827,275,1378),(829,276,1381),(839,279,1398),(853,284,1421),(857,285,1428),(859,286,1431),(863,287,1438),(877,292,1461),(881,293,1468),(883,294,1471),(887,295,1478),(907,302,1511),(911,303,1518),(919,306,1531),(929,309,1548),(937,312,1561),(941,313,1568),(947,315,1578),(953,317,1588),(967,322,1611),(971,323,1618)]
def b2 := pairs a2
theorem v2 : good b2 := good_pairs (by decide +kernel)
def a3 : List Data := [(977,325,1628),(983,327,1638),(991,330,1651),(997,332,1661),(1009,336,1681),(1013,337,1688),(1019,339,1698),(1021,340,1701),(1031,343,1718),(1033,344,1721),(1039,346,1731),(1049,349,1748),(1051,350,1751),(1061,353,1768),(1063,354,1771),(1069,356,1781),(1087,362,1811),(1091,363,1818),(1093,364,1821),(1097,365,1828),(1103,367,1838),(1109,369,1848),(1117,372,1861),(1123,374,1871),(1129,376,1881),(1151,383,1918),(1153,384,1921),(1163,387,1938),(1171,390,1951),(1181,393,1968),(1187,395,1978),(1193,397,1988),(1201,400,2001),(1213,404,2021),(1217,405,2028),(1223,407,2038),(1229,409,2048),(1231,410,2051),(1237,412,2061),(1249,416,2081),(1259,419,2098),(1277,425,2128),(1279,426,2131),(1283,427,2138),(1289,429,2148),(1291,430,2151),(1297,432,2161),(1301,433,2168),(1303,434,2171),(1307,435,2178),(1319,439,2198),(1321,440,2201),(1327,442,2211),(1361,453,2268)]
def b3 := pairs a3
theorem v3 : good b3 := good_pairs (by decide +kernel)
def a4 : List Data := [(1367,455,2278),(1373,457,2288),(1381,460,2301),(1399,466,2331),(1409,469,2348),(1423,474,2371),(1427,475,2378),(1429,476,2381),(1433,477,2388),(1439,479,2398),(1447,482,2411),(1451,483,2418),(1453,484,2421),(1459,486,2431),(1471,490,2451),(1481,493,2468),(1483,494,2471),(1487,495,2478),(1489,496,2481),(1493,497,2488),(1499,499,2498),(1511,503,2518),(1523,507,2538),(1531,510,2551),(1543,514,2571),(1549,516,2581),(1553,517,2588),(1559,519,2598),(1567,522,2611),(1571,523,2618),(1579,526,2631),(1583,527,2638),(1597,532,2661),(1601,533,2668),(1607,535,2678),(1609,536,2681),(1613,537,2688),(1619,539,2698),(1621,540,2701),(1627,542,2711),(1637,545,2728),(1657,552,2761),(1663,554,2771),(1667,555,2778),(1669,556,2781),(1693,564,2821),(1697,565,2828),(1699,566,2831),(1709,569,2848),(1721,573,2868),(1723,574,2871),(1733,577,2888),(1741,580,2901),(1747,582,2911)]
def b4 := pairs a4
theorem v4 : good b4 := good_pairs (by decide +kernel)
def a5 : List Data := [(1753,584,2921),(1759,586,2931),(1777,592,2961),(1783,594,2971),(1787,595,2978),(1789,596,2981),(1801,600,3001),(1811,603,3018),(1823,607,3038),(1831,610,3051),(1847,615,3078),(1861,620,3101),(1867,622,3111),(1871,623,3118),(1873,624,3121),(1877,625,3128),(1879,626,3131),(1889,629,3148),(1901,633,3168),(1907,635,3178),(1913,637,3188),(1931,643,3218),(1933,644,3221),(1949,649,3248),(1951,650,3251),(1973,657,3288),(1979,659,3298),(1987,662,3311),(1993,664,3321),(1997,665,3328),(1999,666,3331),(2003,667,3338),(2011,670,3351),(2017,672,3361),(2027,675,3378),(2029,676,3381),(2039,679,3398),(2053,684,3421),(2063,687,3438),(2069,689,3448),(2081,693,3468),(2083,694,3471),(2087,695,3478),(2089,696,3481),(2099,699,3498),(2111,703,3518),(2113,704,3521),(2129,709,3548),(2131,710,3551),(2137,712,3561),(2141,713,3568),(2143,714,3571),(2153,717,3588),(2161,720,3601)]
def b5 := pairs a5
theorem v5 : good b5 := good_pairs (by decide +kernel)
def a6 : List Data := [(2179,726,3631),(2203,734,3671),(2207,735,3678),(2213,737,3688),(2221,740,3701),(2237,745,3728),(2239,746,3731),(2243,747,3738),(2251,750,3751),(2267,755,3778),(2269,756,3781),(2273,757,3788),(2281,760,3801),(2287,762,3811),(2293,764,3821),(2297,765,3828),(2309,769,3848),(2311,770,3851),(2333,777,3888),(2339,779,3898),(2341,780,3901),(2347,782,3911),(2351,783,3918),(2357,785,3928),(2371,790,3951),(2377,792,3961),(2381,793,3968),(2383,794,3971),(2389,796,3981),(2393,797,3988),(2399,799,3998),(2411,803,4018),(2417,805,4028),(2423,807,4038),(2437,812,4061),(2441,813,4068),(2447,815,4078),(2459,819,4098),(2467,822,4111),(2473,824,4121),(2477,825,4128),(2503,834,4171),(2521,840,4201),(2531,843,4218),(2539,846,4231),(2543,847,4238),(2549,849,4248),(2551,850,4251),(2557,852,4261),(2579,859,4298),(2591,863,4318),(2593,864,4321),(2609,869,4348),(2617,872,4361)]
def b6 := pairs a6
theorem v6 : good b6 := good_pairs (by decide +kernel)
def a7 : List Data := [(2621,873,4368),(2633,877,4388),(2647,882,4411),(2657,885,4428),(2659,886,4431),(2663,887,4438),(2671,890,4451),(2677,892,4461),(2683,894,4471),(2687,895,4478),(2689,896,4481),(2693,897,4488),(2699,899,4498),(2707,902,4511),(2711,903,4518),(2713,904,4521),(2719,906,4531),(2729,909,4548),(2731,910,4551),(2741,913,4568),(2749,916,4581),(2753,917,4588),(2767,922,4611),(2777,925,4628),(2789,929,4648),(2791,930,4651),(2797,932,4661),(2801,933,4668),(2803,934,4671),(2819,939,4698),(2833,944,4721),(2837,945,4728),(2843,947,4738),(2851,950,4751),(2857,952,4761),(2861,953,4768),(2879,959,4798),(2887,962,4811),(2897,965,4828),(2903,967,4838),(2909,969,4848),(2917,972,4861),(2927,975,4878),(2939,979,4898),(2953,984,4921),(2957,985,4928),(2963,987,4938),(2969,989,4948),(2971,990,4951),(2999,999,4998),(3001,1000,5001),(3011,1003,5018),(3019,1006,5031),(3023,1007,5038)]
def b7 := pairs a7
theorem v7 : good b7 := good_pairs (by decide +kernel)
def a8 : List Data := [(3037,1012,5061),(3041,1013,5068),(3049,1016,5081),(3061,1020,5101),(3067,1022,5111),(3079,1026,5131),(3083,1027,5138),(3089,1029,5148),(3109,1036,5181),(3119,1039,5198),(3121,1040,5201),(3137,1045,5228),(3163,1054,5271),(3167,1055,5278),(3169,1056,5281),(3181,1060,5301),(3187,1062,5311),(3191,1063,5318),(3203,1067,5338),(3209,1069,5348),(3217,1072,5361),(3221,1073,5368),(3229,1076,5381),(3251,1083,5418),(3253,1084,5421),(3257,1085,5428),(3259,1086,5431),(3271,1090,5451),(3299,1099,5498),(3301,1100,5501),(3307,1102,5511),(3313,1104,5521),(3319,1106,5531),(3323,1107,5538),(3329,1109,5548),(3331,1110,5551),(3343,1114,5571),(3347,1115,5578),(3359,1119,5598),(3361,1120,5601),(3371,1123,5618),(3373,1124,5621),(3389,1129,5648),(3391,1130,5651),(3407,1135,5678),(3413,1137,5688),(3433,1144,5721),(3449,1149,5748),(3457,1152,5761),(3461,1153,5768),(3463,1154,5771),(3467,1155,5778),(3469,1156,5781),(3491,1163,5818)]
def b8 := pairs a8
theorem v8 : good b8 := good_pairs (by decide +kernel)
def a9 : List Data := [(3499,1166,5831),(3511,1170,5851),(3517,1172,5861),(3527,1175,5878),(3529,1176,5881),(3533,1177,5888),(3539,1179,5898),(3541,1180,5901),(3547,1182,5911),(3557,1185,5928),(3559,1186,5931),(3571,1190,5951),(3581,1193,5968),(3583,1194,5971),(3593,1197,5988),(3607,1202,6011),(3613,1204,6021),(3617,1205,6028),(3623,1207,6038),(3631,1210,6051),(3637,1212,6061),(3643,1214,6071),(3659,1219,6098),(3671,1223,6118),(3673,1224,6121),(3677,1225,6128),(3691,1230,6151),(3697,1232,6161),(3701,1233,6168),(3709,1236,6181),(3719,1239,6198),(3727,1242,6211),(3733,1244,6221),(3739,1246,6231),(3761,1253,6268),(3767,1255,6278),(3769,1256,6281),(3779,1259,6298),(3793,1264,6321),(3797,1265,6328),(3803,1267,6338),(3821,1273,6368),(3823,1274,6371),(3833,1277,6388),(3847,1282,6411),(3851,1283,6418),(3853,1284,6421),(3863,1287,6438),(3877,1292,6461),(3881,1293,6468),(3889,1296,6481),(3907,1302,6511),(3911,1303,6518),(3917,1305,6528)]
def b9 := pairs a9
theorem v9 : good b9 := good_pairs (by decide +kernel)
def a10 : List Data := [(3919,1306,6531),(3923,1307,6538),(3929,1309,6548),(3931,1310,6551),(3943,1314,6571),(3947,1315,6578),(3967,1322,6611),(3989,1329,6648),(4001,1333,6668),(4003,1334,6671),(4007,1335,6678),(4013,1337,6688),(4019,1339,6698),(4021,1340,6701),(4027,1342,6711),(4049,1349,6748),(4051,1350,6751),(4057,1352,6761),(4073,1357,6788),(4079,1359,6798),(4091,1363,6818),(4093,1364,6821),(4099,1366,6831),(4111,1370,6851),(4127,1375,6878),(4129,1376,6881),(4133,1377,6888),(4139,1379,6898),(4153,1384,6921),(4157,1385,6928),(4159,1386,6931),(4177,1392,6961),(4201,1400,7001),(4211,1403,7018),(4217,1405,7028),(4219,1406,7031),(4229,1409,7048),(4231,1410,7051),(4241,1413,7068),(4243,1414,7071),(4253,1417,7088),(4259,1419,7098),(4261,1420,7101),(4271,1423,7118),(4273,1424,7121),(4283,1427,7138),(4289,1429,7148),(4297,1432,7161),(4327,1442,7211),(4337,1445,7228),(4339,1446,7231),(4349,1449,7248),(4357,1452,7261),(4363,1454,7271)]
def b10 := pairs a10
theorem v10 : good b10 := good_pairs (by decide +kernel)
def a11 : List Data := [(4373,1457,7288),(4391,1463,7318),(4397,1465,7328),(4409,1469,7348),(4421,1473,7368),(4423,1474,7371),(4441,1480,7401),(4447,1482,7411),(4451,1483,7418),(4457,1485,7428),(4463,1487,7438),(4481,1493,7468),(4483,1494,7471),(4493,1497,7488),(4507,1502,7511),(4513,1504,7521),(4517,1505,7528),(4519,1506,7531),(4523,1507,7538),(4547,1515,7578),(4549,1516,7581),(4561,1520,7601),(4567,1522,7611),(4583,1527,7638),(4591,1530,7651),(4597,1532,7661),(4603,1534,7671),(4621,1540,7701),(4637,1545,7728),(4639,1546,7731),(4643,1547,7738),(4649,1549,7748),(4651,1550,7751),(4657,1552,7761),(4663,1554,7771),(4673,1557,7788),(4679,1559,7798),(4691,1563,7818),(4703,1567,7838),(4721,1573,7868),(4723,1574,7871),(4729,1576,7881),(4733,1577,7888),(4751,1583,7918),(4759,1586,7931),(4783,1594,7971),(4787,1595,7978),(4789,1596,7981),(4793,1597,7988),(4799,1599,7998),(4801,1600,8001),(4813,1604,8021),(4817,1605,8028),(4831,1610,8051)]
def b11 := pairs a11
theorem v11 : good b11 := good_pairs (by decide +kernel)
def a12 : List Data := [(4861,1620,8101),(4871,1623,8118),(4877,1625,8128),(4889,1629,8148),(4903,1634,8171),(4909,1636,8181),(4919,1639,8198),(4931,1643,8218),(4933,1644,8221),(4937,1645,8228),(4943,1647,8238),(4951,1650,8251),(4957,1652,8261),(4967,1655,8278),(4969,1656,8281),(4973,1657,8288),(4987,1662,8311),(4993,1664,8321),(4999,1666,8331),(5003,1667,8338),(5009,1669,8348),(5011,1670,8351),(5021,1673,8368),(5023,1674,8371),(5039,1679,8398),(5051,1683,8418),(5059,1686,8431),(5077,1692,8461),(5081,1693,8468),(5087,1695,8478),(5099,1699,8498),(5101,1700,8501),(5107,1702,8511),(5113,1704,8521),(5119,1706,8531),(5147,1715,8578),(5153,1717,8588),(5167,1722,8611),(5171,1723,8618),(5179,1726,8631),(5189,1729,8648),(5197,1732,8661),(5209,1736,8681),(5227,1742,8711),(5231,1743,8718),(5233,1744,8721),(5237,1745,8728),(5261,1753,8768),(5273,1757,8788),(5279,1759,8798),(5281,1760,8801),(5297,1765,8828),(5303,1767,8838),(5309,1769,8848)]
def b12 := pairs a12
theorem v12 : good b12 := good_pairs (by decide +kernel)
def a13 : List Data := [(5323,1774,8871),(5333,1777,8888),(5347,1782,8911),(5351,1783,8918),(5381,1793,8968),(5387,1795,8978),(5393,1797,8988),(5399,1799,8998),(5407,1802,9011),(5413,1804,9021),(5417,1805,9028),(5419,1806,9031),(5431,1810,9051),(5437,1812,9061),(5441,1813,9068),(5443,1814,9071),(5449,1816,9081),(5471,1823,9118),(5477,1825,9128),(5479,1826,9131),(5483,1827,9138),(5501,1833,9168),(5503,1834,9171),(5507,1835,9178),(5519,1839,9198),(5521,1840,9201),(5527,1842,9211),(5531,1843,9218),(5557,1852,9261),(5563,1854,9271),(5569,1856,9281),(5573,1857,9288),(5581,1860,9301),(5591,1863,9318),(5623,1874,9371),(5639,1879,9398),(5641,1880,9401),(5647,1882,9411),(5651,1883,9418),(5653,1884,9421),(5657,1885,9428),(5659,1886,9431),(5669,1889,9448),(5683,1894,9471),(5689,1896,9481),(5693,1897,9488),(5701,1900,9501),(5711,1903,9518),(5717,1905,9528),(5737,1912,9561),(5741,1913,9568),(5743,1914,9571),(5749,1916,9581),(5779,1926,9631)]
def b13 := pairs a13
theorem v13 : good b13 := good_pairs (by decide +kernel)
def a14 : List Data := [(5783,1927,9638),(5791,1930,9651),(5801,1933,9668),(5807,1935,9678),(5813,1937,9688),(5821,1940,9701),(5827,1942,9711),(5839,1946,9731),(5843,1947,9738),(5849,1949,9748),(5851,1950,9751),(5857,1952,9761),(5861,1953,9768),(5867,1955,9778),(5869,1956,9781),(5879,1959,9798),(5881,1960,9801),(5897,1965,9828),(5903,1967,9838),(5923,1974,9871),(5927,1975,9878),(5939,1979,9898),(5953,1984,9921),(5981,1993,9968),(5987,1995,9978),(6007,2002,10011),(6011,2003,10018),(6029,2009,10048),(6037,2012,10061),(6043,2014,10071),(6047,2015,10078),(6053,2017,10088),(6067,2022,10111),(6073,2024,10121),(6079,2026,10131),(6089,2029,10148),(6091,2030,10151),(6101,2033,10168),(6113,2037,10188),(6121,2040,10201),(6131,2043,10218),(6133,2044,10221),(6143,2047,10238),(6151,2050,10251),(6163,2054,10271),(6173,2057,10288),(6197,2065,10328),(6199,2066,10331),(6203,2067,10338),(6211,2070,10351),(6217,2072,10361),(6221,2073,10368),(6229,2076,10381),(6247,2082,10411)]
def b14 := pairs a14
theorem v14 : good b14 := good_pairs (by decide +kernel)
def a15 : List Data := [(6257,2085,10428),(6263,2087,10438),(6269,2089,10448),(6271,2090,10451),(6277,2092,10461),(6287,2095,10478),(6299,2099,10498),(6301,2100,10501),(6311,2103,10518),(6317,2105,10528),(6323,2107,10538),(6329,2109,10548),(6337,2112,10561),(6343,2114,10571),(6353,2117,10588),(6359,2119,10598),(6361,2120,10601),(6367,2122,10611),(6373,2124,10621),(6379,2126,10631),(6389,2129,10648),(6397,2132,10661),(6421,2140,10701),(6427,2142,10711),(6449,2149,10748),(6451,2150,10751),(6469,2156,10781),(6473,2157,10788),(6481,2160,10801),(6491,2163,10818),(6521,2173,10868),(6529,2176,10881),(6547,2182,10911),(6551,2183,10918),(6553,2184,10921),(6563,2187,10938),(6569,2189,10948),(6571,2190,10951),(6577,2192,10961),(6581,2193,10968),(6599,2199,10998),(6607,2202,11011),(6619,2206,11031),(6637,2212,11061),(6653,2217,11088),(6659,2219,11098),(6661,2220,11101),(6673,2224,11121),(6679,2226,11131),(6689,2229,11148),(6691,2230,11151),(6701,2233,11168),(6703,2234,11171),(6709,2236,11181)]
def b15 := pairs a15
theorem v15 : good b15 := good_pairs (by decide +kernel)
def a16 : List Data := [(6719,2239,11198),(6733,2244,11221),(6737,2245,11228),(6761,2253,11268),(6763,2254,11271),(6779,2259,11298),(6781,2260,11301),(6791,2263,11318),(6793,2264,11321),(6803,2267,11338),(6823,2274,11371),(6827,2275,11378),(6829,2276,11381),(6833,2277,11388),(6841,2280,11401),(6857,2285,11428),(6863,2287,11438),(6869,2289,11448),(6871,2290,11451),(6883,2294,11471),(6899,2299,11498),(6907,2302,11511),(6911,2303,11518),(6917,2305,11528),(6947,2315,11578),(6949,2316,11581),(6959,2319,11598),(6961,2320,11601),(6967,2322,11611),(6971,2323,11618),(6977,2325,11628),(6983,2327,11638),(6991,2330,11651),(6997,2332,11661),(7001,2333,11668),(7013,2337,11688),(7019,2339,11698),(7027,2342,11711),(7039,2346,11731),(7043,2347,11738),(7057,2352,11761),(7069,2356,11781),(7079,2359,11798),(7103,2367,11838),(7109,2369,11848),(7121,2373,11868),(7127,2375,11878),(7129,2376,11881),(7151,2383,11918),(7159,2386,11931),(7177,2392,11961),(7187,2395,11978),(7193,2397,11988),(7207,2402,12011)]
def b16 := pairs a16
theorem v16 : good b16 := good_pairs (by decide +kernel)
def a17 : List Data := [(7211,2403,12018),(7213,2404,12021),(7219,2406,12031),(7229,2409,12048),(7237,2412,12061),(7243,2414,12071),(7247,2415,12078),(7253,2417,12088),(7283,2427,12138),(7297,2432,12161),(7307,2435,12178),(7309,2436,12181),(7321,2440,12201),(7331,2443,12218),(7333,2444,12221),(7349,2449,12248),(7351,2450,12251),(7369,2456,12281),(7393,2464,12321),(7411,2470,12351),(7417,2472,12361),(7433,2477,12388),(7451,2483,12418),(7457,2485,12428),(7459,2486,12431),(7477,2492,12461),(7481,2493,12468),(7487,2495,12478),(7489,2496,12481),(7499,2499,12498),(7507,2502,12511),(7517,2505,12528),(7523,2507,12538),(7529,2509,12548),(7537,2512,12561),(7541,2513,12568),(7547,2515,12578),(7549,2516,12581),(7559,2519,12598),(7561,2520,12601),(7573,2524,12621),(7577,2525,12628),(7583,2527,12638),(7589,2529,12648),(7591,2530,12651),(7603,2534,12671),(7607,2535,12678),(7621,2540,12701),(7639,2546,12731),(7643,2547,12738),(7649,2549,12748),(7669,2556,12781),(7673,2557,12788),(7681,2560,12801)]
def b17 := pairs a17
theorem v17 : good b17 := good_pairs (by decide +kernel)
def a18 : List Data := [(7687,2562,12811),(7691,2563,12818),(7699,2566,12831),(7703,2567,12838),(7717,2572,12861),(7723,2574,12871),(7727,2575,12878),(7741,2580,12901),(7753,2584,12921),(7757,2585,12928),(7759,2586,12931),(7789,2596,12981),(7793,2597,12988),(7817,2605,13028),(7823,2607,13038),(7829,2609,13048),(7841,2613,13068),(7853,2617,13088),(7867,2622,13111),(7873,2624,13121),(7877,2625,13128),(7879,2626,13131),(7883,2627,13138),(7901,2633,13168),(7907,2635,13178),(7919,2639,13198),(7927,2642,13211),(7933,2644,13221),(7937,2645,13228),(7949,2649,13248),(7951,2650,13251),(7963,2654,13271),(7993,2664,13321),(8009,2669,13348),(8011,2670,13351),(8017,2672,13361),(8039,2679,13398),(8053,2684,13421),(8059,2686,13431),(8069,2689,13448),(8081,2693,13468),(8087,2695,13478),(8089,2696,13481),(8093,2697,13488),(8101,2700,13501),(8111,2703,13518),(8117,2705,13528),(8123,2707,13538),(8147,2715,13578),(8161,2720,13601),(8167,2722,13611),(8171,2723,13618),(8179,2726,13631),(8191,2730,13651)]
def b18 := pairs a18
theorem v18 : good b18 := good_pairs (by decide +kernel)
def a19 : List Data := [(8209,2736,13681),(8219,2739,13698),(8221,2740,13701),(8231,2743,13718),(8233,2744,13721),(8237,2745,13728),(8243,2747,13738),(8263,2754,13771),(8269,2756,13781),(8273,2757,13788),(8287,2762,13811),(8291,2763,13818),(8293,2764,13821),(8297,2765,13828),(8311,2770,13851),(8317,2772,13861),(8329,2776,13881),(8353,2784,13921),(8363,2787,13938),(8369,2789,13948),(8377,2792,13961),(8387,2795,13978),(8389,2796,13981),(8419,2806,14031),(8423,2807,14038),(8429,2809,14048),(8431,2810,14051),(8443,2814,14071),(8447,2815,14078),(8461,2820,14101),(8467,2822,14111),(8501,2833,14168),(8513,2837,14188),(8521,2840,14201),(8527,2842,14211),(8537,2845,14228),(8539,2846,14231),(8543,2847,14238),(8563,2854,14271),(8573,2857,14288),(8581,2860,14301),(8597,2865,14328),(8599,2866,14331),(8609,2869,14348),(8623,2874,14371),(8627,2875,14378),(8629,2876,14381),(8641,2880,14401),(8647,2882,14411),(8663,2887,14438),(8669,2889,14448),(8677,2892,14461),(8681,2893,14468),(8689,2896,14481)]
def b19 := pairs a19
theorem v19 : good b19 := good_pairs (by decide +kernel)
def a20 : List Data := [(8693,2897,14488),(8699,2899,14498),(8707,2902,14511),(8713,2904,14521),(8719,2906,14531),(8731,2910,14551),(8737,2912,14561),(8741,2913,14568),(8747,2915,14578),(8753,2917,14588),(8761,2920,14601),(8779,2926,14631),(8783,2927,14638),(8803,2934,14671),(8807,2935,14678),(8819,2939,14698),(8821,2940,14701),(8831,2943,14718),(8837,2945,14728),(8839,2946,14731),(8849,2949,14748),(8861,2953,14768),(8863,2954,14771),(8867,2955,14778),(8887,2962,14811),(8893,2964,14821),(8923,2974,14871),(8929,2976,14881),(8933,2977,14888),(8941,2980,14901),(8951,2983,14918),(8963,2987,14938),(8969,2989,14948),(8971,2990,14951),(8999,2999,14998),(9001,3000,15001),(9007,3002,15011),(9011,3003,15018),(9013,3004,15021),(9029,3009,15048),(9041,3013,15068),(9043,3014,15071),(9049,3016,15081),(9059,3019,15098),(9067,3022,15111),(9091,3030,15151),(9103,3034,15171),(9109,3036,15181),(9127,3042,15211),(9133,3044,15221),(9137,3045,15228),(9151,3050,15251),(9157,3052,15261),(9161,3053,15268)]
def b20 := pairs a20
theorem v20 : good b20 := good_pairs (by decide +kernel)
def a21 : List Data := [(9173,3057,15288),(9181,3060,15301),(9187,3062,15311),(9199,3066,15331),(9203,3067,15338),(9209,3069,15348),(9221,3073,15368),(9227,3075,15378),(9239,3079,15398),(9241,3080,15401),(9257,3085,15428),(9277,3092,15461),(9281,3093,15468),(9283,3094,15471),(9293,3097,15488),(9311,3103,15518),(9319,3106,15531),(9323,3107,15538),(9337,3112,15561),(9341,3113,15568),(9343,3114,15571),(9349,3116,15581),(9371,3123,15618),(9377,3125,15628),(9391,3130,15651),(9397,3132,15661),(9403,3134,15671),(9413,3137,15688),(9419,3139,15698),(9421,3140,15701),(9431,3143,15718),(9433,3144,15721),(9437,3145,15728),(9439,3146,15731),(9461,3153,15768),(9463,3154,15771),(9467,3155,15778),(9473,3157,15788),(9479,3159,15798),(9491,3163,15818),(9497,3165,15828),(9511,3170,15851),(9521,3173,15868),(9533,3177,15888),(9539,3179,15898),(9547,3182,15911),(9551,3183,15918),(9587,3195,15978),(9601,3200,16001),(9613,3204,16021),(9619,3206,16031),(9623,3207,16038),(9629,3209,16048),(9631,3210,16051)]
def b21 := pairs a21
theorem v21 : good b21 := good_pairs (by decide +kernel)
def a22 : List Data := [(9643,3214,16071),(9649,3216,16081),(9661,3220,16101),(9677,3225,16128),(9679,3226,16131),(9689,3229,16148),(9697,3232,16161),(9719,3239,16198),(9721,3240,16201),(9733,3244,16221),(9739,3246,16231),(9743,3247,16238),(9749,3249,16248),(9767,3255,16278),(9769,3256,16281),(9781,3260,16301),(9787,3262,16311),(9791,3263,16318),(9803,3267,16338),(9811,3270,16351),(9817,3272,16361),(9829,3276,16381),(9833,3277,16388),(9839,3279,16398),(9851,3283,16418),(9857,3285,16428),(9859,3286,16431),(9871,3290,16451),(9883,3294,16471),(9887,3295,16478),(9901,3300,16501),(9907,3302,16511),(9923,3307,16538),(9929,3309,16548),(9931,3310,16551),(9941,3313,16568),(9949,3316,16581),(9967,3322,16611),(9973,3324,16621),(10007,3335,16678),(10009,3336,16681),(10037,3345,16728),(10039,3346,16731),(10061,3353,16768),(10067,3355,16778),(10069,3356,16781),(10079,3359,16798),(10091,3363,16818),(10093,3364,16821),(10099,3366,16831),(10103,3367,16838),(10111,3370,16851),(10133,3377,16888),(10139,3379,16898)]
def b22 := pairs a22
theorem v22 : good b22 := good_pairs (by decide +kernel)
def a23 : List Data := [(10141,3380,16901),(10151,3383,16918),(10159,3386,16931),(10163,3387,16938),(10169,3389,16948),(10177,3392,16961),(10181,3393,16968),(10193,3397,16988),(10211,3403,17018),(10223,3407,17038),(10243,3414,17071),(10247,3415,17078),(10253,3417,17088),(10259,3419,17098),(10267,3422,17111),(10271,3423,17118),(10273,3424,17121),(10289,3429,17148),(10301,3433,17168),(10303,3434,17171),(10313,3437,17188),(10321,3440,17201),(10331,3443,17218),(10333,3444,17221),(10337,3445,17228),(10343,3447,17238),(10357,3452,17261),(10369,3456,17281),(10391,3463,17318),(10399,3466,17331),(10427,3475,17378),(10429,3476,17381),(10433,3477,17388),(10453,3484,17421),(10457,3485,17428),(10459,3486,17431),(10463,3487,17438),(10477,3492,17461),(10487,3495,17478),(10499,3499,17498),(10501,3500,17501),(10513,3504,17521),(10529,3509,17548),(10531,3510,17551),(10559,3519,17598),(10567,3522,17611),(10589,3529,17648),(10597,3532,17661),(10601,3533,17668),(10607,3535,17678),(10613,3537,17688),(10627,3542,17711),(10631,3543,17718),(10639,3546,17731)]
def b23 := pairs a23
theorem v23 : good b23 := good_pairs (by decide +kernel)
def a24 : List Data := [(10651,3550,17751),(10657,3552,17761),(10663,3554,17771),(10667,3555,17778),(10687,3562,17811),(10691,3563,17818),(10709,3569,17848),(10711,3570,17851),(10723,3574,17871),(10729,3576,17881),(10733,3577,17888),(10739,3579,17898),(10753,3584,17921),(10771,3590,17951),(10781,3593,17968),(10789,3596,17981),(10799,3599,17998),(10831,3610,18051),(10837,3612,18061),(10847,3615,18078),(10853,3617,18088),(10859,3619,18098),(10861,3620,18101),(10867,3622,18111),(10883,3627,18138),(10889,3629,18148),(10891,3630,18151),(10903,3634,18171),(10909,3636,18181),(10937,3645,18228),(10939,3646,18231),(10949,3649,18248),(10957,3652,18261),(10973,3657,18288),(10979,3659,18298),(10987,3662,18311),(10993,3664,18321),(11003,3667,18338),(11027,3675,18378),(11047,3682,18411),(11057,3685,18428),(11059,3686,18431),(11069,3689,18448),(11071,3690,18451),(11083,3694,18471),(11087,3695,18478),(11093,3697,18488),(11113,3704,18521),(11117,3705,18528),(11119,3706,18531),(11131,3710,18551),(11149,3716,18581),(11159,3719,18598),(11161,3720,18601)]
def b24 := pairs a24
theorem v24 : good b24 := good_pairs (by decide +kernel)
def a25 : List Data := [(11171,3723,18618),(11173,3724,18621),(11177,3725,18628),(11197,3732,18661),(11213,3737,18688),(11239,3746,18731),(11243,3747,18738),(11251,3750,18751),(11257,3752,18761),(11261,3753,18768),(11273,3757,18788),(11279,3759,18798),(11287,3762,18811),(11299,3766,18831),(11311,3770,18851),(11317,3772,18861),(11321,3773,18868),(11329,3776,18881),(11351,3783,18918),(11353,3784,18921),(11369,3789,18948),(11383,3794,18971),(11393,3797,18988),(11399,3799,18998),(11411,3803,19018),(11423,3807,19038),(11437,3812,19061),(11443,3814,19071),(11447,3815,19078),(11467,3822,19111),(11471,3823,19118),(11483,3827,19138),(11489,3829,19148),(11491,3830,19151),(11497,3832,19161),(11503,3834,19171),(11519,3839,19198),(11527,3842,19211),(11549,3849,19248),(11551,3850,19251),(11579,3859,19298),(11587,3862,19311),(11593,3864,19321),(11597,3865,19328),(11617,3872,19361),(11621,3873,19368),(11633,3877,19388),(11657,3885,19428),(11677,3892,19461),(11681,3893,19468),(11689,3896,19481),(11699,3899,19498),(11701,3900,19501),(11717,3905,19528)]
def b25 := pairs a25
theorem v25 : good b25 := good_pairs (by decide +kernel)
def a26 : List Data := [(11719,3906,19531),(11731,3910,19551),(11743,3914,19571),(11777,3925,19628),(11779,3926,19631),(11783,3927,19638),(11789,3929,19648),(11801,3933,19668),(11807,3935,19678),(11813,3937,19688),(11821,3940,19701),(11827,3942,19711),(11831,3943,19718),(11833,3944,19721),(11839,3946,19731),(11863,3954,19771),(11867,3955,19778),(11887,3962,19811),(11897,3965,19828),(11903,3967,19838),(11909,3969,19848),(11923,3974,19871),(11927,3975,19878),(11933,3977,19888),(11939,3979,19898),(11941,3980,19901),(11953,3984,19921),(11959,3986,19931),(11969,3989,19948),(11971,3990,19951),(11981,3993,19968),(11987,3995,19978),(12007,4002,20011),(12011,4003,20018),(12037,4012,20061),(12041,4013,20068),(12043,4014,20071),(12049,4016,20081),(12071,4023,20118),(12073,4024,20121),(12097,4032,20161),(12101,4033,20168),(12107,4035,20178),(12109,4036,20181),(12113,4037,20188),(12119,4039,20198),(12143,4047,20238),(12149,4049,20248),(12157,4052,20261),(12161,4053,20268),(12163,4054,20271),(12197,4065,20328),(12203,4067,20338),(12211,4070,20351)]
def b26 := pairs a26
theorem v26 : good b26 := good_pairs (by decide +kernel)
def a27 : List Data := [(12227,4075,20378),(12239,4079,20398),(12241,4080,20401),(12251,4083,20418),(12253,4084,20421),(12263,4087,20438),(12269,4089,20448),(12277,4092,20461),(12281,4093,20468),(12289,4096,20481),(12301,4100,20501),(12323,4107,20538),(12329,4109,20548),(12343,4114,20571),(12347,4115,20578),(12373,4124,20621),(12377,4125,20628),(12379,4126,20631),(12391,4130,20651),(12401,4133,20668),(12409,4136,20681),(12413,4137,20688),(12421,4140,20701),(12433,4144,20721),(12437,4145,20728),(12451,4150,20751),(12457,4152,20761),(12473,4157,20788),(12479,4159,20798),(12487,4162,20811),(12491,4163,20818),(12497,4165,20828),(12503,4167,20838),(12511,4170,20851),(12517,4172,20861),(12527,4175,20878),(12539,4179,20898),(12541,4180,20901),(12547,4182,20911),(12553,4184,20921),(12569,4189,20948),(12577,4192,20961),(12583,4194,20971),(12589,4196,20981),(12601,4200,21001),(12611,4203,21018),(12613,4204,21021),(12619,4206,21031),(12637,4212,21061),(12641,4213,21068),(12647,4215,21078),(12653,4217,21088),(12659,4219,21098),(12671,4223,21118)]
def b27 := pairs a27
theorem v27 : good b27 := good_pairs (by decide +kernel)
def a28 : List Data := [(12689,4229,21148),(12697,4232,21161),(12703,4234,21171),(12713,4237,21188),(12721,4240,21201),(12739,4246,21231),(12743,4247,21238),(12757,4252,21261),(12763,4254,21271),(12781,4260,21301),(12791,4263,21318),(12799,4266,21331),(12809,4269,21348),(12821,4273,21368),(12823,4274,21371),(12829,4276,21381),(12841,4280,21401),(12853,4284,21421),(12889,4296,21481),(12893,4297,21488),(12899,4299,21498),(12907,4302,21511),(12911,4303,21518),(12917,4305,21528),(12919,4306,21531),(12923,4307,21538),(12941,4313,21568),(12953,4317,21588),(12959,4319,21598),(12967,4322,21611),(12973,4324,21621),(12979,4326,21631),(12983,4327,21638),(13001,4333,21668),(13003,4334,21671),(13007,4335,21678),(13009,4336,21681),(13033,4344,21721),(13037,4345,21728),(13043,4347,21738),(13049,4349,21748),(13063,4354,21771),(13093,4364,21821),(13099,4366,21831),(13103,4367,21838),(13109,4369,21848),(13121,4373,21868),(13127,4375,21878),(13147,4382,21911),(13151,4383,21918),(13159,4386,21931),(13163,4387,21938),(13171,4390,21951),(13177,4392,21961)]
def b28 := pairs a28
theorem v28 : good b28 := good_pairs (by decide +kernel)
def a29 : List Data := [(13183,4394,21971),(13187,4395,21978),(13217,4405,22028),(13219,4406,22031),(13229,4409,22048),(13241,4413,22068),(13249,4416,22081),(13259,4419,22098),(13267,4422,22111),(13291,4430,22151),(13297,4432,22161),(13309,4436,22181),(13313,4437,22188),(13327,4442,22211),(13331,4443,22218),(13337,4445,22228),(13339,4446,22231),(13367,4455,22278),(13381,4460,22301),(13397,4465,22328),(13399,4466,22331),(13411,4470,22351),(13417,4472,22361),(13421,4473,22368),(13441,4480,22401),(13451,4483,22418),(13457,4485,22428),(13463,4487,22438),(13469,4489,22448),(13477,4492,22461),(13487,4495,22478),(13499,4499,22498),(13513,4504,22521),(13523,4507,22538),(13537,4512,22561),(13553,4517,22588),(13567,4522,22611),(13577,4525,22628),(13591,4530,22651),(13597,4532,22661),(13613,4537,22688),(13619,4539,22698),(13627,4542,22711),(13633,4544,22721),(13649,4549,22748),(13669,4556,22781),(13679,4559,22798),(13681,4560,22801),(13687,4562,22811),(13691,4563,22818),(13693,4564,22821),(13697,4565,22828),(13709,4569,22848),(13711,4570,22851)]
def b29 := pairs a29
theorem v29 : good b29 := good_pairs (by decide +kernel)
def a30 : List Data := [(13721,4573,22868),(13723,4574,22871),(13729,4576,22881),(13751,4583,22918),(13757,4585,22928),(13759,4586,22931),(13763,4587,22938),(13781,4593,22968),(13789,4596,22981),(13799,4599,22998),(13807,4602,23011),(13829,4609,23048),(13831,4610,23051),(13841,4613,23068),(13859,4619,23098),(13873,4624,23121),(13877,4625,23128),(13879,4626,23131),(13883,4627,23138),(13901,4633,23168),(13903,4634,23171),(13907,4635,23178),(13913,4637,23188),(13921,4640,23201),(13931,4643,23218),(13933,4644,23221),(13963,4654,23271),(13967,4655,23278),(13997,4665,23328),(13999,4666,23331),(14009,4669,23348),(14011,4670,23351),(14029,4676,23381),(14033,4677,23388),(14051,4683,23418),(14057,4685,23428),(14071,4690,23451),(14081,4693,23468),(14083,4694,23471),(14087,4695,23478),(14107,4702,23511),(14143,4714,23571),(14149,4716,23581),(14153,4717,23588),(14159,4719,23598),(14173,4724,23621),(14177,4725,23628),(14197,4732,23661),(14207,4735,23678),(14221,4740,23701),(14243,4747,23738),(14249,4749,23748),(14251,4750,23751),(14281,4760,23801)]
def b30 := pairs a30
theorem v30 : good b30 := good_pairs (by decide +kernel)
def a31 : List Data := [(14293,4764,23821),(14303,4767,23838),(14321,4773,23868),(14323,4774,23871),(14327,4775,23878),(14341,4780,23901),(14347,4782,23911),(14369,4789,23948),(14387,4795,23978),(14389,4796,23981),(14401,4800,24001),(14407,4802,24011),(14411,4803,24018),(14419,4806,24031),(14423,4807,24038),(14431,4810,24051),(14437,4812,24061),(14447,4815,24078),(14449,4816,24081),(14461,4820,24101),(14479,4826,24131),(14489,4829,24148),(14503,4834,24171),(14519,4839,24198),(14533,4844,24221),(14537,4845,24228),(14543,4847,24238),(14549,4849,24248),(14551,4850,24251),(14557,4852,24261),(14561,4853,24268),(14563,4854,24271),(14591,4863,24318),(14593,4864,24321),(14621,4873,24368),(14627,4875,24378),(14629,4876,24381),(14633,4877,24388),(14639,4879,24398),(14653,4884,24421),(14657,4885,24428),(14669,4889,24448),(14683,4894,24471),(14699,4899,24498),(14713,4904,24521),(14717,4905,24528),(14723,4907,24538),(14731,4910,24551),(14737,4912,24561),(14741,4913,24568),(14747,4915,24578),(14753,4917,24588),(14759,4919,24598),(14767,4922,24611)]
def b31 := pairs a31
theorem v31 : good b31 := good_pairs (by decide +kernel)
def a32 : List Data := [(14771,4923,24618),(14779,4926,24631),(14783,4927,24638),(14797,4932,24661),(14813,4937,24688),(14821,4940,24701),(14827,4942,24711),(14831,4943,24718),(14843,4947,24738),(14851,4950,24751),(14867,4955,24778),(14869,4956,24781),(14879,4959,24798),(14887,4962,24811),(14891,4963,24818),(14897,4965,24828),(14923,4974,24871),(14929,4976,24881),(14939,4979,24898),(14947,4982,24911),(14951,4983,24918),(14957,4985,24928),(14969,4989,24948),(14983,4994,24971),(15013,5004,25021),(15017,5005,25028),(15031,5010,25051),(15053,5017,25088),(15061,5020,25101),(15073,5024,25121),(15077,5025,25128),(15083,5027,25138),(15091,5030,25151),(15101,5033,25168),(15107,5035,25178),(15121,5040,25201),(15131,5043,25218),(15137,5045,25228),(15139,5046,25231),(15149,5049,25248),(15161,5053,25268),(15173,5057,25288),(15187,5062,25311),(15193,5064,25321),(15199,5066,25331),(15217,5072,25361),(15227,5075,25378),(15233,5077,25388),(15241,5080,25401),(15259,5086,25431),(15263,5087,25438),(15269,5089,25448),(15271,5090,25451),(15277,5092,25461)]
def b32 := pairs a32
theorem v32 : good b32 := good_pairs (by decide +kernel)
def a33 : List Data := [(15287,5095,25478),(15289,5096,25481),(15299,5099,25498),(15307,5102,25511),(15313,5104,25521),(15319,5106,25531),(15329,5109,25548),(15331,5110,25551),(15349,5116,25581),(15359,5119,25598),(15361,5120,25601),(15373,5124,25621),(15377,5125,25628),(15383,5127,25638),(15391,5130,25651),(15401,5133,25668),(15413,5137,25688),(15427,5142,25711),(15439,5146,25731),(15443,5147,25738),(15451,5150,25751),(15461,5153,25768),(15467,5155,25778),(15473,5157,25788),(15493,5164,25821),(15497,5165,25828),(15511,5170,25851),(15527,5175,25878),(15541,5180,25901),(15551,5183,25918),(15559,5186,25931),(15569,5189,25948),(15581,5193,25968),(15583,5194,25971),(15601,5200,26001),(15607,5202,26011),(15619,5206,26031),(15629,5209,26048),(15641,5213,26068),(15643,5214,26071),(15647,5215,26078),(15649,5216,26081),(15661,5220,26101),(15667,5222,26111),(15671,5223,26118),(15679,5226,26131),(15683,5227,26138),(15727,5242,26211),(15731,5243,26218),(15733,5244,26221),(15737,5245,26228),(15739,5246,26231),(15749,5249,26248),(15761,5253,26268)]
def b33 := pairs a33
theorem v33 : good b33 := good_pairs (by decide +kernel)
def a34 : List Data := [(15767,5255,26278),(15773,5257,26288),(15787,5262,26311),(15791,5263,26318),(15797,5265,26328),(15803,5267,26338),(15809,5269,26348),(15817,5272,26361),(15823,5274,26371),(15859,5286,26431),(15877,5292,26461),(15881,5293,26468),(15887,5295,26478),(15889,5296,26481),(15901,5300,26501),(15907,5302,26511),(15913,5304,26521),(15919,5306,26531),(15923,5307,26538),(15937,5312,26561),(15959,5319,26598),(15971,5323,26618),(15973,5324,26621),(15991,5330,26651),(16001,5333,26668),(16007,5335,26678),(16033,5344,26721),(16057,5352,26761),(16061,5353,26768),(16063,5354,26771),(16067,5355,26778),(16069,5356,26781),(16073,5357,26788),(16087,5362,26811),(16091,5363,26818),(16097,5365,26828),(16103,5367,26838),(16111,5370,26851),(16127,5375,26878),(16139,5379,26898),(16141,5380,26901),(16183,5394,26971),(16187,5395,26978),(16189,5396,26981),(16193,5397,26988),(16217,5405,27028),(16223,5407,27038),(16229,5409,27048),(16231,5410,27051),(16249,5416,27081),(16253,5417,27088),(16267,5422,27111),(16273,5424,27121),(16301,5433,27168)]
def b34 := pairs a34
theorem v34 : good b34 := good_pairs (by decide +kernel)
def a35 : List Data := [(16319,5439,27198),(16333,5444,27221),(16339,5446,27231),(16349,5449,27248),(16361,5453,27268),(16363,5454,27271),(16369,5456,27281),(16381,5460,27301),(16411,5470,27351),(16417,5472,27361),(16421,5473,27368),(16427,5475,27378),(16433,5477,27388),(16447,5482,27411),(16451,5483,27418),(16453,5484,27421),(16477,5492,27461),(16481,5493,27468),(16487,5495,27478),(16493,5497,27488),(16519,5506,27531),(16529,5509,27548),(16547,5515,27578),(16553,5517,27588),(16561,5520,27601),(16567,5522,27611),(16573,5524,27621),(16603,5534,27671),(16607,5535,27678),(16619,5539,27698),(16631,5543,27718),(16633,5544,27721),(16649,5549,27748),(16651,5550,27751),(16657,5552,27761),(16661,5553,27768),(16673,5557,27788),(16691,5563,27818),(16693,5564,27821),(16699,5566,27831),(16703,5567,27838),(16729,5576,27881),(16741,5580,27901),(16747,5582,27911),(16759,5586,27931),(16763,5587,27938),(16787,5595,27978),(16811,5603,28018),(16823,5607,28038),(16829,5609,28048),(16831,5610,28051),(16843,5614,28071),(16871,5623,28118),(16879,5626,28131)]
def b35 := pairs a35
theorem v35 : good b35 := good_pairs (by decide +kernel)
def a36 : List Data := [(16883,5627,28138),(16889,5629,28148),(16901,5633,28168),(16903,5634,28171),(16921,5640,28201),(16927,5642,28211),(16931,5643,28218),(16937,5645,28228),(16943,5647,28238),(16963,5654,28271),(16979,5659,28298),(16981,5660,28301),(16987,5662,28311),(16993,5664,28321),(17011,5670,28351),(17021,5673,28368),(17027,5675,28378),(17029,5676,28381),(17033,5677,28388),(17041,5680,28401),(17047,5682,28411),(17053,5684,28421),(17077,5692,28461),(17093,5697,28488),(17099,5699,28498),(17107,5702,28511),(17117,5705,28528),(17123,5707,28538),(17137,5712,28561),(17159,5719,28598),(17167,5722,28611),(17183,5727,28638),(17189,5729,28648),(17191,5730,28651),(17203,5734,28671),(17207,5735,28678),(17209,5736,28681),(17231,5743,28718),(17239,5746,28731),(17257,5752,28761),(17291,5763,28818),(17293,5764,28821),(17299,5766,28831),(17317,5772,28861),(17321,5773,28868),(17327,5775,28878),(17333,5777,28888),(17341,5780,28901),(17351,5783,28918),(17359,5786,28931),(17377,5792,28961),(17383,5794,28971),(17387,5795,28978),(17389,5796,28981)]
def b36 := pairs a36
theorem v36 : good b36 := good_pairs (by decide +kernel)
def a37 : List Data := [(17393,5797,28988),(17401,5800,29001),(17417,5805,29028),(17419,5806,29031),(17431,5810,29051),(17443,5814,29071),(17449,5816,29081),(17467,5822,29111),(17471,5823,29118),(17477,5825,29128),(17483,5827,29138),(17489,5829,29148),(17491,5830,29151),(17497,5832,29161),(17509,5836,29181),(17519,5839,29198),(17539,5846,29231),(17551,5850,29251),(17569,5856,29281),(17573,5857,29288),(17579,5859,29298),(17581,5860,29301),(17597,5865,29328),(17599,5866,29331),(17609,5869,29348),(17623,5874,29371),(17627,5875,29378),(17657,5885,29428),(17659,5886,29431),(17669,5889,29448),(17681,5893,29468),(17683,5894,29471),(17707,5902,29511),(17713,5904,29521),(17729,5909,29548),(17737,5912,29561),(17747,5915,29578),(17749,5916,29581),(17761,5920,29601),(17783,5927,29638),(17789,5929,29648),(17791,5930,29651),(17807,5935,29678),(17827,5942,29711),(17837,5945,29728),(17839,5946,29731),(17851,5950,29751),(17863,5954,29771),(17881,5960,29801),(17891,5963,29818),(17903,5967,29838),(17909,5969,29848),(17911,5970,29851),(17921,5973,29868)]
def b37 := pairs a37
theorem v37 : good b37 := good_pairs (by decide +kernel)
def a38 : List Data := [(17923,5974,29871),(17929,5976,29881),(17939,5979,29898),(17957,5985,29928),(17959,5986,29931),(17971,5990,29951),(17977,5992,29961),(17981,5993,29968),(17987,5995,29978),(17989,5996,29981),(18013,6004,30021),(18041,6013,30068),(18043,6014,30071),(18047,6015,30078),(18049,6016,30081),(18059,6019,30098),(18061,6020,30101),(18077,6025,30128),(18089,6029,30148),(18097,6032,30161),(18119,6039,30198),(18121,6040,30201),(18127,6042,30211),(18131,6043,30218),(18133,6044,30221),(18143,6047,30238),(18149,6049,30248),(18169,6056,30281),(18181,6060,30301),(18191,6063,30318),(18199,6066,30331),(18211,6070,30351),(18217,6072,30361),(18223,6074,30371),(18229,6076,30381),(18233,6077,30388),(18251,6083,30418),(18253,6084,30421),(18257,6085,30428),(18269,6089,30448),(18287,6095,30478),(18289,6096,30481),(18301,6100,30501),(18307,6102,30511),(18311,6103,30518),(18313,6104,30521),(18329,6109,30548),(18341,6113,30568),(18353,6117,30588),(18367,6122,30611),(18371,6123,30618),(18379,6126,30631),(18397,6132,30661),(18401,6133,30668)]
def b38 := pairs a38
theorem v38 : good b38 := good_pairs (by decide +kernel)
def a39 : List Data := [(18413,6137,30688),(18427,6142,30711),(18433,6144,30721),(18439,6146,30731),(18443,6147,30738),(18451,6150,30751),(18457,6152,30761),(18461,6153,30768),(18481,6160,30801),(18493,6164,30821),(18503,6167,30838),(18517,6172,30861),(18521,6173,30868),(18523,6174,30871),(18539,6179,30898),(18541,6180,30901),(18553,6184,30921),(18583,6194,30971),(18587,6195,30978),(18593,6197,30988),(18617,6205,31028),(18637,6212,31061),(18661,6220,31101),(18671,6223,31118),(18679,6226,31131),(18691,6230,31151),(18701,6233,31168),(18713,6237,31188),(18719,6239,31198),(18731,6243,31218),(18743,6247,31238),(18749,6249,31248),(18757,6252,31261),(18773,6257,31288),(18787,6262,31311),(18793,6264,31321),(18797,6265,31328),(18803,6267,31338),(18839,6279,31398),(18859,6286,31431),(18869,6289,31448),(18899,6299,31498),(18911,6303,31518),(18913,6304,31521),(18917,6305,31528),(18919,6306,31531),(18947,6315,31578),(18959,6319,31598),(18973,6324,31621),(18979,6326,31631),(19001,6333,31668),(19009,6336,31681),(19013,6337,31688),(19031,6343,31718)]
def b39 := pairs a39
theorem v39 : good b39 := good_pairs (by decide +kernel)
def a40 : List Data := [(19037,6345,31728),(19051,6350,31751),(19069,6356,31781),(19073,6357,31788),(19079,6359,31798),(19081,6360,31801),(19087,6362,31811),(19121,6373,31868),(19139,6379,31898),(19141,6380,31901),(19157,6385,31928),(19163,6387,31938),(19181,6393,31968),(19183,6394,31971),(19207,6402,32011),(19211,6403,32018),(19213,6404,32021),(19219,6406,32031),(19231,6410,32051),(19237,6412,32061),(19249,6416,32081),(19259,6419,32098),(19267,6422,32111),(19273,6424,32121),(19289,6429,32148),(19301,6433,32168),(19309,6436,32181),(19319,6439,32198),(19333,6444,32221),(19373,6457,32288),(19379,6459,32298),(19381,6460,32301),(19387,6462,32311),(19391,6463,32318),(19403,6467,32338),(19417,6472,32361),(19421,6473,32368),(19423,6474,32371),(19427,6475,32378),(19429,6476,32381),(19433,6477,32388),(19441,6480,32401),(19447,6482,32411),(19457,6485,32428),(19463,6487,32438),(19469,6489,32448),(19471,6490,32451),(19477,6492,32461),(19483,6494,32471),(19489,6496,32481),(19501,6500,32501),(19507,6502,32511),(19531,6510,32551),(19541,6513,32568)]
def b40 := pairs a40
theorem v40 : good b40 := good_pairs (by decide +kernel)
def a41 : List Data := [(19543,6514,32571),(19553,6517,32588),(19559,6519,32598),(19571,6523,32618),(19577,6525,32628),(19583,6527,32638),(19597,6532,32661),(19603,6534,32671),(19609,6536,32681),(19661,6553,32768),(19681,6560,32801),(19687,6562,32811),(19697,6565,32828),(19699,6566,32831),(19709,6569,32848),(19717,6572,32861),(19727,6575,32878),(19739,6579,32898),(19751,6583,32918),(19753,6584,32921),(19759,6586,32931),(19763,6587,32938),(19777,6592,32961),(19793,6597,32988),(19801,6600,33001),(19813,6604,33021),(19819,6606,33031),(19841,6613,33068),(19843,6614,33071),(19853,6617,33088),(19861,6620,33101),(19867,6622,33111),(19889,6629,33148),(19891,6630,33151),(19913,6637,33188),(19919,6639,33198),(19927,6642,33211),(19937,6645,33228),(19949,6649,33248),(19961,6653,33268),(19963,6654,33271),(19973,6657,33288),(19979,6659,33298),(19991,6663,33318),(19993,6664,33321),(19997,6665,33328),(20011,6670,33351),(20021,6673,33368),(20023,6674,33371),(20029,6676,33381),(20047,6682,33411),(20051,6683,33418),(20063,6687,33438),(20071,6690,33451)]
def b41 := pairs a41
theorem v41 : good b41 := good_pairs (by decide +kernel)
def a42 : List Data := [(20089,6696,33481),(20101,6700,33501),(20107,6702,33511),(20113,6704,33521),(20117,6705,33528),(20123,6707,33538),(20129,6709,33548),(20143,6714,33571),(20147,6715,33578),(20149,6716,33581),(20161,6720,33601),(20173,6724,33621),(20177,6725,33628),(20183,6727,33638),(20201,6733,33668),(20219,6739,33698),(20231,6743,33718),(20233,6744,33721),(20249,6749,33748),(20261,6753,33768),(20269,6756,33781),(20287,6762,33811),(20297,6765,33828),(20323,6774,33871),(20327,6775,33878),(20333,6777,33888),(20341,6780,33901),(20347,6782,33911),(20353,6784,33921),(20357,6785,33928),(20359,6786,33931),(20369,6789,33948),(20389,6796,33981),(20393,6797,33988),(20399,6799,33998),(20407,6802,34011),(20411,6803,34018),(20431,6810,34051),(20441,6813,34068),(20443,6814,34071),(20477,6825,34128),(20479,6826,34131),(20483,6827,34138),(20507,6835,34178),(20509,6836,34181),(20521,6840,34201),(20533,6844,34221),(20543,6847,34238),(20549,6849,34248),(20551,6850,34251),(20563,6854,34271),(20593,6864,34321),(20599,6866,34331),(20611,6870,34351)]
def b42 := pairs a42
theorem v42 : good b42 := good_pairs (by decide +kernel)
def a43 : List Data := [(20627,6875,34378),(20639,6879,34398),(20641,6880,34401),(20663,6887,34438),(20681,6893,34468),(20693,6897,34488),(20707,6902,34511),(20717,6905,34528),(20719,6906,34531),(20731,6910,34551),(20743,6914,34571),(20747,6915,34578),(20749,6916,34581),(20753,6917,34588),(20759,6919,34598),(20771,6923,34618),(20773,6924,34621),(20789,6929,34648),(20807,6935,34678),(20809,6936,34681),(20849,6949,34748),(20857,6952,34761),(20873,6957,34788),(20879,6959,34798),(20887,6962,34811),(20897,6965,34828),(20899,6966,34831),(20903,6967,34838),(20921,6973,34868),(20929,6976,34881),(20939,6979,34898),(20947,6982,34911),(20959,6986,34931),(20963,6987,34938),(20981,6993,34968),(20983,6994,34971),(21001,7000,35001),(21011,7003,35018),(21013,7004,35021),(21017,7005,35028),(21019,7006,35031),(21023,7007,35038),(21031,7010,35051),(21059,7019,35098),(21061,7020,35101),(21067,7022,35111),(21089,7029,35148),(21101,7033,35168),(21107,7035,35178),(21121,7040,35201),(21139,7046,35231),(21143,7047,35238),(21149,7049,35248),(21157,7052,35261)]
def b43 := pairs a43
theorem v43 : good b43 := good_pairs (by decide +kernel)
def a44 : List Data := [(21163,7054,35271),(21169,7056,35281),(21179,7059,35298),(21187,7062,35311),(21191,7063,35318),(21193,7064,35321),(21211,7070,35351),(21221,7073,35368),(21227,7075,35378),(21247,7082,35411),(21269,7089,35448),(21277,7092,35461),(21283,7094,35471),(21313,7104,35521),(21317,7105,35528),(21319,7106,35531),(21323,7107,35538),(21341,7113,35568),(21347,7115,35578),(21377,7125,35628),(21379,7126,35631),(21383,7127,35638),(21391,7130,35651),(21397,7132,35661),(21401,7133,35668),(21407,7135,35678),(21419,7139,35698),(21433,7144,35721),(21467,7155,35778),(21481,7160,35801),(21487,7162,35811),(21491,7163,35818),(21493,7164,35821),(21499,7166,35831),(21503,7167,35838),(21517,7172,35861),(21521,7173,35868),(21523,7174,35871),(21529,7176,35881),(21557,7185,35928),(21559,7186,35931),(21563,7187,35938),(21569,7189,35948),(21577,7192,35961),(21587,7195,35978),(21589,7196,35981),(21599,7199,35998),(21601,7200,36001),(21611,7203,36018),(21613,7204,36021),(21617,7205,36028),(21647,7215,36078),(21649,7216,36081),(21661,7220,36101)]
def b44 := pairs a44
theorem v44 : good b44 := good_pairs (by decide +kernel)
def a45 : List Data := [(21673,7224,36121),(21683,7227,36138),(21701,7233,36168),(21713,7237,36188),(21727,7242,36211),(21737,7245,36228),(21739,7246,36231),(21751,7250,36251),(21757,7252,36261),(21767,7255,36278),(21773,7257,36288),(21787,7262,36311),(21799,7266,36331),(21803,7267,36338),(21817,7272,36361),(21821,7273,36368),(21839,7279,36398),(21841,7280,36401),(21851,7283,36418),(21859,7286,36431),(21863,7287,36438),(21871,7290,36451),(21881,7293,36468),(21893,7297,36488),(21911,7303,36518),(21929,7309,36548),(21937,7312,36561),(21943,7314,36571),(21961,7320,36601),(21977,7325,36628),(21991,7330,36651),(21997,7332,36661),(22003,7334,36671),(22013,7337,36688),(22027,7342,36711),(22031,7343,36718),(22037,7345,36728),(22039,7346,36731),(22051,7350,36751),(22063,7354,36771),(22067,7355,36778),(22073,7357,36788),(22079,7359,36798),(22091,7363,36818),(22093,7364,36821),(22109,7369,36848),(22111,7370,36851),(22123,7374,36871),(22129,7376,36881),(22133,7377,36888),(22147,7382,36911),(22153,7384,36921),(22157,7385,36928),(22159,7386,36931)]
def b45 := pairs a45
theorem v45 : good b45 := good_pairs (by decide +kernel)
def a46 : List Data := [(22171,7390,36951),(22189,7396,36981),(22193,7397,36988),(22229,7409,37048),(22247,7415,37078),(22259,7419,37098),(22271,7423,37118),(22273,7424,37121),(22277,7425,37128),(22279,7426,37131),(22283,7427,37138),(22291,7430,37151),(22303,7434,37171),(22307,7435,37178),(22343,7447,37238),(22349,7449,37248),(22367,7455,37278),(22369,7456,37281),(22381,7460,37301),(22391,7463,37318),(22397,7465,37328),(22409,7469,37348),(22433,7477,37388),(22441,7480,37401),(22447,7482,37411),(22453,7484,37421),(22469,7489,37448),(22481,7493,37468),(22483,7494,37471),(22501,7500,37501),(22511,7503,37518),(22531,7510,37551),(22541,7513,37568),(22543,7514,37571),(22549,7516,37581),(22567,7522,37611),(22571,7523,37618),(22573,7524,37621),(22613,7537,37688),(22619,7539,37698),(22621,7540,37701),(22637,7545,37728),(22639,7546,37731),(22643,7547,37738),(22651,7550,37751),(22669,7556,37781),(22679,7559,37798),(22691,7563,37818),(22697,7565,37828),(22699,7566,37831),(22709,7569,37848),(22717,7572,37861),(22721,7573,37868),(22727,7575,37878)]
def b46 := pairs a46
theorem v46 : good b46 := good_pairs (by decide +kernel)
def a47 : List Data := [(22739,7579,37898),(22741,7580,37901),(22751,7583,37918),(22769,7589,37948),(22777,7592,37961),(22783,7594,37971),(22787,7595,37978),(22807,7602,38011),(22811,7603,38018),(22817,7605,38028),(22853,7617,38088),(22859,7619,38098),(22861,7620,38101),(22871,7623,38118),(22877,7625,38128),(22901,7633,38168),(22907,7635,38178),(22921,7640,38201),(22937,7645,38228),(22943,7647,38238),(22961,7653,38268),(22963,7654,38271),(22973,7657,38288),(22993,7664,38321),(23003,7667,38338),(23011,7670,38351),(23017,7672,38361),(23021,7673,38368),(23027,7675,38378),(23029,7676,38381),(23039,7679,38398),(23041,7680,38401),(23053,7684,38421),(23057,7685,38428),(23059,7686,38431),(23063,7687,38438),(23071,7690,38451),(23081,7693,38468),(23087,7695,38478),(23099,7699,38498),(23117,7705,38528),(23131,7710,38551),(23143,7714,38571),(23159,7719,38598),(23167,7722,38611),(23173,7724,38621),(23189,7729,38648),(23197,7732,38661),(23201,7733,38668),(23203,7734,38671),(23209,7736,38681),(23227,7742,38711),(23251,7750,38751),(23269,7756,38781)]
def b47 := pairs a47
theorem v47 : good b47 := good_pairs (by decide +kernel)
def a48 : List Data := [(23279,7759,38798),(23291,7763,38818),(23293,7764,38821),(23297,7765,38828),(23311,7770,38851),(23321,7773,38868),(23327,7775,38878),(23333,7777,38888),(23339,7779,38898),(23357,7785,38928),(23369,7789,38948),(23371,7790,38951),(23399,7799,38998),(23417,7805,39028),(23431,7810,39051),(23447,7815,39078),(23459,7819,39098),(23473,7824,39121),(23497,7832,39161),(23509,7836,39181),(23531,7843,39218),(23537,7845,39228),(23539,7846,39231),(23549,7849,39248),(23557,7852,39261),(23561,7853,39268),(23563,7854,39271),(23567,7855,39278),(23581,7860,39301),(23593,7864,39321),(23599,7866,39331),(23603,7867,39338),(23609,7869,39348),(23623,7874,39371),(23627,7875,39378),(23629,7876,39381),(23633,7877,39388),(23663,7887,39438),(23669,7889,39448),(23671,7890,39451),(23677,7892,39461),(23687,7895,39478),(23689,7896,39481),(23719,7906,39531),(23741,7913,39568),(23743,7914,39571),(23747,7915,39578),(23753,7917,39588),(23761,7920,39601),(23767,7922,39611),(23773,7924,39621),(23789,7929,39648),(23801,7933,39668),(23813,7937,39688)]
def b48 := pairs a48
theorem v48 : good b48 := good_pairs (by decide +kernel)
def a49 : List Data := [(23819,7939,39698),(23827,7942,39711),(23831,7943,39718),(23833,7944,39721),(23857,7952,39761),(23869,7956,39781),(23873,7957,39788),(23879,7959,39798),(23887,7962,39811),(23893,7964,39821),(23899,7966,39831),(23909,7969,39848),(23911,7970,39851),(23917,7972,39861),(23929,7976,39881),(23957,7985,39928),(23971,7990,39951),(23977,7992,39961),(23981,7993,39968),(23993,7997,39988),(24001,8000,40001),(24007,8002,40011),(24019,8006,40031),(24023,8007,40038),(24029,8009,40048),(24043,8014,40071),(24049,8016,40081),(24061,8020,40101),(24071,8023,40118),(24077,8025,40128),(24083,8027,40138),(24091,8030,40151),(24097,8032,40161),(24103,8034,40171),(24107,8035,40178),(24109,8036,40181),(24113,8037,40188),(24121,8040,40201),(24133,8044,40221),(24137,8045,40228),(24151,8050,40251),(24169,8056,40281),(24179,8059,40298),(24181,8060,40301),(24197,8065,40328),(24203,8067,40338),(24223,8074,40371),(24229,8076,40381),(24239,8079,40398),(24247,8082,40411),(24251,8083,40418),(24281,8093,40468),(24317,8105,40528),(24329,8109,40548)]
def b49 := pairs a49
theorem v49 : good b49 := good_pairs (by decide +kernel)
def a50 : List Data := [(24337,8112,40561),(24359,8119,40598),(24371,8123,40618),(24373,8124,40621),(24379,8126,40631),(24391,8130,40651),(24407,8135,40678),(24413,8137,40688),(24419,8139,40698),(24421,8140,40701),(24439,8146,40731),(24443,8147,40738),(24469,8156,40781),(24473,8157,40788),(24481,8160,40801),(24499,8166,40831),(24509,8169,40848),(24517,8172,40861),(24527,8175,40878),(24533,8177,40888),(24547,8182,40911),(24551,8183,40918),(24571,8190,40951),(24593,8197,40988),(24611,8203,41018),(24623,8207,41038),(24631,8210,41051),(24659,8219,41098),(24671,8223,41118),(24677,8225,41128),(24683,8227,41138),(24691,8230,41151),(24697,8232,41161),(24709,8236,41181),(24733,8244,41221),(24749,8249,41248),(24763,8254,41271),(24767,8255,41278),(24781,8260,41301),(24793,8264,41321),(24799,8266,41331),(24809,8269,41348),(24821,8273,41368),(24841,8280,41401),(24847,8282,41411),(24851,8283,41418),(24859,8286,41431),(24877,8292,41461),(24889,8296,41481),(24907,8302,41511),(24917,8305,41528),(24919,8306,41531),(24923,8307,41538),(24943,8314,41571)]
def b50 := pairs a50
theorem v50 : good b50 := good_pairs (by decide +kernel)
def a51 : List Data := [(24953,8317,41588),(24967,8322,41611),(24971,8323,41618),(24977,8325,41628),(24979,8326,41631),(24989,8329,41648),(25013,8337,41688),(25031,8343,41718),(25033,8344,41721),(25037,8345,41728),(25057,8352,41761),(25073,8357,41788),(25087,8362,41811),(25097,8365,41828),(25111,8370,41851),(25117,8372,41861),(25121,8373,41868),(25127,8375,41878),(25147,8382,41911),(25153,8384,41921),(25163,8387,41938),(25169,8389,41948),(25171,8390,41951),(25183,8394,41971),(25189,8396,41981),(25219,8406,42031),(25229,8409,42048),(25237,8412,42061),(25243,8414,42071),(25247,8415,42078),(25253,8417,42088),(25261,8420,42101),(25301,8433,42168),(25303,8434,42171),(25307,8435,42178),(25309,8436,42181),(25321,8440,42201),(25339,8446,42231),(25343,8447,42238),(25349,8449,42248),(25357,8452,42261),(25367,8455,42278),(25373,8457,42288),(25391,8463,42318),(25409,8469,42348),(25411,8470,42351),(25423,8474,42371),(25439,8479,42398),(25447,8482,42411),(25453,8484,42421),(25457,8485,42428),(25463,8487,42438),(25469,8489,42448),(25471,8490,42451)]
def b51 := pairs a51
theorem v51 : good b51 := good_pairs (by decide +kernel)
def a52 : List Data := [(25523,8507,42538),(25537,8512,42561),(25541,8513,42568),(25561,8520,42601),(25577,8525,42628),(25579,8526,42631),(25583,8527,42638),(25589,8529,42648),(25601,8533,42668),(25603,8534,42671),(25609,8536,42681),(25621,8540,42701),(25633,8544,42721),(25639,8546,42731),(25643,8547,42738),(25657,8552,42761),(25667,8555,42778),(25673,8557,42788),(25679,8559,42798),(25693,8564,42821),(25703,8567,42838),(25717,8572,42861),(25733,8577,42888),(25741,8580,42901),(25747,8582,42911),(25759,8586,42931),(25763,8587,42938),(25771,8590,42951),(25793,8597,42988),(25799,8599,42998),(25801,8600,43001),(25819,8606,43031),(25841,8613,43068),(25847,8615,43078),(25849,8616,43081),(25867,8622,43111),(25873,8624,43121),(25889,8629,43148),(25903,8634,43171),(25913,8637,43188),(25919,8639,43198),(25931,8643,43218),(25933,8644,43221),(25939,8646,43231),(25943,8647,43238),(25951,8650,43251),(25969,8656,43281),(25981,8660,43301),(25997,8665,43328),(25999,8666,43331),(26003,8667,43338),(26017,8672,43361),(26021,8673,43368),(26029,8676,43381)]
def b52 := pairs a52
theorem v52 : good b52 := good_pairs (by decide +kernel)
def a53 : List Data := [(26041,8680,43401),(26053,8684,43421),(26083,8694,43471),(26099,8699,43498),(26107,8702,43511),(26111,8703,43518),(26113,8704,43521),(26119,8706,43531),(26141,8713,43568),(26153,8717,43588),(26161,8720,43601),(26171,8723,43618),(26177,8725,43628),(26183,8727,43638),(26189,8729,43648),(26203,8734,43671),(26209,8736,43681),(26227,8742,43711),(26237,8745,43728),(26249,8749,43748),(26251,8750,43751),(26261,8753,43768),(26263,8754,43771),(26267,8755,43778),(26293,8764,43821),(26297,8765,43828),(26309,8769,43848),(26317,8772,43861),(26321,8773,43868),(26339,8779,43898),(26347,8782,43911),(26357,8785,43928),(26371,8790,43951),(26387,8795,43978),(26393,8797,43988),(26399,8799,43998),(26407,8802,44011),(26417,8805,44028),(26423,8807,44038),(26431,8810,44051),(26437,8812,44061),(26449,8816,44081),(26459,8819,44098),(26479,8826,44131),(26489,8829,44148),(26497,8832,44161),(26501,8833,44168),(26513,8837,44188),(26539,8846,44231),(26557,8852,44261),(26561,8853,44268),(26573,8857,44288),(26591,8863,44318),(26597,8865,44328)]
def b53 := pairs a53
theorem v53 : good b53 := good_pairs (by decide +kernel)
def a54 : List Data := [(26627,8875,44378),(26633,8877,44388),(26641,8880,44401),(26647,8882,44411),(26669,8889,44448),(26681,8893,44468),(26683,8894,44471),(26687,8895,44478),(26693,8897,44488),(26699,8899,44498),(26701,8900,44501),(26711,8903,44518),(26713,8904,44521),(26717,8905,44528),(26723,8907,44538),(26729,8909,44548),(26731,8910,44551),(26737,8912,44561),(26759,8919,44598),(26777,8925,44628),(26783,8927,44638),(26801,8933,44668),(26813,8937,44688),(26821,8940,44701),(26833,8944,44721),(26839,8946,44731),(26849,8949,44748),(26861,8953,44768),(26863,8954,44771),(26879,8959,44798),(26881,8960,44801),(26891,8963,44818),(26893,8964,44821),(26903,8967,44838),(26921,8973,44868),(26927,8975,44878),(26947,8982,44911),(26951,8983,44918),(26953,8984,44921),(26959,8986,44931),(26981,8993,44968),(26987,8995,44978),(26993,8997,44988),(27011,9003,45018),(27017,9005,45028),(27031,9010,45051),(27043,9014,45071),(27059,9019,45098),(27061,9020,45101),(27067,9022,45111),(27073,9024,45121),(27077,9025,45128),(27091,9030,45151),(27103,9034,45171)]
def b54 := pairs a54
theorem v54 : good b54 := good_pairs (by decide +kernel)
def a55 : List Data := [(27107,9035,45178),(27109,9036,45181),(27127,9042,45211),(27143,9047,45238),(27179,9059,45298),(27191,9063,45318),(27197,9065,45328),(27211,9070,45351),(27239,9079,45398),(27241,9080,45401),(27253,9084,45421),(27259,9086,45431),(27271,9090,45451),(27277,9092,45461),(27281,9093,45468),(27283,9094,45471),(27299,9099,45498),(27329,9109,45548),(27337,9112,45561),(27361,9120,45601),(27367,9122,45611),(27397,9132,45661),(27407,9135,45678),(27409,9136,45681),(27427,9142,45711),(27431,9143,45718),(27437,9145,45728),(27449,9149,45748),(27457,9152,45761),(27479,9159,45798),(27481,9160,45801),(27487,9162,45811),(27509,9169,45848),(27527,9175,45878),(27529,9176,45881),(27539,9179,45898),(27541,9180,45901),(27551,9183,45918),(27581,9193,45968),(27583,9194,45971),(27611,9203,46018),(27617,9205,46028),(27631,9210,46051),(27647,9215,46078),(27653,9217,46088),(27673,9224,46121),(27689,9229,46148),(27691,9230,46151),(27697,9232,46161),(27701,9233,46168),(27733,9244,46221),(27737,9245,46228),(27739,9246,46231),(27743,9247,46238)]
def b55 := pairs a55
theorem v55 : good b55 := good_pairs (by decide +kernel)
def a56 : List Data := [(27749,9249,46248),(27751,9250,46251),(27763,9254,46271),(27767,9255,46278),(27773,9257,46288),(27779,9259,46298),(27791,9263,46318),(27793,9264,46321),(27799,9266,46331),(27803,9267,46338),(27809,9269,46348),(27817,9272,46361),(27823,9274,46371),(27827,9275,46378),(27847,9282,46411),(27851,9283,46418),(27883,9294,46471),(27893,9297,46488),(27901,9300,46501),(27917,9305,46528),(27919,9306,46531),(27941,9313,46568),(27943,9314,46571),(27947,9315,46578),(27953,9317,46588),(27961,9320,46601),(27967,9322,46611),(27983,9327,46638),(27997,9332,46661),(28001,9333,46668),(28019,9339,46698),(28027,9342,46711),(28031,9343,46718),(28051,9350,46751),(28057,9352,46761),(28069,9356,46781),(28081,9360,46801),(28087,9362,46811),(28097,9365,46828),(28099,9366,46831),(28109,9369,46848),(28111,9370,46851),(28123,9374,46871),(28151,9383,46918),(28163,9387,46938),(28181,9393,46968),(28183,9394,46971),(28201,9400,47001),(28211,9403,47018),(28219,9406,47031),(28229,9409,47048),(28277,9425,47128),(28279,9426,47131),(28283,9427,47138)]
def b56 := pairs a56
theorem v56 : good b56 := good_pairs (by decide +kernel)
def a57 : List Data := [(28289,9429,47148),(28297,9432,47161),(28307,9435,47178),(28309,9436,47181),(28319,9439,47198),(28349,9449,47248),(28351,9450,47251),(28387,9462,47311),(28393,9464,47321),(28403,9467,47338),(28409,9469,47348),(28411,9470,47351),(28429,9476,47381),(28433,9477,47388),(28439,9479,47398),(28447,9482,47411),(28463,9487,47438),(28477,9492,47461),(28493,9497,47488),(28499,9499,47498),(28513,9504,47521),(28517,9505,47528),(28537,9512,47561),(28541,9513,47568),(28547,9515,47578),(28549,9516,47581),(28559,9519,47598),(28571,9523,47618),(28573,9524,47621),(28579,9526,47631),(28591,9530,47651),(28597,9532,47661),(28603,9534,47671),(28607,9535,47678),(28619,9539,47698),(28621,9540,47701),(28627,9542,47711),(28631,9543,47718),(28643,9547,47738),(28649,9549,47748),(28657,9552,47761),(28661,9553,47768),(28663,9554,47771),(28669,9556,47781),(28687,9562,47811),(28697,9565,47828),(28703,9567,47838),(28711,9570,47851),(28723,9574,47871),(28729,9576,47881),(28751,9583,47918),(28753,9584,47921),(28759,9586,47931),(28771,9590,47951)]
def b57 := pairs a57
theorem v57 : good b57 := good_pairs (by decide +kernel)
def a58 : List Data := [(28789,9596,47981),(28793,9597,47988),(28807,9602,48011),(28813,9604,48021),(28817,9605,48028),(28837,9612,48061),(28843,9614,48071),(28859,9619,48098),(28867,9622,48111),(28871,9623,48118),(28879,9626,48131),(28901,9633,48168),(28909,9636,48181),(28921,9640,48201),(28927,9642,48211),(28933,9644,48221),(28949,9649,48248),(28961,9653,48268),(28979,9659,48298),(29009,9669,48348),(29017,9672,48361),(29021,9673,48368),(29023,9674,48371),(29027,9675,48378),(29033,9677,48388),(29059,9686,48431),(29063,9687,48438),(29077,9692,48461),(29101,9700,48501),(29123,9707,48538),(29129,9709,48548),(29131,9710,48551),(29137,9712,48561),(29147,9715,48578),(29153,9717,48588),(29167,9722,48611),(29173,9724,48621),(29179,9726,48631),(29191,9730,48651),(29201,9733,48668),(29207,9735,48678),(29209,9736,48681),(29221,9740,48701),(29231,9743,48718),(29243,9747,48738),(29251,9750,48751),(29269,9756,48781),(29287,9762,48811),(29297,9765,48828),(29303,9767,48838),(29311,9770,48851),(29327,9775,48878),(29333,9777,48888),(29339,9779,48898)]
def b58 := pairs a58
theorem v58 : good b58 := good_pairs (by decide +kernel)
def a59 : List Data := [(29347,9782,48911),(29363,9787,48938),(29383,9794,48971),(29387,9795,48978),(29389,9796,48981),(29399,9799,48998),(29401,9800,49001),(29411,9803,49018),(29423,9807,49038),(29429,9809,49048),(29437,9812,49061),(29443,9814,49071),(29453,9817,49088),(29473,9824,49121),(29483,9827,49138),(29501,9833,49168),(29527,9842,49211),(29531,9843,49218),(29537,9845,49228),(29567,9855,49278),(29569,9856,49281),(29573,9857,49288),(29581,9860,49301),(29587,9862,49311),(29599,9866,49331),(29611,9870,49351),(29629,9876,49381),(29633,9877,49388),(29641,9880,49401),(29663,9887,49438),(29669,9889,49448),(29671,9890,49451),(29683,9894,49471),(29717,9905,49528),(29723,9907,49538),(29741,9913,49568),(29753,9917,49588),(29759,9919,49598),(29761,9920,49601),(29789,9929,49648),(29803,9934,49671),(29819,9939,49698),(29833,9944,49721),(29837,9945,49728),(29851,9950,49751),(29863,9954,49771),(29867,9955,49778),(29873,9957,49788),(29879,9959,49798),(29881,9960,49801),(29917,9972,49861),(29921,9973,49868),(29927,9975,49878),(29947,9982,49911)]
def b59 := pairs a59
theorem v59 : good b59 := good_pairs (by decide +kernel)
def a60 : List Data := [(29959,9986,49931),(29983,9994,49971),(29989,9996,49981),(30011,10003,50018),(30013,10004,50021),(30029,10009,50048),(30047,10015,50078),(30059,10019,50098),(30071,10023,50118),(30089,10029,50148),(30091,10030,50151),(30097,10032,50161),(30103,10034,50171),(30109,10036,50181),(30113,10037,50188),(30119,10039,50198),(30133,10044,50221),(30137,10045,50228),(30139,10046,50231),(30161,10053,50268),(30169,10056,50281),(30181,10060,50301),(30187,10062,50311),(30197,10065,50328),(30203,10067,50338),(30211,10070,50351),(30223,10074,50371),(30241,10080,50401),(30253,10084,50421),(30259,10086,50431),(30269,10089,50448),(30271,10090,50451),(30293,10097,50488),(30307,10102,50511),(30313,10104,50521),(30319,10106,50531),(30323,10107,50538),(30341,10113,50568),(30347,10115,50578),(30367,10122,50611),(30389,10129,50648),(30391,10130,50651),(30403,10134,50671),(30427,10142,50711),(30431,10143,50718),(30449,10149,50748),(30467,10155,50778),(30469,10156,50781),(30491,10163,50818),(30493,10164,50821),(30497,10165,50828),(30509,10169,50848),(30517,10172,50861),(30529,10176,50881)]
def b60 := pairs a60
theorem v60 : good b60 := good_pairs (by decide +kernel)
def a61 : List Data := [(30539,10179,50898),(30553,10184,50921),(30557,10185,50928),(30559,10186,50931),(30577,10192,50961),(30593,10197,50988),(30631,10210,51051),(30637,10212,51061),(30643,10214,51071),(30649,10216,51081),(30661,10220,51101),(30671,10223,51118),(30677,10225,51128),(30689,10229,51148),(30697,10232,51161),(30703,10234,51171),(30707,10235,51178),(30713,10237,51188),(30727,10242,51211),(30757,10252,51261),(30763,10254,51271),(30773,10257,51288),(30781,10260,51301),(30803,10267,51338),(30809,10269,51348),(30817,10272,51361),(30829,10276,51381),(30839,10279,51398),(30841,10280,51401),(30851,10283,51418),(30853,10284,51421),(30859,10286,51431),(30869,10289,51448),(30871,10290,51451),(30881,10293,51468),(30893,10297,51488),(30911,10303,51518),(30931,10310,51551),(30937,10312,51561),(30941,10313,51568),(30949,10316,51581),(30971,10323,51618),(30977,10325,51628),(30983,10327,51638),(31013,10337,51688),(31019,10339,51698),(31033,10344,51721),(31039,10346,51731),(31051,10350,51751),(31063,10354,51771),(31069,10356,51781),(31079,10359,51798),(31081,10360,51801),(31091,10363,51818)]
def b61 := pairs a61
theorem v61 : good b61 := good_pairs (by decide +kernel)
def a62 : List Data := [(31121,10373,51868),(31123,10374,51871),(31139,10379,51898),(31147,10382,51911),(31151,10383,51918),(31153,10384,51921),(31159,10386,51931),(31177,10392,51961),(31181,10393,51968),(31183,10394,51971),(31189,10396,51981),(31193,10397,51988),(31219,10406,52031),(31223,10407,52038),(31231,10410,52051),(31237,10412,52061),(31247,10415,52078),(31249,10416,52081),(31253,10417,52088),(31259,10419,52098),(31267,10422,52111),(31271,10423,52118),(31277,10425,52128),(31307,10435,52178),(31319,10439,52198),(31321,10440,52201),(31327,10442,52211),(31333,10444,52221),(31337,10445,52228),(31357,10452,52261),(31379,10459,52298),(31387,10462,52311),(31391,10463,52318),(31393,10464,52321),(31397,10465,52328),(31469,10489,52448),(31477,10492,52461),(31481,10493,52468),(31489,10496,52481),(31511,10503,52518),(31513,10504,52521),(31517,10505,52528),(31531,10510,52551),(31541,10513,52568),(31543,10514,52571),(31547,10515,52578),(31567,10522,52611),(31573,10524,52621),(31583,10527,52638),(31601,10533,52668),(31607,10535,52678)]
def b62 := pairs a62
theorem v62 : good b62 := good_pairs (by decide +kernel)
def b0_63 := b0 ++ b1
theorem vb0_63 : good b0_63 := good_append v0 v1
def b2_63 := b2 ++ b3
theorem vb2_63 : good b2_63 := good_append v2 v3
def b4_63 := b4 ++ b5
theorem vb4_63 : good b4_63 := good_append v4 v5
def b6_63 := b6 ++ b7
theorem vb6_63 : good b6_63 := good_append v6 v7
def b8_63 := b8 ++ b9
theorem vb8_63 : good b8_63 := good_append v8 v9
def b10_63 := b10 ++ b11
theorem vb10_63 : good b10_63 := good_append v10 v11
def b12_63 := b12 ++ b13
theorem vb12_63 : good b12_63 := good_append v12 v13
def b14_63 := b14 ++ b15
theorem vb14_63 : good b14_63 := good_append v14 v15
def b16_63 := b16 ++ b17
theorem vb16_63 : good b16_63 := good_append v16 v17
def b18_63 := b18 ++ b19
theorem vb18_63 : good b18_63 := good_append v18 v19
def b20_63 := b20 ++ b21
theorem vb20_63 : good b20_63 := good_append v20 v21
def b22_63 := b22 ++ b23
theorem vb22_63 : good b22_63 := good_append v22 v23
def b24_63 := b24 ++ b25
theorem vb24_63 : good b24_63 := good_append v24 v25
def b26_63 := b26 ++ b27
theorem vb26_63 : good b26_63 := good_append v26 v27
def b28_63 := b28 ++ b29
theorem vb28_63 : good b28_63 := good_append v28 v29
def b30_63 := b30 ++ b31
theorem vb30_63 : good b30_63 := good_append v30 v31
def b32_63 := b32 ++ b33
theorem vb32_63 : good b32_63 := good_append v32 v33
def b34_63 := b34 ++ b35
theorem vb34_63 : good b34_63 := good_append v34 v35
def b36_63 := b36 ++ b37
theorem vb36_63 : good b36_63 := good_append v36 v37
def b38_63 := b38 ++ b39
theorem vb38_63 : good b38_63 := good_append v38 v39
def b40_63 := b40 ++ b41
theorem vb40_63 : good b40_63 := good_append v40 v41
def b42_63 := b42 ++ b43
theorem vb42_63 : good b42_63 := good_append v42 v43
def b44_63 := b44 ++ b45
theorem vb44_63 : good b44_63 := good_append v44 v45
def b46_63 := b46 ++ b47
theorem vb46_63 : good b46_63 := good_append v46 v47
def b48_63 := b48 ++ b49
theorem vb48_63 : good b48_63 := good_append v48 v49
def b50_63 := b50 ++ b51
theorem vb50_63 : good b50_63 := good_append v50 v51
def b52_63 := b52 ++ b53
theorem vb52_63 : good b52_63 := good_append v52 v53
def b54_63 := b54 ++ b55
theorem vb54_63 : good b54_63 := good_append v54 v55
def b56_63 := b56 ++ b57
theorem vb56_63 : good b56_63 := good_append v56 v57
def b58_63 := b58 ++ b59
theorem vb58_63 : good b58_63 := good_append v58 v59
def b60_63 := b60 ++ b61
theorem vb60_63 : good b60_63 := good_append v60 v61
def b0_63_32 := b0_63 ++ b2_63
theorem vb0_63_32 : good b0_63_32 := good_append vb0_63 vb2_63
def b4_63_32 := b4_63 ++ b6_63
theorem vb4_63_32 : good b4_63_32 := good_append vb4_63 vb6_63
def b8_63_32 := b8_63 ++ b10_63
theorem vb8_63_32 : good b8_63_32 := good_append vb8_63 vb10_63
def b12_63_32 := b12_63 ++ b14_63
theorem vb12_63_32 : good b12_63_32 := good_append vb12_63 vb14_63
def b16_63_32 := b16_63 ++ b18_63
theorem vb16_63_32 : good b16_63_32 := good_append vb16_63 vb18_63
def b20_63_32 := b20_63 ++ b22_63
theorem vb20_63_32 : good b20_63_32 := good_append vb20_63 vb22_63
def b24_63_32 := b24_63 ++ b26_63
theorem vb24_63_32 : good b24_63_32 := good_append vb24_63 vb26_63
def b28_63_32 := b28_63 ++ b30_63
theorem vb28_63_32 : good b28_63_32 := good_append vb28_63 vb30_63
def b32_63_32 := b32_63 ++ b34_63
theorem vb32_63_32 : good b32_63_32 := good_append vb32_63 vb34_63
def b36_63_32 := b36_63 ++ b38_63
theorem vb36_63_32 : good b36_63_32 := good_append vb36_63 vb38_63
def b40_63_32 := b40_63 ++ b42_63
theorem vb40_63_32 : good b40_63_32 := good_append vb40_63 vb42_63
def b44_63_32 := b44_63 ++ b46_63
theorem vb44_63_32 : good b44_63_32 := good_append vb44_63 vb46_63
def b48_63_32 := b48_63 ++ b50_63
theorem vb48_63_32 : good b48_63_32 := good_append vb48_63 vb50_63
def b52_63_32 := b52_63 ++ b54_63
theorem vb52_63_32 : good b52_63_32 := good_append vb52_63 vb54_63
def b56_63_32 := b56_63 ++ b58_63
theorem vb56_63_32 : good b56_63_32 := good_append vb56_63 vb58_63
def b60_63_32 := b60_63 ++ b62
theorem vb60_63_32 : good b60_63_32 := good_append vb60_63 v62
def b0_63_32_16 := b0_63_32 ++ b4_63_32
theorem vb0_63_32_16 : good b0_63_32_16 := good_append vb0_63_32 vb4_63_32
def b8_63_32_16 := b8_63_32 ++ b12_63_32
theorem vb8_63_32_16 : good b8_63_32_16 := good_append vb8_63_32 vb12_63_32
def b16_63_32_16 := b16_63_32 ++ b20_63_32
theorem vb16_63_32_16 : good b16_63_32_16 := good_append vb16_63_32 vb20_63_32
def b24_63_32_16 := b24_63_32 ++ b28_63_32
theorem vb24_63_32_16 : good b24_63_32_16 := good_append vb24_63_32 vb28_63_32
def b32_63_32_16 := b32_63_32 ++ b36_63_32
theorem vb32_63_32_16 : good b32_63_32_16 := good_append vb32_63_32 vb36_63_32
def b40_63_32_16 := b40_63_32 ++ b44_63_32
theorem vb40_63_32_16 : good b40_63_32_16 := good_append vb40_63_32 vb44_63_32
def b48_63_32_16 := b48_63_32 ++ b52_63_32
theorem vb48_63_32_16 : good b48_63_32_16 := good_append vb48_63_32 vb52_63_32
def b56_63_32_16 := b56_63_32 ++ b60_63_32
theorem vb56_63_32_16 : good b56_63_32_16 := good_append vb56_63_32 vb60_63_32
def b0_63_32_16_8 := b0_63_32_16 ++ b8_63_32_16
theorem vb0_63_32_16_8 : good b0_63_32_16_8 := good_append vb0_63_32_16 vb8_63_32_16
def b16_63_32_16_8 := b16_63_32_16 ++ b24_63_32_16
theorem vb16_63_32_16_8 : good b16_63_32_16_8 := good_append vb16_63_32_16 vb24_63_32_16
def b32_63_32_16_8 := b32_63_32_16 ++ b40_63_32_16
theorem vb32_63_32_16_8 : good b32_63_32_16_8 := good_append vb32_63_32_16 vb40_63_32_16
def b48_63_32_16_8 := b48_63_32_16 ++ b56_63_32_16
theorem vb48_63_32_16_8 : good b48_63_32_16_8 := good_append vb48_63_32_16 vb56_63_32_16
def b0_63_32_16_8_4 := b0_63_32_16_8 ++ b16_63_32_16_8
theorem vb0_63_32_16_8_4 : good b0_63_32_16_8_4 := good_append vb0_63_32_16_8 vb16_63_32_16_8
def b32_63_32_16_8_4 := b32_63_32_16_8 ++ b48_63_32_16_8
theorem vb32_63_32_16_8_4 : good b32_63_32_16_8_4 := good_append vb32_63_32_16_8 vb48_63_32_16_8
def b0_63_32_16_8_4_2 := b0_63_32_16_8_4 ++ b32_63_32_16_8_4
theorem vb0_63_32_16_8_4_2 : good b0_63_32_16_8_4_2 := good_append vb0_63_32_16_8_4 vb32_63_32_16_8_4
def table := b0_63_32_16_8_4_2
theorem table_good : good table := vb0_63_32_16_8_4_2
end PsiSixData
namespace PsiJoint
open PsiRegionCert PsiSixCert

def count (mask b a z : Nat) : Nat :=
  let lo := PsiSixWheel.below (a+1)
  let hi := PsiSixWheel.below (z+1)
  PsiPackedCount.pop4096Mod (PsiMacroCounts.clippedSlice mask (lo-2*b) (hi-lo))

def covered (b w a z : Nat) : Prop :=
  let lo := PsiSixWheel.below (a+1)
  let hi := PsiSixWheel.below (z+1)
  3 ≤ a ∧ 2*b ≤ lo ∧ hi ≤ 2*b+w ∧ hi-lo ≤ 4096

instance (b w a z : Nat) : Decidable (covered b w a z) := by
  unfold covered
  infer_instance

theorem count_upper {ts : List Pair} {b w a z : Nat} (ok : good ts) (hc : covered b w a z) :
    PsiPrimeGrid.primeCount a z ≤ count (PsiSixWheel.keep b w (select ts b)) b a z := by
  have hv := select_valid ok b
  obtain ⟨ha,hl,hh,hlen⟩ := hc
  exact (PsiSixWheel.count_upper ha hl hh hv.1 hv.2).trans
    (PsiMacroCounts.countSlice_le_pop4096Mod _ _ _ hlen)

def run (mask b w : Nat) (e extra : Nat → Nat) (finish : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, acc => decide (acc ≤ finish)
  | fuel+1, i, acc =>
    let a := e i
    let z := e (i+1)
    let next := acc + count mask b a z * PsiQuickLog.weight z
    decide (covered b w a z) &&
      (decide (z < 100000000) || PsiMacroScan.curveOK a (next + extra z)) &&
      run mask b w e extra finish fuel (i+1) next

theorem run_sound {ts : List Pair} {b w : Nat} (ok : good ts) (e extra : Nat → Nat)
    (mono : Monotone e) (cap : ∀ i, e i ≤ 1000000000) (curve : CurveBound extra)
    (finish fuel i acc : Nat)
    (h : run (PsiSixWheel.keep b w (select ts b)) b w e extra finish fuel i acc = true) :
    PsiMacroScan.Region (e i) (e (i+fuel)) acc finish := by
  induction fuel generalizing i acc with
  | zero =>
    simp only [run,decide_eq_true_eq] at h
    exact PsiMacroScan.Region.of_le _ _ _ h
  | succ n ih =>
    simp only [run,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hcover,hbound⟩,hrest⟩ := h
    have hnext := ih _ _ hrest
    rw [PsiQuickLog.weight_eq] at hbound hnext
    have one := PsiMacroScan.Region.step extra curve (e i) (e (i+1)) _ acc
      (mono (Nat.le_add_right i 1)) (cap _) (count_upper ok hcover)
      (hbound.imp_right fun hq => PsiMacroScan.curveOK_sound _ _ hq)
    have joined := one.join hnext
    rwa [show i+1+n = i+(n+1) by omega] at joined

structure Row where
  step : Nat
  stop : Nat
  fuel : Nat
  after : Nat

def leaf (extra : Nat → Nat) (ts : List Pair) (w s before : Nat) (r : Row) : Bool :=
  let b := 5*s
  let mask := PsiSixWheel.keep b w (select ts b)
  decide (s ≤ r.stop ∧ r.stop ≤ s+r.fuel*r.step) &&
    run mask b w (PsiMacroCounts.endpointLast s r.step r.stop) extra r.after r.fuel 0 before

theorem leaf_sound {extra : Nat → Nat} {ts : List Pair} {w s before : Nat} {r : Row}
    (ok : good ts) (h : leaf extra ts w s before r = true) : R extra s r.stop before r.after := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at h
  let e := PsiMacroCounts.endpointLast s r.step r.stop
  have mono : Monotone e := by
    intro a b hab
    dsimp [e,PsiMacroCounts.endpointLast]
    exact min_le_min_left _ (Nat.mul_le_mul_left _ (min_le_min_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _)))
  intro curve
  have hr := run_sound ok e extra mono (fun _ => min_le_left _ _) curve _ _ _ _ h.2
  simpa only [e,PsiMacroCounts.endpointLast,Nat.zero_mul,Nat.add_zero,Nat.zero_add,
    min_eq_right h.1.1,min_eq_left h.1.2] using hr

def check (extra : Nat → Nat) (ts : List Pair) (w finish final : Nat) :
    Nat → Nat → List Row → Bool
  | s, before, [] => decide (s = finish ∧ before = final)
  | s, before, r :: rs => leaf extra ts w s before r && check extra ts w finish final r.stop r.after rs

theorem sound (extra : Nat → Nat) (ts : List Pair) (w s before finish final : Nat)
    (rs : List Row) (ok : good ts) (h : check extra ts w finish final s before rs = true) :
    R extra s finish before final := by
  induction rs generalizing s before with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact fun _ => PsiMacroScan.Region.refl _ _
  | cons r rs ih =>
    simp only [check,Bool.and_eq_true] at h
    exact join (leaf_sound ok h.1) (ih _ _ h.2)

end PsiJoint


namespace PsiRegions
open PsiRegionCert PsiPowerCaps

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem batchPart0 : R extra 0 11337728 0 373955886274663562110 := by
  exact (join
    (join
    (join
    (join
    (join
    (join
    (first extra 41136216765501 (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2) 10 1 41136216765501 2 72648672946273
      [⟨1, 2, 1, 72648672946273⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2) 20 2 72648672946273 4 138865241369566
      [⟨1, 4, 2, 138865241369566⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 4) 40 4 138865241369566 8 266221990723618
      [⟨1, 8, 4, 266221990723618⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 6) 80 8 266221990723618 16 526300675158904
      [⟨1, 16, 8, 526300675158904⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 8) 160 16 526300675158904 32 1032597336754515
      [⟨1, 32, 16, 1032597336754515⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 12) 320 32 1032597336754515 64 2079179094345683
      [⟨2, 64, 16, 2079179094345683⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 16) 640 64 2079179094345683 128 4170530441151204
      [⟨3, 128, 22, 4170530441151204⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 21) 1280 128 4170530441151204 256 8362852628368135
      [⟨4, 256, 32, 8362852628368135⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 28) 2560 256 8362852628368135 512 16792041156988913
      [⟨6, 512, 43, 16792041156988913⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 38) 5120 512 16792041156988913 1024 33550603540319692
      [⟨9, 1024, 57, 33550603540319692⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 51) 10240 1024 33550603540319692 2048 67317338257130179
      [⟨13, 2048, 79, 67317338257130179⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 68) 20480 2048 67317338257130179 4096 134760752184599115
      [⟨18, 4096, 114, 134760752184599115⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 92) 40960 4096 134760752184599115 8192 269725302731409148
      [⟨26, 8192, 158, 269725302731409148⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 124) 81920 8192 269725302731409148 16384 539708410427479198
      [⟨37, 16384, 222, 539708410427479198⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 165) 163840 16384 539708410427479198 32768 1079529977365053517
      [⟨52, 32768, 316, 1079529977365053517⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 530) 327680 32768 1079529977365053517 491520 16208905408897327972
      [⟨74, 65536, 443, 2160605053294325759⟩, ⟨91, 98304, 361, 3240597378043096863⟩, ⟨105, 131072, 313, 4321775360891780691⟩, ⟨118, 163840, 278, 5402518743836935314⟩, ⟨129, 196608, 255, 6482067186875038486⟩, ⟨139, 229376, 236, 7563584689362662609⟩, ⟨149, 262144, 220, 8644370048244691862⟩, ⟨158, 294912, 208, 9725349547833172584⟩, ⟨167, 327680, 197, 10805903495095875511⟩, ⟨175, 360448, 188, 11886012975444815388⟩, ⟨183, 393216, 180, 12967258882473129853⟩, ⟨190, 425984, 173, 14049663437540916015⟩, ⟨197, 458752, 167, 15127743055084361786⟩, ⟨204, 491520, 161, 16208905408897327972⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 704) 327680 491520 16208905408897327972 950272 31340582812352999170
      [⟨211, 524288, 156, 17289119991599245360⟩, ⟨217, 557056, 152, 18369182693912060227⟩, ⟨224, 589824, 147, 19452670706415781979⟩, ⟨230, 622592, 143, 20533048468312644299⟩, ⟨236, 655360, 139, 21611886003032832825⟩, ⟨242, 688128, 136, 22692922675528675657⟩, ⟨248, 720896, 133, 23774036947454307377⟩, ⟨253, 753664, 130, 24854122803067848779⟩, ⟨259, 786432, 127, 25935215307079010389⟩, ⟨264, 819200, 125, 27017116762865234291⟩, ⟨269, 851968, 122, 28095625231300972323⟩, ⟨274, 884736, 120, 29177865346076349345⟩, ⟨279, 917504, 118, 30258256556626849447⟩, ⟨284, 950272, 116, 31340582812352999170⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 824) 327680 950272 31340582812352999170 1343488 44311097535747318632
      [⟨289, 983040, 114, 32419134610509387132⟩, ⟨294, 1015808, 112, 33502787939833735394⟩, ⟨299, 1048576, 110, 34582743183923307762⟩, ⟨303, 1081344, 109, 35663194227235510864⟩, ⟨308, 1114112, 107, 36746282550423413415⟩, ⟨312, 1146880, 106, 37822325322651707283⟩, ⟨317, 1179648, 104, 38902568495100279405⟩, ⟨321, 1212416, 103, 39984635776866002897⟩, ⟨325, 1245184, 101, 41063384187457960100⟩, ⟨330, 1277952, 100, 42146620977680940779⟩, ⟨334, 1310720, 99, 43229817008493203403⟩, ⟨338, 1343488, 97, 44311097535747318632⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 912) 327680 1343488 44311097535747318632 1703936 56198175221520149670
      [⟨342, 1376256, 96, 45391457330606972876⟩, ⟨346, 1409024, 95, 46470739302804865850⟩, ⟨350, 1441792, 94, 47550175092560460248⟩, ⟨354, 1474560, 93, 48629982126140853919⟩, ⟨358, 1507328, 92, 49711811372334047038⟩, ⟨362, 1540096, 91, 50795827727889566285⟩, ⟨366, 1572864, 90, 51876474523568907911⟩, ⟨370, 1605632, 89, 52954896535673642886⟩, ⟨373, 1638400, 88, 54033726909642977982⟩, ⟨377, 1671168, 87, 55118062053058384323⟩, ⟨381, 1703936, 87, 56198175221520149670⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 985) 327680 1703936 56198175221520149670 2031616 67006308588513931506
      [⟨384, 1736704, 86, 57280748565281814986⟩, ⟨388, 1769472, 85, 58360328275705217483⟩, ⟨392, 1802240, 84, 59439564056388196738⟩, ⟨395, 1835008, 83, 60518433761275532832⟩, ⟨399, 1867776, 83, 61599756843757557423⟩, ⟨402, 1900544, 82, 62682594896661858208⟩, ⟨406, 1933312, 81, 63761940034598331271⟩, ⟨409, 1966080, 81, 64844571286321274591⟩, ⟨409, 1998848, 81, 65923724429036501241⟩, ⟨409, 2031616, 81, 67006308588513931506⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1049) 327680 2031616 67006308588513931506 2359296 77813989991477965774
      [⟨409, 2064384, 81, 68084050230140918120⟩, ⟨409, 2097152, 81, 69165409731902647969⟩, ⟨409, 2129920, 81, 70247869388626879130⟩, ⟨409, 2162688, 81, 71325402272113472663⟩, ⟨409, 2195456, 81, 72406317096957990659⟩, ⟨409, 2228224, 81, 73490028843423386371⟩, ⟨409, 2260992, 81, 74572783003294975193⟩, ⟨409, 2293760, 81, 75652003849083619540⟩, ⟨409, 2326528, 81, 76735236746405771337⟩, ⟨409, 2359296, 81, 77813989991477965774⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1107) 327680 2359296 77813989991477965774 2654208 87539273726071082648
      [⟨409, 2392064, 81, 78895838887734325242⟩, ⟨409, 2424832, 81, 79977910404858668373⟩, ⟨409, 2457600, 81, 81059416336577602842⟩, ⟨409, 2490368, 81, 82136856411837445867⟩, ⟨409, 2523136, 81, 83219724513254418818⟩, ⟨409, 2555904, 81, 84298997018159379680⟩, ⟨409, 2588672, 81, 85378932589052946192⟩, ⟨409, 2621440, 81, 86458501753459152185⟩, ⟨409, 2654208, 81, 87539273726071082648⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1161) 327680 2654208 87539273726071082648 2949120 97267841552235133308
      [⟨409, 2686976, 81, 88619538949433385781⟩, ⟨409, 2719744, 81, 89704492233835330422⟩, ⟨409, 2752512, 81, 90784132534592096968⟩, ⟨409, 2785280, 81, 91864477666430088770⟩, ⟨409, 2818048, 81, 92945620500939014104⟩, ⟨409, 2850816, 81, 94025285020891120830⟩, ⟨409, 2883584, 81, 95105186592344678079⟩, ⟨409, 2916352, 81, 96184653493348438514⟩, ⟨409, 2949120, 81, 97267841552235133308⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1208) 327680 2949120 97267841552235133308 3211264 105913074171865139535
      [⟨409, 2981888, 81, 98347904113489468451⟩, ⟨409, 3014656, 81, 99427145661581855768⟩, ⟨409, 3047424, 81, 100509223140970236520⟩, ⟨409, 3080192, 81, 101588709578820074533⟩, ⟨409, 3112960, 81, 102669205674909038912⟩, ⟨409, 3145728, 81, 103749252036573776660⟩, ⟨409, 3178496, 81, 104832576794041966346⟩, ⟨409, 3211264, 81, 105913074171865139535⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1250) 327680 3211264 105913074171865139535 3473408 114562423010012594685
      [⟨409, 3244032, 81, 106993787377990418053⟩, ⟨409, 3276800, 81, 108076145874746875826⟩, ⟨409, 3309568, 81, 109153485965354285076⟩, ⟨261, 3342336, 126, 110236305587786701519⟩, ⟨261, 3375104, 126, 111316480450721306107⟩, ⟨261, 3407872, 126, 112398116006399702650⟩, ⟨208, 3440640, 158, 113479807180654537631⟩, ⟨208, 3473408, 158, 114562423010012594685⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1288) 327680 3473408 114562423010012594685 3735552 123210424937088706610
      [⟨166, 3506176, 198, 115643682727446347150⟩, ⟨166, 3538944, 198, 116722666080037975641⟩, ⟨208, 3571712, 158, 117803511692122836722⟩, ⟨166, 3604480, 198, 118885685966385068708⟩, ⟨84, 3637248, 391, 119969083132056392305⟩, ⟨16, 3670016, 2048, 121054718061765304714⟩, ⟨16, 3702784, 2048, 122131713094149705770⟩, ⟨105, 3735552, 313, 123210424937088706610⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1324) 327680 3735552 123210424937088706610 3964928 130772271314866874749
      [⟨105, 3768320, 313, 124291827803594486762⟩, ⟨84, 3801088, 391, 125370372571169291930⟩, ⟨208, 3833856, 158, 126449766951108171581⟩, ⟨208, 3866624, 158, 127531128498207467981⟩, ⟨208, 3899392, 158, 128612840148997068242⟩, ⟨208, 3932160, 158, 129693815919127057319⟩, ⟨208, 3964928, 158, 130772271314866874749⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1355) 327680 3964928 130772271314866874749 4194304 138338216476620694929
      [⟨327, 3997696, 101, 131851903119467956486⟩, ⟨261, 4030464, 126, 132930147402737599346⟩, ⟨327, 4063232, 101, 134012138229499420254⟩, ⟨327, 4096000, 101, 135092980837472143746⟩, ⟨327, 4128768, 101, 136174226282518836300⟩, ⟨261, 4161536, 126, 137256320631745314364⟩, ⟨261, 4194304, 126, 138338216476620694929⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1387) 327680 4194304 138338216476620694929 4423680 145905060097172443124
      [⟨261, 4227072, 126, 139420750045983773729⟩, ⟨208, 4259840, 158, 140500080737564615137⟩, ⟨261, 4292608, 126, 141583490324654411015⟩, ⟨166, 4325376, 198, 142667013622767088864⟩, ⟨166, 4358144, 198, 143744073982339214886⟩, ⟨166, 4390912, 198, 144827959102545275233⟩, ⟨166, 4423680, 198, 145905060097172443124⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1414) 327680 4423680 145905060097172443124 4653056 153467761724236555269
      [⟨208, 4456448, 158, 146984603282302452924⟩, ⟨261, 4489216, 126, 148065024127005517900⟩, ⟨208, 4521984, 158, 149145680012402022091⟩, ⟨261, 4554752, 126, 150228341383124948273⟩, ⟨261, 4587520, 126, 151310573944229670365⟩, ⟨261, 4620288, 126, 152386253253627740068⟩, ⟨327, 4653056, 101, 153467761724236555269⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1446) 327680 4653056 153467761724236555269 4882432 161037018263066819372
      [⟨327, 4685824, 101, 154547860912085793708⟩, ⟨327, 4718592, 101, 155627042883269363935⟩, ⟨327, 4751360, 101, 156710979088247796261⟩, ⟨261, 4784128, 126, 157795230686983062876⟩, ⟨166, 4816896, 198, 158877460453838150086⟩, ⟨208, 4849664, 158, 159954792767404695904⟩, ⟨208, 4882432, 158, 161037018263066819372⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1476) 327680 4882432 161037018263066819372 5111808 168598037191704271114
      [⟨208, 4915200, 158, 162118575423724999230⟩, ⟨208, 4947968, 158, 163199667993121987642⟩, ⟨208, 4980736, 158, 164279816937870156138⟩, ⟨261, 5013504, 126, 165359536599476582666⟩, ⟨261, 5046272, 126, 166438740905298995368⟩, ⟨327, 5079040, 101, 167516391232506988478⟩, ⟨409, 5111808, 81, 168598037191704271114⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1506) 327680 5111808 168598037191704271114 5308416 175083249508001202171
      [⟨327, 5144576, 101, 169679345743155062295⟩, ⟨327, 5177344, 101, 170760895375357427189⟩, ⟨327, 5210112, 101, 171843306014958314674⟩, ⟨327, 5242880, 101, 172924251526023940327⟩, ⟨327, 5275648, 101, 174004019114442977758⟩, ⟨327, 5308416, 101, 175083249508001202171⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))))
    (join
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1529) 327680 5308416 175083249508001202171 5505024 181569453718636405463
      [⟨409, 5341184, 81, 176165283756179426797⟩, ⟨327, 5373952, 101, 177248375195940775531⟩, ⟨327, 5406720, 101, 178325249250205040673⟩, ⟨409, 5439488, 81, 179405171118613646842⟩, ⟨261, 5472256, 126, 180489698986433499955⟩, ⟨327, 5505024, 101, 181569453718636405463⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1554) 327680 5505024 181569453718636405463 5701632 188057587818134608891
      [⟨409, 5537792, 81, 182646781142119311978⟩, ⟨409, 5570560, 81, 183730252503796485116⟩, ⟨327, 5603328, 101, 184811769806307337217⟩, ⟨327, 5636096, 101, 185893600427786045655⟩, ⟨261, 5668864, 126, 186976054186932452136⟩, ⟨261, 5701632, 126, 188057587818134608891⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1577) 327680 5701632 188057587818134608891 5898240 194545930193535328950
      [⟨208, 5734400, 158, 189139928438774735601⟩, ⟨208, 5767168, 158, 190220530890378238378⟩, ⟨208, 5799936, 158, 191302353967126073029⟩, ⟨208, 5832704, 158, 192381390234160874396⟩, ⟨208, 5865472, 158, 193464127128439817895⟩, ⟨208, 5898240, 158, 194545930193535328950⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1599) 327680 5898240 194545930193535328950 6094848 201025601062683256106
      [⟨166, 5931008, 198, 195628488080434459153⟩, ⟨84, 5963776, 391, 196710504014569253001⟩, ⟨53, 5996544, 619, 197794212261702241628⟩, ⟨67, 6029312, 490, 198871187647129791816⟩, ⟨166, 6062080, 198, 199950604280157141853⟩, ⟨208, 6094848, 158, 201025601062683256106⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1623) 327680 6094848 201025601062683256106 6291456 207514768267217837363
      [⟨327, 6127616, 101, 202107722423634863492⟩, ⟨208, 6160384, 158, 203193035276955392717⟩, ⟨166, 6193152, 198, 204273271332406907297⟩, ⟨166, 6225920, 198, 205354163568967020772⟩, ⟨132, 6258688, 249, 206435500897150936301⟩, ⟨166, 6291456, 198, 207514768267217837363⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1646) 327680 6291456 207514768267217837363 6488064 213998342598721477573
      [⟨166, 6324224, 198, 208595566934904432695⟩, ⟨166, 6356992, 198, 209677267348244613459⟩, ⟨208, 6389760, 158, 210752593238641194032⟩, ⟨327, 6422528, 101, 211834605726735039962⟩, ⟨327, 6455296, 101, 212916571858761513214⟩, ⟨261, 6488064, 126, 213998342598721477573⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1665) 327680 6488064 213998342598721477573 6684672 220479137325524613777
      [⟨208, 6520832, 158, 215080126437878632327⟩, ⟨261, 6553600, 126, 216158710416133076957⟩, ⟨327, 6586368, 101, 217237598041832009744⟩, ⟨409, 6619136, 81, 218316893659318619520⟩, ⟨409, 6651904, 81, 219397813338516701353⟩, ⟨327, 6684672, 101, 220479137325524613777⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1681) 327680 6684672 220479137325524613777 6881280 226964171302624633479
      [⟨409, 6717440, 81, 221559057031560755512⟩, ⟨409, 6750208, 81, 222640324616606821760⟩, ⟨409, 6782976, 81, 223721614634875697481⟩, ⟨409, 6815744, 81, 224802167881215430199⟩, ⟨409, 6848512, 81, 225884276098424824492⟩, ⟨409, 6881280, 81, 226964171302624633479⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1706) 327680 6881280 226964171302624633479 7077888 233449641304108244285
      [⟨409, 6914048, 81, 228045892990556773331⟩, ⟨327, 6946816, 101, 229125165074103570496⟩, ⟨409, 6979584, 81, 230206178156345377929⟩, ⟨327, 7012352, 101, 231289604573739826028⟩, ⟨409, 7045120, 81, 232368765122358964356⟩, ⟨327, 7077888, 101, 233449641304108244285⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1729) 327680 7077888 233449641304108244285 7274496 239934538534661058996
      [⟨409, 7110656, 81, 234530251870991669615⟩, ⟨409, 7143424, 81, 235608823471437478623⟩, ⟨409, 7176192, 81, 236693200853204677009⟩, ⟨327, 7208960, 101, 237774607779590713380⟩, ⟨409, 7241728, 81, 238852641228170204280⟩, ⟨409, 7274496, 81, 239934538534661058996⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1746) 327680 7274496 239934538534661058996 7438336 245336826806370877192
      [⟨409, 7307264, 81, 241013459236643310703⟩, ⟨409, 7340032, 81, 242092800662348619086⟩, ⟨409, 7372800, 81, 243172139599227825400⟩, ⟨409, 7405568, 81, 244254643915386542168⟩, ⟨409, 7438336, 81, 245336826806370877192⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1762) 327680 7438336 245336826806370877192 7602176 250737709847674789127
      [⟨327, 7471104, 101, 246419087821023639928⟩, ⟨327, 7503872, 101, 247501532599082729622⟩, ⟨409, 7536640, 81, 248579973152384441912⟩, ⟨409, 7569408, 81, 249661618579772396886⟩, ⟨409, 7602176, 81, 250737709847674789127⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1779) 327680 7602176 250737709847674789127 7766016 256147379041541639252
      [⟨409, 7634944, 81, 251822782538372944908⟩, ⟨409, 7667712, 81, 252903398511571667931⟩, ⟨409, 7700480, 81, 253985312702851020135⟩, ⟨409, 7733248, 81, 255066936337374955684⟩, ⟨409, 7766016, 81, 256147379041541639252⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1799) 327680 7766016 256147379041541639252 7929856 261552743499186176635
      [⟨409, 7798784, 81, 257221193920788470876⟩, ⟨409, 7831552, 81, 258304354999850431034⟩, ⟨409, 7864320, 81, 259385673744659358270⟩, ⟨409, 7897088, 81, 260468201553143088884⟩, ⟨409, 7929856, 81, 261552743499186176635⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1815) 327680 7929856 261552743499186176635 8093696 266955319710782137171
      [⟨327, 7962624, 101, 262636457019721328509⟩, ⟨327, 7995392, 101, 263715565389245114665⟩, ⟨208, 8028160, 158, 264801649861629131155⟩, ⟨208, 8060928, 158, 265879347639487212859⟩, ⟨327, 8093696, 101, 266955319710782137171⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1834) 327680 8093696 266955319710782137171 8257536 272361145138337107784
      [⟨409, 8126464, 81, 268035891326976876785⟩, ⟨409, 8159232, 81, 269118982500561533318⟩, ⟨261, 8192000, 126, 270202127794361743904⟩, ⟨327, 8224768, 101, 271282842546288960850⟩, ⟨327, 8257536, 101, 272361145138337107784⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1850) 327680 8257536 272361145138337107784 8421376 277768121526157026258
      [⟨327, 8290304, 101, 273445747730309421959⟩, ⟨261, 8323072, 126, 274525087333871666254⟩, ⟨327, 8355840, 101, 275605199572454142368⟩, ⟨261, 8388608, 126, 276689443700338243762⟩, ⟨261, 8421376, 126, 277768121526157026258⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1863) 327680 8421376 277768121526157026258 8585216 283172898986993091870
      [⟨327, 8454144, 101, 278849080092052426868⟩, ⟨327, 8486912, 101, 279929765715643356434⟩, ⟨261, 8519680, 126, 281011496576040996320⟩, ⟨261, 8552448, 126, 282089056693599728142⟩, ⟨327, 8585216, 101, 283172898986993091870⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1881) 327680 8585216 283172898986993091870 8749056 288580811870083316552
      [⟨261, 8617984, 126, 284253036125204197148⟩, ⟨327, 8650752, 101, 285335366503603825839⟩, ⟨261, 8683520, 126, 286413221392084412035⟩, ⟨261, 8716288, 126, 287497231217381161221⟩, ⟨208, 8749056, 158, 288580811870083316552⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1894) 327680 8749056 288580811870083316552 8912896 293979064233485767188
      [⟨166, 8781824, 198, 289659591933452602720⟩, ⟨261, 8814592, 126, 290738175268544027782⟩, ⟨261, 8847360, 126, 291820974635469019471⟩, ⟨208, 8880128, 158, 292901868342987028318⟩, ⟨261, 8912896, 126, 293979064233485767188⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1910) 327680 8912896 293979064233485767188 9076736 299378100245654512776
      [⟨327, 8945664, 101, 295059280745161413401⟩, ⟨261, 8978432, 126, 296144033287224446622⟩, ⟨261, 9011200, 126, 297219277848606477365⟩, ⟨409, 9043968, 81, 298296858777212264986⟩, ⟨409, 9076736, 81, 299378100245654512776⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1923) 327680 9076736 299378100245654512776 9240576 304786857846132945364
      [⟨409, 9109504, 81, 300458538784038905411⟩, ⟨409, 9142272, 81, 301543150792794556613⟩, ⟨409, 9175040, 81, 302624715268315085824⟩, ⟨327, 9207808, 101, 303706456880873537155⟩, ⟨327, 9240576, 101, 304786857846132945364⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1937) 327680 9240576 304786857846132945364 9404416 310193129617179523638
      [⟨261, 9273344, 126, 305869657254086858094⟩, ⟨327, 9306112, 101, 306947501114981108746⟩, ⟨327, 9338880, 101, 308031399620948343043⟩, ⟨327, 9371648, 101, 309112242532826835409⟩, ⟨261, 9404416, 126, 310193129617179523638⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1952) 327680 9404416 310193129617179523638 9568256 315590290008104656414
      [⟨327, 9437184, 101, 311273590122125240650⟩, ⟨327, 9469952, 101, 312353772649298570966⟩, ⟨327, 9502720, 101, 313431493084999014633⟩, ⟨409, 9535488, 81, 314512080924097364799⟩, ⟨409, 9568256, 81, 315590290008104656414⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1967) 327680 9568256 315590290008104656414 9732096 320997618730665548101
      [⟨409, 9601024, 81, 316673356946141119873⟩, ⟨409, 9633792, 81, 317755371655310879567⟩, ⟨409, 9666560, 81, 318837789543946360684⟩, ⟨409, 9699328, 81, 319915146431358440872⟩, ⟨409, 9732096, 81, 320997618730665548101⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 1981) 327680 9732096 320997618730665548101 9895936 326401942951109335686
      [⟨409, 9764864, 81, 322078691694861683904⟩, ⟨409, 9797632, 81, 323161022904125667311⟩, ⟨327, 9830400, 101, 324243260623278201883⟩, ⟨327, 9863168, 101, 325320386676930567852⟩, ⟨409, 9895936, 81, 326401942951109335686⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 1994) 327680 9895936 326401942951109335686 10059776 331807724331598427232
      [⟨409, 9928704, 81, 327482588839485913522⟩, ⟨409, 9961472, 81, 328562280161147379451⟩, ⟨409, 9994240, 81, 329644729047636701179⟩, ⟨409, 10027008, 81, 330726393824483233307⟩, ⟨409, 10059776, 81, 331807724331598427232⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2013) 327680 10059776 331807724331598427232 10223616 337211187538288167058
      [⟨409, 10092544, 81, 332888591208325231247⟩, ⟨409, 10125312, 81, 333965901360317377193⟩, ⟨409, 10158080, 81, 335048437432035295164⟩, ⟨409, 10190848, 81, 336129777272823509967⟩, ⟨409, 10223616, 81, 337211187538288167058⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2025) 327680 10223616 337211187538288167058 10387456 342617811236714304252
      [⟨409, 10256384, 81, 338293119061832010900⟩, ⟨261, 10289152, 126, 339377870587524558913⟩, ⟨261, 10321920, 126, 340458843670626829990⟩, ⟨261, 10354688, 126, 341539003312916573278⟩, ⟨261, 10387456, 126, 342617811236714304252⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2040) 327680 10387456 342617811236714304252 10551296 348023033405488457412
      [⟨327, 10420224, 101, 343701030071633794529⟩, ⟨261, 10452992, 126, 344781669619751152569⟩, ⟨261, 10485760, 126, 345863601052545244981⟩, ⟨327, 10518528, 101, 346942908592226319470⟩, ⟨327, 10551296, 101, 348023033405488457412⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2054) 327680 10551296 348023033405488457412 10715136 353422170396675978104
      [⟨327, 10584064, 101, 349101995053006187648⟩, ⟨327, 10616832, 101, 350182225024273130001⟩, ⟨409, 10649600, 81, 351261656973147162756⟩, ⟨409, 10682368, 81, 352341150865448975600⟩, ⟨409, 10715136, 81, 353422170396675978104⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2069) 327680 10715136 353422170396675978104 10878976 358827528798445598804
      [⟨409, 10747904, 81, 354501592746164751256⟩, ⟨409, 10780672, 81, 355581441374358273573⟩, ⟨409, 10813440, 81, 356661845157525229830⟩, ⟨409, 10846208, 81, 357746359911177984831⟩, ⟨409, 10878976, 81, 358827528798445598804⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2083) 327680 10878976 358827528798445598804 11042816 364227228904536051750
      [⟨409, 10911744, 81, 359907505713023767870⟩, ⟨409, 10944512, 81, 360989394309352500478⟩, ⟨409, 10977280, 81, 362066812210825487280⟩, ⟨409, 11010048, 81, 363148210855259924643⟩, ⟨409, 11042816, 81, 364227228904536051750⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2099) 327680 11042816 364227228904536051750 11206656 369633561140158823426
      [⟨409, 11075584, 81, 365307359127938691588⟩, ⟨409, 11108352, 81, 366391665440822929252⟩, ⟨409, 11141120, 81, 367469272685527184352⟩, ⟨409, 11173888, 81, 368554336205365219451⟩, ⟨409, 11206656, 81, 369633561140158823426⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2110) 327680 11206656 369633561140158823426 11337728 373955886274663562110
      [⟨409, 11239424, 81, 370713162761588415078⟩, ⟨409, 11272192, 81, 371791801750895327774⟩, ⟨409, 11304960, 81, 372874358013370281589⟩, ⟨409, 11337728, 81, 373955886274663562110⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem batchPart1 : R extra 11337728 19922944 373955886274663562110 657145464303815382290 := by
  exact (join
    (join
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2122) 327680 11337728 373955886274663562110 11468800 378280991841802105103
      [⟨409, 11370496, 81, 375037919000592574288⟩, ⟨409, 11403264, 81, 376120110526719918904⟩, ⟨409, 11436032, 81, 377198138673049947736⟩, ⟨409, 11468800, 81, 378280991841802105103⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2128) 327680 11468800 378280991841802105103 11599872 382603293965643031896
      [⟨409, 11501568, 81, 379363915934918130703⟩, ⟨409, 11534336, 81, 380444208681033579675⟩, ⟨409, 11567104, 81, 381525781659257184199⟩, ⟨409, 11599872, 81, 382603293965643031896⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2139) 327680 11599872 382603293965643031896 11730944 386924576374175270698
      [⟨409, 11632640, 81, 383680831267051226169⟩, ⟨409, 11665408, 81, 384766612302539460660⟩, ⟨409, 11698176, 81, 385846339650722269998⟩, ⟨409, 11730944, 81, 386924576374175270698⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2146) 327680 11730944 386924576374175270698 11862016 391251083339716082094
      [⟨409, 11763712, 81, 388008787187771413178⟩, ⟨409, 11796480, 81, 389088931393903674607⟩, ⟨409, 11829248, 81, 390169639097996614559⟩, ⟨409, 11862016, 81, 391251083339716082094⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2154) 327680 11862016 391251083339716082094 11993088 395572808069790329327
      [⟨409, 11894784, 81, 392333220691513285968⟩, ⟨409, 11927552, 81, 393411027082120957878⟩, ⟨409, 11960320, 81, 394491214363392219235⟩, ⟨409, 11993088, 81, 395572808069790329327⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2163) 327680 11993088 395572808069790329327 12124160 399893725550086140006
      [⟨409, 12025856, 81, 396648269840886888595⟩, ⟨409, 12058624, 81, 397731896674848913480⟩, ⟨409, 12091392, 81, 398811902548810328397⟩, ⟨409, 12124160, 81, 399893725550086140006⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2172) 327680 12124160 399893725550086140006 12255232 404221392094342125026
      [⟨409, 12156928, 81, 400972879094984384187⟩, ⟨409, 12189696, 81, 402056559308915047711⟩, ⟨409, 12222464, 81, 403138132368520863237⟩, ⟨409, 12255232, 81, 404221392094342125026⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2184) 327680 12255232 404221392094342125026 12386304 408536373659236292011
      [⟨409, 12288000, 81, 405299355264777299166⟩, ⟨409, 12320768, 81, 406377876249026964945⟩, ⟨409, 12353536, 81, 407457323501366030671⟩, ⟨409, 12386304, 81, 408536373659236292011⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2190) 327680 12386304 408536373659236292011 12517376 412865672267626197130
      [⟨409, 12419072, 81, 409616761698436532241⟩, ⟨409, 12451840, 81, 410698053963569388024⟩, ⟨409, 12484608, 81, 411781291950643711093⟩, ⟨409, 12517376, 81, 412865672267626197130⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2208) 327680 12517376 412865672267626197130 12648448 417195789402356945569
      [⟨409, 12550144, 81, 413946809702109965049⟩, ⟨409, 12582912, 81, 415029718398398848863⟩, ⟨327, 12615680, 101, 416117938229304533051⟩, ⟨327, 12648448, 101, 417195789402356945569⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2219) 327680 12648448 417195789402356945569 12779520 421524657626352733275
      [⟨261, 12681216, 126, 418281297405590461095⟩, ⟨261, 12713984, 126, 419363123829276633799⟩, ⟨261, 12746752, 126, 420442897005758262140⟩, ⟨261, 12779520, 126, 421524657626352733275⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2224) 327680 12779520 421524657626352733275 12910592 425843623918795582747
      [⟨261, 12812288, 126, 422603450837443182111⟩, ⟨327, 12845056, 101, 423683535815706714622⟩, ⟨327, 12877824, 101, 424761499315134253496⟩, ⟨409, 12910592, 81, 425843623918795582747⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2237) 327680 12910592 425843623918795582747 13041664 430164328458324447439
      [⟨327, 12943360, 101, 426926539427426883759⟩, ⟨327, 12976128, 101, 428007005879322133025⟩, ⟨327, 13008896, 101, 429083890868407330472⟩, ⟨409, 13041664, 81, 430164328458324447439⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2246) 327680 13041664 430164328458324447439 13172736 434489100612440283783
      [⟨409, 13074432, 81, 431247535660797871311⟩, ⟨327, 13107200, 101, 432326071066963750183⟩, ⟨409, 13139968, 81, 433407985590837910367⟩, ⟨409, 13172736, 81, 434489100612440283783⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2256) 327680 13172736 434489100612440283783 13303808 438808036102863856991
      [⟨409, 13205504, 81, 435567086278226615861⟩, ⟨409, 13238272, 81, 436646731104434424268⟩, ⟨409, 13271040, 81, 437730473337083643101⟩, ⟨409, 13303808, 81, 438808036102863856991⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2268) 327680 13303808 438808036102863856991 13434880 443133171308975767023
      [⟨409, 13336576, 81, 439893115332345162925⟩, ⟨409, 13369344, 81, 440971686283115576258⟩, ⟨409, 13402112, 81, 442052852306849743777⟩, ⟨409, 13434880, 81, 443133171308975767023⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2280) 327680 13434880 443133171308975767023 13565952 447458911642436006614
      [⟨409, 13467648, 81, 444215780251554481265⟩, ⟨409, 13500416, 81, 445295122841862445670⟩, ⟨409, 13533184, 81, 446379152386595006930⟩, ⟨409, 13565952, 81, 447458911642436006614⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2289) 327680 13565952 447458911642436006614 13697024 451780787645231723674
      [⟨409, 13598720, 81, 448539347311520963656⟩, ⟨409, 13631488, 81, 449618955237835502762⟩, ⟨409, 13664256, 81, 450698127123624054838⟩, ⟨409, 13697024, 81, 451780787645231723674⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2299) 327680 13697024 451780787645231723674 13828096 456105643605502698177
      [⟨409, 13729792, 81, 452861550436660110318⟩, ⟨409, 13762560, 81, 453940872942064426034⟩, ⟨409, 13795328, 81, 455023182583942685937⟩, ⟨409, 13828096, 81, 456105643605502698177⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2308) 327680 13828096 456105643605502698177 13959168 460427458580879406522
      [⟨409, 13860864, 81, 457185397398693714613⟩, ⟨409, 13893632, 81, 458267112915589175084⟩, ⟨409, 13926400, 81, 459349764397360190528⟩, ⟨409, 13959168, 81, 460427458580879406522⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2318) 327680 13959168 460427458580879406522 14090240 464747039550942388751
      [⟨409, 13991936, 81, 461505192798968210641⟩, ⟨409, 14024704, 81, 462585630513864511005⟩, ⟨409, 14057472, 81, 463665955031927843826⟩, ⟨409, 14090240, 81, 464747039550942388751⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2325) 327680 14090240 464747039550942388751 14221312 469076266493035877174
      [⟨409, 14123008, 81, 465829168006079200485⟩, ⟨409, 14155776, 81, 466914044121283839073⟩, ⟨409, 14188544, 81, 467996993163124953605⟩, ⟨409, 14221312, 81, 469076266493035877174⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2335) 327680 14221312 469076266493035877174 14352384 473397230958572803517
      [⟨409, 14254080, 81, 470154091809219993585⟩, ⟨409, 14286848, 81, 471238488314033872057⟩, ⟨409, 14319616, 81, 472316999786794634528⟩, ⟨409, 14352384, 81, 473397230958572803517⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2342) 327680 14352384 473397230958572803517 14483456 477719656553745675107
      [⟨409, 14385152, 81, 474477498718371536101⟩, ⟨409, 14417920, 81, 475557037685365758088⟩, ⟨409, 14450688, 81, 476634819531891355207⟩, ⟨409, 14483456, 81, 477719656553745675107⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2352) 327680 14483456 477719656553745675107 14614528 482040286483857547518
      [⟨409, 14516224, 81, 478797968246903333310⟩, ⟨409, 14548992, 81, 479880208243499610826⟩, ⟨409, 14581760, 81, 480959989490342312303⟩, ⟨409, 14614528, 81, 482040286483857547518⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2365) 327680 14614528 482040286483857547518 14745600 486369933049990270625
      [⟨409, 14647296, 81, 483120989461983482214⟩, ⟨409, 14680064, 81, 484201266958621637364⟩, ⟨409, 14712832, 81, 485286130170327899537⟩, ⟨409, 14745600, 81, 486369933049990270625⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2372) 327680 14745600 486369933049990270625 14876672 490691178472737190560
      [⟨409, 14778368, 81, 487451886729751047943⟩, ⟨327, 14811136, 101, 488530632997100446174⟩, ⟨409, 14843904, 81, 489610418796892049241⟩, ⟨409, 14876672, 81, 490691178472737190560⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2383) 327680 14876672 490691178472737190560 15007744 495014160386818420377
      [⟨409, 14909440, 81, 491771860463161929584⟩, ⟨409, 14942208, 81, 492855355656014200938⟩, ⟨409, 14974976, 81, 493934895976207797949⟩, ⟨409, 15007744, 81, 495014160386818420377⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2389) 327680 15007744 495014160386818420377 15138816 499337810815594710762
      [⟨409, 15040512, 81, 496095668413503907910⟩, ⟨409, 15073280, 81, 497178061545964987017⟩, ⟨409, 15106048, 81, 498257899408001749765⟩, ⟨409, 15138816, 81, 499337810815594710762⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2401) 327680 15138816 499337810815594710762 15269888 503662198936391846461
      [⟨409, 15171584, 81, 500417751802040768478⟩, ⟨409, 15204352, 81, 501502413159248550546⟩, ⟨327, 15237120, 101, 502585810412453994479⟩, ⟨409, 15269888, 81, 503662198936391846461⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2409) 327680 15269888 503662198936391846461 15400960 507984019656157537238
      [⟨409, 15302656, 81, 504742233657905899826⟩, ⟨409, 15335424, 81, 505823305358616087754⟩, ⟨409, 15368192, 81, 506902913859253447975⟩, ⟨409, 15400960, 81, 507984019656157537238⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2420) 327680 15400960 507984019656157537238 15532032 512310887363082233666
      [⟨409, 15433728, 81, 509067741661107209916⟩, ⟨409, 15466496, 81, 510150460038199018942⟩, ⟨409, 15499264, 81, 511228312441219745264⟩, ⟨409, 15532032, 81, 512310887363082233666⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2431) 327680 15532032 512310887363082233666 15663104 516633152349050884106
      [⟨409, 15564800, 81, 513393050016129203558⟩, ⟨327, 15597568, 101, 514476687622676586379⟩, ⟨327, 15630336, 101, 515556663576928881126⟩, ⟨327, 15663104, 101, 516633152349050884106⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2440) 327680 15663104 516633152349050884106 15794176 520954681775381919582
      [⟨409, 15695872, 81, 517716670212222719134⟩, ⟨409, 15728640, 81, 518797929956355467844⟩, ⟨327, 15761408, 101, 519876183771184566703⟩, ⟨409, 15794176, 81, 520954681775381919582⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))))
    (join
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2449) 327680 15794176 520954681775381919582 15925248 525279524976164671765
      [⟨409, 15826944, 81, 522032830467733107417⟩, ⟨409, 15859712, 81, 523113265858060860957⟩, ⟨409, 15892480, 81, 524195328813778480133⟩, ⟨409, 15925248, 81, 525279524976164671765⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2458) 327680 15925248 525279524976164671765 16056320 529608059719293755625
      [⟨409, 15958016, 81, 526362755926699263922⟩, ⟨327, 15990784, 101, 527446625578501654832⟩, ⟨261, 16023552, 126, 528526452020444733995⟩, ⟨327, 16056320, 101, 529608059719293755625⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2466) 327680 16056320 529608059719293755625 16187392 533930843571210473241
      [⟨327, 16089088, 101, 530687117865598501350⟩, ⟨327, 16121856, 101, 531768660351440813083⟩, ⟨327, 16154624, 101, 532851390250401745703⟩, ⟨327, 16187392, 101, 533930843571210473241⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2478) 327680 16187392 533930843571210473241 16318464 538253266306381370058
      [⟨327, 16220160, 101, 535012187423021825169⟩, ⟨327, 16252928, 101, 536091309064267154934⟩, ⟨327, 16285696, 101, 537171309222631411553⟩, ⟨409, 16318464, 81, 538253266306381370058⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2487) 327680 16318464 538253266306381370058 16449536 542574079240682639085
      [⟨327, 16351232, 101, 539333263521286722002⟩, ⟨327, 16384000, 101, 540416097355898816445⟩, ⟨327, 16416768, 101, 541493648053120458555⟩, ⟨409, 16449536, 81, 542574079240682639085⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2496) 327680 16449536 542574079240682639085 16580608 546904405165523701283
      [⟨327, 16482304, 101, 543657215046674629647⟩, ⟨327, 16515072, 101, 544740238443236880275⟩, ⟨261, 16547840, 126, 545820749213947740807⟩, ⟨261, 16580608, 126, 546904405165523701283⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2503) 327680 16580608 546904405165523701283 16711680 551222302707409813276
      [⟨261, 16613376, 126, 547983610216640083070⟩, ⟨261, 16646144, 126, 549063405988918012624⟩, ⟨327, 16678912, 101, 550143836614450575857⟩, ⟨327, 16711680, 101, 551222302707409813276⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2511) 327680 16711680 551222302707409813276 16842752 555535392937475988490
      [⟨409, 16744448, 81, 552299266646754462120⟩, ⟨409, 16777216, 81, 553377393149156444741⟩, ⟨409, 16809984, 81, 554459458211596162137⟩, ⟨409, 16842752, 81, 555535392937475988490⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2519) 327680 16842752 555535392937475988490 16973824 559859194262909796195
      [⟨409, 16875520, 81, 556618219300061370503⟩, ⟨409, 16908288, 81, 557697536220312332548⟩, ⟨409, 16941056, 81, 558778434338939981630⟩, ⟨409, 16973824, 81, 559859194262909796195⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2529) 327680 16973824 559859194262909796195 17104896 564177099585302335753
      [⟨409, 17006592, 81, 560937787518679089474⟩, ⟨409, 17039360, 81, 562013375856260460742⟩, ⟨409, 17072128, 81, 563097887089231238469⟩, ⟨409, 17104896, 81, 564177099585302335753⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2539) 327680 17104896 564177099585302335753 17235968 568498574220006423517
      [⟨409, 17137664, 81, 565255554994498425080⟩, ⟨409, 17170432, 81, 566332348844949512115⟩, ⟨409, 17203200, 81, 567412774179494308182⟩, ⟨409, 17235968, 81, 568498574220006423517⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2548) 327680 17235968 568498574220006423517 17367040 572822921119990290587
      [⟨409, 17268736, 81, 569581852056867279342⟩, ⟨409, 17301504, 81, 570663312767113483941⟩, ⟨409, 17334272, 81, 571745537529375945466⟩, ⟨409, 17367040, 81, 572822921119990290587⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2555) 327680 17367040 572822921119990290587 17498112 577145893111257540907
      [⟨409, 17399808, 81, 573904157876917508586⟩, ⟨409, 17432576, 81, 574983575849845157324⟩, ⟨409, 17465344, 81, 576066185012607473908⟩, ⟨409, 17498112, 81, 577145893111257540907⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2562) 327680 17498112 577145893111257540907 17629184 581471869392548617519
      [⟨409, 17530880, 81, 578224642078110147467⟩, ⟨409, 17563648, 81, 579309166164406813156⟩, ⟨409, 17596416, 81, 580391693341538925669⟩, ⟨409, 17629184, 81, 581471869392548617519⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2576) 327680 17629184 581471869392548617519 17760256 585795227976382817704
      [⟨409, 17661952, 81, 582554022749966493688⟩, ⟨409, 17694720, 81, 583632808067825782953⟩, ⟨409, 17727488, 81, 584712223065450843016⟩, ⟨409, 17760256, 81, 585795227976382817704⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2583) 327680 17760256 585795227976382817704 17891328 590122849010112059300
      [⟨409, 17793024, 81, 586875636830972053436⟩, ⟨409, 17825792, 81, 587956100565575580156⟩, ⟨409, 17858560, 81, 589038939074800368638⟩, ⟨409, 17891328, 81, 590122849010112059300⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2591) 327680 17891328 590122849010112059300 18022400 594446941238312258472
      [⟨409, 17924096, 81, 591201973124619550105⟩, ⟨409, 17956864, 81, 592284135195379754685⟩, ⟨409, 17989632, 81, 593367147262861536911⟩, ⟨409, 18022400, 81, 594446941238312258472⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2600) 327680 18022400 594446941238312258472 18153472 598760899234094530323
      [⟨409, 18055168, 81, 595525130144202381140⟩, ⟨409, 18087936, 81, 596603902832607069764⟩, ⟨409, 18120704, 81, 597682352556917234355⟩, ⟨409, 18153472, 81, 598760899234094530323⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2606) 327680 18153472 598760899234094530323 18284544 603088373673307868159
      [⟨409, 18186240, 81, 599842749832552757514⟩, ⟨409, 18219008, 81, 600923038243358736313⟩, ⟨409, 18251776, 81, 602007361170068718438⟩, ⟨409, 18284544, 81, 603088373673307868159⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2611) 327680 18284544 603088373673307868159 18415616 607418076005420254684
      [⟨409, 18317312, 81, 604169106295656444598⟩, ⟨409, 18350080, 81, 605253519719611754354⟩, ⟨409, 18382848, 81, 606336192550243447270⟩, ⟨409, 18415616, 81, 607418076005420254684⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2621) 327680 18415616 607418076005420254684 18546688 611741870893785712610
      [⟨409, 18448384, 81, 608502954651314397215⟩, ⟨409, 18481152, 81, 609582107228381348412⟩, ⟨409, 18513920, 81, 610660823590544680022⟩, ⟨409, 18546688, 81, 611741870893785712610⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2629) 327680 18546688 611741870893785712610 18644992 614981750057295955521
      [⟨409, 18579456, 81, 612822636654663333386⟩, ⟨409, 18612224, 81, 613903829250884290254⟩, ⟨409, 18644992, 81, 614981750057295955521⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2635) 327680 18644992 614981750057295955521 18743296 618226265344916419072
      [⟨409, 18677760, 81, 616063530073238592176⟩, ⟨409, 18710528, 81, 617142945703384042542⟩, ⟨409, 18743296, 81, 618226265344916419072⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2643) 327680 18743296 618226265344916419072 18841600 621468567871427844844
      [⟨409, 18776064, 81, 619307109120540211617⟩, ⟨409, 18808832, 81, 620387182412161130010⟩, ⟨409, 18841600, 81, 621468567871427844844⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2650) 327680 18841600 621468567871427844844 18939904 624710491310902692055
      [⟨409, 18874368, 81, 622547963641450560842⟩, ⟨409, 18907136, 81, 623628272307107068150⟩, ⟨409, 18939904, 81, 624710491310902692055⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2656) 327680 18939904 624710491310902692055 19038208 627950478360705584060
      [⟨409, 18972672, 81, 625792005230450833450⟩, ⟨409, 19005440, 81, 626870530614256552547⟩, ⟨409, 19038208, 81, 627950478360705584060⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2662) 327680 19038208 627950478360705584060 19136512 631194465991640023890
      [⟨409, 19070976, 81, 629029609278317207812⟩, ⟨409, 19103744, 81, 630113155709699453451⟩, ⟨409, 19136512, 81, 631194465991640023890⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2669) 327680 19136512 631194465991640023890 19234816 634437417210373706994
      [⟨409, 19169280, 81, 632274604147070221161⟩, ⟨409, 19202048, 81, 633354700707064637414⟩, ⟨409, 19234816, 81, 634437417210373706994⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2677) 327680 19234816 634437417210373706994 19333120 637680391435485237389
      [⟨409, 19267584, 81, 635515943947806152377⟩, ⟨409, 19300352, 81, 636595626386499948865⟩, ⟨409, 19333120, 81, 637680391435485237389⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2686) 327680 19333120 637680391435485237389 19431424 640924760047199384188
      [⟨409, 19365888, 81, 638761143068917589851⟩, ⟨409, 19398656, 81, 639840543005085498579⟩, ⟨409, 19431424, 81, 640924760047199384188⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2692) 327680 19431424 640924760047199384188 19529728 644164903128877576019
      [⟨409, 19464192, 81, 642007048015092320309⟩, ⟨409, 19496960, 81, 643084166113515941722⟩, ⟨409, 19529728, 81, 644164903128877576019⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2697) 327680 19529728 644164903128877576019 19628032 647401347375927879514
      [⟨409, 19562496, 81, 645245685689892373843⟩, ⟨409, 19595264, 81, 646325225816531316816⟩, ⟨409, 19628032, 81, 647401347375927879514⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2699) 327680 19628032 647401347375927879514 19726336 650656825584962220493
      [⟨409, 19660800, 81, 648487727314256338585⟩, ⟨409, 19693568, 81, 649570421903334050913⟩, ⟨409, 19726336, 81, 650656825584962220493⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2705) 327680 19726336 650656825584962220493 19824640 653898403691182543714
      [⟨409, 19759104, 81, 651736233749562368921⟩, ⟨409, 19791872, 81, 652813020825165216303⟩, ⟨409, 19824640, 81, 653898403691182543714⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2712) 327680 19824640 653898403691182543714 19922944 657145464303815382290
      [⟨409, 19857408, 81, 654981209703297189129⟩, ⟨409, 19890176, 81, 656067014417410691756⟩, ⟨327, 19922944, 101, 657145464303815382290⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem batchPart2 : R extra 19922944 26705920 657145464303815382290 880873510672569777660 := by
  exact (join
    (join
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2716) 327680 19922944 657145464303815382290 20021248 660385651976401830483
      [⟨409, 19955712, 81, 658225157666466100904⟩, ⟨409, 19988480, 81, 659303427577359986100⟩, ⟨409, 20021248, 81, 660385651976401830483⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2722) 327680 20021248 660385651976401830483 20119552 663632250255696480929
      [⟨409, 20054016, 81, 661467919548818150261⟩, ⟨409, 20086784, 81, 662549185442488513925⟩, ⟨409, 20119552, 81, 663632250255696480929⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2726) 327680 20119552 663632250255696480929 20217856 666873984800798124316
      [⟨261, 20152320, 126, 664719581552061776090⟩, ⟨261, 20185088, 126, 665795261268409567881⟩, ⟨409, 20217856, 81, 666873984800798124316⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2731) 327680 20217856 666873984800798124316 20316160 670115276339705062356
      [⟨409, 20250624, 81, 667955085049355958113⟩, ⟨327, 20283392, 101, 669038162026002776666⟩, ⟨409, 20316160, 81, 670115276339705062356⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2735) 327680 20316160 670115276339705062356 20414464 673359034435833631215
      [⟨409, 20348928, 81, 671198392905009573161⟩, ⟨409, 20381696, 81, 672275745537145050769⟩, ⟨409, 20414464, 81, 673359034435833631215⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2741) 327680 20414464 673359034435833631215 20512768 676602785337925818035
      [⟨327, 20447232, 101, 674442787313827312498⟩, ⟨327, 20480000, 101, 675520707777219170452⟩, ⟨327, 20512768, 101, 676602785337925818035⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2747) 327680 20512768 676602785337925818035 20611072 679836622452142957268
      [⟨327, 20545536, 101, 677682055397400029366⟩, ⟨409, 20578304, 81, 678760987810302642139⟩, ⟨409, 20611072, 81, 679836622452142957268⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2753) 327680 20611072 679836622452142957268 20709376 683081617017966648175
      [⟨409, 20643840, 81, 680917304790101820903⟩, ⟨409, 20676608, 81, 681999629986561734498⟩, ⟨409, 20709376, 81, 683081617017966648175⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2759) 327680 20709376 683081617017966648175 20807680 686323342901120683628
      [⟨409, 20742144, 81, 684160972534039183738⟩, ⟨409, 20774912, 81, 685240545869691973046⟩, ⟨409, 20807680, 81, 686323342901120683628⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2764) 327680 20807680 686323342901120683628 20905984 689565223570405008633
      [⟨409, 20840448, 81, 687404041762918350396⟩, ⟨409, 20873216, 81, 688483354771729283883⟩, ⟨409, 20905984, 81, 689565223570405008633⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2768) 327680 20905984 689565223570405008633 21004288 692811888088853160841
      [⟨409, 20938752, 81, 690651185233094104597⟩, ⟨409, 20971520, 81, 691732397189832795179⟩, ⟨409, 21004288, 81, 692811888088853160841⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2774) 327680 21004288 692811888088853160841 21102592 696051348914357134763
      [⟨409, 21037056, 81, 693888989040205378278⟩, ⟨409, 21069824, 81, 694973413894464490812⟩, ⟨409, 21102592, 81, 696051348914357134763⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2780) 327680 21102592 696051348914357134763 21200896 699294897983202617166
      [⟨409, 21135360, 81, 697130926466379876964⟩, ⟨409, 21168128, 81, 698210809372003783831⟩, ⟨409, 21200896, 81, 699294897983202617166⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2786) 327680 21200896 699294897983202617166 21299200 702537226821747504249
      [⟨409, 21233664, 81, 700376572858882379106⟩, ⟨409, 21266432, 81, 701458240857968840620⟩, ⟨409, 21299200, 81, 702537226821747504249⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2791) 327680 21299200 702537226821747504249 21397504 705782278284347552010
      [⟨409, 21331968, 81, 703616539864221968228⟩, ⟨409, 21364736, 81, 704701129517271964883⟩, ⟨409, 21397504, 81, 705782278284347552010⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2798) 327680 21397504 705782278284347552010 21495808 709016468609246339166
      [⟨409, 21430272, 81, 706860877499418245910⟩, ⟨409, 21463040, 81, 707940249328438146890⟩, ⟨409, 21495808, 81, 709016468609246339166⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2803) 327680 21495808 709016468609246339166 21594112 712263633892606225315
      [⟨409, 21528576, 81, 710100552841614284729⟩, ⟨409, 21561344, 81, 711181729381111633268⟩, ⟨409, 21594112, 81, 712263633892606225315⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2808) 327680 21594112 712263633892606225315 21692416 715509944150806201722
      [⟨409, 21626880, 81, 713344303015386358064⟩, ⟨409, 21659648, 81, 714424896692401480844⟩, ⟨409, 21692416, 81, 715509944150806201722⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2812) 327680 21692416 715509944150806201722 21790720 718749883023297073457
      [⟨409, 21725184, 81, 716588467422940663615⟩, ⟨409, 21757952, 81, 717668811553573104722⟩, ⟨409, 21790720, 81, 718749883023297073457⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2820) 327680 21790720 718749883023297073457 21889024 721991747036358783357
      [⟨409, 21823488, 81, 719832931595485611405⟩, ⟨409, 21856256, 81, 720907221356499308651⟩, ⟨409, 21889024, 81, 721991747036358783357⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2827) 327680 21889024 721991747036358783357 21987328 725236851035568091248
      [⟨409, 21921792, 81, 723075392844646379855⟩, ⟨409, 21954560, 81, 724154697984403915869⟩, ⟨409, 21987328, 81, 725236851035568091248⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2831) 327680 21987328 725236851035568091248 22085632 728483629797808729657
      [⟨409, 22020096, 81, 726317922322454073586⟩, ⟨409, 22052864, 81, 727402355457944771105⟩, ⟨409, 22085632, 81, 728483629797808729657⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2837) 327680 22085632 728483629797808729657 22183936 731723325012589738568
      [⟨409, 22118400, 81, 729564290808448909821⟩, ⟨409, 22151168, 81, 730644963553878699822⟩, ⟨409, 22183936, 81, 731723325012589738568⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2843) 327680 22183936 731723325012589738568 22282240 734966541884298893997
      [⟨409, 22216704, 81, 732803328456097686264⟩, ⟨409, 22249472, 81, 733886672022299215504⟩, ⟨409, 22282240, 81, 734966541884298893997⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2847) 327680 22282240 734966541884298893997 22380544 738208117030448761495
      [⟨409, 22315008, 81, 736044590647407819468⟩, ⟨409, 22347776, 81, 737126985221797619897⟩, ⟨409, 22380544, 81, 738208117030448761495⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2854) 327680 22380544 738208117030448761495 22478848 741448269270711820452
      [⟨409, 22413312, 81, 739284879459356389405⟩, ⟨409, 22446080, 81, 740370927426400321131⟩, ⟨409, 22478848, 81, 741448269270711820452⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2861) 327680 22478848 741448269270711820452 22577152 744684781529973321039
      [⟨409, 22511616, 81, 742528303664815240843⟩, ⟨409, 22544384, 81, 743607051796219968638⟩, ⟨409, 22577152, 81, 744684781529973321039⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2864) 327680 22577152 744684781529973321039 22675456 747929164373718756533
      [⟨409, 22609920, 81, 745767551736358853952⟩, ⟨409, 22642688, 81, 746849035172675894440⟩, ⟨409, 22675456, 81, 747929164373718756533⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2870) 327680 22675456 747929164373718756533 22773760 751164599877966416779
      [⟨409, 22708224, 81, 749008498246719289328⟩, ⟨409, 22740992, 81, 750086611512516013639⟩, ⟨409, 22773760, 81, 751164599877966416779⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2877) 327680 22773760 751164599877966416779 22872064 754413561868403072303
      [⟨409, 22806528, 81, 752248569537626085831⟩, ⟨409, 22839296, 81, 753332951360498322311⟩, ⟨409, 22872064, 81, 754413561868403072303⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2882) 327680 22872064 754413561868403072303 22970368 757660033030013609470
      [⟨409, 22904832, 81, 755497760823896597650⟩, ⟨409, 22937600, 81, 756577695510520929135⟩, ⟨409, 22970368, 81, 757660033030013609470⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2888) 327680 22970368 757660033030013609470 23068672 760905799285715403539
      [⟨409, 23003136, 81, 758743945728833671791⟩, ⟨409, 23035904, 81, 759827419596552635201⟩, ⟨409, 23068672, 81, 760905799285715403539⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2894) 327680 23068672 760905799285715403539 23166976 764148642236945399721
      [⟨409, 23101440, 81, 761984164664172336789⟩, ⟨409, 23134208, 81, 763064082680044663915⟩, ⟨409, 23166976, 81, 764148642236945399721⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2900) 327680 23166976 764148642236945399721 23265280 767391466324618203192
      [⟨409, 23199744, 81, 765232739858836684034⟩, ⟨409, 23232512, 81, 766313979897268538915⟩, ⟨409, 23265280, 81, 767391466324618203192⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))))
    (join
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2905) 327680 23265280 767391466324618203192 23363584 770631067575257416279
      [⟨409, 23298048, 81, 768469027209116673494⟩, ⟨409, 23330816, 81, 769550961809855654928⟩, ⟨409, 23363584, 81, 770631067575257416279⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2910) 327680 23363584 770631067575257416279 23461888 773875884301190339603
      [⟨409, 23396352, 81, 771715346097077865152⟩, ⟨409, 23429120, 81, 772796026061030688108⟩, ⟨409, 23461888, 81, 773875884301190339603⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2914) 327680 23461888 773875884301190339603 23560192 777118971765588462664
      [⟨409, 23494656, 81, 774957541308759472155⟩, ⟨409, 23527424, 81, 776038622829257834038⟩, ⟨409, 23560192, 81, 777118971765588462664⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2919) 327680 23560192 777118971765588462664 23658496 780362588924295504277
      [⟨409, 23592960, 81, 778199371965510994815⟩, ⟨409, 23625728, 81, 779280652349654419440⟩, ⟨409, 23658496, 81, 780362588924295504277⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2925) 327680 23658496 780362588924295504277 23756800 783605388622322652908
      [⟨409, 23691264, 81, 781440811913604987486⟩, ⟨409, 23724032, 81, 782523433387918065857⟩, ⟨409, 23756800, 81, 783605388622322652908⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2934) 327680 23756800 783605388622322652908 23855104 786842726897236004587
      [⟨409, 23789568, 81, 784685310125577931110⟩, ⟨409, 23822336, 81, 785763937241870260917⟩, ⟨409, 23855104, 81, 786842726897236004587⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2938) 327680 23855104 786842726897236004587 23953408 790083029004379540956
      [⟨409, 23887872, 81, 787920871829933740648⟩, ⟨409, 23920640, 81, 789002564331749819574⟩, ⟨409, 23953408, 81, 790083029004379540956⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2944) 327680 23953408 790083029004379540956 24051712 793328041928137594264
      [⟨409, 23986176, 81, 791166369097874325823⟩, ⟨409, 24018944, 81, 792247696426106543896⟩, ⟨409, 24051712, 81, 793328041928137594264⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2950) 327680 24051712 793328041928137594264 24150016 796575252790646836580
      [⟨409, 24084480, 81, 794410253794176582420⟩, ⟨409, 24117248, 81, 795492896654923679884⟩, ⟨409, 24150016, 81, 796575252790646836580⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2956) 327680 24150016 796575252790646836580 24248320 799817234399230156848
      [⟨409, 24182784, 81, 797654024472020924505⟩, ⟨409, 24215552, 81, 798735200899486200094⟩, ⟨409, 24248320, 81, 799817234399230156848⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2961) 327680 24248320 799817234399230156848 24346624 803050749827607116937
      [⟨409, 24281088, 81, 800897185491673220229⟩, ⟨409, 24313856, 81, 801973752588325686580⟩, ⟨409, 24346624, 81, 803050749827607116937⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2968) 327680 24346624 803050749827607116937 24444928 806295498067395999169
      [⟨409, 24379392, 81, 804135582702970563856⟩, ⟨409, 24412160, 81, 805215011132129775848⟩, ⟨409, 24444928, 81, 806295498067395999169⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2973) 327680 24444928 806295498067395999169 24543232 809534914993558181839
      [⟨409, 24477696, 81, 807373631810573879801⟩, ⟨409, 24510464, 81, 808455068576361633769⟩, ⟨409, 24543232, 81, 809534914993558181839⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2975) 327680 24543232 809534914993558181839 24641536 812777100152268979180
      [⟨409, 24576000, 81, 810617234178694061642⟩, ⟨409, 24608768, 81, 811695784882998247204⟩, ⟨409, 24641536, 81, 812777100152268979180⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2980) 327680 24641536 812777100152268979180 24739840 816028743705051672673
      [⟨409, 24674304, 81, 813861112962746893246⟩, ⟨409, 24707072, 81, 814943332487860305144⟩, ⟨409, 24739840, 81, 816028743705051672673⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2986) 327680 24739840 816028743705051672673 24838144 819266982629876817732
      [⟨409, 24772608, 81, 817107442908145112964⟩, ⟨409, 24805376, 81, 818185381021935439638⟩, ⟨409, 24838144, 81, 819266982629876817732⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2989) 327680 24838144 819266982629876817732 24936448 822503265723662396988
      [⟨409, 24870912, 81, 820344925332486567450⟩, ⟨409, 24903680, 81, 821421814276652162313⟩, ⟨409, 24936448, 81, 822503265723662396988⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 2992) 327680 24936448 822503265723662396988 25034752 825741476261585279292
      [⟨409, 24969216, 81, 823580720130565511713⟩, ⟨409, 25001984, 81, 824662490347161888460⟩, ⟨409, 25034752, 81, 825741476261585279292⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 2999) 327680 25034752 825741476261585279292 25133056 828980128776775821763
      [⟨409, 25067520, 81, 826822778452165491642⟩, ⟨409, 25100288, 81, 827903587856837087250⟩, ⟨409, 25133056, 81, 828980128776775821763⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3003) 327680 25133056 828980128776775821763 25231360 832230729824882806423
      [⟨409, 25165824, 81, 830062379847313082769⟩, ⟨409, 25198592, 81, 831150588870858502731⟩, ⟨409, 25231360, 81, 832230729824882806423⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3008) 327680 25231360 832230729824882806423 25329664 835468731673767519995
      [⟨409, 25264128, 81, 833309208422681853391⟩, ⟨409, 25296896, 81, 834384338246803246279⟩, ⟨409, 25329664, 81, 835468731673767519995⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3012) 327680 25329664 835468731673767519995 25427968 838716050192706730316
      [⟨409, 25362432, 81, 836548247200442754399⟩, ⟨409, 25395200, 81, 837631158828789642183⟩, ⟨409, 25427968, 81, 838716050192706730316⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3015) 327680 25427968 838716050192706730316 25526272 841946800039961907925
      [⟨409, 25460736, 81, 839793656172941152080⟩, ⟨409, 25493504, 81, 840867956472915659671⟩, ⟨409, 25526272, 81, 841946800039961907925⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3020) 327680 25526272 841946800039961907925 25624576 845190372576758679205
      [⟨409, 25559040, 81, 843025126507166619772⟩, ⟨409, 25591808, 81, 844108626695796648635⟩, ⟨409, 25624576, 81, 845190372576758679205⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3030) 327680 25624576 845190372576758679205 25722880 848439210201220146772
      [⟨409, 25657344, 81, 846274615734397755774⟩, ⟨409, 25690112, 81, 847356766719216517846⟩, ⟨409, 25722880, 81, 848439210201220146772⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3038) 327680 25722880 848439210201220146772 25821184 851679360981420584608
      [⟨409, 25755648, 81, 849522598650484187623⟩, ⟨409, 25788416, 81, 850598515988693291011⟩, ⟨409, 25821184, 81, 851679360981420584608⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3041) 327680 25821184 851679360981420584608 25919488 854922162867264072208
      [⟨409, 25853952, 81, 852762095886089275220⟩, ⟨409, 25886720, 81, 853837808302350017131⟩, ⟨409, 25919488, 81, 854922162867264072208⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3045) 327680 25919488 854922162867264072208 26017792 858161603595150984035
      [⟨409, 25952256, 81, 856000911898241515340⟩, ⟨409, 25985024, 81, 857079997613590311708⟩, ⟨409, 26017792, 81, 858161603595150984035⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3052) 327680 26017792 858161603595150984035 26116096 861409724959875491824
      [⟨409, 26050560, 81, 859247238626106027868⟩, ⟨409, 26083328, 81, 860326591103117334530⟩, ⟨409, 26116096, 81, 861409724959875491824⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3057) 327680 26116096 861409724959875491824 26214400 864657903185646999144
      [⟨409, 26148864, 81, 862490448157597062515⟩, ⟨409, 26181632, 81, 863571980623609095563⟩, ⟨409, 26214400, 81, 864657903185646999144⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3062) 327680 26214400 864657903185646999144 26312704 867899468866737463489
      [⟨409, 26247168, 81, 865735896689022506750⟩, ⟨409, 26279936, 81, 866814699199431327043⟩, ⟨409, 26312704, 81, 867899468866737463489⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3067) 327680 26312704 867899468866737463489 26411008 871145161806207443858
      [⟨409, 26345472, 81, 868982862760661904021⟩, ⟨409, 26378240, 81, 870065060825577167815⟩, ⟨409, 26411008, 81, 871145161806207443858⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3071) 327680 26411008 871145161806207443858 26509312 874384910356624699208
      [⟨409, 26443776, 81, 872225080319191298767⟩, ⟨409, 26476544, 81, 873307700401273179511⟩, ⟨409, 26509312, 81, 874384910356624699208⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3075) 327680 26509312 874384910356624699208 26607616 877634530140823646722
      [⟨409, 26542080, 81, 875465970971402855449⟩, ⟨409, 26574848, 81, 876551265914367965290⟩, ⟨409, 26607616, 81, 877634530140823646722⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3080) 327680 26607616 877634530140823646722 26705920 880873510672569777660
      [⟨409, 26640384, 81, 878717115552452280876⟩, ⟨409, 26673152, 81, 879792711263709058863⟩, ⟨409, 26705920, 81, 880873510672569777660⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem batchPart3 : R extra 26705920 33333334 880873510672569777660 1099479305345209715903 := by
  exact (join
    (join
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3085) 327680 26705920 880873510672569777660 26804224 884112170834524733201
      [⟨409, 26738688, 81, 881955907543173546517⟩, ⟨409, 26771456, 81, 883031741296906761174⟩, ⟨409, 26804224, 81, 884112170834524733201⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3089) 327680 26804224 884112170834524733201 26902528 887365277313789527280
      [⟨409, 26836992, 81, 885199361145745818912⟩, ⟨409, 26869760, 81, 886282174313043945654⟩, ⟨409, 26902528, 81, 887365277313789527280⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3094) 327680 26902528 887365277313789527280 27000832 890606966202453049631
      [⟨409, 26935296, 81, 888445783739035142739⟩, ⟨409, 26968064, 81, 889524730530767306285⟩, ⟨409, 27000832, 81, 890606966202453049631⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3098) 327680 27000832 890606966202453049631 27099136 893846906864032671140
      [⟨409, 27033600, 81, 891690506480936630872⟩, ⟨409, 27066368, 81, 892767073315289195409⟩, ⟨409, 27099136, 81, 893846906864032671140⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3105) 327680 27099136 893846906864032671140 27197440 897092226277876053790
      [⟨409, 27131904, 81, 894925630960421717939⟩, ⟨409, 27164672, 81, 896008795215866890416⟩, ⟨409, 27197440, 81, 897092226277876053790⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3112) 327680 27197440 897092226277876053790 27295744 900336650357180640275
      [⟨409, 27230208, 81, 898174773288315635829⟩, ⟨409, 27262976, 81, 899256661658972517034⟩, ⟨409, 27295744, 81, 900336650357180640275⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3121) 327680 27295744 900336650357180640275 27394048 903576791903582967444
      [⟨409, 27328512, 81, 901415167656340856696⟩, ⟨409, 27361280, 81, 902496726893329045471⟩, ⟨409, 27394048, 81, 903576791903582967444⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3126) 327680 27394048 903576791903582967444 27492352 906815355267596204057
      [⟨409, 27426816, 81, 904656987625180534520⟩, ⟨409, 27459584, 81, 905739390544380830139⟩, ⟨409, 27492352, 81, 906815355267596204057⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3131) 327680 27492352 906815355267596204057 27590656 910059562421506417948
      [⟨409, 27525120, 81, 907898154829526490581⟩, ⟨409, 27557888, 81, 908979549777472838750⟩, ⟨409, 27590656, 81, 910059562421506417948⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3137) 327680 27590656 910059562421506417948 27688960 913304174776243751082
      [⟨409, 27623424, 81, 911140608412039199544⟩, ⟨409, 27656192, 81, 912221084553908778191⟩, ⟨409, 27688960, 81, 913304174776243751082⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3142) 327680 27688960 913304174776243751082 27787264 916546412467861464282
      [⟨409, 27721728, 81, 914381930218679337922⟩, ⟨409, 27754496, 81, 915462164112402441201⟩, ⟨409, 27787264, 81, 916546412467861464282⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3146) 327680 27787264 916546412467861464282 27885568 919787559160954979321
      [⟨409, 27820032, 81, 917627606184901759477⟩, ⟨409, 27852800, 81, 918708590788701445964⟩, ⟨409, 27885568, 81, 919787559160954979321⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3150) 327680 27885568 919787559160954979321 27983872 923031882600106301281
      [⟨409, 27918336, 81, 920867899437442737946⟩, ⟨409, 27951104, 81, 921955779187884576183⟩, ⟨409, 27983872, 81, 923031882600106301281⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3155) 327680 27983872 923031882600106301281 28082176 926275337242643210536
      [⟨409, 28016640, 81, 924115977666601099145⟩, ⟨409, 28049408, 81, 925190938176286919025⟩, ⟨409, 28082176, 81, 926275337242643210536⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3159) 327680 28082176 926275337242643210536 28180480 929518191471362354865
      [⟨409, 28114944, 81, 927362080357129455447⟩, ⟨409, 28147712, 81, 928440071485482442145⟩, ⟨409, 28180480, 81, 929518191471362354865⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3162) 327680 28180480 929518191471362354865 28278784 932755538784772679991
      [⟨409, 28213248, 81, 930600350306567119629⟩, ⟨409, 28246016, 81, 931676625758041391190⟩, ⟨409, 28278784, 81, 932755538784772679991⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3169) 327680 28278784 932755538784772679991 28377088 936003267174345108990
      [⟨409, 28311552, 81, 933841429749600143568⟩, ⟨409, 28344320, 81, 934922544109702266328⟩, ⟨409, 28377088, 81, 936003267174345108990⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3175) 327680 28377088 936003267174345108990 28475392 939247157109797833926
      [⟨409, 28409856, 81, 937082943074037449812⟩, ⟨409, 28442624, 81, 938161910788281240069⟩, ⟨409, 28475392, 81, 939247157109797833926⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3179) 327680 28475392 939247157109797833926 28573696 942486028063244051958
      [⟨409, 28508160, 81, 940327285891353362867⟩, ⟨409, 28540928, 81, 941408696123449839185⟩, ⟨409, 28573696, 81, 942486028063244051958⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3184) 327680 28573696 942486028063244051958 28672000 945726096558769647941
      [⟨409, 28606464, 81, 943569277848963787063⟩, ⟨409, 28639232, 81, 944647250032266945274⟩, ⟨409, 28672000, 81, 945726096558769647941⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3188) 327680 28672000 945726096558769647941 28770304 948965506683162795784
      [⟨409, 28704768, 81, 946804301824731447820⟩, ⟨409, 28737536, 81, 947884218272999341227⟩, ⟨409, 28770304, 81, 948965506683162795784⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3195) 327680 28770304 948965506683162795784 28868608 952208893403054220536
      [⟨409, 28803072, 81, 950044999754694143739⟩, ⟨409, 28835840, 81, 951129213269109149966⟩, ⟨409, 28868608, 81, 952208893403054220536⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3200) 327680 28868608 952208893403054220536 28966912 955455283672523012271
      [⟨409, 28901376, 81, 953289583616061578155⟩, ⟨409, 28934144, 81, 954374293393368425309⟩, ⟨409, 28966912, 81, 955455283672523012271⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3203) 327680 28966912 955455283672523012271 29065216 958695577672773825612
      [⟨409, 28999680, 81, 956536220222426043828⟩, ⟨409, 29032448, 81, 957618528750280274201⟩, ⟨409, 29065216, 81, 958695577672773825612⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3208) 327680 29065216 958695577672773825612 29163520 961942470876678392795
      [⟨409, 29097984, 81, 959777665323191944289⟩, ⟨409, 29130752, 81, 960859857372988055230⟩, ⟨409, 29163520, 81, 961942470876678392795⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3212) 327680 29163520 961942470876678392795 29261824 965175496443473068131
      [⟨409, 29196288, 81, 963019619447150669340⟩, ⟨409, 29229056, 81, 964097007853102180437⟩, ⟨409, 29261824, 81, 965175496443473068131⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3218) 327680 29261824 965175496443473068131 29360128 968415615717797362431
      [⟨409, 29294592, 81, 966258142049572335083⟩, ⟨409, 29327360, 81, 967340597347510060082⟩, ⟨409, 29360128, 81, 968415615717797362431⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3221) 327680 29360128 968415615717797362431 29458432 971659228818030938161
      [⟨409, 29392896, 81, 969498573393704624375⟩, ⟨409, 29425664, 81, 970581385923257667229⟩, ⟨409, 29458432, 81, 971659228818030938161⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3225) 327680 29458432 971659228818030938161 29556736 974899018558825669049
      [⟨409, 29491200, 81, 972741433450298386596⟩, ⟨409, 29523968, 81, 973816674561081578950⟩, ⟨409, 29556736, 81, 974899018558825669049⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3228) 327680 29556736 974899018558825669049 29655040 978140237254356171833
      [⟨409, 29589504, 81, 975979540530791051094⟩, ⟨409, 29622272, 81, 977062544586990264143⟩, ⟨409, 29655040, 81, 978140237254356171833⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3234) 327680 29655040 978140237254356171833 29753344 981379235822161200772
      [⟨409, 29687808, 81, 979223108349402933523⟩, ⟨409, 29720576, 81, 980298265474147457799⟩, ⟨409, 29753344, 81, 981379235822161200772⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3238) 327680 29753344 981379235822161200772 29851648 984623988362728492598
      [⟨409, 29786112, 81, 982465453248587990701⟩, ⟨409, 29818880, 81, 983545791190167471931⟩, ⟨409, 29851648, 81, 984623988362728492598⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3241) 327680 29851648 984623988362728492598 29949952 987864885404855539564
      [⟨409, 29884416, 81, 985703716157751440365⟩, ⟨409, 29917184, 81, 986781801403352722582⟩, ⟨409, 29949952, 81, 987864885404855539564⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3245) 327680 29949952 987864885404855539564 30048256 991108112238918136628
      [⟨409, 29982720, 81, 988943470567386399261⟩, ⟨409, 30015488, 81, 990024062533553001665⟩, ⟨409, 30048256, 81, 991108112238918136628⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))))
    (join
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3249) 327680 30048256 991108112238918136628 30146560 994348475365910508194
      [⟨409, 30081024, 81, 992185485666358336477⟩, ⟨409, 30113792, 81, 993266498539048188778⟩, ⟨409, 30146560, 81, 994348475365910508194⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3256) 327680 30146560 994348475365910508194 30244864 997592979337583148253
      [⟨409, 30179328, 81, 995425883507513141303⟩, ⟨409, 30212096, 81, 996506795009001669352⟩, ⟨409, 30244864, 81, 997592979337583148253⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3261) 327680 30244864 997592979337583148253 30343168 1000840988111790565228
      [⟨409, 30277632, 81, 998672348903911026705⟩, ⟨409, 30310400, 81, 999757513354255828677⟩, ⟨409, 30343168, 81, 1000840988111790565228⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3266) 327680 30343168 1000840988111790565228 30441472 1004087850712312051614
      [⟨409, 30375936, 81, 1001923408172651324920⟩, ⟨409, 30408704, 81, 1003007200485786711053⟩, ⟨409, 30441472, 81, 1004087850712312051614⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3270) 327680 30441472 1004087850712312051614 30539776 1007335857219516866509
      [⟨409, 30474240, 81, 1005169351490279937121⟩, ⟨409, 30507008, 81, 1006251589205231014124⟩, ⟨409, 30539776, 81, 1007335857219516866509⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3275) 327680 30539776 1007335857219516866509 30638080 1010574658557461096263
      [⟨409, 30572544, 81, 1008415779734589074935⟩, ⟨409, 30605312, 81, 1009490857050185641567⟩, ⟨409, 30638080, 81, 1010574658557461096263⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3279) 327680 30638080 1010574658557461096263 30736384 1013821588348401346463
      [⟨409, 30670848, 81, 1011658992802566393698⟩, ⟨409, 30703616, 81, 1012744222914021749545⟩, ⟨409, 30736384, 81, 1013821588348401346463⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3283) 327680 30736384 1013821588348401346463 30834688 1017060578001982275120
      [⟨409, 30769152, 81, 1014901301790353354893⟩, ⟨409, 30801920, 81, 1015979186993885669729⟩, ⟨409, 30834688, 81, 1017060578001982275120⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3286) 327680 30834688 1017060578001982275120 30932992 1020300249050965436459
      [⟨409, 30867456, 81, 1018142160885080090085⟩, ⟨409, 30900224, 81, 1019223595028949525534⟩, ⟨409, 30932992, 81, 1020300249050965436459⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3292) 327680 30932992 1020300249050965436459 31031296 1023538125970839948386
      [⟨409, 30965760, 81, 1021378592937402583626⟩, ⟨409, 30998528, 81, 1022456628936797002256⟩, ⟨409, 31031296, 81, 1023538125970839948386⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3298) 327680 31031296 1023538125970839948386 31129600 1026784515799993076401
      [⟨409, 31064064, 81, 1024618883539228495757⟩, ⟨409, 31096832, 81, 1025699764481698175346⟩, ⟨409, 31129600, 81, 1026784515799993076401⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3300) 327680 31129600 1026784515799993076401 31227904 1030027699732111060736
      [⟨409, 31162368, 81, 1027864825690935824245⟩, ⟨409, 31195136, 81, 1028948756323220431526⟩, ⟨409, 31227904, 81, 1030027699732111060736⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3304) 327680 31227904 1030027699732111060736 31326208 1033262655014631660682
      [⟨409, 31260672, 81, 1031106629852176131395⟩, ⟨409, 31293440, 81, 1032186477864460516075⟩, ⟨409, 31326208, 81, 1033262655014631660682⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3310) 327680 31326208 1033262655014631660682 31424512 1036506098801709005384
      [⟨409, 31358976, 81, 1034345702101110091745⟩, ⟨409, 31391744, 81, 1035427463510862104698⟩, ⟨409, 31424512, 81, 1036506098801709005384⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3313) 327680 31424512 1036506098801709005384 31522816 1039747943246461856311
      [⟨409, 31457280, 81, 1037584879380702517626⟩, ⟨409, 31490048, 81, 1038668099616163530412⟩, ⟨409, 31522816, 81, 1039747943246461856311⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3317) 327680 31522816 1039747943246461856311 31621120 1042994185660472206420
      [⟨409, 31555584, 81, 1040830295442694953131⟩, ⟨409, 31588352, 81, 1041912997510140719227⟩, ⟨409, 31621120, 81, 1042994185660472206420⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3323) 327680 31621120 1042994185660472206420 31719424 1046232779308109347588
      [⟨409, 31653888, 81, 1044075519002783804254⟩, ⟨409, 31686656, 81, 1045152315169268123754⟩, ⟨409, 31719424, 81, 1046232779308109347588⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))
    (join
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3330) 327680 31719424 1046232779308109347588 31817728 1049477223412735524813
      [⟨409, 31752192, 81, 1047312229028363125451⟩, ⟨409, 31784960, 81, 1048395938198572512507⟩, ⟨409, 31817728, 81, 1049477223412735524813⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3334) 327680 31817728 1049477223412735524813 31916032 1052722880001653933787
      [⟨409, 31850496, 81, 1050561154267326287139⟩, ⟨409, 31883264, 81, 1051636931394657160481⟩, ⟨409, 31916032, 81, 1052722880001653933787⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3338) 327680 31916032 1052722880001653933787 32014336 1055971817034619853345
      [⟨409, 31948800, 81, 1053803811873141285402⟩, ⟨409, 31981568, 81, 1054888253751403469219⟩, ⟨409, 32014336, 81, 1055971817034619853345⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3341) 327680 32014336 1055971817034619853345 32112640 1059213776600643218556
      [⟨409, 32047104, 81, 1057053546326414658423⟩, ⟨409, 32079872, 81, 1058130803300124938855⟩, ⟨409, 32112640, 81, 1059213776600643218556⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3347) 327680 32112640 1059213776600643218556 32210944 1062454850975970428551
      [⟨409, 32145408, 81, 1060296871624952553948⟩, ⟨409, 32178176, 81, 1061377176827675102181⟩, ⟨409, 32210944, 81, 1062454850975970428551⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3350) 327680 32210944 1062454850975970428551 32309248 1065700180305144015980
      [⟨409, 32243712, 81, 1063534579934722313471⟩, ⟨409, 32276480, 81, 1064617364906553598850⟩, ⟨409, 32309248, 81, 1065700180305144015980⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3356) 327680 32309248 1065700180305144015980 32407552 1068942255183936896938
      [⟨409, 32342016, 81, 1066780887334925586251⟩, ⟨409, 32374784, 81, 1067861669941298241962⟩, ⟨409, 32407552, 81, 1068942255183936896938⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3362) 327680 32407552 1068942255183936896938 32505856 1072182757511023520308
      [⟨409, 32440320, 81, 1070018501440061597466⟩, ⟨409, 32473088, 81, 1071101513329115024116⟩, ⟨409, 32505856, 81, 1072182757511023520308⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3370) 327680 32505856 1072182757511023520308 32604160 1075422527218972788453
      [⟨409, 32538624, 81, 1073258706132779874419⟩, ⟨409, 32571392, 81, 1074340988699251142243⟩, ⟨409, 32604160, 81, 1075422527218972788453⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))))
    (join
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3374) 327680 32604160 1075422527218972788453 32702464 1078660128090559597273
      [⟨409, 32636928, 81, 1076499588682411174571⟩, ⟨409, 32669696, 81, 1077580913462097383796⟩, ⟨409, 32702464, 81, 1078660128090559597273⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3378) 327680 32702464 1078660128090559597273 32800768 1081909240790842662873
      [⟨409, 32735232, 81, 1079739872937676013978⟩, ⟨409, 32768000, 81, 1080825156730853636949⟩, ⟨409, 32800768, 81, 1081909240790842662873⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3383) 327680 32800768 1081909240790842662873 32899072 1085152516362626829744
      [⟨409, 32833536, 81, 1082991214085851136936⟩, ⟨409, 32866304, 81, 1084071509065905480903⟩, ⟨409, 32899072, 81, 1085152516362626829744⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3383) 327680 32899072 1085152516362626829744 32997376 1088394551902848794836
      [⟨409, 32931840, 81, 1086233347911291543335⟩, ⟨409, 32964608, 81, 1087313935368089597256⟩, ⟨409, 32997376, 81, 1088394551902848794836⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))))
    (join
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3387) 327680 32997376 1088394551902848794836 33095680 1091637850902001727007
      [⟨409, 33030144, 81, 1089476359028349116430⟩, ⟨409, 33062912, 81, 1090557602920002037483⟩, ⟨409, 33095680, 81, 1091637850902001727007⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3394) 327680 33095680 1091637850902001727007 33193984 1094881546747080935055
      [⟨409, 33128448, 81, 1092717922649322892368⟩, ⟨409, 33161216, 81, 1093799435542012741499⟩, ⟨409, 33193984, 81, 1094881546747080935055⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3398) 327680 33193984 1094881546747080935055 33292288 1098131584388670491814
      [⟨409, 33226752, 81, 1095964256296830877610⟩, ⟨409, 33259520, 81, 1097044966967429018918⟩, ⟨409, 33292288, 81, 1098131584388670491814⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (join
    (PsiJoint.sound extra (PsiSixData.table.take 3399) 327680 33292288 1098131584388670491814 33325056 1099207453424057453332
      [⟨409, 33325056, 81, 1099207453424057453332⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel))
    (PsiJoint.sound extra (PsiSixData.table.take 3399) 82780 33325056 1099207453424057453332 33333334 1099479305345209715903
      [⟨409, 33333334, 21, 1099479305345209715903⟩] (PsiSixCert.good_take PsiSixData.table_good _) (by decide +kernel)))))))))

theorem full : R extra 0 33333334 0 1099479305345209715903 :=
(join
(join
batchPart0
batchPart1)
(join
batchPart2
batchPart3))

end PsiRegions

private theorem psiPreviouslyVerifiedBound : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  have h := PsiRegions.full PsiPowerResult.upper
  rw [show min 1000000000 (30*(0:ℕ)) = 0 by decide,
    show min 1000000000 (30*(33333334:ℕ)) = 1000000000 by decide] at h
  exact PsiMacroScan.target_of_region _ h

end GoldbachDirect8f8c825bd031d2338010acc5

theorem Conjectures.Cuts.Task8f8c825bd031d2338010acc5 : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hx hx'
  exact ⟨GoldbachDirect8f8c825bd031d2338010acc5.psiPreviouslyVerifiedBound x hx.le hx', le_trans (by positivity) hx.le⟩
