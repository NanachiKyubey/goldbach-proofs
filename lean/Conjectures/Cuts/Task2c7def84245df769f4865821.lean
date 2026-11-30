import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

-- Logarithm certificates adapted from Task85114118dc81d4060436fad7,
-- Apache-2.0 contributions credited there to Liang-Chengyuan.
open Filter
open scoped Topology
namespace MertensFiniteCorrection
open Finset

def scale : ℕ := 10 ^ 18

def roundedUp (u v : ℕ) : ℕ :=
  21 + ∑ i ∈ range 20,
    (2 * scale * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))

theorem log_le_roundedUp (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    Real.log ((u : ℝ) / (v : ℝ)) ≤ (roundedUp u v : ℝ) / (scale : ℝ) := by
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
  have huR := hvR.trans_le hvuR
  have huvR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
  have hpos : 0 < (u : ℝ) + (v : ℝ) := by positivity
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvuR) hpos.le
  have ht3 : t ≤ 1 / 3 := by
    apply (div_le_iff₀ hpos).2
    linarith only [huvR]
  have ht1 : t < 1 := ht3.trans_lt (by norm_num)
  have htRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    dsimp [t]
    field_simp
    ring
  have htail : 2 * (scale : ℝ) * (t ^ (41 : ℕ) / (1 - t ^ 2)) ≤ 1 := by
    have htSq : t ^ (2 : ℕ) ≤ (1 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ ht0 ht3 2
    have hden : (0 : ℝ) < 1 - (1 / 3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hden_le : 1 - (1 / 3 : ℝ) ^ (2 : ℕ) ≤ 1 - t ^ (2 : ℕ) := by linarith
    calc
      _ ≤ 2 * (scale : ℝ) * ((1 / 3 : ℝ) ^ (41 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) := by
        gcongr
      _ ≤ _ := by norm_num [scale]
  let term : ℕ → ℕ := fun i =>
    (2 * scale * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))
  have hround (i : ℕ) :
      2 * (scale : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ (term i : ℝ) + 1 := by
    let A : ℕ := 2 * scale * (u - v) ^ (2 * i + 1)
    let B : ℕ := (2 * i + 1) * (u + v) ^ (2 * i + 1)
    have hB : 0 < B := by dsimp [B]; positivity
    have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
    have hf : (A : ℝ) / (B : ℝ) ≤ (term i : ℝ) + 1 := by
      apply (div_le_iff₀ hBR).2
      have h := (Nat.lt_mul_div_succ A hB).le
      simpa [term, A, B, Nat.cast_mul, Nat.cast_add, mul_comm] using
        (show (A : ℝ) ≤ ((B * (A / B + 1) : ℕ) : ℝ) by exact_mod_cast h)
    have heq : 2 * (scale : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) =
        (A : ℝ) / (B : ℝ) := by
      dsimp [t, A, B]
      push_cast [Nat.cast_sub hvu]
      rw [div_pow]
      field_simp [hpos.ne']
    exact heq.le.trans hf
  have hsum : 2 * (scale : ℝ) * (∑ i ∈ range 20, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤
      (∑ i ∈ range 20, (term i : ℝ)) + 20 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ range 20, ((term i : ℝ) + 1) := sum_le_sum (fun i _ => hround i)
      _ = _ := by simp [sum_add_distrib]
  have hseries := Real.log_div_le_sum_range_add ht0 ht1 20
  rw [htRatio] at hseries
  have hscaled : Real.log ((u : ℝ) / (v : ℝ)) * (scale : ℝ) ≤
      2 * (scale : ℝ) * (∑ i ∈ range 20, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
        2 * (scale : ℝ) * (t ^ (41 : ℕ) / (1 - t ^ 2)) := by
    calc
      _ = (2 * (scale : ℝ)) * (1 / 2 * Real.log ((u : ℝ) / (v : ℝ))) := by ring
      _ ≤ _ := by
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] using hseries
  apply (le_div_iff₀ hscale).2
  change _ ≤ ((21 + ∑ i ∈ range 20, term i : ℕ) : ℝ)
  push_cast
  linarith only [hscaled, hsum, htail]


end MertensFiniteCorrection

namespace GammaCert
noncomputable def lower (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - (1/2)/n + (1/12)/(n:ℝ)^2 - (1/120)/(n:ℝ)^4

theorem log_step (x : ℝ) (hx : 0 < x) :
    Real.log ((x+1)/x) ≤ (1/2)/x + (1/2)/(x+1) +
      (1/12)*((1/(x+1))^2-(1/x)^2) - (1/120)*((1/(x+1))^4-(1/x)^4) := by
  let t : ℝ := 1/(2*x+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).2 (by linarith)
  have hid : (1+t)/(1-t) = (x+1)/x := by dsimp [t]; field_simp; ring
  have hU := Real.log_div_le_sum_range_add ht hs 4
  rw [hid] at hU
  have he : t^9/(1-t^2) = 1/((2*x+1)^7*(4*x*(x+1))) := by
    apply (div_eq_div_iff (by nlinarith : 1-t^2 ≠ 0) (by positivity)).2
    dsimp [t]
    field_simp
    ring
  norm_num [Finset.sum_range_succ] at hU
  rw [he] at hU
  apply le_trans (b := 2*(t+t^3/3+t^5/5+t^7/7+1/((2*x+1)^7*(4*x*(x+1))))) (by linarith only [hU])
  dsimp [t]
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

theorem lower_le (N : ℕ) (hN : 0 < N) : lower N ≤ Real.eulerMascheroniConstant := by
  have hL : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h := ((Real.tendsto_harmonic_sub_log.sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (1/12 : ℝ))).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4 |>.const_mul (1/120 : ℝ))
    simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
      mul_zero, add_zero, sub_zero] at h
    convert h using 1
    funext n
    simp [lower, div_eq_mul_inv]
  have step (n : ℕ) (hn : 0 < n) : lower n ≤ lower (n+1) := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := log_step (n : ℝ) hnR
    rw [Real.log_div (by positivity) hnR.ne'] at h
    simp only [lower, harmonic_succ]
    push_cast
    simp only [div_eq_mul_inv, one_mul, inv_pow] at h ⊢
    linarith only [h]
  apply ge_of_tendsto hL
  filter_upwards [eventually_ge_atTop N] with k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (step k (hN.trans_le hk))

private def truncSum : ℕ → ℕ
  | 0 => 0
  | n+1 => truncSum n + 10^18 / (n+1)

private lemma harmonic_rounded (n : ℕ) :
    (truncSum n : ℝ) ≤ (10^18 : ℝ) * (harmonic n : ℝ) ∧
    (10^18 : ℝ) * (harmonic n : ℝ) ≤ (truncSum n : ℝ) + n := by
  induction n with
  | zero => simp [truncSum, harmonic_zero]
  | succ n ih =>
    let q : ℕ := 10^18 / (n+1)
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hleft : (q : ℝ) ≤ (10^18 : ℝ) / (n+1) := by
      rw [le_div_iff₀ hn]
      exact_mod_cast Nat.div_mul_le_self (10^18) (n+1)
    have hright : (10^18 : ℝ) / (n+1) ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ hn]
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ (10^18) (Nat.succ_pos n)).le
    change (↑(truncSum n + q) : ℝ) ≤ _ ∧ _ ≤ (↑(truncSum n + q) : ℝ) + _
    simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one, mul_add, ← div_eq_mul_inv]
    constructor <;> linarith only [ih.1,ih.2,hleft,hright]



theorem gamma_bound : (0.5772156649014 : ℝ) ≤ Real.eulerMascheroniConstant := by
  have hA := lower_le 64 (by decide)
  have hP := (harmonic_rounded 64).1
  have ht : truncSum 64 = 4743890903705769006 := by decide +kernel
  rw [ht] at hP
  have hlog := MertensFiniteCorrection.log_le_roundedUp 2 1 (by decide) (by decide) (by decide)
  have hnum : MertensFiniteCorrection.roundedUp 2 1 ≤ 693147180559945330 := by decide +kernel
  have hnumR : (MertensFiniteCorrection.roundedUp 2 1 : ℝ) ≤ 693147180559945330 := by exact_mod_cast hnum
  have he : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    convert Real.log_pow (2:ℝ) 6 using 1
    norm_num
  norm_num only [lower, Nat.cast_ofNat] at hA hP
  norm_num [MertensFiniteCorrection.scale] at hlog
  rw [he] at hA
  linarith only [hA,hP,hlog,hnumR]
end GammaCert


namespace ZetaCert
private def scaledPrefix (scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => scaledPrefix scale n + scale / (n + 1)^3

private theorem scaledBounds (scale n : ℕ) :
    (scaledPrefix scale n : ℝ) ≤ scale * (∑ j ∈ Finset.range n, 1 / ((j + 1 : ℕ) : ℝ)^3) ∧
    scale * (∑ j ∈ Finset.range n, 1 / ((j + 1 : ℕ) : ℝ)^3) ≤ (scaledPrefix scale n : ℝ) + n := by
  induction n with
  | zero => simp [scaledPrefix]
  | succ n ih =>
    let k := (n + 1)^3
    have hk : 0 < k := by dsimp [k]; positivity
    have hl : ((scale / k : ℕ) : ℝ) ≤ (scale : ℝ) / k := Nat.cast_div_le
    have hu : (scale : ℝ) / k ≤ ((scale / k : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mpr
      exact_mod_cast (by simpa only [Nat.mul_comm k] using (Nat.lt_mul_div_succ scale hk).le :
        scale ≤ (scale / k + 1) * k)
    rw [Finset.sum_range_succ, mul_add, scaledPrefix]
    simp only [Nat.cast_add, Nat.cast_succ, mul_one_div] at *
    dsimp only [k] at hl hu
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hl hu
    constructor <;> linarith [ih.1, ih.2]



noncomputable def tail (n : ℕ) : ℝ :=
  (1/2)*(1/(n:ℝ)^2) + (1/2)*(1/(n:ℝ)^3) + (1/4)*(1/(n:ℝ)^4)

theorem tail_step (x : ℝ) (hx : 0 < x) :
    1/x^3 ≤ (1/(2*x^2)+1/(2*x^3)+1/(4*x^4)) -
      (1/(2*(x+1)^2)+1/(2*(x+1)^3)+1/(4*(x+1)^4)) := by
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

theorem tail_summable (k : ℕ) : Summable (fun n : ℕ => tail (n+k)) := by
  apply (summable_nat_add_iff k).mpr
  exact (((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (1/2)).add
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left (1/2))).add
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left (1/4))

theorem difference_hasSum (k : ℕ) :
    HasSum (fun n : ℕ => tail (n+k) - tail ((n+1)+k)) (tail k) := by
  have h := tail_summable k
  have h' := (summable_nat_add_iff 1).mpr h
  have ht := h.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add] at ht
  have hd := h.hasSum.sub h'.hasSum
  convert hd using 1
  linarith

theorem zeta_upper : (∑' n : ℕ, (1:ℝ)/((n+1:ℕ):ℝ)^3) ≤ 1.2020569031597 := by
  let f := fun n : ℕ => (1:ℝ)/((n+1:ℕ):ℝ)^3
  have hf : Summable f :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  have hu : (∑' n : ℕ, f (n+128)) ≤ tail 129 := by
    apply hasSum_le _ ((summable_nat_add_iff 128).mpr hf).hasSum (difference_hasSum 129)
    intro n
    have h := tail_step ((n:ℝ)+129) (by positivity)
    unfold tail f
    push_cast
    simp only [one_div, mul_inv_rev] at h ⊢
    convert h using 1 <;> ring
  have hp := (scaledBounds (10^18) 128).2
  have hn : scaledPrefix (10^18) 128 = 1202026623068744701 := by decide +kernel
  rw [hn] at hp
  norm_num only [Nat.cast_ofNat] at hp
  change (∑' n, f n) ≤ _
  rw [← hf.sum_add_tsum_nat_add 128]
  norm_num [tail] at hu
  dsimp [f]
  linarith only [hp,hu]

theorem log_upper : Real.log (∑' n : ℕ, (1:ℝ)/((n+1:ℕ):ℝ)^3) ≤ 0.184034175392 := by
  have hpos : 0 < ∑' n : ℕ, (1:ℝ)/((n+1:ℕ):ℝ)^3 :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))).tsum_pos
      (fun n => by positivity) 0 (by norm_num)
  have h := MertensFiniteCorrection.log_le_roundedUp 12020569031597 (10^13)
    (by decide) (by decide) (by decide)
  have hn : MertensFiniteCorrection.roundedUp 12020569031597 (10^13) ≤ 184034175392000000 := by decide +kernel
  have hnR : (MertensFiniteCorrection.roundedUp 12020569031597 (10^13) : ℝ) ≤ 184034175392000000 := by exact_mod_cast hn
  have hmon := Real.log_le_log hpos zeta_upper
  norm_num [MertensFiniteCorrection.scale] at h
  have he : (12020569031597:ℝ)/10000000000000 = 1.2020569031597 := by norm_num
  rw [he] at h
  norm_num only [Nat.reducePow] at hnR
  linarith only [h,hmon,hnR]
end ZetaCert

namespace MertensFiniteCorrection
open Finset

def scaleF : ℕ := 10 ^ 14

def logUpF (u v : ℕ) : ℕ :=
  17 + ∑ i ∈ range 16,
    (2 * scaleF * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))

def logUpOne (p : ℕ) : ℕ :=
  17 + ∑ i ∈ range 16,
    (2 * scaleF) / ((2 * i + 1) * (2 * p - 1) ^ (2 * i + 1))

theorem log_le_logUpF (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    Real.log ((u : ℝ) / (v : ℝ)) ≤ (logUpF u v : ℝ) / (scaleF : ℝ) := by
  have hscale : 0 < (scaleF : ℝ) := by norm_num [scaleF]
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
  have huvR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
  have hpos : 0 < (u : ℝ) + (v : ℝ) := by positivity
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvuR) hpos.le
  have ht3 : t ≤ 1 / 3 := by
    apply (div_le_iff₀ hpos).2
    linarith only [huvR]
  have ht1 : t < 1 := ht3.trans_lt (by norm_num)
  have htRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    dsimp [t]
    field_simp
    ring
  have htail : 2 * (scaleF : ℝ) * (t ^ (33 : ℕ) / (1 - t ^ 2)) ≤ 1 := by
    have htSq : t ^ (2 : ℕ) ≤ (1 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ ht0 ht3 2
    have hden : (0 : ℝ) < 1 - (1 / 3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hden_le : 1 - (1 / 3 : ℝ) ^ (2 : ℕ) ≤ 1 - t ^ (2 : ℕ) := by linarith
    calc
      _ ≤ 2 * (scaleF : ℝ) * ((1 / 3 : ℝ) ^ (33 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) := by
        gcongr
      _ ≤ _ := by norm_num [scaleF]
  let term : ℕ → ℕ := fun i =>
    (2 * scaleF * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))
  have hround (i : ℕ) :
      2 * (scaleF : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ (term i : ℝ) + 1 := by
    let A : ℕ := 2 * scaleF * (u - v) ^ (2 * i + 1)
    let B : ℕ := (2 * i + 1) * (u + v) ^ (2 * i + 1)
    have hB : 0 < B := by dsimp [B]; positivity
    have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
    have hf : (A : ℝ) / (B : ℝ) ≤ (term i : ℝ) + 1 := by
      apply (div_le_iff₀ hBR).2
      have h := (Nat.lt_mul_div_succ A hB).le
      simpa [term, A, B, Nat.cast_mul, Nat.cast_add, mul_comm] using
        (show (A : ℝ) ≤ ((B * (A / B + 1) : ℕ) : ℝ) by exact_mod_cast h)
    have heq : 2 * (scaleF : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) =
        (A : ℝ) / (B : ℝ) := by
      dsimp [t, A, B]
      push_cast [Nat.cast_sub hvu]
      rw [div_pow]
      field_simp [hpos.ne']
    exact heq.le.trans hf
  have hsum : 2 * (scaleF : ℝ) * (∑ i ∈ range 16, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤
      (∑ i ∈ range 16, (term i : ℝ)) + 16 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ range 16, ((term i : ℝ) + 1) := sum_le_sum (fun i _ => hround i)
      _ = _ := by simp [sum_add_distrib]
  have hseries := Real.log_div_le_sum_range_add ht0 ht1 16
  rw [htRatio] at hseries
  have hscaled : Real.log ((u : ℝ) / (v : ℝ)) * (scaleF : ℝ) ≤
      2 * (scaleF : ℝ) * (∑ i ∈ range 16, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
        2 * (scaleF : ℝ) * (t ^ (33 : ℕ) / (1 - t ^ 2)) := by
    calc
      _ = (2 * (scaleF : ℝ)) * (1 / 2 * Real.log ((u : ℝ) / (v : ℝ))) := by ring
      _ ≤ _ := by
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] using hseries
  apply (le_div_iff₀ hscale).2
  dsimp only [term] at hsum
  rw [logUpF, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum]
  linarith only [hscaled, hsum, htail]

theorem logUpOne_eq (p : ℕ) (hp : 2 ≤ p) : logUpOne p = logUpF p (p - 1) := by
  unfold logUpOne logUpF
  apply congrArg (17 + ·)
  apply Finset.sum_congr rfl
  intro i _
  have h1 : p - (p - 1) = 1 := by omega
  have h2 : p + (p - 1) = 2 * p - 1 := by omega
  rw [h1, h2, one_pow, mul_one]

private theorem sum_le_neg_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ i ∈ range m, x ^ (i + 1) / ((i + 1 : ℕ) : ℝ) ≤ -Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => -Real.log (1 - t) - ∑ i ∈ range m, t ^ (i + 1) / ((i + 1 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (t ^ m / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hx1]
    have hlog : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (1 / (1 - t)) t := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 := (h1.log ht1).neg
      convert h2 using 1
      field_simp [ht1]
    have hpoly : HasDerivAt (fun y : ℝ => ∑ i ∈ range m, y ^ (i + 1) / ((i + 1 : ℕ) : ℝ))
        (∑ i ∈ range m, t ^ i) t := by
      have hterm : ∀ i ∈ range m, HasDerivAt (fun y : ℝ => y ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) (t ^ i) t := by
        intro i _
        have h := ((hasDerivAt_pow (i + 1) t).div_const ((i + 1 : ℕ) : ℝ))
        convert h using 1
        have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        field_simp [hi]
      simpa using HasDerivAt.fun_sum hterm
    convert hlog.sub hpoly using 1
    have hgeom : (∑ i ∈ range m, t ^ i) * (1 - t) = 1 - t ^ m := by
      have h := geom_sum_mul t m
      linarith
    field_simp [ht1]
    linarith
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have h1t : 0 < 1 - t := by linarith [hmem.2, hx1]
      exact div_nonneg (pow_nonneg hmem.1 m) h1t.le
  have h0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [h0] at hle
  dsimp [g] at hle
  linarith

def negLogLow (a m : ℕ) : ℕ :=
  ∑ i ∈ range m, scaleF / ((i + 1) * a ^ (i + 1))

private theorem negLogLow_le {a : ℕ} (ha : 2 ≤ a) (m : ℕ) :
    (negLogLow a m : ℝ) / (scaleF : ℝ) ≤ -Real.log (1 - 1 / (a : ℝ)) := by
  have hscale : 0 < (scaleF : ℝ) := by norm_num [scaleF]
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hx0 : 0 ≤ 1 / (a : ℝ) := by positivity
  have hx1 : 1 / (a : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hstep : ∀ i ∈ range m,
      ((scaleF / ((i + 1) * a ^ (i + 1)) : ℕ) : ℝ) / (scaleF : ℝ) ≤
        (1 / (a : ℝ)) ^ (i + 1) / ((i + 1 : ℕ) : ℝ) := by
    intro i _
    have hdiv : ((scaleF / ((i + 1) * a ^ (i + 1)) : ℕ) : ℝ) ≤
        (scaleF : ℝ) / (((i + 1) * a ^ (i + 1) : ℕ) : ℝ) := Nat.cast_div_le
    apply (div_le_iff₀ hscale).2
    calc
      ((scaleF / ((i + 1) * a ^ (i + 1)) : ℕ) : ℝ)
          ≤ (scaleF : ℝ) / (((i + 1) * a ^ (i + 1) : ℕ) : ℝ) := hdiv
      _ = (1 / (a : ℝ)) ^ (i + 1) / ((i + 1 : ℕ) : ℝ) * (scaleF : ℝ) := by
        push_cast
        rw [one_div_pow]
        field_simp
  calc
    (negLogLow a m : ℝ) / (scaleF : ℝ)
        = ∑ i ∈ range m, ((scaleF / ((i + 1) * a ^ (i + 1)) : ℕ) : ℝ) / (scaleF : ℝ) := by
          unfold negLogLow
          rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ i ∈ range m, (1 / (a : ℝ)) ^ (i + 1) / ((i + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum hstep
    _ ≤ -Real.log (1 - 1 / (a : ℝ)) := sum_le_neg_log_one_sub hx0 hx1 m

def lowerTermInt (p : ℕ) : ℤ :=
  6 * ((scaleF / p : ℕ) : ℤ) - 6 * (logUpOne p : ℤ) +
    3 * (negLogLow (p ^ 2) 16 : ℤ) + 2 * (negLogLow (p ^ 3) 12 : ℤ)

noncomputable def term (p : ℕ) : ℝ := Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) -
  Real.log (1 - 1 / (p : ℝ) ^ 2) / 2 - Real.log (1 - 1 / (p : ℝ) ^ 3) / 3

private theorem term_lower (p : ℕ) (hp : p.Prime) :
    (lowerTermInt p : ℝ) / (6 * (scaleF : ℝ)) ≤ term p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hscale : 0 < (scaleF : ℝ) := by norm_num [scaleF]
  have hrecip : ((scaleF / p : ℕ) : ℝ) / (scaleF : ℝ) ≤ 1 / (p : ℝ) := by
    have h : ((scaleF / p : ℕ) : ℝ) ≤ (scaleF : ℝ) / (p : ℝ) := Nat.cast_div_le
    rw [div_le_iff₀ hscale]
    calc
      ((scaleF / p : ℕ) : ℝ) ≤ (scaleF : ℝ) / (p : ℝ) := h
      _ = 1 / (p : ℝ) * (scaleF : ℝ) := by ring
  have hlog1 : -((logUpOne p : ℝ) / (scaleF : ℝ)) ≤ Real.log (1 - 1 / (p : ℝ)) := by
    rw [logUpOne_eq p hp2]
    have hu := log_le_logUpF p (p - 1) (by omega) (by omega) (by omega)
    have iden : Real.log (1 - 1 / (p : ℝ)) = -Real.log ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
      rw [← Real.log_inv]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, inv_div]
      field_simp
    rw [iden]
    exact neg_le_neg hu
  have hlog2 := negLogLow_le (a := p ^ 2) (by nlinarith) 16
  have hlog3 := negLogLow_le (a := p ^ 3) (by
    have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    omega) 12
  push_cast at hlog2 hlog3
  simp only [lowerTermInt, term, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat]
  have h6s : (0 : ℝ) < 6 * (scaleF : ℝ) := by positivity
  rw [div_le_iff₀ h6s]
  have h1' : ((scaleF / p : ℕ) : ℝ) ≤ (scaleF : ℝ) * (1 / (p : ℝ)) := by
    have := (div_le_iff₀ hscale).mp hrecip
    linarith
  have h2' : -(logUpOne p : ℝ) ≤ (scaleF : ℝ) * Real.log (1 - 1 / (p : ℝ)) := by
    have := (le_div_iff₀ hscale).mp (neg_le.mp hlog1)
    linarith
  have h3' : (negLogLow (p ^ 2) 16 : ℝ) ≤ (scaleF : ℝ) * (-Real.log (1 - 1 / (p : ℝ) ^ 2)) := by
    have := (div_le_iff₀ hscale).mp hlog2
    linarith
  have h4' : (negLogLow (p ^ 3) 12 : ℝ) ≤ (scaleF : ℝ) * (-Real.log (1 - 1 / (p : ℝ) ^ 3)) := by
    have := (div_le_iff₀ hscale).mp hlog3
    linarith
  linarith only [h1', h2', h3', h4']

def piHi : ℕ := 3141592653589794
def piDen : ℕ := 6 * 10 ^ 30

private theorem piTermUpper :
    Real.log (Real.pi ^ 2 / 6) ≤ (logUpF (piHi ^ 2) piDen : ℝ) / (scaleF : ℝ) := by
  have u := log_le_logUpF (piHi ^ 2) piDen (by decide) (by decide) (by decide)
  have b : Real.pi < (3141592653589794 / 10 ^ 15 : ℝ) := by linarith only [Real.pi_lt_d20]
  refine (Real.log_le_log (by positivity) ?_).trans u
  norm_num [piHi, piDen]
  nlinarith [mul_self_le_mul_self Real.pi_pos.le b.le]

private theorem numerics :
    (-152624236161155 : ℤ) ≤ -3 * (logUpF (piHi ^ 2) piDen : ℤ) +
      ∑ p ∈ (range 301).filter Nat.Prime, lowerTermInt p := by decide +kernel

end MertensFiniteCorrection

open MertensFiniteCorrection Finset in
theorem finiteCorrection :
    let w := fun p : ℕ => Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) -
      Real.log (1 - 1 / (p : ℝ) ^ 2) / 2 - Real.log (1 - 1 / (p : ℝ) ^ 3) / 3
    let c := -(Real.log (Real.pi ^ 2 / 6) / 2) + ∑ p ∈ (range 301).filter Nat.Prime, w p
    (-0.254373726936 : ℝ) ≤ c := by
  change (-0.254373726936 : ℝ) ≤ -(Real.log (Real.pi ^ 2 / 6) / 2) +
    ∑ p ∈ (range 301).filter Nat.Prime, term p
  have hscale : (0 : ℝ) < (scaleF : ℝ) := by norm_num [scaleF]
  have h6s : (0 : ℝ) < 6 * (scaleF : ℝ) := by positivity
  have hL : (∑ p ∈ (range 301).filter Nat.Prime, (lowerTermInt p : ℝ)) / (6 * (scaleF : ℝ)) ≤
      ∑ p ∈ (range 301).filter Nat.Prime, term p := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun p hp => term_lower p (mem_filter.mp hp).2)
  have hPi : (-3 * (logUpF (piHi ^ 2) piDen : ℝ)) / (6 * (scaleF : ℝ)) ≤
      -(Real.log (Real.pi ^ 2 / 6) / 2) := by
    have h := piTermUpper
    rw [le_div_iff₀ hscale] at h
    rw [div_le_iff₀ h6s]
    linarith only [h]
  have hNum : ((-152624236161155 : ℤ) : ℝ) ≤
      ((-3 * (logUpF (piHi ^ 2) piDen : ℤ) +
        ∑ p ∈ (range 301).filter Nat.Prime, lowerTermInt p : ℤ) : ℝ) := by
    exact_mod_cast numerics
  push_cast at hNum
  have hNumDiv : (-152624236161155 : ℝ) / (6 * (scaleF : ℝ)) ≤
      (-3 * (logUpF (piHi ^ 2) piDen : ℝ)) / (6 * (scaleF : ℝ)) +
        (∑ p ∈ (range 301).filter Nat.Prime, (lowerTermInt p : ℝ)) / (6 * (scaleF : ℝ)) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hNum h6s.le
  have hConst : (-0.254373726936 : ℝ) ≤ (-152624236161155 : ℝ) / (6 * (scaleF : ℝ)) := by
    norm_num [scaleF]
  linarith only [hConst, hNumDiv, hPi, hL]

namespace MertensCert

private theorem log_euler_nat (k : ℕ) (hk : 1 < k) :
    HasSum (fun p : Nat.Primes => Real.log (1 - 1 / (p.1 : ℝ)^k))
      (-Real.log (∑' n : ℕ, (1 : ℝ) / (n : ℝ)^k)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => 1 / (n : ℝ)^k
      map_zero' := by simp [zero_pow (by omega : k ≠ 0)]
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_pow, one_div, mul_comm] }
  have hs : Summable (fun n : ℕ => f n) := Real.summable_one_div_nat_pow.mpr hk
  have hn (n : ℕ) : 0 ≤ f n := by change 0 ≤ 1 / (n : ℝ)^k; positivity
  have hsn : Summable (fun n : ℕ => ‖f n‖) := by simpa [Real.norm_eq_abs, abs_of_nonneg, hn] using hs
  have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsn
  have hpos : 0 < ∑' n : ℕ, f n := hs.tsum_pos hn 1 (by simp)
  have fac (p : Nat.Primes) : 0 < 1 - f p := by
    change 0 < 1 - 1 / (p.1 : ℝ)^k
    have hprime : 1 < (p.1 : ℝ) := by exact_mod_cast p.prop.one_lt
    have hpow : 1 < (p.1 : ℝ)^k := one_lt_pow₀ hprime (by omega)
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hpow))
  have hlog : HasSum (fun p : Nat.Primes => Real.log ((1-f p)⁻¹))
      (Real.log (∑' n : ℕ, f n)) := by
    have h := (Real.continuousAt_log hpos.ne').tendsto.comp hprod
    unfold HasSum
    simpa only [Function.comp_def, Real.log_prod (fun p _ => inv_ne_zero (fac p).ne')] using h
  simpa [f, Real.log_inv] using hlog.neg

theorem log_two : HasSum (fun p : Nat.Primes => Real.log (1 - 1 / (p.1 : ℝ)^2))
    (-Real.log (Real.pi^2/6)) := by
  simpa only [hasSum_zeta_two.tsum_eq] using log_euler_nat 2 (by decide)

theorem log_three : HasSum (fun p : Nat.Primes => Real.log (1 - 1 / (p.1 : ℝ)^3))
    (-Real.log (∑' n : ℕ, (1 : ℝ) / ((n+1 : ℕ) : ℝ)^3)) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), div_zero, zero_add] at h
  rw [h]
  exact log_euler_nat 3 (by decide)

noncomputable def rem (p : ℕ) : ℝ :=
  Real.log (1 - 1/(p : ℝ)) + 1/(p : ℝ) -
    Real.log (1 - 1/(p : ℝ)^2)/2 - Real.log (1 - 1/(p : ℝ)^3)/3

private theorem remainder_at {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/256) :
    |Real.log (1-x) + x - Real.log (1-x^2)/2 - Real.log (1-x^3)/3| ≤ (1/4)*x^5 := by
  have hquarter : x ≤ 1/4 := hsmall.trans (by norm_num)
  have xsq := pow_le_pow_of_le_one hx (by linarith : x ≤ 1) (show 1 ≤ 2 by decide)
  have xcu := pow_le_pow_of_le_one hx (by linarith : x ≤ 1) (show 1 ≤ 3 by decide)
  rw [pow_one] at xsq xcu
  have approx (a : ℝ) (ha : 0 ≤ a) (hs : a ≤ 1/4) (n : ℕ) :
      |(∑ i ∈ Finset.range n, a^(i+1)/((i:ℝ)+1)) + Real.log (1-a)| ≤ (4/3)*a^(n+1) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := a) (by rw [abs_of_nonneg ha]; linarith) n
    rw [abs_of_nonneg ha] at h
    apply h.trans
    apply (div_le_iff₀ (by linarith : 0 < 1-a)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hs (pow_nonneg ha (n+1))]
  have h₁ := approx x hx hquarter 5
  have h₂ := approx (x^2) (by positivity) (xsq.trans hquarter) 2
  have h₃ := approx (x^3) (by positivity) (xcu.trans hquarter) 1
  norm_num [Finset.sum_range_succ, ← pow_mul] at h₁ h₂ h₃
  have h₆ : x^6 ≤ x^5/256 := by
    rw [pow_succ x 5]
    nlinarith [mul_le_mul_of_nonneg_left hsmall (pow_nonneg hx 5)]
  rw [abs_le] at *
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,pow_nonneg hx 5]

theorem rem_bound {p : ℕ} (hp : 300 < p) : |rem p| ≤ (1/4)/(p : ℝ)^5 := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hs : 1 / (p : ℝ) ≤ 1/256 := by
    rw [div_le_iff₀ hpos]
    have hlarge : (300:ℝ) < p := by exact_mod_cast hp
    linarith
  simpa only [rem, div_pow, one_pow, mul_one_div] using
    remainder_at (x := 1/(p:ℝ)) (by positivity) hs

private theorem tail_step (x : ℝ) (hx : 0 < x) :
    (1/4) / (x + 1) ^ 5 ≤ 1 / (16 * x ^ 4) - 1 / (16 * (x + 1) ^ 4) := by
  have hx1 : 0 < x + 1 := by positivity
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

theorem prime_tail (r : ℕ → ℝ) (hr : ∀ n : ℕ, 300 < n → |r n| ≤ (1/4) / (n : ℝ)^5) :
    Summable (fun p : Nat.Primes => r p.1) ∧
    |(∑' p : Nat.Primes, r p.1) - ∑ p ∈ (Finset.range 301).filter Nat.Prime, r p| ≤ 8e-12 := by
  classical
  let f : ℕ → ℝ := {p : ℕ | p.Prime}.indicator r
  let B (n : ℕ) : ℝ := 1 / (16 * ((n : ℝ) + 300)^4)
  have hpn (n : ℕ) : |f (n+301)| ≤ B n - B (n+1) := by
    have hstep := tail_step ((n : ℝ) + 300) (by positivity)
    have he : (n : ℝ) + 300 + 1 = (n : ℝ) + 301 := by ring
    have he' : (n : ℝ) + 1 + 300 = (n : ℝ) + 301 := by ring
    simp only [B, Nat.cast_add, Nat.cast_one, he', he] at *
    have he2 : (1/4) / ((n : ℝ) + 301)^5 ≤
        1 / (16 * ((n : ℝ) + 300)^4) - 1 / (16 * ((n : ℝ) + 301)^4) := hstep
    apply le_trans _ he2
    by_cases hp : (n + 301).Prime
    · simpa [f, hp] using hr (n+301) (by omega)
    · simp [f, hp]
      positivity
  have hfinite (N : ℕ) : ∑ k ∈ Finset.range N, |f (k+301)| ≤ 8e-12 := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, (B k - B (k+1)) := Finset.sum_le_sum fun k _ => hpn k
      _ = B 0 - B N := Finset.sum_range_sub' B N
      _ ≤ B 0 := sub_le_self _ (by dsimp [B]; positivity)
      _ ≤ _ := by norm_num [B]
  have hsabs : Summable (fun k : ℕ => |f (k+301)|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) hfinite
  have hstail : Summable (fun k : ℕ => f (k+301)) := by
    apply hsabs.of_norm_bounded
    simp
  have hs : Summable f := (summable_nat_add_iff 301).mp hstail
  refine ⟨summable_subtype_iff_indicator.mpr hs, ?_⟩
  have hsub : (∑' p : Nat.Primes, r p.1) = ∑' n, f n :=
    tsum_subtype {p : ℕ | p.Prime} r
  rw [hsub, ← hs.sum_add_tsum_nat_add 301]
  have hprefix : ∑ p ∈ Finset.range 301, f p = ∑ p ∈ (Finset.range 301).filter Nat.Prime, r p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n.Prime <;> simp [f, h]
  rw [hprefix, add_sub_cancel_left]
  calc
    _ ≤ ∑' k : ℕ, |f (k+301)| := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hstail.norm
    _ ≤ _ := Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hfinite

theorem cancellation : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); have x2 : ℝ := ∑' (x2 : ℕ), (1 : ℝ) / (↑(x2 + (1 : ℕ)) : ℝ) ^ (3 : ℕ); have x3 : ℕ → ℝ := fun (x3 : ℕ) => Real.log ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ)) + (1 : ℝ) / (↑x3 : ℝ) - Real.log ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ) ^ (2 : ℕ)) / (2 : ℝ) - Real.log ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ) ^ (3 : ℕ)) / (3 : ℝ); have x4 : ℝ := -(Real.log (Real.pi ^ (2 : ℕ) / (6 : ℝ)) / (2 : ℝ)) + ∑ x4 ∈ Finset.range (301 : ℕ) with Nat.Prime x4, x3 x4; |x1 - (Real.eulerMascheroniConstant - Real.log x2 / (3 : ℝ) + x4)| ≤ 8e-12 := by
  let Z := ∑' n : ℕ, (1 : ℝ) / ((n+1 : ℕ) : ℝ)^3
  let a (p : Nat.Primes) := Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)
  let X := ∑' p : Nat.Primes, rem p.1
  let Y := ∑ p ∈ (Finset.range 301).filter Nat.Prime, rem p
  have htail := prime_tail rem (fun _ hn => rem_bound hn)
  have hsum : HasSum a (X + (-Real.log (Real.pi^2/6))/2 + (-Real.log Z)/3) := by
    apply ((htail.1.hasSum.add (log_two.div_const 2)).add (log_three.div_const 3)).congr_fun
    intro p
    dsimp [a, rem]
    ring
  change |Real.eulerMascheroniConstant + (∑' p, a p) -
        (Real.eulerMascheroniConstant - Real.log Z/3 + (-(Real.log (Real.pi^2/6)/2) + Y))| ≤ 8e-12
  rw [hsum.tsum_eq]
  convert htail.2 using 2
  change _ = X - Y
  ring

end MertensCert

theorem Conjectures.Cuts.Task2c7def84245df769f4865821 :
  (0.2614972128 ≤ Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1)) := by
  have ht := MertensCert.cancellation
  have hc := finiteCorrection
  have hg := GammaCert.gamma_bound
  have hz := ZetaCert.log_upper
  dsimp only at ht hc
  have hl := (abs_le.mp ht).1
  linarith only [hl,hc,hg,hz]
