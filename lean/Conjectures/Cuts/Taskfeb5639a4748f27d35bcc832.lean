import Mathlib
import Conjectures.Cuts.Taskc47543a5f4a9f338db5e8f4e
import Conjectures.Goldbach.BinaryShiftThirteen
import Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion
import Conjectures.Goldbach.DyadicCellShortPrimeFloor
import Conjectures.Goldbach.PacketMangoldtUniformSpectralError
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

section

namespace WideNearProvider

/- Near-zero expansion and large odd-part resonance weights at the widened denominator cap. -/

section

namespace PacketResidualPrincipal

private theorem fractionProduct (S : Finset ℕ) (hs : ∀ p ∈ S, 2≤p) :
    (∏ p ∈ S, (p:ℝ)/((p:ℝ)-1)) ≤ (S.card:ℝ)+1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha := hs a (Finset.mem_insert_self ..)
    have old (p : ℕ) (hp : p∈S) := hs p (Finset.mem_insert_of_mem hp)
    have ha' : 0 < (a:ℝ)-1 := by
      have h : (2:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have notMem : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have sub : S ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨old p hp,hmax p hp⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have cr : (S.card:ℝ)+2 ≤ (a:ℝ) := by exact_mod_cast (show S.card+2≤a by omega)
    rw [Finset.prod_insert notMem,Finset.card_insert_of_notMem notMem,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left (ih old) (div_nonneg (Nat.cast_nonneg _) ha'.le)).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ha').mpr
    linarith

theorem totientLogLower (q : ℕ) (hq : 0<q) :
    (q:ℝ)/(q.totient:ℝ) ≤ (Nat.log 2 q:ℝ)+1 := by
  let S := q.primeFactors
  have hs (p : ℕ) (hp : p∈S) := (Nat.prime_of_mem_primeFactors hp).two_le
  have card : S.card ≤ Nat.log 2 q := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ _p ∈ S, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hs
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have id : (q:ℝ)/(q.totient:ℝ) = ∏ p ∈ S, (p:ℝ)/((p:ℝ)-1) := by
    rw [Finset.prod_div_distrib]
    have pos : 0 < ∏ p ∈ S, ((p:ℝ)-1) := Finset.prod_pos (fun p hp => by
      have h : (2:ℝ)≤p := by exact_mod_cast hs p hp
      linarith)
    apply (div_eq_div_iff hf.ne' pos.ne').mpr
    have formula := congrArg (fun k : ℕ => (k:ℝ)) (Nat.totient_mul_prod_primeFactors q)
    simp only [Nat.cast_mul,Nat.cast_prod] at formula
    change (q:ℝ)*_ = _*(q.totient:ℝ)
    rw [mul_comm _ (q.totient:ℝ)]
    dsimp [S]
    rw [formula]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have h := hs p hp; omega),Nat.cast_one]
  rw [id]
  exact (fractionProduct S hs).trans (by exact_mod_cast (show S.card+1≤Nat.log 2 q+1 by omega))

end PacketResidualPrincipal

end

section

namespace PacketResidualPrincipal

open Finset
open scoped BigOperators

private theorem harmonic_pow_two (k : ℕ) :
    (∑ m ∈ Finset.range (2^k), 1/((m:ℝ)+1)) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    have block : (∑ j ∈ Finset.range (2^k), 1/(((2^k+j:ℕ):ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (2^k), 1/((2:ℝ)^k) := by
          apply Finset.sum_le_sum
          intro j _
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) j]
        _ = _ := by simp
    push_cast at block ⊢
    linarith only [ih,block]

theorem sum_nat_inv_le_binary_log (P : ℕ) :
    (∑ q ∈ Finset.Icc 1 P, 1/(q:ℝ)) ≤ (Nat.log 2 P:ℝ)+2 := by
  let k := Nat.log 2 P
  have hidx : Finset.Icc 1 P = (Finset.range P).map (addRightEmbedding 1) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    constructor
    · intro h
      exact ⟨q-1, by omega, by omega⟩
    · rintro ⟨j,h,rfl⟩
      omega
  have hP : P ≤ (2:ℕ)^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) P).le
  rw [hidx, sum_map]
  calc
    _ ≤ ∑ j ∈ Finset.range (2^(k+1)), 1/((j:ℝ)+1) := by
      simp only [addRightEmbedding_apply, Nat.cast_add, Nat.cast_one]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hP) (fun j _ _ => by positivity)
    _ ≤ ((k+1:ℕ):ℝ)+1 := harmonic_pow_two (k+1)
    _ = _ := by push_cast; dsimp [k]; ring

theorem conductor_harmonic_weight_le {P r : ℕ} (hr : 0 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q ≤ P ∧ r ∣ q) :
    (∑ q ∈ s, (r:ℝ)/(q:ℝ)) ≤ (Nat.log 2 P:ℝ)+2 := by
  let f : ℕ → ℕ := fun q => q / r
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro x hx y hy he
    have hx' := Nat.div_mul_cancel (hs x hx).2.2
    have hy' := Nat.div_mul_cancel (hs y hy).2.2
    change x/r = y/r at he
    rw [← hx', ← hy', he]
  have hsub : s.image f ⊆ Finset.Icc 1 P := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    obtain ⟨hq0,hqP,hd⟩ := hs q hq
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq0 hd) hr, (Nat.div_le_self _ _).trans hqP⟩
  calc
    _ = ∑ j ∈ s.image f, 1/(j:ℝ) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro q hq
      obtain ⟨hq0,hqP,hd⟩ := hs q hq
      have hqr : (0:ℝ) < q := by exact_mod_cast hq0
      have hj : (0:ℝ) < f q := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq0 hd) hr
      have hprod : (q:ℝ) = (f q:ℝ)*(r:ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel hd).symm
      rw [hprod]
      have hrR : (0:ℝ) < r := by exact_mod_cast hr
      field_simp
    _ ≤ ∑ j ∈ Finset.Icc 1 P, 1/(j:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ ≤ _ := sum_nat_inv_le_binary_log P

theorem weighted_rational_grid_le {P r : ℕ} (hr : 0 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q ≤ P ∧ r ∣ q)
    (V : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hV : ∀ q ∈ s, V q ≤ c * (q:ℝ)) :
    (∑ q ∈ s, V q * (r:ℝ) / (q.totient:ℝ)^2) ≤
      c * (((Nat.log 2 P:ℝ)+1)^2 * ((Nat.log 2 P:ℝ)+2)) := by
  let D : ℝ := (Nat.log 2 P : ℝ)+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsingle (q : ℕ) (hq : q ∈ s) :
      V q * (r:ℝ) / (q.totient:ℝ)^2 ≤ (c*D^2) * ((r:ℝ)/(q:ℝ)) := by
    obtain ⟨hq0,hqP,hd⟩ := hs q hq
    have hf : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    have hratio : (q:ℝ)/(q.totient:ℝ) ≤ D :=
      (totientLogLower q hq0).trans
        (add_le_add (by exact_mod_cast Nat.log_mono_right (b := 2) hqP) le_rfl)
    have hsq : ((q:ℝ)/(q.totient:ℝ))^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) hratio 2
    calc
      _ ≤ (c*(q:ℝ))*(r:ℝ)/(q.totient:ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hV q hq) (Nat.cast_nonneg _))
          (sq_nonneg _)
      _ = (c*((q:ℝ)/(q.totient:ℝ))^2)*((r:ℝ)/(q:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) (by positivity)
  calc
    _ ≤ ∑ q ∈ s, (c*D^2) * ((r:ℝ)/(q:ℝ)) := sum_le_sum hsingle
    _ = (c*D^2)*(∑ q ∈ s, (r:ℝ)/(q:ℝ)) := (mul_sum ..).symm
    _ ≤ (c*D^2)*((Nat.log 2 P:ℝ)+2) :=
      mul_le_mul_of_nonneg_left (conductor_harmonic_weight_le hr s hs) (mul_nonneg hc (sq_nonneg _))
    _ = _ := by dsimp only [D]; ring

noncomputable def oddGridExponent : ℝ := 1 / (640 * Real.log 2)

noncomputable def oddGridConstant : ℝ := 8 * Real.exp (1/64)

theorem oddGridExponent_pos : 0 < oddGridExponent := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold oddGridExponent
  positivity

theorem oddGridConstant_pos : 0 < oddGridConstant := by unfold oddGridConstant; positivity

theorem oddGridExponent_ge_inv640 : (1/640:ℝ) ≤ oddGridExponent := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])

theorem oddGrid_decay_le {u d B : ℕ} (hu : 0 < u) (hd : u^B < d) :
    (d:ℝ)^(-oddGridExponent) ≤ (u:ℝ)^(-((B:ℝ)*oddGridExponent)) := by
  have huR : (0:ℝ)<u := Nat.cast_pos.mpr hu
  have hdu : ((u:ℝ)^B) ≤ (d:ℝ) := by exact_mod_cast hd.le
  calc
    _ ≤ ((u:ℝ)^B)^(-oddGridExponent) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdu (neg_nonpos.mpr oddGridExponent_pos.le)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul huR.le]; ring_nf

theorem oddGrid_decay_le_inv_nat_pow {u d B A : ℕ} (hu : 0 < u) (hd : u^B < d)
    (hB : 640 * A ≤ B) :
    (d:ℝ)^(-oddGridExponent) ≤ 1/(u:ℝ)^A := by
  have huR : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hreal : (640:ℝ)*(A:ℝ) ≤ B := by exact_mod_cast hB
  have hexp : (A:ℝ) ≤ (B:ℝ)*oddGridExponent := by
    apply le_trans _ (mul_le_mul_of_nonneg_left oddGridExponent_ge_inv640 (Nat.cast_nonneg _))
    linarith only [hreal]
  calc
    _ ≤ (u:ℝ)^(-((B:ℝ)*oddGridExponent)) := oddGrid_decay_le hu hd
    _ ≤ (u:ℝ)^(-(A:ℝ)) := Real.rpow_le_rpow_of_exponent_le huR (neg_le_neg hexp)
    _ = _ := by rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]

end PacketResidualPrincipal

end

section

namespace PacketResidualPrincipal

open Finset
open scoped BigOperators

noncomputable def cosineWave (j : ℕ) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (2 : ℝ) ^ j * t)

noncomputable def cosinePrefix (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, cosineWave j t

noncomputable def cosinePacket (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, cosineWave (j + 1) t

theorem cosineWave_mul_binary (j s : ℕ) (t : ℝ) :
    cosineWave j ((2 : ℝ) ^ s * t) = cosineWave (s + j) t := by
  unfold cosineWave
  rw [pow_add]
  congr 1
  ring

theorem cosinePacket_eq_prefix_double (m : ℕ) (t : ℝ) :
    cosinePacket m t = cosinePrefix m (2 * t) := by
  unfold cosinePacket cosinePrefix
  refine sum_congr rfl fun j _ => ?_
  rw [show (2 : ℝ) * t = (2 : ℝ)^1 * t by simp,
    cosineWave_mul_binary, Nat.add_comm]

theorem cosineWave_sub_le (j : ℕ) (x y : ℝ) :
    |cosineWave j x - cosineWave j y| ≤
      (2 * Real.pi * (2 : ℝ) ^ j) * |x - y| := by
  unfold cosineWave
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 2 * Real.pi * (2 : ℝ) ^ j)]

theorem sum_two_pow_le (m : ℕ) :
    (∑ j ∈ range m, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    linarith only [ih]

theorem cosinePrefix_sub_le (m : ℕ) (x y : ℝ) :
    |cosinePrefix m x - cosinePrefix m y| ≤
      2 * Real.pi * (2 : ℝ) ^ m * |x - y| := by
  unfold cosinePrefix
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range m, |cosineWave j x - cosineWave j y| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ range m, (2 * Real.pi * (2 : ℝ) ^ j) * |x - y| :=
      sum_le_sum fun j _ => cosineWave_sub_le j x y
    _ = (2 * Real.pi * |x - y|) * (∑ j ∈ range m, (2 : ℝ) ^ j) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (2 * Real.pi * |x - y|) * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left (sum_two_pow_le m) (by positivity)
    _ = _ := by ring

theorem cosinePacket_sub_le (m : ℕ) (x y : ℝ) :
    |cosinePacket m x - cosinePacket m y| ≤
      4 * Real.pi * (2 : ℝ) ^ m * |x - y| := by
  rw [cosinePacket_eq_prefix_double, cosinePacket_eq_prefix_double]
  apply (cosinePrefix_sub_le m (2*x) (2*y)).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  rfl

end PacketResidualPrincipal

end

section

namespace PacketResidualPrincipal

open Finset MeasureTheory
open scoped BigOperators

def poleOwnedArc (n P q a : ℕ) : Set ℝ :=
  {t | |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)}

def polePacketBand (L : ℕ) : Set ℝ :=
  {t | 1/2 < cosinePacket L t / (L : ℝ)}

/- The chord bound and geometric-series argument specialize the proof of
`goldbach_geometric_sum_le_inv_twice_round_distance` in goldbach-proofs PR
2486 (revision f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f) to the central period.
The multiplicative estimate includes the offset zero. -/
theorem cosinePacket_continuous (L : ℕ) : Continuous (cosinePacket L) := by
  unfold cosinePacket cosineWave
  fun_prop

end PacketResidualPrincipal

end

section

namespace PacketResidualPrincipal

open Set Filter Real
open scoped Topology

def poleLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

def poleLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

noncomputable def poleCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

theorem poleLength_pos (n : ℕ) : 0 < poleLength n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem poleLog_pos (n : ℕ) : 0 < poleLog n :=
  Nat.log_pos (by decide) (by omega)

theorem pole_log_comparison {n : ℕ} (hn : 2 ≤ n) : 1 + Real.log n ≤ 2*poleLog n := by
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn₂ : (n:ℝ) ≤ (2:ℝ)^(poleLog n+1) := by
    exact_mod_cast (show n ≤ 2^(poleLog n+1) from
      (Nat.le_add_right n 2).trans (Nat.lt_pow_succ_log_self (by decide) (n+2)).le)
  have hp := Real.log_le_log hnR hn₂
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hp
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hl' : 2 ≤ poleLog n := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hl : (2:ℝ) ≤ poleLog n := by exact_mod_cast hl'
  have hm := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ ((poleLog n : ℝ)+1))
  have hh := hp.trans hm
  linarith only [hh, hl]

theorem poleCutoff_le (n : ℕ) (hn : 1 ≤ n) : poleCutoff n ≤ n := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold poleCutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (show (2/5:ℝ) ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one (n:ℝ))

theorem poleLog_tendsto : Tendsto poleLog atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro a
  refine ⟨2^a, fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right n 2))

theorem pole_ownedArc_targets :
    ∀ᶠ n : ℕ in atTop, ∀ q a : ℕ, 0 < q → ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |t - (a:ℝ)/q| ≤ 1/2 ∧
      |cosinePacket (poleLength n) ((a:ℝ)/q) - cosinePacket (poleLength n) t| ≤ 1/10000 := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(1/10):ℝ) < 1/160000 := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (tendsto_order.1 ht).2 _ (by norm_num)
  filter_upwards [eventually_ge_atTop 4, hsmall] with n h4 hsm q a hq t ht
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hfloor : (poleCutoff n : ℝ) ≤ (n:ℝ)^(2/5:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn.le _)
  have hdist : |t-(a:ℝ)/q| ≤ (n:ℝ)^(-(3/5):ℝ) := by
    calc
      _ ≤ (poleCutoff n : ℝ) / ((q:ℝ)*(n:ℝ)) := ht
      _ ≤ (poleCutoff n : ℝ) / (n:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn (by
          simpa using mul_le_mul_of_nonneg_right hqr hn.le)
      _ ≤ (n:ℝ)^(2/5:ℝ)/(n:ℝ) := div_le_div_of_nonneg_right hfloor hn.le
      _ = _ := by rw [show (-(3/5):ℝ) = (2/5)-1 by norm_num, Real.rpow_sub hn, Real.rpow_one]
  have hpow : (2:ℝ) ^ poleLength n ≤ (n:ℝ)^(1/2:ℝ) := by
    have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using h4)
    have hlen : poleLength n = Nat.log 2 n / 2 := max_eq_right (by omega)
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) hn.le).2
    rw [← pow_mul]
    exact_mod_cast (show (2:ℕ)^(poleLength n * 2) ≤ n from
      (Nat.pow_le_pow_right (by decide) (by omega : poleLength n * 2 ≤ Nat.log 2 n)).trans
        (Nat.pow_log_le_self _ (by omega : n ≠ 0)))
  constructor
  · exact (hdist.trans (Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num : (-(3/5):ℝ) ≤ -(1/10)))).trans (hsm.le.trans (by norm_num))
  · have hd' := hdist
    rw [abs_sub_comm] at hd'
    calc
      _ ≤ 4 * Real.pi * (2:ℝ)^poleLength n * |(a:ℝ)/q-t| :=
        cosinePacket_sub_le _ _ _
      _ ≤ 16 * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(-(3/5):ℝ) := by
        gcongr
        nlinarith only [Real.pi_lt_four]
      _ = 16 * (n:ℝ)^(-(1/10):ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn, show (1/2:ℝ) + -(3/5) = -(1/10) by norm_num]
      _ ≤ _ := by linarith only [hsm]

end PacketResidualPrincipal

end

section

open scoped BigOperators
open Finset

namespace PacketRationalGrid

private noncomputable def gridCharacter (q : ℕ) [NeZero q] (a : ZMod q) (k : ℤ) : ℂ :=
  ZMod.stdAddChar (a * (k : ZMod q))

private theorem gridCharacter_zero (q : ℕ) [NeZero q] (a : ZMod q) :
    gridCharacter q a 0 = 1 := by
  simp [gridCharacter, AddChar.map_zero_eq_one]

private theorem gridCharacter_add (q : ℕ) [NeZero q] (a : ZMod q) (j k : ℤ) :
    gridCharacter q a (j + k) = gridCharacter q a j * gridCharacter q a k := by
  simp only [gridCharacter, Int.cast_add, mul_add, AddChar.map_add_eq_mul]

private theorem gridCharacter_sum_zero (q : ℕ) [NeZero q] (k : ℤ)
    (hnz : (k : ZMod q) ≠ 0) :
    (∑ a : ZMod q, gridCharacter q a k) = 0 := by
  simpa [gridCharacter, hnz] using
    AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q)

private noncomputable def gridSum (q : ℕ) [NeZero q] (stride : ℤ) (c : ℂ)
    (m : ℕ) (k : ℤ) : ℂ :=
  ∑ a : ZMod q, gridCharacter q a (stride * k) *
    ∏ j ∈ range m, (1 + c * (gridCharacter q a (stride * (2 ^ j)) +
      gridCharacter q a (stride * (-(2 ^ j)))))

private theorem gridSum_succ (q : ℕ) [NeZero q] (stride : ℤ) (c : ℂ) (m : ℕ) (k : ℤ) :
    gridSum q stride c (m + 1) k =
      gridSum q stride c m k + c * (gridSum q stride c m (k + (2 : ℤ) ^ m) +
        gridSum q stride c m (k - (2 : ℤ) ^ m)) := by
  simp only [gridSum, prod_range_succ, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [sub_eq_add_neg, mul_add, gridCharacter_add]
  ring

private theorem gridSum_zero (q : ℕ) [NeZero q] (stride : ℤ) (c : ℂ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0) :
    ∀ (m : ℕ) (k : ℤ), (2 : ℤ) ^ m ≤ |k| →
      |k| + (2 : ℤ) ^ m - 1 < bound → gridSum q stride c m k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hsize hq
    simp only [pow_zero] at hsize hq
    have hk : k ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hsize
      omega
    simpa [gridSum] using gridCharacter_sum_zero q (stride * k) (hmode k hk (by omega))
  | succ m ih =>
    intro k hsize hq
    let r : ℤ := 2 ^ m
    have hr : 0 < r := pow_pos (by decide : (0 : ℤ) < 2) m
    have hstep : (2 : ℤ) ^ (m + 1) = 2 * r := by
      simp [r, pow_succ, mul_comm]
    rw [hstep] at hsize hq
    have hlu : |k| ≤ |k + r| + r := by
      simpa only [add_neg_cancel_right, abs_neg, abs_of_pos hr] using abs_add_le (k + r) (-r)
    have hll : |k| ≤ |k - r| + r := by
      simpa only [sub_add_cancel, abs_of_pos hr] using abs_add_le (k - r) r
    have huu : |k + r| ≤ |k| + r := by
      simpa only [abs_of_pos hr] using abs_add_le k r
    have hul : |k - r| ≤ |k| + r := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_pos hr] using abs_add_le k (-r)
    have hmid : gridSum q stride c m k = 0 := ih k (by change r ≤ |k|; omega)
      (by change |k| + r - 1 < bound; omega)
    have hupper : gridSum q stride c m (k + r) = 0 := ih (k + r)
      (by change r ≤ |k + r|; omega) (by change |k + r| + r - 1 < bound; omega)
    have hlower : gridSum q stride c m (k - r) = 0 := ih (k - r)
      (by change r ≤ |k - r|; omega) (by change |k - r| + r - 1 < bound; omega)
    rw [gridSum_succ]
    change gridSum q stride c m k +
      c * (gridSum q stride c m (k + r) + gridSum q stride c m (k - r)) = 0
    simp [hmid, hupper, hlower]

private theorem character_product_sum_of_frequency_gap (q : ℕ) [NeZero q]
    (stride : ℤ) (c : ℂ) (m : ℕ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0)
    (hq : (2 : ℤ) ^ m - 1 < bound) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + c * (gridCharacter q a (stride * ((2 : ℤ) ^ j)) +
        gridCharacter q a (stride * (-((2 : ℤ) ^ j)))))) = (q : ℂ) := by
  suffices h : gridSum q stride c m 0 = (q : ℂ) by
    rw [gridSum] at h
    simp only [mul_zero, gridCharacter_zero, one_mul] at h
    exact h
  induction m with
  | zero => simp [gridSum, gridCharacter_zero, ZMod.card]
  | succ m ih =>
    let r : ℤ := 2 ^ m
    have hr : 0 < r := pow_pos (by decide : (0 : ℤ) < 2) m
    have hstep : (2 : ℤ) ^ (m + 1) = 2 * r := by
      simp [r, pow_succ, mul_comm]
    rw [hstep] at hq
    have hprev : (2 : ℤ) ^ m - 1 < bound := by change r - 1 < bound; omega
    have hposmode : gridSum q stride c m r = 0 :=
      gridSum_zero q stride c bound hmode m r (by change r ≤ |r|; rw [abs_of_pos hr])
        (by change |r| + r - 1 < bound; rw [abs_of_pos hr]; omega)
    have hnegmode : gridSum q stride c m (-r) = 0 :=
      gridSum_zero q stride c bound hmode m (-r) (by change r ≤ |-r|; rw [abs_neg, abs_of_pos hr])
        (by change |-r| + r - 1 < bound; rw [abs_neg, abs_of_pos hr]; omega)
    rw [gridSum_succ]
    change gridSum q stride c m 0 +
      c * (gridSum q stride c m (0 + r) + gridSum q stride c m (0 - r)) = (q : ℂ)
    simp [ih hprev, hposmode, hnegmode]

/- The product of additive character factors has mean one when its degree is below the grid size. -/
private theorem gridCharacter_pair (q : ℕ) [NeZero q] (a : ZMod q) (k : ℤ) :
    gridCharacter q a k + gridCharacter q a (-k) =
      ((2 * Real.cos (2 * Real.pi * (a.val : ℝ) * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
  let x : ℝ := 2 * Real.pi * (a.val : ℝ) * (k : ℝ) / (q : ℝ)
  have hexp (j : ℤ) : gridCharacter q a j =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℤ) * j : ℤ) / (q : ℂ)) := by
    unfold gridCharacter
    have harg : a * (j : ZMod q) = ((↑(a.val) * j : ℤ) : ZMod q) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [harg, ZMod.stdAddChar_coe]
  have hpos : gridCharacter q a k = Complex.exp ((x : ℂ) * Complex.I) := by
    rw [hexp]
    congr 1
    dsimp [x]
    push_cast
    ring
  have hneg : gridCharacter q a (-k) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
    rw [hexp]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hpos, hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  change ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) +
    ((Real.cos x : ℂ) + ((-Real.sin x : ℝ) : ℂ) * Complex.I) = ((2 * Real.cos x : ℝ) : ℂ)
  push_cast
  ring

private theorem cosine_product_sum_of_frequency_gap (q : ℕ) [NeZero q]
    (stride : ℤ) (c : ℝ) (m : ℕ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0)
    (hq : (2 : ℤ) ^ m - 1 < bound) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + c * Real.cos
        (2 * Real.pi * (a.val : ℝ) * ((stride : ℝ) * (2 : ℝ) ^ j) / (q : ℝ)))) =
      (q : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  trans ∑ a : ZMod q, ∏ j ∈ range m,
      (1 + (c : ℂ) / 2 *
        (gridCharacter q a (stride * (2 : ℤ) ^ j) +
          gridCharacter q a (-(stride * (2 : ℤ) ^ j))))
  · refine sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [gridCharacter_pair]
    push_cast
    ring
  · simpa only [mul_neg] using
      character_product_sum_of_frequency_gap q stride ((c : ℂ) / 2) m bound hmode hq

/- The Riesz product with a real coefficient has mean one on the finite rational grid. -/
private theorem log_one_add_ge_quadratic {z : ℝ} (hlo : -(1 / 8 : ℝ) ≤ z)
    (hhi : z ≤ (1 / 8 : ℝ)) : z - z ^ 2 ≤ Real.log (1 + z) := by
  have hpos : 0 < 1 + z := by linarith
  have hbase : 0 ≤ 1 + (z ^ 2 - z) / 2 := by nlinarith [sq_nonneg z]
  have hexp : (1 + (z ^ 2 - z) / 2) ^ 2 ≤ Real.exp (z ^ 2 - z) := by
    calc
      _ ≤ Real.exp ((z ^ 2 - z) / 2) ^ 2 := by
        apply pow_le_pow_left₀ hbase _ 2
        simpa only [add_comm] using Real.add_one_le_exp ((z ^ 2 - z) / 2)
      _ = _ := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hsq : z ^ 2 ≤ 1 / 64 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 + z by linarith)
      (show 0 ≤ 1 / 8 - z by linarith)]
  have hcub : -(1 / 8 : ℝ) * z ^ 2 ≤ z ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ z + 1 / 8 by linarith) (sq_nonneg z)]
  have hpoly : 0 ≤ 1 + 3 * z - z ^ 2 + z ^ 3 := by nlinarith
  have hmult : 1 ≤ (1 + z) * Real.exp (z ^ 2 - z) := by
    calc
      1 ≤ (1 + z) * (1 + (z ^ 2 - z) / 2) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg z) hpoly]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hpos.le
  apply (Real.le_log_iff_exp_le hpos).2
  calc
    Real.exp (z - z ^ 2) = Real.exp (z - z ^ 2) * 1 := by rw [mul_one]
    _ ≤ Real.exp (z - z ^ 2) * ((1 + z) * Real.exp (z ^ 2 - z)) :=
      mul_le_mul_of_nonneg_left hmult (Real.exp_pos _).le
    _ = 1 + z := by
      rw [mul_left_comm, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]

private theorem grid_large_cos_count_of_mean (q : ℕ) [NeZero q] (m : ℕ)
    (c : ZMod q → ℕ → ℝ) (hlo : ∀ a j, -1 ≤ c a j) (hhi : ∀ a j, c a j ≤ 1)
    (hsum : (∑ a : ZMod q, ∏ j ∈ range m, (1 + c a j / 8)) = (q : ℝ)) :
    (((univ.filter fun a : ZMod q => (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a j).card : ℕ) : ℝ)
      ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  classical
  let product (a : ZMod q) := ∏ j ∈ range m, (1 + c a j / 8)
  let good := univ.filter fun a : ZMod q => (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a j
  change (good.card : ℝ) ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64)
  have hfactor (a : ZMod q) (j : ℕ) : 0 < 1 + c a j / 8 := by linarith [hlo a j]
  have hprod (a : ZMod q) : 0 < product a := prod_pos fun j _ => hfactor a j
  have hpoint (a : ZMod q) (j : ℕ) : c a j / 8 - 1 / 64 ≤ Real.log (1 + c a j / 8) := by
    refine le_trans ?_ (log_one_add_ge_quadratic
      (by linarith [hlo a j]) (by linarith [hhi a j]))
    nlinarith [mul_nonneg (show 0 ≤ 1 + c a j by linarith [hlo a j])
      (show 0 ≤ 1 - c a j by linarith [hhi a j])]
  have hg (a : ZMod q) (ha : a ∈ good) : Real.exp ((m : ℝ) / 64) ≤ product a := by
    have ha' := (mem_filter.mp ha).2
    apply (Real.le_log_iff_exp_le (hprod a)).1
    rw [Real.log_prod (fun j _ => (hfactor a j).ne')]
    calc
      (m : ℝ) / 64 ≤ ∑ j ∈ range m, (c a j / 8 - 1 / 64) := by
        rw [sum_sub_distrib, ← sum_div]
        simp only [sum_const, card_range, nsmul_eq_mul]
        linarith
      _ ≤ _ := sum_le_sum fun j _ => hpoint a j
  have hmass : Real.exp ((m : ℝ) / 64) * (good.card : ℝ) ≤ (q : ℝ) := calc
    _ = ∑ a ∈ good, Real.exp ((m : ℝ) / 64) := by simp [mul_comm]
    _ ≤ ∑ a ∈ good, product a := sum_le_sum hg
    _ ≤ ∑ a : ZMod q, product a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ good) fun a _ _ => (hprod a).le
    _ = _ := hsum
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos ((m : ℝ) / 64))).2 (by simpa [mul_comm] using hmass)

/- A rational grid of size greater than the largest product frequency has at most
q times exp(-m/64) points where the first m doubling cosines have sum at least m/4. -/
private theorem shifted_frequency_ne_zero (q d shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (k : ℤ) (hk : k ≠ 0) (hsize : |k| < (d : ℤ)) :
    ((((2 : ℤ) ^ shift * k : ℤ) : ZMod q)) ≠ 0 := by
  intro h
  have hdvd : (d : ℤ) ∣ (2 : ℤ) ^ shift * k :=
    (Int.natCast_dvd_natCast.mpr hd).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have habs : d ∣ (2 : ℕ) ^ shift * k.natAbs := by
    have htwo : (2 : ℤ).natAbs = 2 := by decide
    simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, htwo] using
      Int.natAbs_dvd_natAbs.mpr hdvd
  have hkabs : d ∣ k.natAbs := (hodd.coprime_two_right.pow_right shift).dvd_of_dvd_mul_left habs
  exact hk (Int.eq_zero_of_abs_lt_dvd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hkabs)) hsize)

/- An odd divisor of the grid size gives the same exponential tail bound for
every shifted block of doubling cosines whose unshifted degree is smaller. -/
theorem grid_shifted_large_cos_count (q d m shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hgap : (2 : ℤ) ^ m - 1 < (d : ℤ)) :
    (((univ.filter fun a : ZMod q =>
      (m : ℝ) / 4 ≤ ∑ j ∈ range m,
        Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))).card : ℕ) : ℝ)
      ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  apply grid_large_cos_count_of_mean q m _ (fun _ _ => Real.neg_one_le_cos _)
    (fun _ _ => Real.cos_le_one _)
  have hsum := cosine_product_sum_of_frequency_gap q ((2 : ℤ) ^ shift) (1 / 8) m d
    (shifted_frequency_ne_zero q d shift hd hodd) hgap
  simpa [Int.cast_pow, Int.cast_ofNat, ← pow_add, div_eq_mul_inv, mul_comm] using hsum

private theorem sum_range_blocks (f : ℕ → ℝ) (m k : ℕ) :
    (∑ j ∈ range (k * m), f j) = ∑ b ∈ range k, ∑ j ∈ range m, f (b * m + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/- The full orbit count, with the size of the final incomplete block controlled by
8m ≤ L. The odd divisor d controls the frequency gap in every full block. -/
theorem grid_full_orbit_large_cos_count (q d L m shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hgap : (2 : ℤ) ^ m - 1 < (d : ℤ))
    (hblockLen : 8 * m ≤ L) :
    (((univ.filter fun a : ZMod q =>
      (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
        Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))).card : ℕ) : ℝ)
      ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  classical
  let c (a : ZMod q) (j : ℕ) :=
    Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))
  let good := univ.filter fun a : ZMod q =>
    (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L, c a j
  change (good.card : ℝ) ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64)
  by_cases hm0 : m = 0
  · have hcard : good.card ≤ q := by
      simpa [ZMod.card] using card_le_card (subset_univ good)
    have hcard' : (good.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
    rw [hm0]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  let k := L / m
  let tail := L % m
  have hlength : k * m + tail = L := by
    simpa [k, tail, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div L m
  have hlength' : (k : ℝ) * (m : ℝ) + (tail : ℝ) = (L : ℝ) := by exact_mod_cast hlength
  have htail : (8 : ℝ) * (tail : ℝ) ≤ (L : ℝ) := by
    have htail_lt : tail < m := Nat.mod_lt _ hm
    have : 8 * tail ≤ L := by omega
    exact_mod_cast this
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast Nat.div_pos (show m ≤ L by omega) hm
  let mark (a : ZMod q) (b : ℕ) : ℝ :=
    if (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a (b * m + j) then 1 else 0
  have hmark (a : ZMod q) (b : ℕ) : 0 ≤ mark a b := by
    unfold mark
    split <;> norm_num
  have hblock (a : ZMod q) (b : ℕ) :
      (∑ j ∈ range m, c a (b * m + j)) ≤ (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * mark a b := by
    unfold mark
    split
    · calc
        _ ≤ ∑ _j ∈ range m, (1 : ℝ) := sum_le_sum fun _j _ => Real.cos_le_one _
        _ = _ := by simp; ring
    · rename_i h
      simp only [mul_zero, add_zero]
      exact le_of_lt (lt_of_not_ge h)
  have hweight (a : ZMod q) (ha : a ∈ good) : (k : ℝ) / 8 ≤ ∑ b ∈ range k, mark a b := by
    have hres := (mem_filter.mp ha).2
    have htail_sum : (∑ j ∈ range tail, c a (k * m + j)) ≤ (tail : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ range tail, (1 : ℝ) := sum_le_sum fun _j _ => Real.cos_le_one _
        _ = _ := by simp
    have hmain_sum : (∑ b ∈ range k, ∑ j ∈ range m, c a (b * m + j)) ≤
        (k : ℝ) * (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * (∑ b ∈ range k, mark a b) := by
      calc
        _ ≤ ∑ b ∈ range k, ((m : ℝ) / 4 + (3 * (m : ℝ) / 4) * mark a b) :=
          sum_le_sum fun b _ => hblock a b
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
    have hwhole : (49 / 100 : ℝ) * (L : ℝ) ≤
        (k : ℝ) * (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * (∑ b ∈ range k, mark a b) + tail := by
      rw [← hlength, sum_range_add, sum_range_blocks] at hres
      have hres' : (49 / 100 : ℝ) * (L : ℝ) ≤
          (∑ b ∈ range k, ∑ j ∈ range m, c a (b * m + j)) +
            (∑ j ∈ range tail, c a (k * m + j)) := by simpa only [hlength] using hres
      exact hres'.trans (add_le_add hmain_sum htail_sum)
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ hm'
    nlinarith only [hwhole, hlength', htail, Nat.cast_nonneg (α := ℝ) L]
  have hcolumn (b : ℕ) : (∑ a : ZMod q, mark a b) ≤
      (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
    calc
      _ = ((univ.filter fun a : ZMod q =>
          (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a (b * m + j)).card : ℝ) := by
        simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        simpa only [c, Nat.add_assoc] using
          grid_shifted_large_cos_count q d m (shift + b * m) hd hodd hgap
  have hmass : (k : ℝ) / 8 * (good.card : ℝ) ≤
      (k : ℝ) * ((q : ℝ) * Real.exp (-(m : ℝ) / 64)) := calc
    _ = ∑ a ∈ good, (k : ℝ) / 8 := by simp [mul_comm]
    _ ≤ ∑ a ∈ good, ∑ b ∈ range k, mark a b := sum_le_sum hweight
    _ ≤ ∑ a : ZMod q, ∑ b ∈ range k, mark a b := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ good)
      exact fun a _ _ => sum_nonneg fun b _ => hmark a b
    _ = ∑ b ∈ range k, ∑ a : ZMod q, mark a b := sum_comm
    _ ≤ ∑ _b ∈ range k, (q : ℝ) * Real.exp (-(m : ℝ) / 64) :=
      sum_le_sum fun b _ => hcolumn b
    _ = _ := by simp
  apply le_of_mul_le_mul_left _ hk
  calc
    (k : ℝ) * (good.card : ℝ) = 8 * ((k : ℝ) / 8 * (good.card : ℝ)) := by ring
    _ ≤ 8 * ((k : ℝ) * ((q : ℝ) * Real.exp (-(m : ℝ) / 64))) :=
      mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = _ := by ring

/- Taking the block size to be one tenth of the binary logarithm of the
odd divisor gives a fixed power saving uniformly in the orbit shift. -/
theorem grid_full_orbit_power_count (q d L shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hblockLen : 8 * (Nat.log 2 d / 10) ≤ L) :
    (((univ.filter fun a : ZMod q =>
      (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
        Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))).card : ℕ) : ℝ)
      ≤ 8 * Real.exp (1 / 64) * (q : ℝ) * (d : ℝ) ^ (-(1 / (640 * Real.log 2))) := by
  let m := Nat.log 2 d / 10
  have hdpos : 0 < d := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hdpos' : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hg : (2 : ℤ) ^ m - 1 < (d : ℤ) := by
    have hnat : (2 : ℕ) ^ m ≤ d :=
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
        (Nat.pow_log_le_self 2 hdpos.ne')
    have hint : (2 : ℤ) ^ m ≤ (d : ℤ) := by exact_mod_cast hnat
    omega
  have hlog : Real.log (d : ℝ) ≤ 10 * ((m : ℝ) + 1) * Real.log 2 := by
    have hexponent : Nat.log 2 d + 1 ≤ 10 * (m + 1) := by
      dsimp [m]
      omega
    have hnat : d ≤ (2 : ℕ) ^ (10 * (m + 1)) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) d).le.trans
        (Nat.pow_le_pow_right (by decide) hexponent)
    have hreal : (d : ℝ) ≤ (2 : ℝ) ^ (10 * (m + 1)) := by exact_mod_cast hnat
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      Real.log_le_log hdpos' hreal
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdecay : Real.exp (-(m : ℝ) / 64) ≤
      Real.exp (1 / 64) * (d : ℝ) ^ (-(1 / (640 * Real.log 2))) := by
    rw [Real.rpow_def_of_pos hdpos', ← Real.exp_add, Real.exp_le_exp]
    have hratio : Real.log (d : ℝ) / (640 * Real.log 2) ≤ ((m : ℝ) + 1) / 64 := by
      rw [div_le_iff₀ (show 0 < 640 * Real.log 2 by positivity)]
      nlinarith only [hlog]
    rw [show Real.log (d : ℝ) * -(1 / (640 * Real.log 2)) =
      -(Real.log (d : ℝ) / (640 * Real.log 2)) by ring]
    linarith only [hratio]
  calc
    _ ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64) :=
      grid_full_orbit_large_cos_count q d L m shift hd hodd hg hblockLen
    _ ≤ 8 * (q : ℝ) * (Real.exp (1 / 64) * (d : ℝ) ^ (-(1 / (640 * Real.log 2)))) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = _ := by ring

end PacketRationalGrid

end

section

namespace PacketResidualPrincipal

open Finset Filter MeasureTheory
open scoped BigOperators

def poleOddPart (q : ℕ) : ℕ := q / 2^(q.factorization 2)

theorem poleOddPart_dvd (q : ℕ) : poleOddPart q ∣ q := Nat.ordCompl_dvd q 2

theorem poleOddPart_odd {q : ℕ} (hq : 0 < q) : Odd (poleOddPart q) :=
  Nat.coprime_two_right.mp (Nat.coprime_ordCompl Nat.prime_two hq.ne').symm

noncomputable def resonantNarrowNumerators (n P L q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (q+1)).filter (fun a => a.Coprime q ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, t ∈ poleOwnedArc n P q a ∧ t ∈ polePacketBand L)

theorem mem_resonantNarrowNumerators {n P L q a : ℕ} :
    a ∈ resonantNarrowNumerators n P L q ↔
      a ≤ q ∧ a.Coprime q ∧
        ∃ t ∈ Set.Icc (0:ℝ) 1, t ∈ poleOwnedArc n P q a ∧ t ∈ polePacketBand L := by
  simp only [resonantNarrowNumerators, Finset.mem_filter, Finset.mem_range]
  exact and_congr_left' Nat.lt_succ_iff

theorem reduced_numerator_card_le_riesz (q L : ℕ) (hq : 1 < q) (s : Finset ℕ)
    (hs : ∀ a ∈ s, a ≤ q ∧ a.Coprime q ∧
      (49/100:ℝ)*(L:ℝ) ≤ cosinePacket L ((a:ℝ)/q))
    (hblock : 8*(Nat.log 2 (poleOddPart q)/10) ≤ L) :
    (s.card : ℝ) ≤ oddGridConstant*(q:ℝ)*(poleOddPart q:ℝ)^(-oddGridExponent) := by
  classical
  let _ : NeZero q := ⟨by omega⟩
  let A := Finset.univ.filter (fun a : ZMod q =>
    (49/100:ℝ)*(L:ℝ) ≤ ∑ j ∈ Finset.range L,
      Real.cos (2*Real.pi*(a.val:ℝ)*(2:ℝ)^(1+j)/(q:ℝ)))
  have halt (a : ℕ) (ha : a ∈ s) : a < q := by
    obtain ⟨hle,hcop,_⟩ := hs a ha
    by_contra! hge
    have h : a = q := by omega
    subst a
    have hq1 : q = 1 := by simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] using hcop
    omega
  have hcard : s.card ≤ A.card := by
    apply card_le_card_of_injOn (fun a : ℕ => (a : ZMod q))
    · intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt (halt a ha)]
      apply (hs a ha).2.2.trans_eq
      unfold cosinePacket cosineWave
      apply sum_congr rfl
      intro j _
      apply congrArg Real.cos
      rw [Nat.add_comm 1 j]
      ring
    · intro a ha b hb hab
      have he := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (halt a ha), ZMod.val_natCast_of_lt (halt b hb)] at he
      exact he
  apply (Nat.cast_le.mpr hcard : (s.card:ℝ) ≤ A.card).trans
  exact PacketRationalGrid.grid_full_orbit_power_count q (poleOddPart q) L 1
    (poleOddPart_dvd q) (poleOddPart_odd (by omega)) hblock

theorem poleCutoff_sq_le (n : ℕ) : poleCutoff n ^ 2 ≤ n := by
  have hp : (poleCutoff n:ℝ) ≤ (n:ℝ)^(2/5:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hn : n = 0
  · subst n
    simp [poleCutoff, Real.zero_rpow (by norm_num : (2/5:ℝ) ≠ 0)]
  · have hR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hsqrt : (poleCutoff n:ℝ) ≤ Real.sqrt (n:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact hp.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num))
    have hsq := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hsqrt
    exact_mod_cast hsq

theorem oddPart_blockLength_le {n q : ℕ} (hq : 0 < q) (hP : q ≤ poleCutoff n) :
    8*(Nat.log 2 (poleOddPart q)/10) ≤ poleLength n := by
  have hs : q^2 ≤ n := (Nat.pow_le_pow_left hP _).trans (poleCutoff_sq_le n)
  have hlogQ : 2 * Nat.log 2 q ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hq.ne') _).trans hs
  have hlogD : Nat.log 2 (poleOddPart q) ≤ Nat.log 2 q :=
    Nat.log_mono_right (Nat.le_of_dvd hq (poleOddPart_dvd q))
  have hL : Nat.log 2 n / 2 ≤ poleLength n := le_max_right ..
  omega

theorem resonantNarrowNumerators_center (n P L q : ℕ) (hL : 0 < L)
    (hvar : ∀ a : ℕ, ∀ t ∈ poleOwnedArc n P q a,
      |cosinePacket L ((a:ℝ)/q)-cosinePacket L t| ≤ (1/10000:ℝ)) :
    ∀ a ∈ resonantNarrowNumerators n P L q,
      a ≤ q ∧ a.Coprime q ∧ (49/100:ℝ)*(L:ℝ) ≤ cosinePacket L ((a:ℝ)/q) := by
  intro a ha
  obtain ⟨haq,hc,t,ht01,htarc,htband⟩ := mem_resonantNarrowNumerators.mp ha
  have hLR : (0:ℝ) < L := by exact_mod_cast hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hlarge : (1/2:ℝ) < cosinePacket L t / (L:ℝ) := htband
  have hlarge' := (lt_div_iff₀ hLR).mp hlarge
  have hv := hvar a t htarc
  have habs := neg_abs_le (cosinePacket L ((a:ℝ)/q)-cosinePacket L t)
  exact ⟨haq,hc,by linarith only [hlarge',hv,habs,hL1]⟩

theorem resonantNarrowNumerators_card_le (n q : ℕ) (hq : 1 < q) (hP : q ≤ poleCutoff n)
    (hvar : ∀ a : ℕ, ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |cosinePacket (poleLength n) ((a:ℝ)/q)-cosinePacket (poleLength n) t| ≤ 1/10000) :
    ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) ≤
      oddGridConstant*(q:ℝ)*(poleOddPart q:ℝ)^(-oddGridExponent) :=
  reduced_numerator_card_le_riesz q (poleLength n) hq _
    (resonantNarrowNumerators_center n (poleCutoff n) (poleLength n) q (poleLength_pos n) hvar)
    (oddPart_blockLength_le (by omega) hP)

noncomputable def largeOddConductorMultiples (n B r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (poleCutoff n)).filter (fun q => r ∣ q ∧ poleLog n ^ B < poleOddPart q)

theorem mem_largeOddConductorMultiples {n B r q : ℕ} :
    q ∈ largeOddConductorMultiples n B r ↔
      0 < q ∧ q ≤ poleCutoff n ∧ r ∣ q ∧ poleLog n ^ B < poleOddPart q := by
  simp only [largeOddConductorMultiples, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem resonant_large_odd_conductor_log_power (n B r A : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hB : 640*(A+3) ≤ B)
    (hvar : ∀ q a : ℕ, 0 < q → ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |cosinePacket (poleLength n) ((a:ℝ)/q)-cosinePacket (poleLength n) t| ≤ 1/10000) :
    (∑ q ∈ largeOddConductorMultiples n B r,
      ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
        (r:ℝ)/(q.totient:ℝ)^2) ≤
      27 * oddGridConstant / (poleLog n:ℝ)^A := by
  let S := largeOddConductorMultiples n B r
  let V := fun q => ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ)
  let u := poleLog n
  let C := oddGridConstant / (u:ℝ)^(A+3)
  have hC : 0 ≤ C := div_nonneg oddGridConstant_pos.le (by positivity)
  have hprelim : (∑ q ∈ S, V q * (r:ℝ)/(q.totient:ℝ)^2) ≤
      C * (((Nat.log 2 (poleCutoff n):ℝ)+1)^2*((Nat.log 2 (poleCutoff n):ℝ)+2)) := by
    refine weighted_rational_grid_le hr S ?_ V C hC ?_
    · intro q hq
      obtain ⟨hq₀,hqP,hrq,_⟩ := mem_largeOddConductorMultiples.mp hq
      exact ⟨hq₀,hqP,hrq⟩
    · intro q hq
      obtain ⟨hq₀,hqP,_,hodd⟩ := mem_largeOddConductorMultiples.mp hq
      have huB : 1 ≤ u ^ B := Nat.one_le_pow _ _ (poleLog_pos n)
      have hq' : 1 < q := (huB.trans_lt hodd).trans_le (Nat.le_of_dvd hq₀ (poleOddPart_dvd q))
      have hriesz := resonantNarrowNumerators_card_le n q hq' hqP (fun a => hvar q a hq₀)
      calc
        V q ≤ _ := hriesz
        _ ≤ (oddGridConstant*(q:ℝ)) * (1/(u:ℝ)^(A+3)) :=
          mul_le_mul_of_nonneg_left (oddGrid_decay_le_inv_nat_pow (poleLog_pos n) hodd hB)
            (mul_nonneg oddGridConstant_pos.le (Nat.cast_nonneg _))
        _ = C*(q:ℝ) := by dsimp only [C]; ring
  have hlog : (Nat.log 2 (poleCutoff n):ℝ) ≤ (u:ℝ) := by
    exact_mod_cast Nat.log_mono_right ((poleCutoff_le n hn).trans (Nat.le_add_right n 2))
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast poleLog_pos n
  have huR : (0:ℝ) < u := by positivity
  apply hprelim.trans
  calc
    _ ≤ C*((3*(u:ℝ))^2 * (3*(u:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hlog,hu1]) 2)
        (by linarith only [hlog,hu1]) (by positivity) (by positivity)
    _ = _ := by
      change C*((3*(u:ℝ))^2 * (3*(u:ℝ))) = 27*oddGridConstant/(u:ℝ)^A
      dsimp only [C]
      rw [pow_add]
      field_simp
      ring

theorem eventually_resonant_large_odd_conductor_weight :
    ∀ᶠ n : ℕ in atTop, ∀ A B r : ℕ, 0 < r → 640*(A+3) ≤ B →
      (∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) ≤
        27 * oddGridConstant / (poleLog n:ℝ)^A := by
  filter_upwards [eventually_ge_atTop 1, pole_ownedArc_targets] with n hn htarget A B r hr hB
  exact resonant_large_odd_conductor_log_power n B r A hn hr hB
    (fun q a hq t ht => (htarget q a hq t ht).2)

theorem integral_zero_of_inactive_resonant_arc (n P L q a : ℕ) (haq : a ≤ q)
    (hc : a.Coprime q) (hinactive : a ∉ resonantNarrowNumerators n P L q) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, (poleOwnedArc n P q a ∩ polePacketBand L).indicator f t) = 0 := by
  calc
    _ = ∫ _t in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      apply Set.indicator_of_notMem
      intro h
      exact hinactive (mem_resonantNarrowNumerators.mpr ⟨haq,hc,t,ht,h⟩)
    _ = 0 := intervalIntegral.integral_zero

theorem resonant_large_odd_sum_of_domination (n B r : ℕ) (term : ℕ → ℕ → ℝ) (M : ℝ)
    (hzero : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        a ∉ resonantNarrowNumerators n (poleCutoff n) (poleLength n) q → term q a = 0)
    (hbound : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ resonantNarrowNumerators n (poleCutoff n) (poleLength n) q,
        term q a ≤ M*((r:ℝ)/(q.totient:ℝ)^2)) :
    (∑ q ∈ largeOddConductorMultiples n B r,
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q), term q a) ≤
      M*(∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  let R := resonantNarrowNumerators n (poleCutoff n) (poleLength n) q
  let A := (Finset.range (q+1)).filter (fun a => a.Coprime q)
  have hsub : R ⊆ A := by
    intro a ha
    obtain ⟨haq,hc,_⟩ := mem_resonantNarrowNumerators.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩
  have heq := sum_subset hsub (fun a ha hna => hzero q hq a ha hna)
  change (∑ a ∈ A, term q a) ≤ M*((R.card:ℝ)*(r:ℝ)/(q.totient:ℝ)^2)
  rw [← heq]
  calc
    _ ≤ ∑ _a ∈ R, M*((r:ℝ)/(q.totient:ℝ)^2) := sum_le_sum (hbound q hq)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem interval_resonant_large_odd_of_domination (n B r : ℕ)
    (f : ℕ → ℕ → ℝ → ℝ) (M : ℝ)
    (hint : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        IntervalIntegrable
          ((poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator (f q a))
          volume 0 1)
    (hbound : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ resonantNarrowNumerators n (poleCutoff n) (poleLength n) q,
        (∫ t in (0:ℝ)..1,
          (poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator
            (f q a) t) ≤ M*((r:ℝ)/(q.totient:ℝ)^2)) :
    (∫ t in (0:ℝ)..1, ∑ q ∈ largeOddConductorMultiples n B r,
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator
          (f q a) t) ≤
      M*(∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) := by
  let G (q a : ℕ) := (poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator
    (f q a)
  let R (q : ℕ) := (Finset.range (q+1)).filter (fun a => a.Coprime q)
  change (∫ t in (0:ℝ)..1, ∑ q ∈ largeOddConductorMultiples n B r,
    ∑ a ∈ R q, G q a t) ≤ _
  have hInt (q : ℕ) (hq : q ∈ largeOddConductorMultiples n B r) :
      IntervalIntegrable (fun t => ∑ a ∈ R q, G q a t) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (R q) (hint q hq)
  rw [intervalIntegral.integral_finsetSum hInt]
  have hEq : (∑ q ∈ largeOddConductorMultiples n B r, ∫ t in (0:ℝ)..1,
      ∑ a ∈ R q, G q a t) =
      ∑ q ∈ largeOddConductorMultiples n B r, ∑ a ∈ R q, ∫ t in (0:ℝ)..1, G q a t := by
    apply sum_congr rfl
    intro q hq
    exact intervalIntegral.integral_finsetSum (hint q hq)
  rw [hEq]
  apply resonant_large_odd_sum_of_domination n B r (fun q a => ∫ t in (0:ℝ)..1, G q a t) M
  · intro q hq a ha hna
    obtain ⟨ha', hc⟩ := mem_filter.mp ha
    exact integral_zero_of_inactive_resonant_arc n (poleCutoff n) (poleLength n) q a
      (Nat.lt_succ_iff.mp (mem_range.mp ha')) hc hna _
  · exact hbound

end PacketResidualPrincipal

end

section

namespace PacketResidualPrincipal

open Finset Filter MeasureTheory
open scoped BigOperators Topology

noncomputable def largeOddDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (poleCutoff n)).filter (fun q => poleLog n ^ B < poleOddPart q)

noncomputable def ownedResonantBand (n q a : ℕ) : Set ℝ :=
  poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)

theorem ownedResonantBand_measurable (n q a : ℕ) : MeasurableSet (ownedResonantBand n q a) := by
  have hArc : MeasurableSet (poleOwnedArc n (poleCutoff n) q a) :=
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hPacket : Continuous (fun t => cosinePacket (poleLength n) t / (poleLength n : ℝ)) :=
    (cosinePacket_continuous _).div_const _
  exact hArc.inter (isOpen_lt continuous_const hPacket).measurableSet

theorem largeOddConductorMultiples_eq_filter (n B r : ℕ) :
    largeOddConductorMultiples n B r = (largeOddDenominators n B).filter (fun q => r ∣ q) := by
  ext q
  simp only [largeOddConductorMultiples, largeOddDenominators, mem_filter]
  tauto

noncomputable def weightedWindowEnergy (n B : ℕ) (coefficient : ℕ → ℕ → ℂ)
    (window : ℝ → ℂ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∑ q ∈ largeOddDenominators n B,
    ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
      (ownedResonantBand n q a).indicator
        (fun u => ‖coefficient q a * window (u-(a:ℝ)/q)‖^2) t

theorem masked_translated_window_const_mul (mask : Set ℝ) (window : ℝ → ℂ) (c : ℝ)
    (z : ℂ) :
    (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖z * window (u-c)‖^2) t) =
      ‖z‖^2 * (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖window (u-c)‖^2) t) := by
  have hpoint (t : ℝ) : mask.indicator (fun u => ‖z * window (u-c)‖^2) t =
      ‖z‖^2 * mask.indicator (fun u => ‖window (u-c)‖^2) t := by
    by_cases ht : t ∈ mask
    · simp only [Set.indicator_of_mem ht, norm_mul, mul_pow]
    · simp only [Set.indicator_of_notMem ht, mul_zero]
  simp_rw [hpoint]
  exact intervalIntegral.integral_const_mul ..

theorem weightedWindowEnergy_le_conductor_count (n B r : ℕ)
    (coefficient : ℕ → ℕ → ℂ) (window : ℝ → ℂ) (E : ℝ)
    (hContinuous : Continuous window) (hE : 0 ≤ E)
    (hMasked : ∀ (c : ℝ) (mask : Set ℝ), MeasurableSet mask →
      (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖window (u-c)‖^2) t) ≤ E)
    (hZero : ∀ q ∈ largeOddDenominators n B,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        ¬r ∣ q → coefficient q a = 0)
    (hCoeff : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        ‖coefficient q a‖^2 ≤ (r:ℝ)/(q.totient:ℝ)^2) :
    weightedWindowEnergy n B coefficient window ≤
      E * (∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) := by
  let f (q a : ℕ) (t : ℝ) := ‖coefficient q a * window (t-(a:ℝ)/q)‖^2
  let N (q : ℕ) := (Finset.range (q+1)).filter (fun a => a.Coprime q)
  let W (q a : ℕ) := (ownedResonantBand n q a).indicator (f q a)
  have hFilter (t : ℝ) :
      (∑ q ∈ largeOddDenominators n B, ∑ a ∈ N q, W q a t) =
        ∑ q ∈ largeOddConductorMultiples n B r, ∑ a ∈ N q, W q a t := by
    rw [largeOddConductorMultiples_eq_filter, sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hrq : r ∣ q
    · rw [ite_eq_left hrq]
    · rw [ite_eq_right hrq]
      apply sum_eq_zero
      intro a ha
      have hz := hZero q hq a ha hrq
      change (ownedResonantBand n q a).indicator (f q a) t = 0
      by_cases ht : t ∈ ownedResonantBand n q a
      · simp only [Set.indicator_of_mem ht, f, hz, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · exact Set.indicator_of_notMem ht _
  change (∫ t in (0:ℝ)..1, ∑ q ∈ largeOddDenominators n B, ∑ a ∈ N q, W q a t) ≤ _
  simp_rw [hFilter]
  apply interval_resonant_large_odd_of_domination n B r f E
  · intro q _ a _
    have hf : Continuous (f q a) := by
      dsimp [f]
      fun_prop
    have hi := hf.intervalIntegrable (μ := volume) (0:ℝ) 1
    exact ⟨hi.1.indicator (ownedResonantBand_measurable ..),
      hi.2.indicator (ownedResonantBand_measurable ..)⟩
  · intro q hq a ha
    obtain ⟨haq,hcop,_⟩ := mem_resonantNarrowNumerators.mp ha
    have hn : a ∈ N q := mem_filter.mpr ⟨mem_range.mpr (by omega),hcop⟩
    have hC := hCoeff q hq a hn
    let mask := ownedResonantBand n q a
    change (∫ t in (0:ℝ)..1, mask.indicator (f q a) t) ≤ _
    calc
      _ = ‖coefficient q a‖^2 *
          (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖window (u-(a:ℝ)/q)‖^2) t) :=
        masked_translated_window_const_mul mask window _ _
      _ ≤ ‖coefficient q a‖^2 * E :=
        mul_le_mul_of_nonneg_left (hMasked _ mask (ownedResonantBand_measurable ..)) (sq_nonneg _)
      _ ≤ ((r:ℝ)/(q.totient:ℝ)^2) * E := mul_le_mul_of_nonneg_right hC hE
      _ = _ := mul_comm ..

end PacketResidualPrincipal

end

section

namespace PacketWindowPlancherel

open Complex MeasureTheory FourierTransform Set
open scoped SchwartzMap FourierTransform ContDiff ComplexInnerProductSpace

-- The ordinary Fourier integral and the L² transform agree by smooth testing.
-- This argument is adapted from ShortProgressionsMeanTheta.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a1e65c48/lean/Conjectures/Goldbach/ShortProgressionsMeanTheta.lean

private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h


theorem compact_window_energy_le {f : ℝ → ℂ} {a b B : ℝ}
    (hab : a ≤ b)
    (hContinuous : ContinuousOn f (Icc a b))
    (hSupport : ∀ t ∉ Icc a b, f t = 0)
    (hBound : ∀ t ∈ Icc a b, ‖f t‖ ≤ B) :
    Integrable (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) ∧
      (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2) ≤ (b - a) * B ^ 2 := by
  have hCut : (Icc a b).indicator f = f := by
    funext t
    by_cases ht : t ∈ Icc a b
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht, hSupport t ht]
  have hCutSquare :
      (Icc a b).indicator (fun t => ‖f t‖ ^ 2) = (fun t => ‖f t‖ ^ 2) := by
    funext t
    by_cases ht : t ∈ Icc a b
    · exact Set.indicator_of_mem ht _
    · simp [Set.indicator_of_notMem ht, hSupport t ht]
  have hfLocal := hContinuous.integrableOn_Icc (μ := volume)
  have hSquareLocal := (hContinuous.norm.pow 2).integrableOn_Icc (μ := volume)
  have hfI : Integrable f := hCut ▸ (integrable_indicator_iff measurableSet_Icc).2 hfLocal
  have hf2 : MemLp f 2 :=
    (memLp_two_iff_integrable_sq_norm hfI.aestronglyMeasurable).mpr
      (hCutSquare ▸ (integrable_indicator_iff measurableSet_Icc).2 hSquareLocal)
  have hFourier := box_plancherel hfI hf2
  refine ⟨hFourier.1, ?_⟩
  calc
    _ = ∫ t : ℝ, ‖f t‖ ^ 2 := hFourier.2
    _ = ∫ t in Icc a b, ‖f t‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc, hCutSquare]
    _ ≤ ∫ _t in Icc a b, B ^ 2 :=
      setIntegral_mono_on hSquareLocal continuous_const.integrableOn_Icc measurableSet_Icc
        (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hBound t ht) _)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]

open GoldbachTwistedMellin

set_option maxHeartbeats 1000000 in
theorem tapered_mode_energy_le {X a b : ℝ} (hX : 1 ≤ X) (ha : X ≤ a)
    (hab : a + 1 ≤ b) (hb : b + 1 ≤ 2 * X) {s : ℂ} (hσ : s.re ≤ 1) :
    Integrable (fun t : ℝ => ‖transform a b (2 * Real.pi * t) s‖ ^ 2) ∧
      (∫ t : ℝ, ‖transform a b (2 * Real.pi * t) s‖ ^ 2) ≤ X ^ (2 * s.re - 1) := by
  let g (x : ℝ) : ℂ := (taper a b x : ℂ) * (x : ℂ) ^ (s - 1)
  have hX0 := zero_lt_one.trans_le hX
  have ha0 := hX0.trans_le ha
  have hab' : a ≤ b + 1 := by linarith
  have hContinuous : ContinuousOn g (Icc a (b + 1)) := by
    apply ((continuous_ofReal.comp (continuous_taper a b)).continuousOn).mul
    intro x hx
    exact (differentiableAt_id.ofReal_cpow_const (s - 1) (ha0.trans_le hx.1).ne').continuousAt
      |>.continuousWithinAt
  have hSupport (x : ℝ) (hx : x ∉ Icc a (b + 1)) : g x = 0 := by
    by_cases hl : x ≤ a
    · simp [g, taper_left hl]
    · have hr : b + 1 ≤ x := by
        by_contra! hh
        exact hx ⟨(lt_of_not_ge hl).le, hh.le⟩
      simp [g, taper_right hr]
  have hBound (x : ℝ) (hx : x ∈ Icc a (b + 1)) : ‖g x‖ ≤ X ^ (s.re - 1) := by
    have hx0 := ha0.trans_le hx.1
    have hTaper0 : 0 ≤ taper a b x := le_max_left _ _
    have hTaper1 : taper a b x ≤ 1 :=
      max_le zero_le_one ((min_le_right ..).trans (min_le_left ..))
    have hRe : (s - 1).re = s.re - 1 := by simp
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hTaper0,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, hRe]
    calc
      _ ≤ 1 * x ^ (s.re - 1) := mul_le_mul_of_nonneg_right hTaper1 (Real.rpow_nonneg hx0.le _)
      _ ≤ _ := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_nonpos hX0 (ha.trans hx.1) (sub_nonpos.mpr hσ)
  have hTransform (t : ℝ) : transform a b (2 * Real.pi * t) s = 𝓕 g (-t) := by
    rw [transform_eq_taper_integral ha0 hab, intervalIntegral.integral_of_le hab',
      Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ioc a (b + 1)
    · rw [Set.indicator_of_mem hx, smul_eq_mul]
      have hPhase : -2 * Real.pi * x * -t = (2 * Real.pi * t) * x := by ring
      simp only [density, phase, g, hPhase]
      ring
    · rw [Set.indicator_of_notMem hx, smul_eq_mul]
      have hZero : g x = 0 := by
        by_cases hl : x ≤ a
        · simp [g, taper_left hl]
        · have hr : b + 1 ≤ x := by
            by_contra! hh
            exact hx ⟨lt_of_not_ge hl, hh.le⟩
          simp [g, taper_right hr]
      rw [hZero, mul_zero]
  have he := compact_window_energy_le hab' hContinuous hSupport hBound
  refine ⟨?_, ?_⟩
  · simp_rw [hTransform]
    exact he.1.comp_neg
  calc
    _ = ∫ t : ℝ, ‖𝓕 g (-t)‖ ^ 2 := by simp_rw [hTransform]
    _ = ∫ t : ℝ, ‖𝓕 g t‖ ^ 2 :=
      integral_neg_eq_self (fun t : ℝ => ‖𝓕 g t‖ ^ 2) (volume : Measure ℝ)
    _ ≤ (b + 1 - a) * (X ^ (s.re - 1)) ^ 2 := he.2
    _ ≤ X * (X ^ (s.re - 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [ha, hb]) (sq_nonneg _)
    _ = X ^ (1 : ℝ) * (X ^ (s.re - 1)) ^ 2 := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_add hX0]
      congr 1
      push_cast
      ring

theorem tapered_mode_masked_energy_le {X a b : ℝ} (hX : 1 ≤ X) (ha : X ≤ a)
    (hab : a + 1 ≤ b) (hb : b + 1 ≤ 2 * X) {s : ℂ} (hσ : s.re ≤ 1)
    (c : ℝ) {M : Set ℝ} (hM : MeasurableSet M) :
    (∫ t in (0 : ℝ)..1, M.indicator (fun u => ‖transform a b (2 * Real.pi * (u - c)) s‖ ^ 2) t)
      ≤ X ^ (2 * s.re - 1) := by
  let g (t : ℝ) := ‖transform a b (2 * Real.pi * t) s‖ ^ 2
  have hE := tapered_mode_energy_le hX ha hab hb hσ
  have hShift : Integrable (fun t : ℝ => g (t - c)) := by
    simpa only [sub_eq_add_neg] using hE.1.comp_add_right (-c)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hM]
  change (∫ t in Ioc (0 : ℝ) 1 ∩ M, g (t - c)) ≤ _
  calc
    _ ≤ ∫ t : ℝ, g (t - c) :=
      setIntegral_le_integral hShift (ae_of_all _ (fun _ => sq_nonneg _))
    _ = ∫ t : ℝ, g t := by
      simp only [sub_eq_add_neg]
      exact integral_add_right_eq_self (μ := volume) g (-c)
    _ ≤ _ := hE.2

end PacketWindowPlancherel

end

section

open Finset Filter MeasureTheory Set GoldbachTwistedMellin DeepThreeQuarters
open scoped Classical Topology Interval

noncomputable section

namespace PacketCanonicalDiscrepancy

def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(2/5 : ℝ)⌋₊

def resonantMask (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ)/q| ≤ (cutoff n : ℝ) / ((q : ℝ) * (n : ℝ))} ∩
  {t : ℝ | (1/2 : ℝ) <
    (∑ j ∈ range (length n), Real.cos (2 * Real.pi * (2 : ℝ)^(j+1) * t)) / (length n : ℝ)}

theorem measurable_resonantMask (n q a : ℕ) : MeasurableSet (resonantMask n q a) := by
  unfold resonantMask
  refine MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const) ?_
  refine measurableSet_lt measurable_const (Continuous.measurable ?_)
  refine (continuous_finsetSum _ (fun j _ => ?_)).div_const _
  fun_prop

-- Adapted from GoldbachCorrectionBands.continuous_mellin_band in BinaryShiftExceptionUnion.
/- The contour error meets any fixed multiple of the residual budget eventually. -/
end PacketCanonicalDiscrepancy
end

end

section

namespace PacketFiniteModeEnergy

open MeasureTheory
open scoped BigOperators

theorem square_sum_integral_le {ι κ : Type*}
    (modes : Finset ι) (arcs : Finset κ)
    (mask : κ → Set ℝ) (f : ι → κ → ℝ → ℂ)
    (hMask : ∀ a, MeasurableSet (mask a)) (hContinuous : ∀ i a, Continuous (f i a)) :
    (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator
      (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2) t) ≤
      (modes.card : ℝ) * ∑ i ∈ modes,
        ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator (fun u => ‖f i a u‖ ^ 2) t := by
  let modeTerm (i : ι) (a : κ) := (mask a).indicator (fun u => ‖f i a u‖ ^ 2)
  let summedTerm (a : κ) := (mask a).indicator (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2)
  have hMasked (a : κ) (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable ((mask a).indicator g) volume (0 : ℝ) 1 := by
    exact ⟨(hg.intervalIntegrable _ _).1.indicator (hMask a),
      (hg.intervalIntegrable _ _).2.indicator (hMask a)⟩
  have hModeTerm (i : ι) (a : κ) : IntervalIntegrable (modeTerm i a) volume (0 : ℝ) 1 := by
    unfold modeTerm
    exact hMasked a _ ((hContinuous i a).norm.pow 2)
  have hSummedTerm (a : κ) : IntervalIntegrable (summedTerm a) volume (0 : ℝ) 1 := by
    have h : Continuous (fun u => ∑ i ∈ modes, f i a u) := by
      fun_prop
    exact hMasked a _ (h.norm.pow 2)
  have hMode (i : ι) :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hModeTerm i a)
  have hSummed :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, summedTerm a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hSummedTerm a)
  have hModes :
      IntervalIntegrable (fun t => ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum modes (fun i _ => hMode i)
  have hPoint (a : κ) (t : ℝ) :
      summedTerm a t ≤ (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t := by
    by_cases ht : t ∈ mask a
    · simp only [summedTerm, modeTerm, Set.indicator_of_mem ht]
      calc
        _ ≤ (∑ i ∈ modes, ‖f i a t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ _ := sq_sum_le_card_mul_sum_sq
    · simp [summedTerm, modeTerm, Set.indicator_of_notMem ht]
  change (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, summedTerm a t) ≤
    (modes.card : ℝ) * ∑ i ∈ modes, ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, modeTerm i a t
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (modes.card : ℝ) * ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t := by
      apply intervalIntegral.integral_mono_on zero_le_one hSummed (hModes.const_mul _)
      intro t _
      calc
        _ ≤ ∑ a ∈ arcs, (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t :=
          Finset.sum_le_sum fun a _ => hPoint a t
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => hMode i)]

end PacketFiniteModeEnergy

end

section

open Complex Finset Filter DirichletCharacter Goldbach GoldbachTwistedMellin
open scoped Classical Topology Interval

noncomputable section

namespace PacketCorrectionPartition

def shortHeight (n P r : ℕ) : ℝ := 32 * (n : ℝ)^(1/100 : ℝ) * (P : ℝ) / (r : ℝ)

def realGap (n : ℕ) : ℝ := 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

def near (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ 1-realGap n < z.re

def blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) : Finset ℂ :=
  (exceptionalZeros χ (heightCut (p.1 : ℝ))).filter (keep χ.conductor)

theorem mem_blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (z : ℂ) :
    z ∈ blockZerosOn χ p keep ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (p.1 : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  rw [blockZerosOn,mem_filter,mem_exceptionalZeros]
  tauto

theorem blockZerosOn_re_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (z : ℂ) (hz : z ∈ blockZerosOn χ p keep) :
    z.re ≤ 1 := by
  have h := (mem_blockZerosOn χ p keep z).mp hz
  exact le_of_not_gt (fun hgt => regularizedL_ne_zero_right χ hgt h.2.2.1)

theorem blockZerosOn_subset_global {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (keep : ℕ → ℂ → Prop) :
    blockZerosOn χ p keep ⊆ blockZerosOn χ (n,n) keep := by
  obtain ⟨_,hab,_,hbn⟩ := prefixBlocks_valid hp
  have hpn : p.1 ≤ n := by omega
  have hH : heightCut (p.1 : ℝ) ≤ heightCut (n : ℝ) := by
    unfold heightCut
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpn) (by norm_num)) 8
  intro z hz
  obtain ⟨hre,him,hzero,hkeep⟩ := (mem_blockZerosOn χ p keep z).mp hz
  exact (mem_blockZerosOn χ (n,n) keep z).mpr ⟨hre,him.trans hH,hzero,hkeep⟩

def blockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  ∑ z ∈ blockZerosOn χ p keep, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z

def correctionOn {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  ((prefixBlocks (n-2)).map fun p =>
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * blockTermOn χ p keep β).sum

/- Partition the exact dyadic canonical correction at conductor-dependent heights. -/
-- The Euler factors and orders below follow the same proofs as
-- FixedModulusZeroClassSquare and BinaryShiftExceptionUnion.
private theorem euler_factor_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.re) :
    1 - χ (p : ZMod q) * (p : ℂ)^(-z) ≠ 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hre : (-z).re < 0 := by simpa only [neg_re,neg_neg_iff_pos] using hz
  have hpw : ‖(p : ℂ)^(-z)‖ < 1 := by
    rw [norm_natCast_cpow_of_re_ne_zero _ hre.ne]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hre
  have h := (mul_le_of_le_one_left (norm_nonneg ((p : ℂ)^(-z)))
    (χ.norm_le_one (p : ZMod q))).trans_lt hpw
  intro he
  have hh : χ (p : ZMod q) * (p : ℂ)^(-z) = 1 := (sub_eq_zero.mp he).symm
  rw [← norm_mul,hh,norm_one] at h
  exact (lt_irrefl (1 : ℝ)) h

private theorem regularized_changeLevel_coeff {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (χ : DirichletCharacter ℂ r) {z : ℂ} (hz : z ≠ 1) :
    regularizedL (changeLevel hr χ) z =
      regularizedL χ z * (∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ)^(-z))) := by
  have h := LFunction_changeLevel hr χ (Or.inr hz)
  by_cases hχ : χ = 1
  · subst χ
    rw [changeLevel_one] at h ⊢
    simp only [regularizedL,ite_true,LFunctionTrivChar₁,Function.update_of_ne hz]
    change (z - 1) * LFunction (1 : DirichletCharacter ℂ q) z = _
    rw [h,LFunctionTrivChar,mul_assoc]
  · have hq : changeLevel hr χ ≠ 1 := hχ ∘ (changeLevel_eq_one_iff hr).mp
    simpa only [regularizedL,hχ,hq,ite_false] using h

theorem regularized_primitive_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {z : ℂ} (hz : 0 < z.re) :
    regularizedL χ z = 0 ↔ regularizedL χ.primitiveCharacter z = 0 := by
  by_cases hz1 : z = 1
  · subst z
    simp only [Goldbach.regularizedL_ne_zero_at_one]
  · have hF : (∏ p ∈ q.primeFactors,
        (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ)^(-z))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr
        (fun p hp => euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hz)
    have he := regularized_changeLevel_coeff χ.conductor_dvd_level χ.primitiveCharacter hz1
    rw [changeLevel_primitiveCharacter χ] at he
    rw [he,mul_eq_zero,or_iff_left hF]

theorem regularized_primitive_order {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {z : ℂ} (hz : 0 < z.re) :
    analyticOrderNatAt (regularizedL χ) z =
      analyticOrderNatAt (regularizedL χ.primitiveCharacter) z := by
  by_cases hz1 : z = 1
  · subst z
    have h {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) :
        analyticOrderAt (regularizedL ψ) 1 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (Goldbach.regularizedL_ne_zero_at_one ψ))
    unfold analyticOrderNatAt
    rw [h χ,h χ.primitiveCharacter]
  · let F (s : ℂ) := ∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ)^(-s))
    have hF : F z ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun p hp => euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hz)
    have hFA : AnalyticAt ℂ F z := by
      apply Finset.analyticAt_fun_prod
      intro p hp
      have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hc : AnalyticAt ℂ (fun s : ℂ => (p : ℂ)^(-s)) z := by
        simp_rw [Complex.cpow_def_of_ne_zero hp₀]
        fun_prop
      exact analyticAt_const.sub (analyticAt_const.mul hc)
    have hEq : regularizedL χ =ᶠ[𝓝 z] fun s => regularizedL χ.primitiveCharacter s * F s := by
      filter_upwards [eventually_ne_nhds hz1] with s hs
      simpa only [changeLevel_primitiveCharacter χ] using
        regularized_changeLevel_coeff χ.conductor_dvd_level χ.primitiveCharacter hs
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr hEq]
    change (analyticOrderAt (regularizedL χ.primitiveCharacter * F) z).toNat = _
    rw [analyticOrderAt_mul (analytic_regularizedL χ.primitiveCharacter z (Set.mem_univ z)) hFA,
      hFA.analyticOrderAt_eq_zero.mpr hF,add_zero]

theorem blockZerosOn_eq_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) :
    blockZerosOn χ p keep = blockZerosOn χ.primitiveCharacter p keep := by
  have hc : χ.primitiveCharacter.conductor = χ.conductor := χ.primitiveCharacter_isPrimitive
  ext z
  rw [mem_blockZerosOn,mem_blockZerosOn,hc]
  constructor
  · rintro ⟨hre,him,hzero,hkeep⟩
    exact ⟨hre,him,(regularized_primitive_zero_iff χ ((by norm_num : (0 : ℝ) < 1/2).trans hre)).mp
      hzero,hkeep⟩
  · rintro ⟨hre,him,hzero,hkeep⟩
    exact ⟨hre,him,(regularized_primitive_zero_iff χ ((by norm_num : (0 : ℝ) < 1/2).trans hre)).mpr
      hzero,hkeep⟩

theorem blockTermOn_eq_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) :
    blockTermOn χ p keep β = blockTermOn χ.primitiveCharacter p keep β := by
  unfold blockTermOn
  apply sum_congr (blockZerosOn_eq_primitive χ p keep)
  intro z hz
  have hRe := (mem_blockZerosOn χ.primitiveCharacter p keep z).mp hz |>.1
  have hpos : 0 < z.re := (show (0 : ℝ) < 1/2 by norm_num).trans hRe
  exact congrArg (fun k : ℕ => (k : ℂ) * _) (regularized_primitive_order χ hpos)

def primitiveBlockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  blockTermOn χ.primitiveCharacter p keep β

/- This uses the original character's additive coefficient and the primitive zero profile. -/
theorem correctionOn_eq_primitive_profiles {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) (β : ℝ) :
    correctionOn n v keep β = ((prefixBlocks (n-2)).map fun p =>
      ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * primitiveBlockTermOn χ p keep β).sum := by
  have h (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) :
      blockTermOn χ p keep β = primitiveBlockTermOn χ p keep β := by
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact blockTermOn_eq_primitive χ p keep β
  simp_rw [correctionOn,h]

def primitiveTag {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

theorem primitiveTag_injective (q : ℕ) :
    Function.Injective (primitiveTag (q := q)) := by
  let recover (x : Σ r : ℕ, DirichletCharacter ℂ r) : DirichletCharacter ℂ q :=
    if h : x.1 ∣ q then changeLevel h x.2 else 1
  have h : Function.LeftInverse recover primitiveTag := by
    intro χ
    simp only [recover,primitiveTag,dite_eq_left χ.conductor_dvd_level,changeLevel_primitiveCharacter]
  exact h.injective

-- This inversion of the conductor tag follows GoldbachConductorRegroup.
private theorem changeLevel_cast {r s q : ℕ} (h : r = s) (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) :
    changeLevel hs (cast (congrArg (DirichletCharacter ℂ) h) χ) = changeLevel hr χ := by
  subst s
  rfl

private theorem primitiveTag_changeLevel {r q : ℕ} [NeZero q] (h : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (hp : ψ.IsPrimitive) :
    primitiveTag (changeLevel h ψ) = (⟨r,ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) := by
  let χ := changeLevel h ψ
  have hc : χ.conductor = r := (conductor_changeLevel ψ h).trans hp
  change (⟨χ.conductor,χ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r,ψ⟩
  refine Sigma.ext hc ?_
  have hh : cast (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter = ψ := by
    apply changeLevel_injective (R := ℂ) h
    calc
      _ = changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
        changeLevel_cast hc χ.conductor_dvd_level h χ.primitiveCharacter
      _ = χ := changeLevel_primitiveCharacter χ
      _ = _ := rfl
  exact (cast_heq (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter).symm.trans (heq_of_eq hh)

theorem sum_by_conductor {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
  classical
  let S := q.divisors.sigma fun r => (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive)
  have hsum : (∑ x ∈ S, F x.1 x.2) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
    simp only [S,Finset.sum_sigma]
  rw [← hsum]
  refine Finset.sum_bij (fun χ _ => primitiveTag χ) ?_ ?_ ?_ ?_
  · intro χ _
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  · intro χ _ ψ _ h
    exact primitiveTag_injective q h
  · rintro ⟨r,ψ⟩ hx
    obtain ⟨hr,hp⟩ := Finset.mem_sigma.mp hx
    let h := (Nat.mem_divisors.mp hr).1
    exact ⟨changeLevel h ψ,mem_univ _,primitiveTag_changeLevel h ψ (mem_filter.mp hp).2⟩
  · intro χ _
    rfl

/- Regroup the selected arc moduli into multiples of each primitive conductor. -/
/- The powers one and two give the denominator costs for the character energy
and the individually counted resonant centers, respectively. -/
theorem additiveWeight_eq_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    additiveWeight a χ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) := by
  rw [weight_expansion]
  congr 1
  unfold gaussSum
  apply sum_congr rfl
  intro r _
  simp only [AddChar.mulShift_apply,starRingEnd_apply,MulChar.star_apply']
  rw [mul_comm]

theorem additiveWeight_unit_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) :
    additiveWeight (u : ZMod q) χ = additiveWeight 1 χ * χ (u : ZMod q) := by
  rw [additiveWeight_eq_gauss,additiveWeight_eq_gauss,gaussSum_mulShift_eq,inv_inv,
    AddChar.mulShift_one]
  ring

/- A conductor-sensitive Gauss bound applies with the original modulus totient. -/
theorem additiveWeight_sq_le_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a)
    (hGauss : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor) :
    ‖additiveWeight a χ‖^2 ≤ (χ.conductor : ℝ) / (q.totient : ℝ)^2 := by
  obtain ⟨u,rfl⟩ := ha
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hnorm : ‖additiveWeight (u : ZMod q) χ‖ ≤
      Real.sqrt χ.conductor / (q.totient : ℝ) := calc
    _ = ‖additiveWeight 1 χ‖ * ‖χ (u : ZMod q)‖ := by
      rw [additiveWeight_unit_factor,norm_mul]
    _ ≤ ‖additiveWeight 1 χ‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ _ := by
      rw [additiveWeight_eq_gauss,AddChar.mulShift_one,norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hGauss hφ.le
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

open MeasureTheory

-- The continuity proof for the unfiltered discrepancy works with any fixed zero filter.
theorem continuous_block_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (z : ℂ) :
    Continuous (fun β : ℝ => transform a b β z) := by
  let f (β x : ℝ) := (taper a b x : ℂ) * phase β x *
    Complex.exp ((z-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hf : Continuous f.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((z-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), f β x) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(z-1) = Complex.exp ((z-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [f,density,hmax,hcp]
  ring

def arcPart (n q a : ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    correctionOn n (a : ZMod q) keep β

def largeDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (PacketCanonicalDiscrepancy.cutoff n)).filter
    (fun q => Nat.log 2 (n+2)^B < q / 2^(q.factorization 2))

def maskedEnergy (n : ℕ) (Q : Finset ℕ) (f : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    (PacketCanonicalDiscrepancy.resonantMask n q a).indicator
      (fun u => ‖f q a (u - (a : ℝ)/q)‖^2) t

end PacketCorrectionPartition
end

end

section

namespace PacketGaussBound

open Complex Finset
open scoped BigOperators

-- Gauss sum argument adapted from B13BilateralVaughanReduction at
-- 6a93e700fcd050321ea9f79da363efe72497de57 under the repository license.

noncomputable section

def additivePhase (x : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * x)

theorem additivePhase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  dsimp [additivePhase]
  rw [circleMap_zero_mul, one_mul, mul_add]

theorem sum_natCast_range_eq_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q] (f : ZMod q → R) :
    ∑ u ∈ range q, f (u : ZMod q) = ∑ z : ZMod q, f z := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun u _ => (u : ZMod q))
  · simp
  · intro u uMember v vMember equal
    have valEqual := congrArg ZMod.val equal
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp uMember),
      Nat.mod_eq_of_lt (mem_range.mp vMember)] using valEqual
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro u _
    rfl


section

open scoped Classical

namespace DyadicMixedB4GaussLift

noncomputable section

theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (d f : ℕ) (F : ℕ → R) :
    ∑ x ∈ range (d * f), F x = ∑ j ∈ range f, ∑ a ∈ range d, F (d * j + a) := by
  induction f with
  | zero => simp
  | succ f ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem stdAddChar_nat_fraction {q : ℕ} [NeZero q] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod q) = additivePhase ((k : ℝ) / q) := by
  rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
  unfold additivePhase
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  push_cast
  congr 1
  ring

theorem stdAddChar_mul_nat_fraction {q : ℕ} [NeZero q] (k a : ℕ) :
    ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) = additivePhase ((k : ℝ) * a / q) := by
  rw [← Nat.cast_mul, stdAddChar_nat_fraction, Nat.cast_mul]

set_option maxHeartbeats 600000 in
theorem sum_phase_fraction_eq_if_dvd {q : ℕ} [NeZero q] (k : ℕ) :
    (∑ a ∈ range q, additivePhase ((k : ℝ) * a / q)) = if q ∣ k then (q : ℂ) else 0 := by
  simp_rw [← stdAddChar_mul_nat_fraction]
  rw [sum_natCast_range_eq_zmod (fun z => ZMod.stdAddChar ((k : ZMod q) * z))]
  simp_rw [mul_comm (k : ZMod q)]
  rw [AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have zeroIff : (k : ZMod q) = 0 ↔ q ∣ k := by rw [ZMod.natCast_eq_zero_iff]
  by_cases divides : q ∣ k
  · simp [divides, zeroIff.mpr divides]
  · have nonzero : (k : ZMod q) ≠ 0 := fun zero => divides (zeroIff.mp zero)
    simp [divides, nonzero]

theorem gaussSum_as_fraction_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod d)) =
      ∑ a ∈ range d, χ (a : ZMod d) * additivePhase ((k : ℝ) * a / d) := by
  unfold gaussSum
  rw [← sum_natCast_range_eq_zmod]
  simp_rw [AddChar.mulShift_apply, stdAddChar_mul_nat_fraction]

set_option maxHeartbeats 600000 in
theorem lift_gaussSum {d f : ℕ} [NeZero d] [NeZero f]
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    (∑ u ∈ range (d * f), χ (u : ZMod d) * additivePhase ((k : ℝ) * u / ((d : ℝ) * f))) =
      if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
  have dNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have fNonzero : (f : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne f
  rw [sum_range_blocks, Finset.sum_comm]
  have liftEntry (a j : ℕ) :
      χ ((d * j + a : ℕ) : ZMod d) * additivePhase ((k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f)) =
        (χ (a : ZMod d) * additivePhase ((k : ℝ) * a / ((d : ℝ) * f))) *
          additivePhase ((k : ℝ) * j / f) := by
    have angle : (k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f) =
        (k : ℝ) * a / ((d : ℝ) * f) + (k : ℝ) * j / f := by
      push_cast
      field_simp
      ring
    rw [angle, additivePhase_add, ← mul_assoc]
    have same : ((d * j + a : ℕ) : ZMod d) = (a : ZMod d) := by push_cast; simp
    rw [same]
  simp_rw [liftEntry, ← mul_sum, sum_phase_fraction_eq_if_dvd]
  by_cases divisible : f ∣ k
  · simp only [ite_eq_left divisible, ← Finset.sum_mul, gaussSum_as_fraction_sum]
    rw [mul_comm _ (f : ℂ)]
    apply congrArg (fun z : ℂ => (f : ℂ) * z)
    refine sum_congr rfl fun a _ => ?_
    have h : (k : ℝ) = ((k / f : ℕ) : ℝ) * f := by
      exact_mod_cast (Nat.div_mul_cancel divisible).symm
    have sameAngle : (k : ℝ) * a / ((d : ℝ) * f) = (((k / f : ℕ) : ℝ)) * a / d := by
      conv_lhs => rw [h]
      field_simp
    rw [sameAngle]
  · simp [divisible]

end
end DyadicMixedB4GaussLift

end

section

open Finset ArithmeticFunction DyadicMixedB4GaussLift
open scoped ArithmeticFunction.Moebius Classical

namespace DyadicMixedB4MoebiusGauss

noncomputable section

def moebiusComplex (m : ℕ) : ℂ := (μ m : ℂ)

theorem norm_moebiusComplex_le_one (m : ℕ) : ‖moebiusComplex m‖ ≤ 1 := by
  rw [moebiusComplex, Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := m))

theorem moebius_coprime_indicator {M : ℕ} (MPositive : 0 < M) (u : ℕ) :
    (∑ e ∈ M.divisors.filter (fun e => e ∣ u), moebiusComplex e) =
      if u.Coprime M then (1 : ℂ) else 0 := by
  let g := u.gcd M
  have gPositive : 0 < g := Nat.gcd_pos_of_pos_right u MPositive
  have divisorsEquality : M.divisors.filter (fun e => e ∣ u) = g.divisors := by
    ext e
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨eDividesM, _⟩, eDividesU⟩
      exact ⟨Nat.dvd_gcd eDividesU eDividesM, gPositive.ne'⟩
    · rintro ⟨eDividesG, _⟩
      exact ⟨⟨eDividesG.trans (Nat.gcd_dvd_right u M), MPositive.ne'⟩,
        eDividesG.trans (Nat.gcd_dvd_left u M)⟩
  have convolution : (∑ e ∈ g.divisors, μ e) = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta]
  rw [divisorsEquality]
  simp_rw [moebiusComplex, ← Int.cast_sum, convolution]
  change (((1 : ArithmeticFunction ℤ) g : ℤ) : ℂ) = if g = 1 then (1 : ℂ) else 0
  by_cases one : g = 1
  · simp [one]
  · simp [one]

theorem changeLevel_nat_indicator {d M : ℕ} (dDivides : d ∣ M) (χ : DirichletCharacter ℂ d)
    (u : ℕ) : DirichletCharacter.changeLevel dDivides χ (u : ZMod M) =
      (if u.Coprime M then (1 : ℂ) else 0) * χ (u : ZMod d) := by
  by_cases coprime : u.Coprime M
  · rw [ite_eq_left coprime, one_mul]
    have same := DirichletCharacter.changeLevel_eq_cast_of_dvd χ dDivides (ZMod.unitOfCoprime u coprime)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dDivides] at same
    exact same
  · rw [ite_eq_right coprime, zero_mul]
    exact MulChar.map_nonunit _ (fun unit => coprime ((ZMod.isUnit_iff_coprime u M).mp unit))

theorem sum_filter_dvd_range {R : Type*} [AddCommMonoid R] {e M : ℕ}
    (ePositive : 0 < e) (eDivides : e ∣ M) (F : ℕ → R) :
    (∑ u ∈ (range M).filter (fun u => e ∣ u), F u) = ∑ v ∈ range (M / e), F (e * v) := by
  have quotient : e * (M / e) = M := Nat.mul_div_cancel' eDivides
  symm
  apply sum_bij (s := range (M / e)) (t := (range M).filter (fun u => e ∣ u)) (fun v _ => e * v)
  · intro v vMember
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right e v⟩
    rw [← quotient]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp vMember) ePositive
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_left ePositive eq
  · intro u uMember
    obtain ⟨uRange, v, h⟩ := mem_filter.mp uMember
    refine ⟨v, mem_range.mpr ?_, h.symm⟩
    have prodLt : e * v < e * (M / e) := h ▸ quotient.symm ▸ mem_range.mp uRange
    exact Nat.lt_of_mul_lt_mul_left prodLt
  · intro v _
    rfl

theorem sum_inducedGauss_moebius {d M : ℕ} [NeZero M] (dDivides : d ∣ M)
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M)) =
      ∑ e ∈ M.divisors, moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) * additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) := by
  rw [gaussSum_as_fraction_sum]
  calc
    _ = ∑ u ∈ range M, ∑ e ∈ M.divisors.filter (fun e => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [changeLevel_nat_indicator, ← moebius_coprime_indicator (NeZero.pos M), mul_assoc, sum_mul]
    _ = ∑ e ∈ M.divisors, ∑ u ∈ (range M).filter (fun u => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      simp_rw [sum_filter]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun e eMember => ?_
      have eDivides := (Nat.mem_divisors.mp eMember).1
      have ePositive := Nat.pos_of_mem_divisors eMember
      have eNonzero : (e : ℝ) ≠ 0 := by exact_mod_cast ePositive.ne'
      have MNonzero : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
      have quotientNonzero : ((M / e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast quotientPositive.ne'
      have quotient : (M : ℝ) = e * ((M / e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' eDivides).symm
      rw [sum_filter_dvd_range ePositive eDivides, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have scales : (k : ℝ) * (e * v : ℕ) / M = (k : ℝ) * v / ((M / e : ℕ) : ℝ) := by
        push_cast
        rw [quotient]
        field_simp
      rw [scales, Nat.cast_mul, map_mul]
      ring

end
end DyadicMixedB4MoebiusGauss

end

section

open Finset DyadicMixedB4GaussLift DyadicMixedB4MoebiusGauss
open scoped Classical

namespace DyadicMixedB4ImprimitiveBound

noncomputable section

theorem norm_primitive_gauss_shift_le {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (primitive : χ.IsPrimitive) (x : ZMod d) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift x)‖ ≤ Real.sqrt d := by
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar primitive, norm_mul,
    DirichletCharacter.norm_gaussSum_stdAddChar primitive]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (DirichletCharacter.norm_le_one _ _)

theorem conductor_cofactor {M d e : ℕ} [NeZero d] [NeZero M] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (coprime : e.Coprime d) :
    0 < M / e / d ∧ d * (M / e / d) = M / e ∧ e * (d * (M / e / d)) = M := by
  have eDivides := (Nat.mem_divisors.mp eMember).1
  have ePositive := Nat.pos_of_mem_divisors eMember
  have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
  have joint : e * d ∣ M := coprime.mul_dvd_of_dvd_of_dvd eDivides dDivides
  have dividesQuotient : d ∣ M / e := (Nat.dvd_div_iff_mul_dvd eDivides).mpr (by simpa [mul_comm] using joint)
  have quotient := Nat.mul_div_cancel' dividesQuotient
  exact ⟨Nat.div_pos (Nat.le_of_dvd quotientPositive dividesQuotient) (NeZero.pos d), quotient,
    by rw [quotient, Nat.mul_div_cancel' eDivides]⟩

theorem norm_induced_gauss_term {M d e : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (k : ℕ) {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) :
    ‖moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) *
         additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ)))‖ ≤
      if e.Coprime d ∧ (M / e / d) ∣ k then ((M / e / d : ℕ) : ℝ) * Real.sqrt d else 0 := by
  by_cases coprime : e.Coprime d
  · obtain ⟨fPositive, hFactor, _⟩ := conductor_cofactor dDivides eMember coprime
    let f := M / e / d
    let _ : NeZero f := ⟨fPositive.ne'⟩
    have liftIdentity : (∑ v ∈ range (M / e), χ (v : ZMod d) *
       additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) =
        if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
      convert lift_gaussSum (f := f) χ k using 1
      rw [show (M / e : ℕ) = d * f from hFactor.symm, Nat.cast_mul]
    rw [liftIdentity]
    by_cases divides : f ∣ k
    · have divides' : (M / e / d) ∣ k := divides
      have relevant : e.Coprime d ∧ (M / e / d) ∣ k := ⟨coprime, divides'⟩
      simp only [ite_eq_left divides, ite_eq_left relevant, norm_mul, Complex.norm_natCast]
      have factor : ‖moebiusComplex e‖ * ‖χ (e : ZMod d)‖ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
          (by simpa only [mul_one] using norm_moebiusComplex_le_one e)
      refine (mul_le_of_le_one_left (by positivity) factor).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_primitive_gauss_shift_le primitive _) (Nat.cast_nonneg _)
    · have divides' : ¬(M / e / d) ∣ k := divides
      simp [divides, divides']
  · have valZero : χ (e : ZMod d) = 0 := MulChar.map_nonunit _
      (fun h => coprime ((ZMod.isUnit_iff_coprime e d).mp h))
    simp [coprime, valZero]

theorem norm_induced_gauss_le {M d : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M))‖ ≤
      Real.sqrt d * ∑ f ∈ k.divisors.filter (fun f => d * f ∣ M), (f : ℝ) := by
  let cof (e : ℕ) := M / e / d
  let support := M.divisors.filter (fun e => e.Coprime d ∧ cof e ∣ k)
  let bound := k.divisors.filter (fun f => d * f ∣ M)
  have imageSubset : support.image cof ⊆ bound := by
    intro f member
    obtain ⟨e, eMember, rfl⟩ := mem_image.mp member
    obtain ⟨divisor, coprime, divides⟩ := mem_filter.mp eMember
    obtain ⟨_, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨divides, kPositive.ne'⟩,
      ⟨e, by rw [mul_comm]; exact identity.symm⟩⟩
  have injectiveOn : Set.InjOn cof (support : Set ℕ) := by
    intro e eMember e' e'Member same
    obtain ⟨divisor, coprime, _⟩ := mem_filter.mp eMember
    obtain ⟨divisor', coprime', _⟩ := mem_filter.mp e'Member
    obtain ⟨fPositive, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    obtain ⟨_, _, identity'⟩ := conductor_cofactor dDivides divisor' coprime'
    change e * (d * cof e) = M at identity
    change e' * (d * cof e') = M at identity'
    rw [← same] at identity'
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (NeZero.pos d) fPositive) (identity.trans identity'.symm)
  have sumBound : (∑ e ∈ support, (cof e : ℝ)) ≤ ∑ f ∈ bound, (f : ℝ) := by
    rw [← sum_image injectiveOn]
    exact sum_le_sum_of_subset_of_nonneg imageSubset fun _ _ _ => Nat.cast_nonneg _
  rw [sum_inducedGauss_moebius]
  refine (norm_sum_le _ _).trans ?_
  have boundTerms := sum_le_sum (s := M.divisors)
    (fun e member => norm_induced_gauss_term dDivides member k primitive)
  refine boundTerms.trans ?_
  change (∑ e ∈ M.divisors, if e.Coprime d ∧ cof e ∣ k then (cof e : ℝ) * Real.sqrt d else 0) ≤
    Real.sqrt d * ∑ f ∈ bound, (f : ℝ)
  rw [← sum_filter, ← sum_mul, mul_comm (Real.sqrt d)]
  exact mul_le_mul_of_nonneg_right sumBound (Real.sqrt_nonneg _)

end
end DyadicMixedB4ImprimitiveBound
end

open DyadicMixedB4ImprimitiveBound

theorem norm_dirichlet_gauss_induced {r q : ℕ} [NeZero r] [NeZero q] (rDivides : r ∣ q)
    (χ : DirichletCharacter ℂ r) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel rDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod q))‖ ≤
      Real.sqrt χ.conductor * ∑ f ∈ k.divisors.filter (fun f => χ.conductor * f ∣ q), (f : ℝ) := by
  have conductorNonzero : χ.conductor ≠ 0 := fun zero => NeZero.ne r
    (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp zero)
  let _ : NeZero χ.conductor := ⟨conductorNonzero⟩
  have inductionBound := norm_induced_gauss_le (χ.conductor_dvd_level.trans rDivides)
    χ.primitiveCharacter_isPrimitive k kPositive
  rw [DirichletCharacter.changeLevel_trans χ.primitiveCharacter χ.conductor_dvd_level rDivides,
    DirichletCharacter.changeLevel_primitiveCharacter] at inductionBound
  exact inductionBound

theorem norm_dirichlet_gauss_standard {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  have induced := norm_dirichlet_gauss_induced (dvd_refl r) χ 1 (by decide)
  have onlyOne : ((1 : ℕ).divisors.filter (fun f => χ.conductor * f ∣ r)) = {1} := by
    ext f
    simp only [Nat.divisors_one, mem_filter, mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, by simpa only [mul_one] using χ.conductor_dvd_level⟩
  rw [onlyOne] at induced
  simpa [DirichletCharacter.changeLevel_self, AddChar.mulShift_one] using induced


end
end PacketGaussBound

end

section

namespace PacketResidualPrincipal

open Finset Filter MeasureTheory GoldbachTwistedMellin
open scoped BigOperators Topology

noncomputable def primitiveZeroWindow (p : ℕ × ℕ) (m : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (m:ℂ) * transform (p.1:ℝ) (p.2:ℝ) (2*Real.pi*t) s

theorem prefix_mode_scale_le {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    {s : ℂ} (hs : (1/2:ℝ) ≤ s.re) :
    (p.1:ℝ)^(2*s.re-1) ≤ (n:ℝ)^(2*s.re-1) := by
  obtain ⟨_,h₁,_,h₂⟩ := prefixBlocks_valid hp
  have hpn : p.1 ≤ n := by omega
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpn) (by linarith only [hs])

theorem primitiveZeroWindow_continuous {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (m : ℕ) (s : ℂ) : Continuous (primitiveZeroWindow p m s) := by
  obtain ⟨h₁,h₂,_,_⟩ := prefixBlocks_valid hp
  have ha : (0:ℝ) < p.1 := by exact_mod_cast h₁
  have hab : (p.1:ℝ)+1 ≤ (p.2:ℝ) := by exact_mod_cast h₂
  unfold primitiveZeroWindow
  exact continuous_const.mul ((PacketCorrectionPartition.continuous_block_transform ha hab s).comp
    (by fun_prop : Continuous (fun t : ℝ => 2*Real.pi*t)))

theorem primitiveZeroWindow_masked_energy_le {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (m : ℕ) {s : ℂ} (hσ : s.re ≤ 1) (c : ℝ) {mask : Set ℝ} (hmask : MeasurableSet mask) :
    (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖primitiveZeroWindow p m s (u-c)‖^2) t) ≤
      (m:ℝ)^2 * (p.1:ℝ)^(2*s.re-1) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := prefixBlocks_valid hp
  have hX : (1:ℝ) ≤ p.1 := by exact_mod_cast h₁
  have hab : (p.1:ℝ)+1 ≤ p.2 := by exact_mod_cast h₂
  have hb : (p.2:ℝ)+1 ≤ 2*(p.1:ℝ) := by exact_mod_cast h₃
  let F (t : ℝ) := transform (p.1:ℝ) (p.2:ℝ) (2*Real.pi*t) s
  have hEnergy := PacketWindowPlancherel.tapered_mode_masked_energy_le hX le_rfl hab hb hσ c hmask
  change (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖(m:ℂ)*F (u-c)‖^2) t) ≤ _
  rw [masked_translated_window_const_mul mask F c (m:ℂ), Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)

noncomputable def primitiveWindowCoefficient {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (q a : ℕ) : ℂ :=
  if h : 0 < q ∧ r ∣ q then
    haveI : NeZero q := ⟨h.1.ne'⟩
    additiveWeight (a : ZMod q) (DirichletCharacter.changeLevel h.2 χ)
  else 0

theorem primitiveWindowCoefficient_of_dvd {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hd : r ∣ q) (a : ℕ) :
    primitiveWindowCoefficient χ q a =
      additiveWeight (a : ZMod q) (DirichletCharacter.changeLevel hd χ) := by
  unfold primitiveWindowCoefficient
  rw [dif_pos ⟨NeZero.pos q, hd⟩]

theorem primitiveWindowCoefficient_eq_zero_of_not_dvd {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {q : ℕ} (h : ¬r ∣ q) (a : ℕ) :
    primitiveWindowCoefficient χ q a = 0 := by
  simp [primitiveWindowCoefficient, h]

theorem primitiveWindowCoefficient_sq_le {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hd : r ∣ q)
    {a : ℕ} (ha : a.Coprime q) :
    ‖primitiveWindowCoefficient χ q a‖^2 ≤ (r:ℝ)/(q.totient:ℝ)^2 := by
  have hr : (DirichletCharacter.changeLevel hd χ).conductor = r :=
    (χ.conductor_changeLevel hd).trans hχ
  have hGauss' : ‖gaussSum (DirichletCharacter.changeLevel hd χ)⁻¹ ZMod.stdAddChar‖ ≤
      Real.sqrt ((DirichletCharacter.changeLevel hd χ).conductor:ℝ) := by
    simpa only [DirichletCharacter.conductor_inv] using
      PacketGaussBound.norm_dirichlet_gauss_standard (DirichletCharacter.changeLevel hd χ)⁻¹
  rw [primitiveWindowCoefficient_of_dvd χ hd]
  simpa only [hr] using PacketCorrectionPartition.additiveWeight_sq_le_conductor
    (DirichletCharacter.changeLevel hd χ) ((ZMod.isUnit_iff_coprime a q).mpr ha) hGauss'

end PacketResidualPrincipal

end

section

namespace PacketNearModeExpansion

open Complex Finset Goldbach GoldbachTwistedMellin DirichletCharacter MeasureTheory
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition PacketResidualPrincipal
open scoped Classical

noncomputable section

abbrev CharacterTag := Σ r : ℕ, DirichletCharacter ℂ r
abbrev ZeroTag := Σ _ : CharacterTag, ℂ
abbrev ZeroCopy := Σ _ : ZeroTag, ℕ
abbrev Mode := (ℕ × ℕ) × ZeroCopy

def primitiveFamily (Q : ℕ) : Finset CharacterTag :=
  (Icc 1 Q).sigma fun r => univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive)

def globalZeros (n : ℕ) (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if h : r = 0 then ∅ else
    letI : NeZero r := ⟨h⟩
    blockZerosOn χ (n,n) (near n (cutoff n))

def zeroOrder (i : ZeroTag) : ℕ :=
  if h : i.1.1 = 0 then 0 else
    letI : NeZero i.1.1 := ⟨h⟩
    analyticOrderNatAt (regularizedL i.1.2) i.2

def zeroTags (n : ℕ) : Finset ZeroTag :=
  (primitiveFamily (cutoff n)).sigma fun i => globalZeros n i.1 i.2

def copies (n : ℕ) : Finset ZeroCopy :=
  (zeroTags n).sigma fun z => range (zeroOrder z)

def modes (n : ℕ) : Finset Mode :=
  (prefixBlocks (n-2)).toFinset ×ˢ copies n

def modeWindow (n : ℕ) (i : Mode) (q a : ℕ) (β : ℝ) : ℂ :=
  if h : i.2.1.1.1 = 0 then 0 else
    letI : NeZero i.2.1.1.1 := ⟨h⟩
    if i.1 ∈ prefixBlocks (n-2) ∧
        i.2.1.2 ∈ blockZerosOn i.2.1.1.2 i.1 (near n (cutoff n)) then
      primitiveWindowCoefficient i.2.1.1.2 q a * primitiveZeroWindow i.1 1 i.2.1.2 β
    else 0

theorem prefixBlocks_length_le_log (m : ℕ) : (prefixBlocks m).length ≤ Nat.log 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · rw [prefixBlocks, dite_eq_left hm]
      exact Nat.zero_le _
    · have hbig : 2 ≤ m := by omega
      rw [prefixBlocks, dite_eq_right hm, List.length_cons,
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) hbig]
      exact Nat.succ_le_succ (ih (m / 2) (Nat.div_lt_self (by omega) (by decide)))

private theorem prefixBlocks_head_not_mem {m : ℕ} (hm : 2 ≤ m) :
    (m / 2 + 2, m + 2) ∉ prefixBlocks (m / 2) := by
  intro h
  have hp := (prefixBlocks_valid h).2.2.2
  dsimp at hp
  have hh := Nat.div_lt_self (by omega : 0 < m) (by decide : 1 < 2)
  omega

theorem sum_prefixBlocks_toFinset {α : Type*} [AddCommMonoid α] (m : ℕ) (f : (ℕ × ℕ) → α) :
    ((prefixBlocks m).map f).sum = ∑ p ∈ (prefixBlocks m).toFinset, f p := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · rw [prefixBlocks, dite_eq_left hm]
      simp
    · have hbig : 2 ≤ m := by omega
      have hhead : (m / 2 + 2, m + 2) ∉ (prefixBlocks (m / 2)).toFinset :=
        fun h => prefixBlocks_head_not_mem hbig (List.mem_toFinset.mp h)
      rw [prefixBlocks, dite_eq_right hm, List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert hhead, ih (m/2) (Nat.div_lt_self (by omega) (by decide))]

theorem nearModes_card_le (n : ℕ) :
    (modes n).card ≤ Nat.log 2 (n+2) * ∑ z ∈ zeroTags n, zeroOrder z := by
  rw [modes, card_product, copies, card_sigma]
  simp only [card_range]
  exact Nat.mul_le_mul_right _
    ((List.toFinset_card_le _).trans ((prefixBlocks_length_le_log _).trans
      (Nat.log_mono_right (by omega))))

theorem continuous_modeWindow (n : ℕ) (j : Mode) (q a : ℕ) :
    Continuous (modeWindow n j q a) := by
  unfold modeWindow
  split_ifs with h hp
  · exact continuous_const
  · exact (primitiveZeroWindow_continuous hp.1 1 j.2.1.2).const_mul _
  · exact continuous_const

private theorem character_copies_sum (n : ℕ) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) (r q a : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (β : ℝ) :
    (∑ z ∈ globalZeros n r χ,
      ∑ j ∈ range (zeroOrder (⟨⟨r,χ⟩,z⟩ : ZeroTag)),
        modeWindow n (p,⟨⟨⟨r,χ⟩,z⟩,j⟩) q a β) =
      primitiveWindowCoefficient χ q a * blockTermOn χ p (near n (cutoff n)) β := by
  let localZeros := blockZerosOn χ p (near n (cutoff n))
  let contribution (z : ℂ) := ∑ j ∈ range (zeroOrder (⟨⟨r,χ⟩,z⟩ : ZeroTag)),
    modeWindow n (p,⟨⟨⟨r,χ⟩,z⟩,j⟩) q a β
  have hsub : localZeros ⊆ globalZeros n r χ := by
    simpa only [localZeros, globalZeros, dite_eq_right (NeZero.ne r)] using
      blockZerosOn_subset_global χ hn hp (near n (cutoff n))
  have hout (z : ℂ) (_ : z ∈ globalZeros n r χ) (hz : z ∉ localZeros) : contribution z = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [modeWindow, NeZero.ne r, localZeros, hp, hz]
  calc
    _ = ∑ z ∈ localZeros, contribution z := (sum_subset hsub hout).symm
    _ = _ := by
      rw [blockTermOn, mul_sum]
      apply sum_congr rfl
      intro z hz
      dsimp only [localZeros] at hz
      have hIn : p ∈ prefixBlocks (n-2) ∧ z ∈ blockZerosOn χ p (near n (cutoff n)) := ⟨hp,hz⟩
      simp only [contribution, modeWindow, zeroOrder, dite_eq_right (NeZero.ne r),
        ite_eq_left hIn, primitiveZeroWindow, Nat.cast_one, one_mul]
      let m := analyticOrderNatAt (regularizedL χ) z
      let c := primitiveWindowCoefficient χ q a
      let w := transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z
      calc
        _ = (range m).card • (c * w) := Finset.sum_eq_card_nsmul (fun _ _ => rfl)
        _ = _ := by rw [Finset.card_range, nsmul_eq_mul]; ring

theorem block_characters_eq_copies (n : ℕ) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) (q : ℕ) [NeZero q] (hq : q ≤ cutoff n) (a : ℕ) (β : ℝ) :
    (∑ χ : DirichletCharacter ℂ q,
      additiveWeight (a : ZMod q) χ * primitiveBlockTermOn χ p (near n (cutoff n)) β) =
      ∑ j ∈ copies n, modeWindow n (p,j) q a β := by
  let f (r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
    if hr : r = 0 then 0 else
      letI : NeZero r := ⟨hr⟩
      primitiveWindowCoefficient χ q a * blockTermOn χ p (near n (cutoff n)) β
  have hf (χ : DirichletCharacter ℂ q) :
      additiveWeight (a : ZMod q) χ * primitiveBlockTermOn χ p (near n (cutoff n)) β =
        f χ.conductor χ.primitiveCharacter := by
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    simp only [f, dite_eq_right χ.conductor_ne_zero]
    rw [primitiveWindowCoefficient_of_dvd _ χ.conductor_dvd_level, changeLevel_primitiveCharacter]
    rfl
  let sumFiber (r : ℕ) :=
    ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive), f r ψ
  have hsub : q.divisors ⊆ Icc 1 (cutoff n) := by
    intro r hr
    have hd := (Nat.mem_divisors.mp hr).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (NeZero.pos q), (Nat.le_of_dvd (NeZero.pos q) hd).trans hq⟩
  have hzero (r : ℕ) (hr : r ∈ Icc 1 (cutoff n)) (hnd : r ∉ q.divisors) : sumFiber r = 0 := by
    have hr0 : r ≠ 0 := (show 0 < r from (mem_Icc.mp hr).1).ne'
    let _ : NeZero r := ⟨hr0⟩
    have hNo : ¬r ∣ q := fun h => hnd (Nat.mem_divisors.mpr ⟨h, NeZero.ne q⟩)
    apply sum_eq_zero
    intro ψ _
    simp [f, hr0, primitiveWindowCoefficient_eq_zero_of_not_dvd ψ hNo]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, f χ.conductor χ.primitiveCharacter :=
      sum_congr rfl (fun χ _ => hf χ)
    _ = ∑ r ∈ q.divisors, sumFiber r := sum_by_conductor q f
    _ = ∑ r ∈ Icc 1 (cutoff n), sumFiber r := sum_subset hsub hzero
    _ = _ := by
      simp only [copies, zeroTags, primitiveFamily, sum_sigma]
      apply sum_congr rfl
      intro r hr
      let _ : NeZero r := ⟨(show 0 < r from (mem_Icc.mp hr).1).ne'⟩
      apply sum_congr rfl
      intro ψ _
      simpa only [f, dite_eq_right (NeZero.ne r)] using (character_copies_sum n hn hp r q a ψ β).symm

theorem near_arcPart_eq_modes (n : ℕ) (hn : 2 ≤ n) (q : ℕ) [NeZero q]
    (hq : q ≤ cutoff n) (a : ℕ) (β : ℝ) :
    arcPart n q a (near n (cutoff n)) β = ∑ j ∈ modes n, modeWindow n j q a β := by
  rw [arcPart, dite_eq_right (NeZero.ne q), correctionOn_eq_primitive_profiles,
    sum_prefixBlocks_toFinset, modes, sum_product]
  apply sum_congr rfl
  intro p hp
  exact block_characters_eq_copies n hn (List.mem_toFinset.mp hp) q hq a β

end
end PacketNearModeExpansion

end

section

namespace PacketLargeOddResidual

open Finset Filter MeasureTheory
open DeepThreeQuarters (weightedSum)
open PacketCanonicalDiscrepancy
open scoped Topology

noncomputable section

def largeOddDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (cutoff n)).filter
    (fun q => (Nat.log 2 (n + 2)) ^ B < q / 2 ^ (q.factorization 2))

private def maskedDenominatorSquare (n : ℕ) (f : ℕ → ℕ → ℝ → ℂ)
    (q : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
    (resonantMask n q a).indicator (fun u => ‖f q a u‖ ^ 2) t

def squareEnergyOver (n : ℕ) (denominators : Finset ℕ) (f : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ denominators, maskedDenominatorSquare n f q t

end
end PacketLargeOddResidual

end

section

namespace PacketLargeOddResidual

open Finset Filter MeasureTheory
open scoped Topology

theorem squareEnergyOver_sum_modes_le {ι : Type*} (n B : ℕ) (modes : Finset ι)
    (f : ι → ℕ → ℕ → ℝ → ℂ) (hf : ∀ i q a, Continuous (f i q a)) :
    squareEnergyOver n (largeOddDenominators n B) (fun q a t => ∑ i ∈ modes, f i q a t) ≤
      (modes.card : ℝ) * ∑ i ∈ modes, squareEnergyOver n (largeOddDenominators n B) (f i) := by
  let arcs : Finset (Σ _ : ℕ, ℕ) := (largeOddDenominators n B).sigma
    (fun q => (Finset.range (q + 1)).filter (fun a => a.Coprime q))
  have h := PacketFiniteModeEnergy.square_sum_integral_le modes arcs
    (fun p => PacketCanonicalDiscrepancy.resonantMask n p.1 p.2)
    (fun i p => f i p.1 p.2)
    (fun p => PacketCanonicalDiscrepancy.measurable_resonantMask n p.1 p.2)
    (fun i p => hf i p.1 p.2)
  simp only [arcs, Finset.sum_sigma] at h
  exact h

theorem summed_mode_energy_eventually_le {ι : Type*} (B D : ℕ) {C E : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (modes : ℕ → Finset ι) (f : ℕ → ι → ℕ → ℕ → ℝ → ℂ)
    (hf : ∀ n i q a, Continuous (f n i q a))
    (hCard : ∀ᶠ n : ℕ in atTop, ((modes n).card : ℝ) ≤ C * (PacketResidualPrincipal.poleLog n : ℝ) ^ D)
    (hEnergy : ∀ᶠ n : ℕ in atTop, ∀ i ∈ modes n,
      squareEnergyOver n (largeOddDenominators n B) (f n i) ≤
        E * (n : ℝ) / (PacketResidualPrincipal.poleLog n : ℝ) ^ (2 * D + 3)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      squareEnergyOver n (largeOddDenominators n B)
        (fun q a t => ∑ i ∈ modes n, f n i q a t) ≤
        ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  intro ε hε
  have hu : Tendsto (fun n : ℕ => (PacketResidualPrincipal.poleLog n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp PacketResidualPrincipal.poleLog_tendsto
  have huLarge := (tendsto_atTop.1 hu) (max 1 (4 * C ^ 2 * E / ε))
  filter_upwards [hCard, hEnergy, huLarge, eventually_ge_atTop (2 : ℕ)] with n hCard' hEnergy' hLarge hn
  let u : ℝ := PacketResidualPrincipal.poleLog n
  let scale := 1 + Real.log (n : ℝ)
  have hu1 : 1 ≤ u := (le_max_left ..).trans hLarge
  have hu0 := zero_lt_one.trans_le hu1
  have hscale : 0 < scale := by
    dsimp [scale]
    linarith only [Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)]
  have hcomparison : scale ≤ 2 * u :=
    PacketResidualPrincipal.pole_log_comparison hn
  have hScaleSquare : scale ^ 2 ≤ (2 * u) ^ 2 :=
    pow_le_pow_left₀ hscale.le hcomparison 2
  have hpart : ∀ i ∈ modes n, squareEnergyOver n (largeOddDenominators n B) (f n i) ≤
      E * (n : ℝ) / u ^ (2 * D + 3) := hEnergy'
  have hsum :
      squareEnergyOver n (largeOddDenominators n B) (fun q a t => ∑ i ∈ modes n, f n i q a t) ≤
        C ^ 2 * E * (n : ℝ) / u ^ 3 := by
    calc
      _ ≤ ((modes n).card : ℝ) *
          ∑ i ∈ modes n, squareEnergyOver n (largeOddDenominators n B) (f n i) :=
        squareEnergyOver_sum_modes_le n B (modes n) (f n) (hf n)
      _ ≤ ((modes n).card : ℝ) *
          (∑ _i ∈ modes n, E * (n : ℝ) / u ^ (2 * D + 3)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpart) (Nat.cast_nonneg _)
      _ = ((modes n).card : ℝ) ^ 2 * (E * (n : ℝ) / u ^ (2 * D + 3)) := by
        simp [nsmul_eq_mul]
        ring
      _ ≤ (C * u ^ D) ^ 2 * (E * (n : ℝ) / u ^ (2 * D + 3)) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard' 2)
        positivity
      _ = _ := by
        rw [mul_pow, show 2 * D + 3 = D * 2 + 3 by omega, pow_add, pow_mul]
        field_simp
  have hthreshold : 4 * C ^ 2 * E / ε ≤ u := (le_max_right ..).trans hLarge
  have hcoef : 4 * C ^ 2 * E / u ≤ ε := by
    apply (div_le_iff₀ hu0).mpr
    exact ((div_le_iff₀ hε).mp hthreshold).trans_eq (mul_comm _ _)
  change _ ≤ ε * (n : ℝ) / scale ^ 2
  apply (le_div_iff₀ (pow_pos hscale 2)).mpr
  calc
    _ ≤ (C ^ 2 * E * (n : ℝ) / u ^ 3) * (2 * u) ^ 2 :=
      mul_le_mul hsum hScaleSquare (sq_nonneg _) (by positivity)
    _ = (4 * C ^ 2 * E / u) * (n : ℝ) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)

end PacketLargeOddResidual

end

section

namespace PacketLargeOddResidual

open Filter PacketCorrectionPartition PacketCanonicalDiscrepancy
open scoped Topology

noncomputable section

def spectralEnergy (n B : ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  maskedEnergy n (largeDenominators n B) (fun q a => arcPart n q a keep)

end
end PacketLargeOddResidual

end

section

namespace PacketLargeOddResidual

open Finset Filter MeasureTheory GoldbachTwistedMellin
open PacketNearModeExpansion PacketCorrectionPartition
open PacketCanonicalDiscrepancy (cutoff resonantMask)
open PacketResidualPrincipal hiding largeOddDenominators
open scoped Classical Topology

noncomputable section

private def shiftedModeWindow (n : ℕ) (j : Mode) (q a : ℕ) (t : ℝ) : ℂ :=
  modeWindow n j q a (t - (a : ℝ) / q)

private theorem modeEnergy_eventually_le (A B : ℕ) (hB : 640 * (A + 3) ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ modes n,
      squareEnergyOver n (largeOddDenominators n B) (shiftedModeWindow n j) ≤
        (27 * oddGridConstant) * (n : ℝ) / (poleLog n : ℝ) ^ A := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_resonant_large_odd_conductor_weight]
    with n hn hGrid j hj
  have hpj := mem_product.mp (show j ∈ (prefixBlocks (n-2)).toFinset ×ˢ copies n from hj)
  have hp := List.mem_toFinset.mp hpj.1
  have hzj := (mem_sigma.mp (show j.2 ∈ (zeroTags n).sigma
    (fun z => range (zeroOrder z)) from hpj.2)).1
  have hcj := (mem_sigma.mp (show j.2.1 ∈ (primitiveFamily (cutoff n)).sigma
    (fun i => globalZeros n i.1 i.2) from hzj)).1
  obtain ⟨hr,hχ⟩ := mem_sigma.mp (show j.2.1.1 ∈ (Icc 1 (cutoff n)).sigma
    (fun r => univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive)) from hcj)
  have hPrim := (mem_filter.mp hχ).2
  let r := j.2.1.1.1
  let χ := j.2.1.1.2
  let z := j.2.1.2
  have hrpos : 0 < r := (mem_Icc.mp hr).1
  let _ : NeZero r := ⟨hrpos.ne'⟩
  have hBound0 : 0 ≤ (27 * oddGridConstant) * (n : ℝ) / (poleLog n : ℝ)^A :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) oddGridConstant_pos.le) (Nat.cast_nonneg _))
      (by positivity)
  by_cases hz : z ∈ blockZerosOn χ j.1 (near n (cutoff n))
  · have hσ := blockZerosOn_re_le_one χ j.1 (near n (cutoff n)) z hz
    have hσ₀ := ((mem_blockZerosOn χ j.1 (near n (cutoff n)) z).mp hz).1
    have hEnergyEq :
        shiftedModeWindow n j = fun q a t =>
          primitiveWindowCoefficient χ q a * primitiveZeroWindow j.1 1 z (t - (a : ℝ)/q) := by
      funext q a t
      unfold shiftedModeWindow modeWindow
      have hIn : j.1 ∈ prefixBlocks (n-2) ∧
          z ∈ blockZerosOn χ j.1 (near n (cutoff n)) := ⟨hp,hz⟩
      rw [dite_eq_right (show j.2.1.1.1 ≠ 0 from hrpos.ne'), ite_eq_left hIn]
    rw [hEnergyEq]
    change weightedWindowEnergy n B (primitiveWindowCoefficient χ) (primitiveZeroWindow j.1 1 z) ≤ _
    have hWindow := weightedWindowEnergy_le_conductor_count n B r (primitiveWindowCoefficient χ)
      (primitiveZeroWindow j.1 1 z) ((j.1.1 : ℝ) ^ (2 * z.re - 1))
      (primitiveZeroWindow_continuous hp 1 z) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun c m hm => by
        simpa only [Nat.cast_one, one_pow, one_mul] using
          (primitiveZeroWindow_masked_energy_le hp 1 hσ c (mask := m) hm))
      (fun q _ a _ hnd => primitiveWindowCoefficient_eq_zero_of_not_dvd χ hnd a)
      (fun q hq a ha => by
        obtain ⟨hq₀,_,hd,_⟩ := mem_largeOddConductorMultiples.mp hq
        let _ : NeZero q := ⟨hq₀.ne'⟩
        exact primitiveWindowCoefficient_sq_le χ hPrim hd (mem_filter.mp ha).2)
    have hScale : (j.1.1 : ℝ) ^ (2 * z.re - 1) ≤ (n : ℝ) := by
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact (prefix_mode_scale_le hn hp hσ₀.le).trans (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hn₁ (show 2*z.re-1 ≤ 1 by linarith only [hσ])))
    have hWeight := hGrid A B r hrpos hB
    calc
      _ ≤ (j.1.1 : ℝ) ^ (2*z.re-1) * (27*oddGridConstant/(poleLog n : ℝ)^A) :=
        hWindow.trans (mul_le_mul_of_nonneg_left hWeight (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (n : ℝ) * (27*oddGridConstant/(poleLog n : ℝ)^A) :=
        mul_le_mul_of_nonneg_right hScale
          (div_nonneg (mul_nonneg (by norm_num) oddGridConstant_pos.le) (by positivity))
      _ = _ := by ring
  · have hEnergyEq : shiftedModeWindow n j = fun _ _ _ => 0 := by
      funext q a t
      unfold shiftedModeWindow modeWindow
      have hOut : ¬(j.1 ∈ prefixBlocks (n-2) ∧
          z ∈ blockZerosOn χ j.1 (near n (cutoff n))) := fun h => hz h.2
      rw [dite_eq_right (show j.2.1.1.1 ≠ 0 from hrpos.ne'), ite_eq_right hOut]
    rw [hEnergyEq]
    change (∫ t in (0 : ℝ)..1, ∑ q ∈ largeOddDenominators n B,
      ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (resonantMask n q a).indicator (fun _ => ‖(0 : ℂ)‖^2) t) ≤ _
    simpa using hBound0

private theorem spectralEnergy_near_eq_modes (n : ℕ) (hn : 2 ≤ n) (B : ℕ) :
    spectralEnergy n B (near n (cutoff n)) =
      squareEnergyOver n (largeOddDenominators n B)
        (fun q a t => ∑ j ∈ modes n, shiftedModeWindow n j q a t) := by
  let F (q a : ℕ) (t : ℝ) := arcPart n q a (near n (cutoff n)) (t-(a : ℝ)/q)
  let G (q a : ℕ) (t : ℝ) := ∑ j ∈ modes n, shiftedModeWindow n j q a t
  change squareEnergyOver n (largeOddDenominators n B) F =
    squareEnergyOver n (largeOddDenominators n B) G
  unfold squareEnergyOver
  apply congrArg (fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t)
  funext t
  apply sum_congr rfl
  intro q hq
  have hqI := mem_Icc.mp (mem_filter.mp
    (show q ∈ (Icc 1 (cutoff n)).filter (fun d => poleLog n ^ B < poleOddPart d) from hq)).1
  let _ : NeZero q := ⟨(show 0 < q from hqI.1).ne'⟩
  have hFG (a : ℕ) : F q a = G q a := by
    funext u
    exact near_arcPart_eq_modes n hn q hqI.2 a (u - (a : ℝ)/q)
  change (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    (resonantMask n q a).indicator (fun u => ‖F q a u‖^2) t) =
    ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      (resonantMask n q a).indicator (fun u => ‖G q a u‖^2) t
  exact sum_congr rfl (fun a _ => by rw [hFG a])

/- A polylogarithmic count with multiplicity implies an arbitrarily small
near-one energy budget on denominators with large odd part. -/
theorem nearEnergy_eventually_le_of_count (D : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hCount : ∀ᶠ n : ℕ in atTop,
      (∑ z ∈ zeroTags n, (zeroOrder z : ℝ)) ≤ C * (poleLog n : ℝ)^D) :
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (near n (cutoff n)) ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  let A := 2 * (D + 1) + 3
  let B := 640 * (A + 3)
  have hCard : ∀ᶠ n : ℕ in atTop, ((modes n).card : ℝ) ≤ C * (poleLog n : ℝ)^(D+1) := by
    filter_upwards [hCount] with n hn
    have h : ((modes n).card : ℝ) ≤
        ((Nat.log 2 (n+2) * ∑ z ∈ zeroTags n, zeroOrder z : ℕ) : ℝ) := by
      exact_mod_cast nearModes_card_le n
    rw [Nat.cast_mul, Nat.cast_sum] at h
    change ((modes n).card : ℝ) ≤ (poleLog n : ℝ) * ∑ z ∈ zeroTags n, (zeroOrder z : ℝ) at h
    calc
      _ ≤ _ := h
      _ ≤ (poleLog n : ℝ) * (C * (poleLog n : ℝ)^D) :=
        mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
      _ = _ := by rw [pow_succ]; ring
  have hCont (n : ℕ) (j : Mode) (q a : ℕ) : Continuous (shiftedModeWindow n j q a) :=
    (continuous_modeWindow n j q a).comp (continuous_id.sub continuous_const)
  have h := summed_mode_energy_eventually_le B (D+1) hC
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27) oddGridConstant_pos.le)
    modes shiftedModeWindow hCont hCard (modeEnergy_eventually_le A B le_rfl)
  refine ⟨B, fun ε hε => ?_⟩
  filter_upwards [h ε hε, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  exact (spectralEnergy_near_eq_modes n hn₂ B).trans_le hn

end
end PacketLargeOddResidual

end

section

open Complex Filter Finset Goldbach GoldbachTwistedMellin OAI.Ostmann
open scoped Classical Topology

noncomputable section
namespace PacketPrimitiveDensity

abbrev CharacterTag (Q : ℕ) := Σ r : Fin Q, DirichletCharacter ℂ (r.val + 1)
abbrev ZeroTag (Q : ℕ) := Σ _ : CharacterTag Q, ℂ

def nonprincipalFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  @Finset.filter (CharacterTag Q) (fun i => i.2.IsPrimitive ∧ i.2 ≠ 1)
    (fun _ => Classical.propDecidable _) univ

theorem mem_nonprincipalFamily {Q : ℕ} {i : CharacterTag Q} :
    i ∈ nonprincipalFamily Q ↔ i.2.IsPrimitive ∧ i.2 ≠ 1 := by
  simp [nonprincipalFamily]

def primitiveFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  univ.filter (fun i => i.2.IsPrimitive)

def selectedNonprincipal (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (nonprincipalFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

def selected (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (primitiveFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

def order {Q : ℕ} (i : ZeroTag Q) : ℝ :=
  analyticOrderNatAt (regularizedL i.1.2) i.2

private def familyCharacter {Q : ℕ} (i : ↥(nonprincipalFamily Q)) :
    PrimitiveComplexCharacter :=
  ⟨i.val.1.val + 1, Nat.succ_pos _, i.val.2,
    (mem_nonprincipalFamily.mp i.property).1, (mem_nonprincipalFamily.mp i.property).2⟩

private theorem familyCharacter_injective (Q : ℕ) :
    Function.Injective (familyCharacter (Q := Q)) := by
  intro i j h
  have hr : i.val.1 = j.val.1 :=
    Fin.ext (Nat.add_right_cancel (congrArg PrimitiveComplexCharacter.modulus h))
  have hchar := congrArg
    (fun χ : PrimitiveComplexCharacter => (⟨χ.modulus, χ.character⟩ :
      Σ r : ℕ, DirichletCharacter ℂ r)) h
  exact Subtype.ext (Sigma.ext hr (Sigma.mk.inj_iff.mp hchar).2)

/- Each analytic multiplicity index of a chosen zero yields a distinct Ostmann index.
The injection adapts `GoldbachScaledDensity.densityZeros_order_le_ostmann_count`
to an arbitrary finite selection. -/
theorem nonprincipal_order_le_ostmann {Q : ℕ} (i : ↥(nonprincipalFamily Q))
    {σ T : ℝ} (hσ : 0 < σ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL i.val.2 z = 0) :
    (∑ z ∈ S, analyticOrderNatAt (regularizedL i.val.2) z) ≤
      (V1 (familyCharacter i)).count σ T := by
  let m := fun z : ℂ => analyticOrderNatAt (regularizedL i.val.2) z
  let F := S.attach.sigma (fun z => range (m z.val))
  let χ := familyCharacter i
  have hχ : i.val.2 ≠ 1 := (mem_nonprincipalFamily.mp i.property).2
  have hL : χ.L = i.val.2.LFunction := rfl
  have he : χ.L = regularizedL i.val.2 := by
    simpa only [regularizedL, ite_eq_right hχ] using hL
  let packed (p : ↥F) : V2o χ := by
    obtain ⟨hre, _, hzero⟩ := hS p.val.1.val p.val.1.property
    have hz' : i.val.2.LFunction p.val.1.val = 0 := by
      simpa only [regularizedL, ite_eq_right hχ] using hzero
    have hre' : p.val.1.val.re < 1 := lt_of_not_ge fun h =>
      i.val.2.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h hz'
    refine ⟨⟨p.val.1.val, p.val.2⟩, ⟨hσ.trans_le hre, hre', by rw [hL, hz']⟩, ?_⟩
    rw [he]
    exact mem_range.mp (mem_sigma.mp p.property).2
  let index (p : ↥F) := (V37 χ).symm (packed p)
  have hIndex (p : ↥F) : (V1 χ).zeros (index p) = p.val.1.val := by
    change ((V37 χ) ((V37 χ).symm (packed p))).val.1 = _
    rw [Equiv.apply_symm_apply]
  have hInj : Function.Injective index := by
    intro p p' hp
    have hh := congrArg Subtype.val ((V37 χ).symm.injective hp : packed p = packed p')
    change (p.val.1.val, p.val.2) = (p'.val.1.val, p'.val.2) at hh
    apply Subtype.ext
    refine Sigma.ext (Subtype.ext (congrArg Prod.fst hh)) ?_
    exact heq_of_eq (congrArg Prod.snd hh)
  have hCard : F.card = ((Finset.univ : Finset ↥F).card) := by simp
  calc
    _ = F.card := by simp only [F, card_sigma, card_range, m, Finset.sum_attach]
    _ = (Finset.univ : Finset ↥F).card := hCard
    _ ≤ _ := by
      unfold ComplexZeroEnumeration.count
      apply card_le_card_of_injOn index
      · intro p _
        obtain ⟨hre, him, _⟩ := hS p.val.1.val p.val.1.property
        refine mem_filter.mpr ⟨(ComplexZeroEnumeration.V2r (V1 χ) T _).mpr ?_, ?_⟩
        · rwa [hIndex]
        · rwa [hIndex]
      · intro p _ p' _ h
        exact hInj h

/- The raw verified density bound on a finite selection of regularized zeros of
primitive nonprincipal characters, including analytic multiplicities. -/
theorem nonprincipal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(3*(1-σ)/(2-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C, hC, hCount⟩ := OAI.Ostmann.V1f0
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let g : (↥(nonprincipalFamily Q)) ↪ PrimitiveComplexCharacter :=
    ⟨familyCharacter, familyCharacter_injective Q⟩
  let K := (nonprincipalFamily Q).attach.map g
  have hK : ∀ χ ∈ K, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, _, rfl⟩ := mem_map.mp hχ
    exact i.val.1.isLt
  refine le_trans ?_ (hCount Q hQ T σ hT hσ hσ1 K hK)
  rw [selectedNonprincipal, Finset.sum_sigma, show K = (nonprincipalFamily Q).attach.map g from rfl,
    Finset.sum_map, ← Finset.sum_attach (s := nonprincipalFamily Q)]
  apply sum_le_sum
  intro i _
  obtain ⟨hprim, hne⟩ := mem_nonprincipalFamily.mp i.property
  have hh := nonprincipal_order_le_ostmann i (show 0 < σ by linarith only [hσ]) _
    (hF _ i.val.2 i.val.1.isLt hprim hne)
  change (∑ z ∈ F (i.val.1.val+1) i.val.2,
    (analyticOrderNatAt (regularizedL i.val.2) z : ℝ)) ≤
      ((V1 (familyCharacter i)).count σ T : ℝ)
  exact_mod_cast hh

private theorem principal_zero_mem {z : ℂ}
    (hre : 0 < z.re) (hz : regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    z ∈ Vx.V59 := by
  have h1 : z ≠ 1 := fun he =>
    regularizedL_ne_zero_at_one (1 : DirichletCharacter ℂ 1) (he ▸ hz)
  have hzeta : riemannZeta z = 0 := by
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne h1] at hz
    change (z-1)*(1:DirichletCharacter ℂ 1).LFunction z = 0 at hz
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h1)
  exact ⟨hre, lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hzeta), hzeta⟩

private theorem principal_order_eq {z : ℂ} (h1 : z ≠ 1) :
    analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z =
      analyticOrderNatAt riemannZeta z := by
  have he : regularizedL (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 z]
      (fun s : ℂ => (s-1)*riemannZeta s) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (Set.mem_compl_singleton_iff.mp hw)]
    change (w-1)*(1:DirichletCharacter ℂ 1).LFunction w = _
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hAn : AnalyticAt ℂ (fun w : ℂ => w-1) z := analyticAt_id.sub analyticAt_const
  have hZ : AnalyticAt ℂ riemannZeta z := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    exact differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)
  have hm := hAn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hAn hZ, hm, zero_add]

/- The multiplicity injection from
`GoldbachPrincipalDensity.regularized_principal_finite_count_three`. -/
private theorem principal_order_le_of_tag_count {σ T E : ℝ} (hσ : 0 < σ)
    (hCount : ∀ U : Finset Vx.V1o, (∀ t ∈ U, σ ≤ t.val.1.re) →
      (∀ t ∈ U, |t.val.1.im| ≤ T) → (U.card : ℝ) ≤ E)
    (S : Finset ℂ) (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
      regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤ E := by
  let m (z : ℂ) := analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z
  let D := S.attach.sigma (fun z => range (m z.1))
  let f (t : D) : Vx.V1o := ⟨(t.1.1.1,t.1.2),
    principal_zero_mem (hσ.trans_le (hS t.1.1.1 t.1.1.2).1)
      (hS t.1.1.1 t.1.1.2).2.2, by
    have hm := mem_range.mp (mem_sigma.mp t.2).2
    rw [← principal_order_eq (fun h => regularizedL_ne_zero_at_one
      (1 : DirichletCharacter ℂ 1) (h ▸ (hS t.1.1.1 t.1.1.2).2.2))]
    exact hm⟩
  have hf : Function.Injective f := by
    intro s t he
    have hv := congrArg Subtype.val he
    have hz : s.1.1=t.1.1 := Subtype.ext (congrArg Prod.fst hv)
    have hn : s.1.2=t.1.2 := congrArg Prod.snd hv
    exact Subtype.ext (Sigma.ext hz (heq_of_eq hn))
  let U := D.attach.image f
  have hCount' := hCount U
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).1)
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).2.1)
  have hCard : (U.card : ℝ) = ∑ z ∈ S, (m z : ℝ) := by
    rw [show U = D.attach.image f from rfl, card_image_of_injective _ hf, card_attach, card_sigma]
    simp only [card_range, Nat.cast_sum]
    exact sum_attach S (fun z : ℂ => (m z : ℝ))
  rw [← hCard]
  exact hCount'

/- The finite regularized principal count from the certified zeta density theorem. -/
theorem principal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(3*(1-σ)) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨C, hC, ?_⟩
  intro σ T hT hlo hhi S hS
  exact principal_order_le_of_tag_count (by linarith only [hlo]) (hCount T σ hT hlo hhi) S hS

/- The zeta count capped by the total multiplicity through the given height. -/
theorem principal_count_capped :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(min 1 (3*(1-σ))) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := principal_count
  let D : ℝ := (39/Real.log (14/13))*(Real.log 2)⁻¹^12
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C+D, by positivity, ?_⟩
  intro σ T hT hσ hσ1 S hS
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hLogT := Real.log_nonneg (show 1 ≤ T by linarith only [hT])
  by_cases h : 3*(1-σ) ≤ 1
  · rw [min_eq_right h]
    exact (hCount hT hσ hσ1 S hS).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (Real.rpow_nonneg hT0 _)) (pow_nonneg hLogT _))
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h)), Real.rpow_one]
    have hLinear : (∑ z ∈ S,
        (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        (39/Real.log (14/13))*T*Real.log T := by
      apply principal_order_le_of_tag_count (by linarith only [hσ]) _ S hS
      intro U hU hUT
      exact Vam.Vdt T hT U (fun t ht => hσ.trans (hU t ht)) hUT
    have hLog := OAI.Ostmann.Vka (Real.log T)
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT)
    refine hLinear.trans ?_
    calc
      (39/Real.log (14/13))*T*Real.log T ≤
          (39/Real.log (14/13))*T*((Real.log 2)⁻¹^12*(Real.log T)^13) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = D*T*(Real.log T)^13 := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) hT0) (pow_nonneg hLogT _)

def fiberSum {A : Type*} [AddCommMonoid A]
    (P : (r : ℕ) → DirichletCharacter ℂ r → Prop) (r : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) : A :=
  if h : r = 0 then 0 else
    letI : NeZero r := ⟨h⟩
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (P r), ∑ z ∈ F r χ, w r χ z

theorem family_sum_eq {A : Type*} [AddCommMonoid A] (Q : ℕ)
    (P : (r : ℕ) → DirichletCharacter ℂ r → Prop)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i ∈ ((univ : Finset (CharacterTag Q)).filter (fun i => P (i.1.val+1) i.2)).sigma
      (fun i => F (i.1.val+1) i.2), w _ i.1.2 i.2) =
    ∑ r ∈ Icc 1 Q, fiberSum P r F w := by
  let f (r : ℕ) := fiberSum P r F w
  calc
    _ = ∑ r : Fin Q, f (r.val+1) := by
      rw [sum_sigma]
      simp only [sum_filter, Fintype.sum_sigma, f, fiberSum, Nat.succ_ne_zero, dite_false]
    _ = _ := by
      refine sum_bij (fun r _ => r.val+1) ?_ ?_ ?_ ?_
      · intro r _
        exact mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩
      · intro r _ s _ h
        exact Fin.ext (Nat.add_right_cancel h)
      · intro r hr
        obtain ⟨hr₁, hrQ⟩ := mem_Icc.mp hr
        exact ⟨⟨r-1, by omega⟩, mem_univ _, by dsimp; omega⟩
      · intro r _
        rfl

/- Rewrite the exact selected primitive tags as a sum over positive integer conductors. -/
theorem selected_sum_eq {A : Type*} [AddCommMonoid A] (Q : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i ∈ selected Q F, w _ i.1.2 i.2) =
      ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive) r F w :=
  family_sum_eq Q (fun _ χ => χ.IsPrimitive) F w

private theorem fiberSum_eq_split {A : Type*} [AddCommMonoid A] {r : ℕ} (hr : 1 ≤ r)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    fiberSum (fun _ χ => χ.IsPrimitive) r F w =
      fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w +
        if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0 := by
  have hr0 : r ≠ 0 := by omega
  letI : NeZero r := ⟨hr0⟩
  simp only [fiberSum, dite_eq_right hr0]
  by_cases he : r = 1
  · subst r
    have hchars : (univ : Finset (DirichletCharacter ℂ 1)).filter (fun χ => χ.IsPrimitive) = {1} := by
      ext χ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => DirichletCharacter.level_one χ, fun h => by
        rw [h]
        exact DirichletCharacter.isPrimitive_one_level_one⟩
    have hnone : (univ : Finset (DirichletCharacter ℂ 1)).filter
        (fun χ => χ.IsPrimitive ∧ χ ≠ 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro χ hχ
      exact (mem_filter.mp hχ).2.2 (DirichletCharacter.level_one χ)
    rw [hchars, hnone, sum_singleton, sum_empty, zero_add, ite_eq_left rfl]
  · rw [ite_eq_right he, add_zero]
    congr 1
    ext χ
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hp => ⟨hp, ?_⟩, And.left⟩
    intro hc
    exact he (((DirichletCharacter.isPrimitive_def χ).mp hp).symm.trans
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mp hc))

private theorem selected_count_split (Q : ℕ) (hQ : 1 ≤ Q)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    (∑ i ∈ selected Q F, order i) =
      (∑ i ∈ selectedNonprincipal Q F, order i) +
        ∑ z ∈ F 1 1, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) := by
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    analyticOrderNatAt (regularizedL χ) z
  have hnon : (∑ i ∈ selectedNonprincipal Q F, w _ i.1.2 i.2) =
      ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w :=
    family_sum_eq Q (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) F w
  have hone : (∑ r ∈ Icc 1 Q, if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0) =
      ∑ z ∈ F 1 1, w 1 1 z := by
    calc
      _ = if (1 : ℕ) = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0 :=
        sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hQ⟩)
          (fun _ _ hne => ite_eq_right hne)
      _ = _ := ite_eq_left rfl
  change (∑ i ∈ selected Q F, w _ i.1.2 i.2) =
    (∑ i ∈ selectedNonprincipal Q F, w _ i.1.2 i.2) + ∑ z ∈ F 1 1, w 1 1 z
  calc
    _ = ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive) r F w := selected_sum_eq Q F w
    _ = ∑ r ∈ Icc 1 Q, (fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w +
      if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0) :=
      sum_congr rfl fun r hr => fiberSum_eq_split (mem_Icc.mp hr).1 F w
    _ = (∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w) +
        ∑ z ∈ F 1 1, w 1 1 z := by
      rw [sum_add_distrib, hone]
    _ = _ := congrArg (fun v : ℝ => v + ∑ z ∈ F 1 1, w 1 1 z) hnon.symm

/- Principal and nonprincipal selected zero tags with an exponent at most one. -/
theorem selected_count_capped :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(min 1 (3*(1-σ))) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨A, hA, hNon⟩ := nonprincipal_count
  obtain ⟨B, hB, hPrin⟩ := principal_count_capped
  refine ⟨A+B, by positivity, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  have hNon' := hNon Q hQ hT hσ hσ1 F (by
    intro r _ χ hr hpri _ z hz
    exact hF r χ hr hpri z hz)
  have hPrin' := hPrin hT hσ hσ1 (F 1 1)
    (hF 1 1 hQ DirichletCharacter.isPrimitive_one_level_one)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : (1 : ℝ) ≤ (Q : ℝ)^2 := one_le_pow₀ hQ1
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hbase : 1 ≤ (Q : ℝ)^2*T := one_le_mul_of_one_le_of_one_le hQsq hT1
  have hexp : 0 ≤ 3*(1-σ) := by linarith only [hσ1]
  have hNonExp : 3*(1-σ)/(2-σ) ≤ min 1 (3*(1-σ)) :=
    le_min ((div_le_iff₀ (by linarith only [hσ1] : 0 < 2-σ)).mpr
      (by linarith only [hσ])) (div_le_self hexp (by linarith only [hσ1]))
  have hNonPow : ((Q : ℝ)^2*T)^(3*(1-σ)/(2-σ)) ≤ ((Q : ℝ)^2*T)^(min 1 (3*(1-σ))) :=
    Real.rpow_le_rpow_of_exponent_le hbase hNonExp
  have hPrinPow : T^(min 1 (3*(1-σ))) ≤ ((Q : ℝ)^2*T)^(min 1 (3*(1-σ))) :=
    Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) hQsq)
      (le_min zero_le_one hexp)
  have hL : Real.log T ≤ Real.log ((Q : ℝ)*T) :=
    Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hQ1)
  have hA' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hNonPow hA.le) (by
      exact pow_nonneg (Real.log_nonneg (hT1.trans (le_mul_of_one_le_left (by positivity) hQ1))) 13)
  have hB' := mul_le_mul (mul_le_mul_of_nonneg_left hPrinPow hB.le)
    (pow_le_pow_left₀ (Real.log_nonneg hT1) hL 13)
    (pow_nonneg (Real.log_nonneg hT1) 13) (by positivity)
  rw [selected_count_split Q hQ F]
  exact (add_le_add (hNon'.trans hA') (hPrin'.trans hB')).trans_eq (by ring)

/- Principal and nonprincipal selected zero tags in one count with a common exponent. -/
theorem selected_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(3*(1-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C, hC, hCount⟩ := selected_count_capped
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hbase : 1 ≤ (Q : ℝ)^2*T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1) hT1
  have hlog := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 hT1)
  exact (hCount Q hQ hT hσ hσ1 F hF).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hbase (min_le_right _ _)) hC.le) (pow_nonneg hlog _))

/- Rescale the exact family count for a box with base bounded by a fixed power of `x`. -/
theorem selected_count_scaled {A a : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x → ∀ (Q : ℕ), 1 ≤ Q →
      ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      (Q : ℝ)^2*T ≤ A*x^a → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤ C*(1+Real.log x)^13*x^(3*a*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := selected_count
  have hA0 := zero_lt_one.trans_le hA
  have hLA := Real.log_nonneg hA
  let D := 1 + Real.log A + a
  refine ⟨C*A^2*D^13, by dsimp [D]; positivity, ?_⟩
  intro x hx Q hQ σ T hT hσ hσ1 hScale F hF
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 := zero_lt_one.trans_le hx1
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : (Q : ℝ) ≤ (Q : ℝ)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) (sub_nonneg.mpr hQ1)]
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hQT : 1 ≤ (Q : ℝ)*T := one_le_mul_of_one_le_of_one_le hQ1 hT1
  have hL0 := Real.log_nonneg hQT
  have hxL := Real.log_nonneg hx1
  have hL : Real.log ((Q : ℝ)*T) ≤ D*(1+Real.log x) := by
    have h := Real.log_le_log (zero_lt_one.trans_le hQT)
      ((mul_le_mul_of_nonneg_right hQsq (by positivity)).trans hScale)
    rw [Real.log_mul hA0.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h
    dsimp only [D]
    nlinarith only [h, hxL, hLA, ha, mul_nonneg hxL hLA]
  let e := 3*(1-σ)
  have he0 : 0 ≤ e := by dsimp [e]; linarith only [hσ1]
  have he2 : e ≤ 2 := by dsimp [e]; linarith only [hσ]
  have hPow : ((Q : ℝ)^2*T)^e ≤ A^2*x^(a*e) := calc
    _ ≤ (A*x^a)^e := Real.rpow_le_rpow (by positivity) hScale he0
    _ = A^e*x^(a*e) := by rw [Real.mul_rpow hA0.le (by positivity), ← Real.rpow_mul hx0.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hA (by simpa using he2)
  refine (hCount Q hQ hT hσ hσ1 F hF).trans ?_
  calc
    _ ≤ C*(A^2*x^(a*e))*(D*(1+Real.log x))^13 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPow hC.le)
        (pow_le_pow_left₀ hL0 hL 13) (by positivity) (by positivity)
    _ = _ := by rw [show a*e = 3*a*(1-σ) by dsimp [e]; ring]; ring

/- The multiplicity of an individual selected zero is logarithmic in a polynomial-height box. -/
/- The common short-box family bound with density exponent `15/8`. -/
/- The same finite family count at the full height of the canonical block correction. -/
theorem canonical_height_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x → ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ x →
      ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 1 →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ heightCut x ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤ C*(1+Real.log x)^13*x^(30*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := selected_count_scaled (A := 256) (a := 10) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro x hx Q hQ hQx σ hσ hσ1 F hF
  have hHeight : 2 ≤ heightCut x := by
    unfold heightCut
    calc
      (2 : ℝ) ≤ 2^8 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hx]) 8
  have hScale : (Q : ℝ)^2*heightCut x ≤ 256*x^(10 : ℝ) := calc
    _ ≤ x^2*(2*x)^8 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQx 2) (by positivity)
    _ = _ := by rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  simpa only [show (3 : ℝ)*10 = 30 by norm_num] using hCount hx Q hQ hHeight hσ hσ1 hScale F hF

end PacketPrimitiveDensity
end

end

section

open Complex Filter Finset Goldbach GoldbachTwistedMellin
open PacketCorrectionPartition PacketPrimitiveDensity
open scoped Classical Topology

noncomputable section
namespace PacketCanonicalSelectedDensity

/- The upper-height zero sets containing every block's selected zeros. -/
def globalSelection (n : ℕ) (keep : ℕ → ℂ → Prop)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if hr : r = 0 then ∅ else
    letI : NeZero r := ⟨hr⟩
    blockZerosOn χ (n,n) keep

theorem mem_globalSelection {n r : ℕ} [NeZero r] (keep : ℕ → ℂ → Prop)
    (χ : DirichletCharacter ℂ r) (z : ℂ) : z ∈ globalSelection n keep r χ ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (n : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  unfold globalSelection
  rw [dite_eq_right (NeZero.ne r), mem_blockZerosOn]

/- Analytic multiplicities dominate the unweighted number of actual selected tags. -/
/- The exact selected near-one order sum on the full canonical height.
The cutoff `keep` may impose an additional restriction on the ordinate. -/
theorem global_near_order_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q : ℕ), 2 ≤ n → 1 ≤ Q → Q ≤ n →
      0 ≤ realGap n → realGap n ≤ 1/2 →
      ∀ (keep : ℕ → ℂ → Prop), (∀ r z, keep r z → 1-realGap n ≤ z.re) →
      (∑ i ∈ selected Q (globalSelection n keep), order i) ≤
        C*(1+Real.log (n : ℝ))^(90013 : ℕ) := by
  obtain ⟨C, hC, hCount⟩ := canonical_height_count
  refine ⟨C, hC, ?_⟩
  intro n Q hn hQ hQn hGap0 hGap1 keep hKeep
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := by linarith only [hn2]
  have hn0 := zero_lt_one.trans hn1
  have hLog := Real.log_pos hn1
  have hh := hCount (x := (n : ℝ)) hn2 Q hQ (by exact_mod_cast hQn)
    (σ := 1-realGap n) (by linarith only [hGap1]) (by linarith only [hGap0])
    (globalSelection n keep) (by
      intro r _ χ _ _ z hz
      obtain ⟨_, him, hzero, hkeep⟩ := (mem_globalSelection keep χ z).mp hz
      exact ⟨hKeep _ _ hkeep, him, hzero⟩)
  have hExp : (n : ℝ)^(30*(1-(1-realGap n))) = (Real.log (n : ℝ))^(90000 : ℕ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hLog]
    congr 1
    unfold realGap
    push_cast
    field_simp [hLog.ne']
    <;> ring
  rw [hExp] at hh
  refine hh.trans ?_
  calc
    _ ≤ C*(1+Real.log (n : ℝ))^13*(1+Real.log (n : ℝ))^(90000 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le (by linarith) 90000) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]

theorem realGap_eventually_small :
    ∀ᶠ n : ℕ in atTop, 0 ≤ realGap n ∧ realGap n ≤ 1/2 := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (tendsto_atTop.1 hlog) 1
  have ht : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hGap : Tendsto realGap atTop (𝓝 0) := by
    have h := (ht.comp hlog).const_mul (3000 : ℝ)
    change Tendsto (fun n : ℕ => 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0)
    simpa only [Function.comp_apply, mul_div_assoc, mul_zero] using h
  filter_upwards [hl, (tendsto_order.1 hGap).2 (1/2) (by norm_num)] with n hl hn
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl)) (zero_le_one.trans hl), hn.le⟩

private theorem cutoff_le_self {n : ℕ} (hn : 1 ≤ n) :
    PacketCanonicalDiscrepancy.cutoff n ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold PacketCanonicalDiscrepancy.cutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2/5 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one (n : ℝ))

/- Eventual growth in the exact binary logarithm used for the large odd-part cutoff. -/
theorem global_near_order_count_eventually
    (hLog : ∀ {n : ℕ}, 2 ≤ n → 1+Real.log (n : ℝ) ≤ 2*(Nat.log 2 (n+2) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → Q ≤ n →
      ∀ (keep : ℕ → ℂ → Prop), (∀ r z, keep r z → 1-realGap n ≤ z.re) →
      (∑ i ∈ selected Q (globalSelection n keep), order i) ≤
        C*(Nat.log 2 (n+2) : ℝ)^(90013 : ℕ) := by
  obtain ⟨C, hC, hCount⟩ := global_near_order_count
  refine ⟨C*(2 : ℝ)^90013, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, realGap_eventually_small] with n hn hgap
  intro Q hQ hQn keep hkeep
  have hlog0 : 0 ≤ 1+Real.log (n : ℝ) := by
    have hh : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact add_nonneg zero_le_one (Real.log_nonneg hh)
  calc
    _ ≤ C*(1+Real.log (n : ℝ))^90013 := hCount n Q hn hQ hQn hgap.1 hgap.2 keep hkeep
    _ ≤ C*(2*(Nat.log 2 (n+2) : ℝ))^90013 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 (hLog hn) _) hC.le
    _ = _ := by rw [mul_pow, mul_assoc]

/- The near-one order sum for the canonical denominator cutoff. -/
theorem canonical_near_order_count_eventually
    (hLog : ∀ {n : ℕ}, 2 ≤ n → 1+Real.log (n : ℝ) ≤ 2*(Nat.log 2 (n+2) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ selected (PacketCanonicalDiscrepancy.cutoff n)
        (globalSelection n (near n (PacketCanonicalDiscrepancy.cutoff n))), order i) ≤
          C*(Nat.log 2 (n+2) : ℝ)^(90013 : ℕ) := by
  obtain ⟨C, hC, hCount⟩ := global_near_order_count_eventually hLog
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCount, eventually_ge_atTop 2] with n hcount hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hP : 1 ≤ PacketCanonicalDiscrepancy.cutoff n := by
    have hp := Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 2/5 by norm_num)
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hp)
  exact hcount _ hP (cutoff_le_self (by omega)) _ (fun _ _ h => h.2.le)

/- The low-height, far-real zero sets in a conductor bin with lower endpoint `R`. -/
/- Short-box distribution of the exact canonical far-real modes, with all multiplicities. -/
/- A conductor interval up to twice its lower endpoint fits the canonical short box. -/
end PacketCanonicalSelectedDensity
end

end

section

namespace PacketLargeOddResidual

open Finset Filter Goldbach
open PacketNearModeExpansion PacketCorrectionPartition PacketCanonicalSelectedDensity
open PacketCanonicalDiscrepancy (cutoff)
open PacketResidualPrincipal (poleLog pole_log_comparison)
open scoped Classical Topology

noncomputable section

private theorem selected_near_order_sum (n : ℕ) :
    (∑ i ∈ PacketPrimitiveDensity.selected (cutoff n)
      (globalSelection n (near n (cutoff n))), PacketPrimitiveDensity.order i) =
        ∑ z ∈ zeroTags n, (zeroOrder z : ℝ) := by
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    analyticOrderNatAt (regularizedL χ) z
  calc
    _ = ∑ r ∈ Icc 1 (cutoff n), PacketPrimitiveDensity.fiberSum
      (fun _ χ => χ.IsPrimitive) r (globalSelection n (near n (cutoff n))) w :=
        PacketPrimitiveDensity.selected_sum_eq _ _ w
    _ = _ := by
      simp only [zeroTags, primitiveFamily, sum_sigma]
      apply sum_congr rfl
      intro r hr
      have hr₀ : r ≠ 0 := (show 0 < r from (mem_Icc.mp hr).1).ne'
      simp only [PacketPrimitiveDensity.fiberSum, zeroOrder, dite_eq_right hr₀, w] <;> rfl

theorem near_spectralEnergy_eventually_le :
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (near n (cutoff n)) ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨C,hC,hDensity⟩ := canonical_near_order_count_eventually
    (fun hn => pole_log_comparison hn)
  apply nearEnergy_eventually_le_of_count 90013 hC.le
  filter_upwards [hDensity] with n hn
  rwa [← selected_near_order_sum]

end
end PacketLargeOddResidual

end

section

namespace PacketLargeOddResidual

open Filter PacketCorrectionPartition PacketCanonicalDiscrepancy
open scoped Topology

theorem near_maskedEnergy_eventually_le :
    ∃ B : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
      maskedEnergy n (largeDenominators n B) (fun q a => arcPart n q a (near n (cutoff n))) ≤
        A * (n : ℝ) / (1 + Real.log (n : ℝ))^2 :=
  near_spectralEnergy_eventually_le

end PacketLargeOddResidual

end

end WideNearProvider

end

section

namespace WideSmallProvider

/-!
The small-odd near-zero exclusion from the Jenkins-accepted
`Conjectures.Cuts.Task53f4048aba99b0156954db4b` at commit
`580f366cc0686c8f0db83c380dbd1da24b5b343f`, with the denominator
cutoff exponent widened to `2/5` and the short-height exponent set to `1/100`.
The real-part gap is the same as in that proof.
-/

namespace PacketResidualPrincipal

def poleLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

noncomputable def poleCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

theorem poleCutoff_le (n : ℕ) (hn : 1 ≤ n) : poleCutoff n ≤ n := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold poleCutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (show (2/5:ℝ) ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one (n:ℝ))

def poleOddPart (q : ℕ) : ℕ := q / 2^(q.factorization 2)

end PacketResidualPrincipal

namespace PacketCanonicalDiscrepancy

noncomputable def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(2/5 : ℝ)⌋₊

end PacketCanonicalDiscrepancy

noncomputable section

namespace PacketCorrectionPartition

def shortHeight (n P r : ℕ) : ℝ := 32 * (n : ℝ)^(1/100 : ℝ) * (P : ℝ) / (r : ℝ)

def realGap (n : ℕ) : ℝ := 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

def near (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ 1-realGap n < z.re

def far (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ z.re ≤ 1-realGap n

def high (n P r : ℕ) (z : ℂ) : Prop :=
  shortHeight n P r ≤ |z.im|

end PacketCorrectionPartition

end

section

namespace PacketSmallOddResidual

open Finset
open scoped Classical

noncomputable section

private theorem primeFactors_weight_le_two_mul_oddPart (q : ℕ) [NeZero q] :
    (2 : ℕ)^q.primeFactors.card ≤ 2 * ordCompl[2] q := by
  let d := ordCompl[2] q
  let k := q.factorization 2
  have hd : 0 < d := Nat.ordCompl_pos 2 (NeZero.ne q)
  have heq : q = 2^k * d := (Nat.ordProj_mul_ordCompl_eq_self q 2).symm
  have hsub : q.primeFactors ⊆ insert 2 d.primeFactors := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rw [heq] at hpd
    rcases hprime.dvd_mul.mp hpd with hTwo | hOdd
    · have hpTwo := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) (hprime.dvd_of_dvd_pow hTwo)
      exact mem_insert.mpr (Or.inl (Nat.le_antisymm hpTwo hprime.two_le))
    · exact mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hprime,hOdd,hd.ne'⟩))
  have hcard : q.primeFactors.card ≤ d.primeFactors.card + 1 :=
    (card_le_card hsub).trans (card_insert_le _ _)
  have hdWeight : (2 : ℕ)^d.primeFactors.card ≤ d := calc
    _ = ∏ _ ∈ d.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod' fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  calc
    _ ≤ (2 : ℕ)^(d.primeFactors.card+1) := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hcard
    _ = 2 * (2 : ℕ)^d.primeFactors.card := pow_succ' _ _
    _ ≤ 2*d := Nat.mul_le_mul_left _ hdWeight

private theorem norm_eulerFactors_le {q : ℕ} [NeZero q] {r : ℕ}
    (χ : DirichletCharacter ℂ r) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ)^(-s))‖ ≤
      2 * ((ordCompl[2] q : ℕ) : ℝ) := by
  have hFactor (p : ℕ) (hp : p ∈ q.primeFactors) :
      ‖(1 : ℂ) - χ (p : ZMod r) * (p : ℂ)^(-s)‖ ≤ 2 := by
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.one_lt.le
    have hPow : (p : ℝ)^(-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr hs)
    have hTriangle := norm_sub_le (1 : ℂ) (χ (p : ZMod r) * (p : ℂ)^(-s))
    rw [norm_one,norm_mul,Complex.norm_natCast_cpow_of_pos hpPrime.pos,Complex.neg_re] at hTriangle
    have hProduct := mul_le_mul (χ.norm_le_one (p : ZMod r)) hPow
      (Real.rpow_nonneg (Nat.cast_nonneg p) _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [hTriangle,hProduct]
  rw [norm_prod]
  calc
    _ ≤ ∏ _ ∈ q.primeFactors, (2 : ℝ) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) hFactor
    _ = (2 : ℝ)^q.primeFactors.card := by simp
    _ ≤ _ := by
      have h : ((2^q.primeFactors.card : ℕ) : ℝ) ≤ ((2*ordCompl[2] q : ℕ) : ℝ) :=
        Nat.cast_le.mpr (primeFactors_weight_le_two_mul_oddPart q)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

theorem inducing_character_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter,h,DirichletCharacter.changeLevel_one]

theorem norm_LFunction_le_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖χ.LFunction s‖ ≤ (2 * ((ordCompl[2] q : ℕ) : ℝ)) * ‖χ.primitiveCharacter.LFunction s‖ := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hChange := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (s := s) (Or.inl (inducing_character_ne_one χ hχ))
  rw [χ.changeLevel_primitiveCharacter] at hChange
  rw [hChange,norm_mul]
  have hEuler := norm_eulerFactors_le (q := q) χ.primitiveCharacter s hs
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hEuler (norm_nonneg (χ.primitiveCharacter.LFunction s))

end
end PacketSmallOddResidual

end

section

namespace PacketSmallRadical

/-- The dyadic scale of the degree at height logarithm H. -/
def smallOddDyadicIndex (H : ℕ) : ℕ :=
  Nat.log 2 H / 32

def smallOddDegree (H : ℕ) : ℕ :=
  2 ^ smallOddDyadicIndex H

/-- The quotient used by Binary13.dD.gP for the Postnikov level. -/
def smallOddPostnikovLevel (k K : ℕ) : ℕ :=
  (2 * k) / (2 * K + 1)

/-- The first dyadic exponent for the head and tail decomposition. -/
def smallOddHeadCutoff (H K : ℕ) : ℕ :=
  (200 * H + K - 1) / K

theorem smallOddDegree_bounds {H : ℕ} (hH : 0 < H) :
    smallOddDegree H ^ 32 ≤ H ∧ H < (2 * smallOddDegree H) ^ 32 := by
  let j := smallOddDyadicIndex H
  have hj : j * 32 ≤ Nat.log 2 H := Nat.div_mul_le_self _ _
  have hj' : Nat.log 2 H < (j + 1) * 32 := by
    simpa only [j, smallOddDyadicIndex, Nat.mul_comm] using
      (Nat.lt_mul_div_succ (Nat.log 2 H) (by decide : 0 < (32 : ℕ)))
  change (2 ^ j) ^ 32 ≤ H ∧ H < (2 * 2 ^ j) ^ 32
  constructor
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj).trans
      (Nat.pow_log_le_self 2 hH.ne')
  · calc
      H < 2 ^ (Nat.log 2 H).succ := Nat.lt_pow_succ_log_self (by decide) H
      _ ≤ 2 ^ ((j + 1) * 32) := Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_of_lt hj')
      _ = (2 * 2 ^ j) ^ 32 := by
        rw [pow_mul, show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j from Nat.pow_succ']

theorem smallOddDyadicIndex_ge {H J : ℕ} (hH : 2 ^ (32 * J) ≤ H) :
    J ≤ smallOddDyadicIndex H := by
  have hlog : 32 * J ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by decide) hH
  exact (Nat.le_div_iff_mul_le (by decide : 0 < (32 : ℕ))).2 (by omega)

theorem smallOddDegree_ge {H J : ℕ} (hH : 2 ^ (32 * J) ≤ H) :
    2 ^ J ≤ smallOddDegree H :=
  Nat.pow_le_pow_right (by decide) (smallOddDyadicIndex_ge hH)

/-- The floor quotient has the degree and density margins needed in the large k range. -/
theorem smallOddPostnikovLevel_bounds {k K : ℕ} (hK : 128 ≤ K) (hk : K ^ 8 ≤ k) :
    let s := smallOddPostnikovLevel k K
    K ^ 2 ≤ s ∧ 20 * K ≤ s ∧ 8 * K + 2 ≤ s ∧ s * K ≤ k ∧
      99 * k ≤ 100 * (s * K) := by
  let s := smallOddPostnikovLevel k K
  change K ^ 2 ≤ s ∧ 20 * K ≤ s ∧ 8 * K + 2 ≤ s ∧ s * K ≤ k ∧
    99 * k ≤ 100 * (s * K)
  have hKpos : 0 < K := by omega
  have hden : 0 < 2 * K + 1 := by omega
  have hK4 : K ^ 4 ≤ k := (Nat.pow_le_pow_right hKpos (by decide)).trans hk
  have hdouble : 2 * K ≤ K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hLarge : K ^ 2 ≤ s := by
    apply (Nat.le_div_iff_mul_le hden).2
    calc
      _ ≤ K ^ 2 * (2 * K ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K ^ 4 := by ring
      _ ≤ 2 * k := Nat.mul_le_mul_left _ hK4
  have htwenty : 20 * K ≤ s := by
    apply le_trans _ hLarge
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hfloor : (2 * K + 1) * s ≤ 2 * k := Nat.mul_div_le _ _
  have hfloorSucc : 2 * k < (2 * K + 1) * (s + 1) :=
    Nat.lt_mul_div_succ (2 * k) hden
  have hupper : s * K ≤ k := by nlinarith only [hfloor]
  have hwidth : 2 * K + 1 ≤ s := by omega
  have hlower : k < s * K + s := by nlinarith only [hfloorSucc, hwidth]
  have hmargin : 99 * s ≤ s * K := calc
    _ = s * 99 := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left s (by omega)
  exact ⟨hLarge, htwenty, by omega, hupper, by nlinarith only [hlower, hmargin]⟩

/-- An explicit threshold absorbs the odd part bounded by a fixed power of H. -/
theorem smallOddOddPartExponent_le {H B k : ℕ}
    (hH : 2 ^ (32 * max 7 (32 * B)) ≤ H) (hk : smallOddDegree H ^ 8 ≤ k) :
    32 * B * (smallOddDyadicIndex H + 1) ≤
      smallOddPostnikovLevel k (smallOddDegree H) := by
  have hK : 128 ≤ smallOddDegree H := by
    change (2 : ℕ) ^ 7 ≤ smallOddDegree H
    exact Nat.pow_le_pow_right (by decide)
      ((le_max_left _ _).trans (smallOddDyadicIndex_ge hH))
  have hB : 32 * B ≤ smallOddDegree H :=
    (le_max_right _ _).trans (Nat.lt_two_pow_self.le.trans (smallOddDegree_ge hH))
  have hj : smallOddDyadicIndex H + 1 ≤ smallOddDegree H := Nat.lt_two_pow_self
  exact (Nat.mul_le_mul hB hj).trans
    ((pow_two (smallOddDegree H)).ge.trans (smallOddPostnikovLevel_bounds hK hk).1)

theorem smallOddOddPart_le_pow_level {H B k d : ℕ} (hd : d ≤ H ^ B)
    (hH : 2 ^ (32 * max 7 (32 * B)) ≤ H) (hk : smallOddDegree H ^ 8 ≤ k) :
    d ≤ 2 ^ smallOddPostnikovLevel k (smallOddDegree H) := by
  have hHpos : 0 < H := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hH
  calc
    d ≤ H ^ B := hd
    _ ≤ ((2 * smallOddDegree H) ^ 32) ^ B :=
      Nat.pow_le_pow_left (smallOddDegree_bounds hHpos).2.le _
    _ = 2 ^ (32 * B * (smallOddDyadicIndex H + 1)) := by
      rw [show 2 * smallOddDegree H = (2 : ℕ) ^ (smallOddDyadicIndex H + 1)
        from Nat.pow_succ'.symm, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (smallOddOddPartExponent_le hH hk)

/-- The moment order of DyadicCellShortPrimeFloor is below the dyadic cutoff. -/
theorem smallOddMomentOrder_le {H k : ℕ} (hK : 128 ≤ smallOddDegree H)
    (hk : smallOddDegree H ^ 8 ≤ k) :
    (10 * smallOddDegree H + 1) * smallOddDegree H ≤ 2 ^ (k / 100) := by
  let K := smallOddDegree H
  let j := smallOddDyadicIndex H
  change (10 * K + 1) * K ≤ _
  have hj : j + 1 ≤ K := Nat.lt_two_pow_self
  have hKpos : 0 < K := by omega
  have hK2 : 400 ≤ K ^ 2 :=
    (by decide : 400 ≤ (128 : ℕ) ^ 2).trans (Nat.pow_le_pow_left hK 2)
  have hK3 : K ^ 3 ≤ k := (Nat.pow_le_pow_right hKpos (by decide)).trans hk
  have h400 : 400 * K ≤ k := calc
    _ ≤ K ^ 2 * K := Nat.mul_le_mul_right _ hK2
    _ = K ^ 3 := (Nat.pow_succ _ _).symm
    _ ≤ k := hK3
  have hexp : 4 + 2 * j ≤ k / 100 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (100 : ℕ))).2 (by omega)
  calc
    _ ≤ (16 * K) * K := Nat.mul_le_mul_right _ (by omega)
    _ = 16 * K ^ 2 := by ring
    _ = 2 ^ (4 + 2 * j) := by
      change 16 * ((2 : ℕ) ^ j) ^ 2 = _
      rw [pow_add, ← pow_mul, Nat.mul_comm 2 j]
      rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

theorem smallOddMomentExponent_le_k {k K : ℕ} (hK : 128 ≤ K) (hk : K ^ 8 ≤ k) :
    let r := (10 * K + 1) * K
    7800 * (2 * r * r) ≤ k := by
  let r := (10 * K + 1) * K
  change 7800 * (2 * r * r) ≤ k
  have hr : r ≤ 11 * K ^ 2 := calc
    _ ≤ (11 * K) * K := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hr' : 2 * r * r ≤ 242 * K ^ 4 := calc
    _ ≤ 2 * (11 * K ^ 2) * (11 * K ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hr
    _ = _ := by ring
  have hnum : 7800 * 242 ≤ K ^ 4 :=
    (by decide : 7800 * 242 ≤ (128 : ℕ) ^ 4).trans (Nat.pow_le_pow_left hK 4)
  calc
    _ ≤ 7800 * (242 * K ^ 4) := Nat.mul_le_mul_left _ hr'
    _ = (7800 * 242) * K ^ 4 := by ring
    _ ≤ K ^ 4 * K ^ 4 := Nat.mul_le_mul_right _ hnum
    _ = K ^ 8 := (pow_add K 4 4).symm
    _ ≤ k := hk

theorem smallOddMomentPrefactor_le_pow {R K : ℕ} (hR : R + 32 ≤ K) :
    R + K + 32 ≤ 2 ^ K := by
  have hdouble : ∀ j : ℕ, 2 * j ≤ 2 ^ j
    | 0 => by decide
    | j + 1 => by
      rw [show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j from Nat.pow_succ']
      exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  exact (show R + K + 32 ≤ 2 * K by omega).trans (hdouble K)

theorem smallOddHeadCutoff_bounds {H K : ℕ} (hK : 128 ≤ K) (hH : K ^ 32 ≤ H) :
    let N := smallOddHeadCutoff H K
    1 ≤ H ∧ 2 * K ≤ H ∧ 200 * H ≤ N * K ∧ N * K ≤ 201 * H ∧ N ≤ 10 * H := by
  let N := smallOddHeadCutoff H K
  change 1 ≤ H ∧ 2 * K ≤ H ∧ 200 * H ≤ N * K ∧ N * K ≤ 201 * H ∧ N ≤ 10 * H
  have hKpos : 0 < K := by omega
  have hdouble : 2 * K ≤ K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hdoubleH : 2 * K ≤ H := hdouble.trans
    ((Nat.pow_le_pow_right hKpos (by decide : 2 ≤ (32 : ℕ))).trans hH)
  have hfloor : N * K ≤ 200 * H + K - 1 := Nat.div_mul_le_self _ _
  have hfloorSucc : 200 * H + K - 1 < K * (N + 1) :=
    Nat.lt_mul_div_succ _ hKpos
  have hsum : K * (N + 1) = N * K + K := by ring
  rw [hsum] at hfloorSucc
  have hN : 21 * N ≤ N * K := calc
    _ ≤ K * N := Nat.mul_le_mul_right _ (by omega)
    _ = _ := Nat.mul_comm _ _
  exact ⟨by omega, hdoubleH, by omega, by omega, by omega⟩

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Filter
open scoped Topology

/-- A dyadic height parameter covering polynomial truncation heights. -/
def smallOddHeight (n : ℕ) : ℕ :=
  8 * Nat.log 2 (n + 2)

theorem smallOddHeight_ge {n : ℕ} (hn : 2 ≤ n) : 8 ≤ smallOddHeight n := by
  have hm : 1 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  simpa only [smallOddHeight, mul_one] using Nat.mul_le_mul_left 8 hm

theorem smallOddHeight_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ (smallOddHeight n : ℝ) ∧
    (smallOddHeight n : ℝ) ≤ (16 / Real.log 2) * Real.log (n : ℝ) := by
  let m := Nat.log 2 (n + 2)
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog2le : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hLower : (2 : ℝ)^m ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have hUpper : (n : ℝ) ≤ (2 : ℝ)^(m + 1) := by
    exact_mod_cast (show n ≤ (2 : ℕ)^(m + 1) from
      (show n ≤ n + 2 by omega).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n + 2)).le)
  have hlogLower := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^m) hLower
  have hlogUpper := Real.log_le_log hnPos hUpper
  rw [Real.log_pow] at hlogLower hlogUpper
  rw [Nat.cast_add, Nat.cast_one] at hlogUpper
  have hTranslate : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast
    linarith only [hnR]
  have hLogTranslate := Real.log_le_log (by positivity : (0 : ℝ) < ((n+2:ℕ):ℝ)) hTranslate
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnPos.ne'] at hLogTranslate
  have hLogn2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
  have hlogLower' : (m : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    linarith only [hlogLower, hLogTranslate, hLogn2]
  have hlogUpper' : Real.log (n : ℝ) ≤ (m : ℝ) + 1 :=
    hlogUpper.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hLog2le (by positivity : 0 ≤ (m : ℝ) + 1))
  change Real.log (n : ℝ) ≤ ((8 * m : ℕ) : ℝ) ∧
    ((8 * m : ℕ) : ℝ) ≤ (16 / Real.log 2) * Real.log (n : ℝ)
  push_cast
  refine ⟨by linarith only [hlogUpper', hmR], ?_⟩
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hLog2).2
  nlinarith only [hlogLower']

theorem smallOddDegree_ge_rpow {H : ℕ} (hH : 0 < H) :
    (H : ℝ)^(1/32 : ℝ) ≤ 2 * (smallOddDegree H : ℝ) := by
  have hUpper : (H : ℝ) ≤ (2 * (smallOddDegree H : ℝ))^32 :=
    by exact_mod_cast (smallOddDegree_bounds hH).2.le
  calc
    _ ≤ ((2 * (smallOddDegree H : ℝ))^32)^(1/32 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hUpper (by norm_num)
    _ = (2 * (smallOddDegree H : ℝ))^((32 : ℝ) * (1/32 : ℝ)) :=
      (Real.rpow_natCast_mul (by positivity) 32 _).symm
    _ = _ := by rw [show (32 : ℝ) * (1/32 : ℝ) = 1 by norm_num, Real.rpow_one]

theorem smallOddHeight_tendsto : Tendsto (fun n : ℕ => (smallOddHeight n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (smallOddHeight_log_bounds hn).1

/-- The disk width at the small odd conductor scale dominates the requested gap. -/
theorem smallOddGap_le_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        c * (smallOddDegree (smallOddHeight n) : ℝ) /
          ((smallOddHeight n : ℝ) * Real.log (smallOddHeight n : ℝ)) := by
  let C : ℝ := 16 / Real.log 2
  have hC : 0 < C := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hLittle := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1/32 by norm_num)).bound
      (show 0 < c / (6000 * C) by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), smallOddHeight_tendsto.eventually hLittle]
    with n hn hSmall
  let H : ℝ := smallOddHeight n
  let K : ℝ := smallOddDegree (smallOddHeight n)
  let L := Real.log (n : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hH1 : 1 < H := by
    change (1 : ℝ) < ((smallOddHeight n : ℕ) : ℝ)
    exact_mod_cast ((show (1 : ℕ) < 8 by decide).trans_le (smallOddHeight_ge hn))
  have hH : 0 < H := zero_lt_one.trans hH1
  have hLogH : 0 < Real.log H := Real.log_pos hH1
  have hLH : L ≤ H := (smallOddHeight_log_bounds hn).1
  have hHL : H ≤ C * L := (smallOddHeight_log_bounds hn).2
  have hLogLH : Real.log L ≤ Real.log H := Real.log_le_log hL hLH
  have hPow : H^(1/32 : ℝ) ≤ 2 * K :=
    smallOddDegree_ge_rpow ((by decide : 0 < (8 : ℕ)).trans_le (smallOddHeight_ge hn))
  have hSmall' : Real.log H ^ 2 ≤ c / (6000 * C) * H^(1/32 : ℝ) := by
    change ‖Real.log H ^ (2 : ℝ)‖ ≤ c / (6000 * C) * ‖H^(1/32 : ℝ)‖ at hSmall
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hH.le _)] at hSmall
  have hSaving : 3000 * C * Real.log H ^ 2 ≤ c * K := calc
    _ ≤ (3000 * C) * (c / (6000 * C) * H^(1/32 : ℝ)) :=
      mul_le_mul_of_nonneg_left hSmall' (by positivity)
    _ = c / 2 * H^(1/32 : ℝ) := by field_simp [hC.ne']; ring
    _ ≤ c / 2 * (2 * K) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by ring
  change 3000 * Real.log L / L ≤ c * K / (H * Real.log H)
  apply (div_le_div_iff₀ hL (mul_pos hH hLogH)).2
  calc
    _ = Real.log L * (3000 * H * Real.log H) := by ring
    _ ≤ Real.log H * (3000 * H * Real.log H) :=
      mul_le_mul_of_nonneg_right hLogLH (by positivity)
    _ = (3000 * H) * Real.log H ^ 2 := by ring
    _ ≤ (3000 * (C * L)) * Real.log H ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHL (by norm_num)) (sq_nonneg _)
    _ = (3000 * C * Real.log H ^ 2) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSaving hL.le

end PacketSmallRadical

end

section

namespace PacketSmallOddResidual

open Finset Filter
open PacketCanonicalDiscrepancy (cutoff)
open PacketResidualPrincipal (poleOddPart poleLog)
open PacketSmallRadical (smallOddHeight smallOddDegree)
open scoped Classical Topology

noncomputable section

def smallRadius (n : ℕ) : ℝ :=
  (smallOddDegree (smallOddHeight n) : ℝ) / (smallOddHeight n : ℝ)

/-- Bounds on the canonical low-height strip. The primitive case is enough
once the Euler factors depending on the odd part have been accounted for. -/
def growthOnLowStrip (n B D : ℕ) (C : ℝ) (P : (q : ℕ) → DirichletCharacter ℂ q → Prop) : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → P q χ → ∀ s : ℂ,
      1-smallRadius n ≤ s.re → s.re ≤ 2 → |s.im| ≤ 4*(n : ℝ) →
      ‖χ.LFunction s‖ ≤ C*(smallOddHeight n : ℝ)^D

theorem growthOnLowStrip_of_primitive {n B D : ℕ} {C : ℝ}
    (hRadius : smallRadius n ≤ 1)
    (hGrowth : growthOnLowStrip n B D C (fun _ χ => χ.IsPrimitive)) :
    growthOnLowStrip n B (B+D) (2*C) (fun _ _ => True) := by
  intro q _ hq hOdd χ hχ _ s hlo hhi him
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hDiv := χ.conductor_dvd_level
  have hCond := (Nat.le_of_dvd (NeZero.pos q) hDiv).trans hq
  have hOddDiv : poleOddPart χ.conductor ∣ poleOddPart q :=
    Nat.ordCompl_dvd_ordCompl_of_dvd hDiv 2
  have hOddCond :=
    (Nat.le_of_dvd (show 0 < poleOddPart q from Nat.ordCompl_pos 2 (NeZero.ne q)) hOddDiv).trans hOdd
  have hL := hGrowth χ.conductor hCond hOddCond χ.primitiveCharacter
    (inducing_character_ne_one χ hχ) χ.primitiveCharacter_isPrimitive s hlo hhi him
  have hOddHeight : (poleOddPart q : ℝ) ≤ (smallOddHeight n : ℝ)^B := by
    have hLogHeight : poleLog n ≤ smallOddHeight n := by
      change Nat.log 2 (n+2) ≤ 8 * Nat.log 2 (n+2)
      omega
    exact_mod_cast hOdd.trans (Nat.pow_le_pow_left hLogHeight B)
  calc
    _ ≤ (2 * (poleOddPart q : ℝ)) * ‖χ.primitiveCharacter.LFunction s‖ :=
      norm_LFunction_le_primitive χ hχ (by linarith only [hlo,hRadius])
    _ ≤ (2 * (smallOddHeight n : ℝ)^B) * (C*(smallOddHeight n : ℝ)^D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hOddHeight (by norm_num)) hL (norm_nonneg _)
        (by positivity)
    _ = _ := by rw [pow_add]; ring

end
end PacketSmallOddResidual

end

section

namespace PacketSmallOddResidual

open Filter Complex
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition (shortHeight)
open PacketResidualPrincipal (poleOddPart poleLog)
open PacketSmallRadical
open scoped Topology

noncomputable section

theorem smallRadius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < smallRadius n := by
  have hH : 0 < smallOddHeight n := (by decide : 0 < (8 : ℕ)).trans_le (smallOddHeight_ge hn)
  unfold smallRadius smallOddDegree
  exact div_pos (by positivity) (Nat.cast_pos.mpr hH)

theorem smallRadius_inv_le_height {n : ℕ} :
    1 / smallRadius n ≤ (smallOddHeight n : ℝ) := by
  have hK : (1 : ℝ) ≤ (smallOddDegree (smallOddHeight n) : ℝ) := by
    exact_mod_cast (show 1 ≤ smallOddDegree (smallOddHeight n) by
      unfold smallOddDegree
      exact Nat.one_le_pow _ _ (by decide))
  unfold smallRadius
  rw [div_div_eq_mul_div, one_mul]
  exact div_le_self (Nat.cast_nonneg _) hK

theorem smallRadius_eventually_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, smallRadius n ≤ a := by
  have hLarge := (tendsto_atTop.1 smallOddHeight_tendsto) ((1/a)^2)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLarge] with n hn hHlarge
  let H := smallOddHeight n
  let K := smallOddDegree H
  have hH : 0 < H := (by decide : 0 < (8 : ℕ)).trans_le (smallOddHeight_ge hn)
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hk1 : 1 ≤ K := by
    unfold K smallOddDegree
    exact Nat.one_le_pow _ _ (by decide)
  have hk2 : K^2 ≤ H :=
    (pow_le_pow_right₀ hk1 (by decide : 2 ≤ 32)).trans (smallOddDegree_bounds hH).1
  have hk2R : (K : ℝ)^2 ≤ H := by exact_mod_cast hk2
  have hksqrt := (Real.le_sqrt (Nat.cast_nonneg K) hHR.le).mpr hk2R
  have hInversesqrt : 1/a ≤ √(H : ℝ) :=
    (Real.le_sqrt (by positivity) hHR.le).mpr hHlarge
  have haSqrt : 1 ≤ a*√(H : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hInversesqrt
  change (K : ℝ)/(H : ℝ) ≤ a
  apply (div_le_iff₀ hHR).mpr
  calc
    _ ≤ √(H : ℝ) := hksqrt
    _ ≤ (a*√(H : ℝ))*√(H : ℝ) :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) haSqrt
    _ = a * (H : ℝ) := by rw [mul_assoc, ← sq, Real.sq_sqrt hHR.le]

theorem shortHeight_le_scale {n q : ℕ} (hn : 1024 ≤ n) (hq : 0 < q) :
    shortHeight n (cutoff n) q ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hCut : (cutoff n : ℝ) ≤ (n : ℝ)^(2/5 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hnR : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hSquare : (32 : ℝ)^2 ≤ (n : ℝ) := by
    calc
      (32 : ℝ)^2 = 1024 := by norm_num
      _ ≤ (n : ℝ) := hnR
  have hSqrt : (32 : ℝ) ≤ √(n : ℝ) :=
    (Real.le_sqrt (by norm_num) hn0.le).mpr hSquare
  unfold shortHeight
  calc
    _ ≤ 32*(n : ℝ)^(1/100 : ℝ)*(cutoff n : ℝ) := div_le_self (by positivity) hq1
    _ ≤ 32*(n : ℝ)^(1/100 : ℝ)*(n : ℝ)^(2/5 : ℝ) :=
      mul_le_mul_of_nonneg_left hCut (by positivity)
    _ = 32*(n : ℝ)^(1/100+2/5 : ℝ) := by rw [Real.rpow_add hn0, mul_assoc]
    _ ≤ 32 * √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
    _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg _)
    _ = _ := by rw [← sq, Real.sq_sqrt hn0.le]

/-- The normalized disk evaluated in the character growth estimate stays
in the required real strip and height range. -/
theorem low_disk_geometry {n : ℕ} (hn : 1 ≤ n) {r t : ℝ}
    (hr : 0 < r) (hrSmall : r ≤ 1/8) (ht : |t| ≤ 2*(n : ℝ)) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (15/16)) :
    1-r ≤ (OAI.Vg.V1a r t z).re ∧ (OAI.Vg.V1a r t z).re ≤ 2 ∧
      |(OAI.Vg.V1a r t z).im| ≤ 4*(n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzNorm : ‖z‖ ≤ 15/16 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have hzRe := (Complex.abs_re_le_norm z).trans hzNorm
  have hzIm := (Complex.abs_im_le_norm z).trans hzNorm
  have hrRe : (OAI.Vg.V1a r t z).re = 1+2*r+3*r*z.re := by
    simp only [OAI.Vg.V1a,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero]
    ring
  have hrIm : (OAI.Vg.V1a r t z).im = t+3*r*z.im := by
    simp only [OAI.Vg.V1a,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add]
  have hLow := mul_le_mul_of_nonneg_left (abs_le.mp hzRe).1 (by positivity : 0 ≤ 3*r)
  have hHigh := mul_le_mul_of_nonneg_left (abs_le.mp hzRe).2 (by positivity : 0 ≤ 3*r)
  have hImag := mul_le_mul_of_nonneg_left hzIm (by positivity : 0 ≤ 3*r)
  have habs := abs_add_le t (3*r*z.im)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 3*r)] at habs
  rw [hrRe,hrIm]
  exact ⟨by linarith only [hLow,hr], by linarith only [hHigh,hrSmall],
    by linarith only [habs,hImag,ht,hrSmall,hnR]⟩

theorem normalized_growth_eventually (B D : ℕ) {C : ℝ} (hC : 0 < C)
    (hGrowth : ∀ᶠ n : ℕ in atTop, growthOnLowStrip n B D C (fun _ _ => True)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      1 ≤ A*Real.log (smallOddHeight n : ℝ) ∧
      ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ t : ℝ, |t| ≤ 2*(n : ℝ) →
          ∀ z ∈ Metric.closedBall (0 : ℂ) (15/16),
            ‖OAI.Vg.V1w χ (smallRadius n) t z‖ ≤ Real.exp (A*Real.log (smallOddHeight n : ℝ)) := by
  obtain ⟨a,ha,_,hInverse⟩ := OAI.Vg.V1ks
  let A : ℝ := ((D+1 : ℕ) : ℝ) + 1 + max 0 (Real.log C)
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    linarith only [Nat.cast_nonneg (α := ℝ) (D+1), le_max_left 0 (Real.log C)]
  refine ⟨A,zero_lt_one.trans_le hA1,?_⟩
  have hTlog := Real.tendsto_log_atTop.comp smallOddHeight_tendsto
  have hLog := (tendsto_atTop.1 hTlog) 1
  filter_upwards [eventually_ge_atTop (2 : ℕ), hGrowth, hLog,
    smallRadius_eventually_le ha, smallRadius_eventually_le (by norm_num : (0 : ℝ) < 1/8)]
    with n hn hL hgLog hrA hrSmall
  let H : ℝ := smallOddHeight n
  have hH : 0 < H := by
    change (0 : ℝ) < (smallOddHeight n : ℝ)
    exact_mod_cast ((show 0 < (8 : ℕ) by decide).trans_le (smallOddHeight_ge hn))
  have hLogH : 1 ≤ Real.log H := hgLog
  have hr := smallRadius_pos hn
  refine ⟨one_le_mul_of_one_le_of_one_le hA1 hLogH,?_⟩
  intro q _ hq hOdd χ hχ t ht z hz
  obtain ⟨hlo,hhi,him⟩ := low_disk_geometry (show 1 ≤ n by omega) hr hrSmall ht hz
  have hN := hL q hq hOdd χ hχ trivial (OAI.Vg.V1a (smallRadius n) t z) hlo hhi him
  have hInv := (hInverse (smallRadius n) hr hrA q χ t).trans (smallRadius_inv_le_height (n := n))
  have hCLog := le_max_right 0 (Real.log C)
  have hMax := le_max_left 0 (Real.log C)
  have hProd := le_mul_of_one_le_right hMax hLogH
  unfold OAI.Vg.V1w
  rw [div_eq_mul_inv,norm_mul]
  calc
    _ ≤ (C*H^D)*H := mul_le_mul hN hInv (norm_nonneg _) (by positivity)
    _ = C*H^(D+1) := by rw [pow_succ,mul_assoc]
    _ = Real.exp (Real.log C + ((D+1 : ℕ) : ℝ)*Real.log H) := by
      rw [Real.exp_add,Real.exp_log hC,Real.exp_nat_mul,Real.exp_log hH]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp only [A]
      nlinarith only [hCLog,hProd,hLogH]

end
end PacketSmallOddResidual

end

namespace PacketSmallOddResidual

open Goldbach
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition (near)
open PacketResidualPrincipal (poleOddPart poleLog)

/-- The analytic input is nonvanishing for primitive conductors that can occur
in the selected denominators, at the exact near-one zeros of the correction. -/
def noSmallNearZeros (n B : ℕ) : Prop :=
  ∀ (r : ℕ) [NeZero r], r ≤ cutoff n → poleOddPart r ≤ poleLog n ^ B →
    ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ z : ℂ, near n (cutoff n) r z → regularizedL χ z ≠ 0

end PacketSmallOddResidual

section

namespace PacketSmallOddResidual

open Filter Complex Goldbach
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition (near realGap)
open PacketResidualPrincipal (poleOddPart poleLog)
open PacketSmallRadical (smallOddHeight smallOddDegree smallOddGap_le_eventually)
open scoped Topology

theorem eventually_no_nonquadratic_near_zeros (B D : ℕ) {C : ℝ} (hC : 0 < C)
    (hPrimitive : ∀ᶠ n : ℕ in atTop,
      growthOnLowStrip n B D C (fun _ χ => χ.IsPrimitive)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ^2 ≠ 1 →
          ∀ z : ℂ, near n (cutoff n) q z → regularizedL χ z ≠ 0 := by
  have hGrowth : ∀ᶠ n : ℕ in atTop, growthOnLowStrip n B (B+D) (2*C) (fun _ _ => True) := by
    filter_upwards [hPrimitive, smallRadius_eventually_le (by norm_num : (0 : ℝ) < 1)] with n hp hr
    exact growthOnLowStrip_of_primitive hr hp
  obtain ⟨A,hA,hNorm⟩ := normalized_growth_eventually B (B+D) (by positivity) hGrowth
  obtain ⟨c,a,hc,ha,hStrip⟩ := aiF.awr
  have hGap := smallOddGap_le_eventually (div_pos hc hA)
  filter_upwards [hNorm, hGap, smallRadius_eventually_le ha,
    eventually_ge_atTop (1024 : ℕ)] with n hNorm hGap hrA hn
  intro q _ hq hOdd χ hχ hχ₂ z hz
  have hn2 : 2 ≤ n := by omega
  have hr := smallRadius_pos hn2
  have ht : |z.im| ≤ (n : ℝ) :=
    hz.1.le.trans (shortHeight_le_scale hn (NeZero.pos q))
  have ht₁ : |z.im| ≤ 2*(n : ℝ) := by linarith only [ht, Nat.cast_nonneg (α := ℝ) n]
  have ht₂ : |2*z.im| ≤ 2*(n : ℝ) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have hGap' : realGap n ≤ c*smallRadius n/(A*Real.log (smallOddHeight n : ℝ)) :=
    hGap.trans_eq (by simp only [smallRadius, div_eq_mul_inv, mul_inv_rev]; ring)
  have hzRe : 1 - c*smallRadius n/(A*Real.log (smallOddHeight n : ℝ)) ≤ z.re := by
    linarith only [hGap',hz.2]
  have hL := hStrip q χ hχ hχ₂ (smallRadius n) z.im (A*Real.log (smallOddHeight n : ℝ))
    z.re hr hrA hNorm.1 (hNorm.2 q hq hOdd χ hχ z.im ht₁)
    (hNorm.2 q hq hOdd (χ^2) hχ₂ (2*z.im) ht₂) hzRe
  have hzEq : (z.re : ℂ) + I*(z.im : ℂ) = z := by
    simpa only [mul_comm] using Complex.re_add_im z
  rw [hzEq] at hL
  simpa only [regularizedL,ite_eq_right hχ] using hL

theorem eventually_noSmallNearZeros_of_character_cases (B D : ℕ) {C : ℝ} (hC : 0 < C)
    (hGrowth : ∀ᶠ n : ℕ in atTop,
      growthOnLowStrip n B D C (fun _ χ => χ.IsPrimitive))
    (hReal : ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
        ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ^2 = 1 →
          ∀ z : ℂ, near n (cutoff n) q z → regularizedL χ z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, noSmallNearZeros n B := by
  have hNon := eventually_no_nonquadratic_near_zeros B D hC hGrowth
  filter_upwards [hReal, hNon] with n hReal hNon
  intro q _ hq hOdd χ hPrim z hz
  by_cases hqdr : χ^2 = 1
  · exact hReal q hq hOdd χ hPrim hqdr z hz
  · have hχ : χ ≠ 1 := by
      intro h
      exact hqdr (by rw [h, one_pow])
    exact hNon q hq hOdd χ hχ hqdr z hz

end PacketSmallOddResidual

end

section

namespace PacketSmallRadical

theorem smallOddHeight_covers_strip {n : ℕ} (hn : 2 ≤ n) :
    4*n+2 ≤ 2^(smallOddHeight n) := by
  let u := Nat.log 2 (n+2)
  have hu : 1 ≤ u := Nat.le_log_of_pow_le (by decide) (by omega)
  have hUpper : n+2 ≤ (2 : ℕ)^(u+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n+2)).le
  change 4*n+2 ≤ 2^(8*u)
  calc
    _ ≤ 4*(n+2) := by omega
    _ ≤ 4 * (2 : ℕ)^(u+1) := Nat.mul_le_mul_left 4 hUpper
    _ = (2 : ℕ)^(2+(u+1)) := by
      simpa only [show (2 : ℕ)^2 = 4 by rfl] using (pow_add (2 : ℕ) 2 (u+1)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem smallOddModulus_le_height {n q : ℕ} (hn : 2 ≤ n) (hq : q ≤ n) :
    q ≤ 2^(smallOddHeight n) :=
  hq.trans ((show n ≤ 4*n+2 by omega).trans (smallOddHeight_covers_strip hn))

theorem smallOddNorm_le_height {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hRe₀ : 0 ≤ z.re) (hRe₁ : z.re ≤ 2) (hIm : |z.im| ≤ 4*(n : ℝ)) :
    ‖z‖ ≤ (2 : ℝ)^(smallOddHeight n) := by
  calc
    _ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 2 + 4*(n : ℝ) := add_le_add (by rwa [abs_of_nonneg hRe₀]) hIm
    _ = ((4*n+2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast smallOddHeight_covers_strip hn

end PacketSmallRadical

end

section

/- Local check of the finite argument in the verified
Conjectures.Goldbach.DyadicCellShortPrimeFloor, declarations OAI.V2.V1np and OAI.V2.V1ad.
The eventual combined proof can call those declarations directly. -/

namespace PacketSmallRadical

open Finset
open scoped BigOperators

private lemma norm_shifted_sum_sub_sum (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1) (N d : ℕ) :
    ‖(∑ n∈range N,f (n+d))-(∑ n∈range N,f n)‖≤2*d := by
  have he : (∑ n∈range N,f (n+d))-(∑ n∈range N,f n)=
      (∑ n∈range d,f (n+N))-(∑ n∈range d,f n) := by
    have h1 := sum_range_add f N d
    have h2 := sum_range_add f d N
    rw [Nat.add_comm d N] at h2
    have hh := h1.symm.trans h2
    simp_rw [Nat.add_comm] at hh ⊢
    linear_combination -hh
  rw [he]
  have h1 : ‖∑ n∈range d,f (n+N)‖≤d := by
    calc
      _ ≤ ∑ n∈range d,‖f (n+N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  have h2 : ‖∑ n∈range d,f n‖≤d := by
    calc
      _ ≤ ∑ n∈range d,‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  exact (norm_sub_le _ _).trans (by linarith)
theorem double_shift_average (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1)
    (N M₁ M₂ : ℕ) (B : ℝ)
    (hB : ∀ n∈range N, ‖∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1))‖≤B) :
    ((M₁*M₂:ℕ):ℝ)*‖∑ n∈range N,f n‖≤(N:ℝ)*B+2*((M₁*M₂:ℕ):ℝ)^2 := by
  let S := ∑ n∈range N,f n
  let T := ∑ a : Fin M₁,∑ b : Fin M₂,∑ n∈range N,f (n+(a.val+1)*(b.val+1))
  have he : T=∑ n∈range N,∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1)) := by
    calc
      _ = ∑ a : Fin M₁,∑ n∈range N,∑ b : Fin M₂,f (n+(a.val+1)*(b.val+1)) := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
      _ = _ := sum_comm
  have hT : ‖T‖≤(N:ℝ)*B := by
    rw [he]
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum hB).trans_eq (by simp)
  have herror : ‖T-((M₁*M₂:ℕ):ℂ)*S‖≤2*((M₁*M₂:ℕ):ℝ)^2 := by
    have he' : T-((M₁*M₂:ℕ):ℂ)*S=
        ∑ a : Fin M₁,∑ b : Fin M₂,((∑ n∈range N,
          f (n+(a.val+1)*(b.val+1)))-S) := by
      simp only [T,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul]
      ring
    rw [he']
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _a : Fin M₁,∑ _b : Fin M₂,2*((M₁*M₂:ℕ):ℝ) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        have hh := norm_shifted_sum_sub_sum f hf N ((a.val+1)*(b.val+1))
        have hab : (a.val+1)*(b.val+1)≤M₁*M₂ := Nat.mul_le_mul (by omega) (by omega)
        exact hh.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hab)
      _ = _ := by simp [pow_two]; ring
  calc
    _ = ‖((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖T+(((M₁*M₂:ℕ):ℂ)*S-T)‖ := by congr 1; ring
    _ ≤ ‖T‖+‖((M₁*M₂:ℕ):ℂ)*S-T‖ := norm_add_le _ _
    _ = ‖T‖+‖T-((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_sub_rev]
    _ ≤ _ := add_le_add hT herror

end PacketSmallRadical

end

section

open Finset

namespace PacketSmallRadical

def selectedDegrees (K : ℕ) : Finset (Fin K) :=
  univ.filter (fun j => 2*K ≤ 5*(j.val+1) ∧ 20*(j.val+1) ≤ 9*K)

theorem selectedDegrees_card {K : ℕ} (hK : 240 ≤ K) :
    K ≤ 24*(selectedDegrees K).card := by
  let S := Icc ((2*K+4)/5) ((9*K)/20)
  let f : ℕ → Fin K := fun d =>
    if h : d-1<K then ⟨d-1,h⟩ else ⟨0,by omega⟩
  have hf (d : ℕ) (hd : d ∈ S) : (f d).val + 1 = d := by
    have hbounds := mem_Icc.mp hd
    change (2*K+4)/5≤d ∧ d≤(9*K)/20 at hbounds
    have h : d-1 < K := by omega
    simp only [f, dite_eq_left h]
    omega
  have hmaps : Set.MapsTo f (S : Set ℕ) (selectedDegrees K : Set (Fin K)) := by
    intro d hd
    have hdS : d ∈ S := hd
    have hbounds := mem_Icc.mp hdS
    change (2*K+4)/5≤d ∧ d≤(9*K)/20 at hbounds
    change f d ∈ selectedDegrees K
    apply mem_filter.mpr
    rw [hf d hdS]
    exact ⟨mem_univ _, by omega⟩
  have hinj : (S : Set ℕ).InjOn f := by
    intro d hd d' hd' h
    calc
      d = (f d).val + 1 := (hf d hd).symm
      _ = (f d').val + 1 := congrArg (fun j : Fin K => j.val+1) h
      _ = d' := hf d' hd'
  have hcount := card_le_card_of_injOn f hmaps hinj
  have hcard : S.card = (9*K)/20 + 1 - ((2*K+4)/5) := Nat.card_Icc _ _
  omega

theorem selectedDegree_exponents {k K s r : ℕ} {j : Fin K}
    (hj : j ∈ selectedDegrees K) (hsK : s*K ≤ k) (hsk : 99*k ≤ 100*(s*K))
    (hKr : K ≤ r) (hr : r ≤ 2^(k/100)) :
    let d := j.val+1
    let qExponent := k-s*d+d.factorization 2
    let radiusExponent := k/100+s*d
    39*k ≤ 100*(s*d) ∧ 100*(s*d) ≤ 45*k ∧
      55*k ≤ 100*qExponent ∧ 100*qExponent ≤ 62*k ∧
      r*(2^s)^d ≤ 2^radiusExponent ∧ 100*radiusExponent ≤ 46*k := by
  dsimp only
  let d := j.val+1
  change 39*k≤100*(s*d) ∧ 100*(s*d)≤45*k ∧
    55*k≤100*(k-s*d+d.factorization 2) ∧ 100*(k-s*d+d.factorization 2)≤62*k ∧
    r*(2^s)^d ≤ 2^(k/100+s*d) ∧ 100*(k/100+s*d)≤46*k
  have hd : d ≤ K := j.isLt
  have hd0 : 0 < d := by dsimp only [d]; omega
  have hsel : 2*K ≤ 5*d ∧ 20*d ≤ 9*K := (mem_filter.mp hj).2
  have hsd : s*d ≤ k := (Nat.mul_le_mul_left s hd).trans hsK
  have hlow : 39*k ≤ 100*(s*d) := by
    have hmul := Nat.mul_le_mul_left s hsel.1
    rw [show s*(2*K)=2*(s*K) by ring, show s*(5*d)=5*(s*d) by ring] at hmul
    omega
  have hhi : 100*(s*d) ≤ 45*k := by
    have hmul := Nat.mul_le_mul_left s hsel.2
    rw [show s*(20*d)=20*(s*d) by ring, show s*(9*K)=9*(s*K) by ring] at hmul
    omega
  have hfac : d.factorization 2 ≤ k/100 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2:ℕ))).mp
      (((Nat.ordProj_le 2 hd0.ne').trans hd).trans (hKr.trans hr))
  refine ⟨hlow,hhi,by omega,by omega,?_,by omega⟩
  rw [← pow_mul, pow_add]
  exact Nat.mul_le_mul_right _ hr

theorem selectedDegree_rational_scales {k K s r : ℕ} {j : Fin K}
    (hk : 72 ≤ k) (hr0 : 0 < r) (hj : j ∈ selectedDegrees K)
    (hsK : s*K ≤ k) (hsk : 99*k ≤ 100*(s*K))
    (hKr : K ≤ r) (hr : r ≤ 2^(k/100)) {τ : ℝ}
    (hτ0 : 0≤τ) (hτ : τ ≤ 1/(2:ℝ)^(2*k)) :
    let d := j.val+1
    let q := 2^(k-s*d+d.factorization 2)
    let L := r*(2^s)^d
    2*L < q ∧ τ*(L:ℝ) ≤ 1/(8*(L:ℝ)) ∧
      (q:ℝ)/((2:ℝ)^(s*d))^2 + 1/(2:ℝ)^(s*d) ≤ 1/(2:ℝ)^(k/8) := by
  let d := j.val+1
  let e := k-s*d+d.factorization 2
  let b := k/100+s*d
  let L := r*(2^s)^d
  obtain ⟨hlow,hhi,hemin,hemax,hL,hb⟩ := selectedDegree_exponents hj hsK hsk hKr hr
  change 39*k≤100*(s*d) at hlow
  change 100*(s*d)≤45*k at hhi
  change 55*k≤100*e at hemin
  change 100*e≤62*k at hemax
  change L≤2^b at hL
  change 100*b≤46*k at hb
  change 2*L < 2^e ∧ τ*(L:ℝ) ≤ 1/(8*(L:ℝ)) ∧
    ((2^e:ℕ):ℝ)/((2:ℝ)^(s*d))^2 + 1/(2:ℝ)^(s*d) ≤ 1/(2:ℝ)^(k/8)
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hLposR : (0:ℝ)<L := by exact_mod_cast hLpos
  constructor
  · calc
      _ ≤ 2^(b+1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right 2 hL
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  constructor
  · have hL2 : 8*L^2 ≤ (2:ℕ)^(2*k) := calc
      _ ≤ 8*((2:ℕ)^b)^2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hL 2)
      _ = (2:ℕ)^(3+2*b) := by rw [← pow_mul, pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hL2R : (8:ℝ)*(L:ℝ)^2 ≤ (2:ℝ)^(2*k) := by exact_mod_cast hL2
    have ht := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(2*k))).mp hτ
    apply (le_div_iff₀ (by positivity : 0 < 8*(L:ℝ))).2
    calc
      _ = τ*((8:ℝ)*(L:ℝ)^2) := by ring
      _ ≤ τ*(2:ℝ)^(2*k) := mul_le_mul_of_nonneg_left hL2R hτ0
      _ ≤ _ := ht
  · have hend : e ≤ 2*(s*d) := by omega
    have hfactor : ((2:ℝ)^(s*d))^2 = (2:ℝ)^e*(2:ℝ)^(2*(s*d)-e) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hend]
      ring_nf
    have hdiv : ((2^e:ℕ):ℝ)/((2:ℝ)^(s*d))^2 = 1/(2:ℝ)^(2*(s*d)-e) := by
      rw [hfactor]
      push_cast
      field_simp
    have hone : 1/(2:ℝ)^(2*(s*d)-e) ≤ 1/(2:ℝ)^(k/8+1) :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have htwo : 1/(2:ℝ)^(s*d) ≤ 1/(2:ℝ)^(k/8+1) :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [hdiv]
    calc
      _ ≤ 1/(2:ℝ)^(k/8+1) + 1/(2:ℝ)^(k/8+1) := add_le_add hone htwo
      _ = _ := by rw [pow_succ]; field_simp; ring

theorem selectedDegree_saving_exponent {k K s : ℕ}
    (hk : 72 ≤ k) (hK : 240 ≤ K) (hsK : s*K ≤ k) :
    (s:ℝ)*(K:ℝ)^2/1024 - ((selectedDegrees K).card:ℝ)*(k/8:ℕ) ≤
      -(k:ℝ)*(K:ℝ)/300 := by
  have hdiv : k ≤ 9*(k/8) := by omega
  have hdivR : (k:ℝ) ≤ 9*(k/8:ℕ) := by exact_mod_cast hdiv
  have hcard : (K:ℝ) ≤ 24*((selectedDegrees K).card:ℝ) := by
    exact_mod_cast selectedDegrees_card hK
  have hbudget : (s:ℝ)*(K:ℝ) ≤ k := by exact_mod_cast hsK
  have hscaled := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α:=ℝ) K)
  have hgain := mul_le_mul hdivR hcard (Nat.cast_nonneg (α:=ℝ) K)
    (show (0:ℝ)≤9*(k/8:ℕ) by positivity)
  nlinarith only [hscaled,hgain]


theorem selectedDegree_product_scaling {k K s : ℕ} (hk : 72≤k) (hK : 240≤K)
    (hsK : s*K≤k) {a W : ℝ} (ha : 0≤a)
    (hW : W ≤ a^K * (1/(2:ℝ)^(k/8))^(selectedDegrees K).card) :
    (((2^s:ℕ):ℝ))^((K:ℝ)^2/1024) * W ≤ a^K * (2:ℝ)^(-(k:ℝ)*(K:ℝ)/300) := by
  have hscale : (((2^s:ℕ):ℝ))^((K:ℝ)^2/1024) =
      (2:ℝ)^((s:ℝ)*(K:ℝ)^2/1024) := by
    push_cast
    have hs : ((2:ℝ)^s) = (2:ℝ)^(s:ℝ) := (Real.rpow_natCast _ _).symm
    rw [hs, ← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    congr 1
    ring
  let N := (selectedDegrees K).card
  have hsmall : (1/(2:ℝ)^(k/8))^N = (2:ℝ)^(-((N:ℝ)*(k/8:ℕ))) := by
    rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    congr 2
    push_cast
    ring
  have hne : 0 < (2:ℝ) := by norm_num
  have hmargin := selectedDegree_saving_exponent hk hK hsK
  calc
    _ ≤ (((2^s:ℕ):ℝ))^((K:ℝ)^2/1024) * (a^K * (1/(2:ℝ)^(k/8))^N) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = a^K * (2:ℝ)^((s:ℝ)*(K:ℝ)^2/1024 - (N:ℝ)*(k/8:ℕ)) := by
      rw [hscale,hsmall, sub_eq_add_neg, Real.rpow_add hne]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmargin) (pow_nonneg ha K)


theorem postnikov_step_parameters {k K : ℕ} (hK : 240≤K) (hk : 1200*K^2≤k) :
    let s := 2*k/(2*K+1)
    8*K+2 ≤ s ∧ s*K≤k ∧ 99*k≤100*(s*K) ∧ (10*K+1)*K≤2^(k/100) := by
  dsimp only
  generalize hstep : 2*k/(2*K+1)=s
  have hKsq : K≤K^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right K (by omega)
  have hM : s*(2*K+1)≤2*k := by
    rw [← hstep]
    exact Nat.div_mul_le_self (2*k) (2*K+1)
  have hsmul : 2*(s*K)+s≤2*k := by
    rwa [Nat.mul_add,Nat.mul_one,show s*(2*K)=2*(s*K) by ring] at hM
  have hsK : s*K≤k := by omega
  have hs100 : 100*s≤k := by
    have h := Nat.mul_le_mul_left s (show 100≤K by omega)
    rw [Nat.mul_comm s 100] at h
    exact h.trans hsK
  have hd100 : 100*(2*K+1)≤k := by nlinarith only [hKsq,hk,hK]
  have hrem := Nat.mod_lt (2*k) (by omega : 0<2*K+1)
  have hq := Nat.mod_add_div (2*k) (2*K+1)
  rw [hstep] at hq
  have hnextRaw : 2*k < (2*K+1)*s+(2*K+1) := calc
    _ = Nat.mod (2*k) (2*K+1)+(2*K+1)*s := hq.symm
    _ < _ := by
      rw [Nat.add_comm ((2*K+1)*s) (2*K+1)]
      exact Nat.add_lt_add_right hrem _
  have hnext : 2*k < 2*(s*K)+s+(2*K+1) := by
    rwa [show (2*K+1)*s=2*(s*K)+s by ring] at hnextRaw
  refine ⟨?_,hsK,by omega,?_⟩
  · rw [← hstep]
    apply (Nat.le_div_iff_mul_le (by omega)).2
    nlinarith only [hk,hKsq,hK]
  · calc
      _ ≤ 12*K^2 := by nlinarith only [hKsq]
      _ ≤ k/100 := by omega
      _ ≤ _ := (show k/100 < (2:ℕ)^(k/100) from Nat.lt_two_pow_self).le


theorem dyadic_taylor_perturbation {k K s H N d : ℕ}
    (hK : 0<K) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (hd : 2*K≤5*d) {stride base t : ℝ}
    (hstride : 0 ≤ stride) (hstride_upper : stride≤(2:ℝ)^(4*s))
    (hbase : (2:ℝ)^N≤base) (ht : |t| ≤ (2:ℝ)^H) :
    |t| * (stride/base)^d ≤ 1/(2:ℝ)^(2*k) := by
  have h4 : 4*s≤N := by
    by_contra! h
    have hmul := Nat.mul_lt_mul_of_pos_right h hK
    rw [show (4*s)*K=4*(s*K) by ring] at hmul
    omega
  have hdiff : (N-4*s)*K + 4*(s*K)=N*K := by
    calc
      _ = (N-4*s+4*s)*K := by ring
      _ = _ := by rw [Nat.sub_add_cancel h4]
  have hleft := Nat.mul_le_mul_left (N-4*s) hd
  rw [show (N-4*s)*(2*K)=2*((N-4*s)*K) by ring,
    show (N-4*s)*(5*d)=5*((N-4*s)*d) by ring] at hleft
  let e := (N-4*s)*d
  have he : 3*H≤e := by
    change 3*H ≤ (N-4*s)*d
    omega
  have hpos : 0<base := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hbase
  have hratio : stride/base≤1/(2:ℝ)^(N-4*s) := calc
    _ ≤ (2:ℝ)^(4*s)/base := div_le_div_of_nonneg_right hstride_upper hpos.le
    _ ≤ (2:ℝ)^(4*s)/(2:ℝ)^N :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hbase
    _ = _ := by
      have hpow : (2:ℝ)^N=(2:ℝ)^(4*s)*(2:ℝ)^(N-4*s) := by
        rw [← pow_add, Nat.add_sub_cancel' h4]
      rw [hpow]
      field_simp
  calc
    _ ≤ (2:ℝ)^H*(1/(2:ℝ)^(N-4*s))^d :=
      mul_le_mul ht (pow_le_pow_left₀ (div_nonneg hstride hpos.le) hratio d)
        (by positivity) (by positivity)
    _ = 1/(2:ℝ)^(e-H) := by
      rw [div_pow, one_pow, ← pow_mul]
      change (2:ℝ)^H*(1/(2:ℝ)^e)=1/(2:ℝ)^(e-H)
      have hpow : (2:ℝ)^e=(2:ℝ)^H*(2:ℝ)^(e-H) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : H≤e)]
      rw [hpow]
      field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

noncomputable def logarithmTaylor (K : ℕ) (base stride : ℝ) : ℝ[X] :=
  C (Real.log base) - ∑ j ∈ Icc 1 K, C ((-stride/base)^j/(j:ℝ))*X^j

theorem logarithmTaylor_coeff {K j : ℕ} (hj0 : 0<j) (hjK : j≤K) (base stride : ℝ) :
    (logarithmTaylor K base stride).coeff j = -((-stride/base)^j/(j:ℝ)) := by
  unfold logarithmTaylor
  rw [coeff_sub,coeff_C,ite_eq_right hj0.ne',zero_sub,finsetSum_coeff]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul,coeff_X_pow_self,mul_one]
  · intro i _ hij
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right hij.symm,mul_zero]
  · intro hnot
    exact False.elim (hnot (mem_Icc.mpr ⟨hj0,hjK⟩))

theorem logarithmTaylor_phase_perturbation {k K s H N : ℕ}
    (hK : 0<K) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (P : ℝ[X]) (j : Fin K) (hj : j ∈ selectedDegrees K)
    {stride base t : ℝ} (hstride : 0 ≤ stride) (hstride_upper : stride≤(2:ℝ)^(4*s))
    (hbase : (2:ℝ)^N≤base) (ht : |t| ≤ (2:ℝ)^H) :
    |(P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff (j.val+1)
      - P.coeff (j.val+1)| ≤ 1/(2:ℝ)^(2*k) := by
  let d := j.val+1
  have hd : 2*K≤5*d := (mem_filter.mp hj).2.1
  have hd0 : 0<d := by dsimp only [d]; omega
  have hdK : d≤K := j.isLt
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd0
  have hbase0 : 0<base := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hbase
  have hpi : (1:ℝ)≤2*Real.pi := by linarith [Real.pi_gt_three]
  have hphase := dyadic_taylor_perturbation hK hsK hkH hN hd hstride hstride_upper hbase ht
  change |(P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff d - P.coeff d| ≤ _
  rw [coeff_sub,coeff_C_mul,logarithmTaylor_coeff hd0 hdK,
    sub_sub_cancel_left,abs_neg,abs_mul,abs_neg,abs_div,abs_div,abs_pow,neg_div,abs_neg,
    abs_of_nonneg (zero_le_one.trans hpi),abs_of_nonneg (zero_le_one.trans hdR),
    abs_of_nonneg (div_nonneg hstride hbase0.le)]
  exact (mul_le_mul
    (div_le_self (abs_nonneg _) hpi)
    (div_le_self (by positivity) hdR)
    (by positivity) (abs_nonneg _)).trans hphase


theorem polynomial_eval_double_shift {K : ℕ} (P : ℝ[X]) (hP : P.natDegree≤K) (u v : ℝ) :
    P.eval (u*v) = P.coeff 0 +
      ∑ j : Fin K, P.coeff (j.val+1) * u^(j.val+1) * v^(j.val+1) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
      (fun (j : ℕ) => P.coeff (j+1) * u^(j+1) * v^(j+1)) K]
  simp only [pow_zero,mul_one,mul_pow,mul_assoc,add_comm]

end PacketSmallRadical

end

section

/- The Taylor and exponential comparison uses the verified argument in
BinaryShiftThirteen, declarations Binary13.dD.aAb and Binary13.dD.axp.
The local statements expose the real phase and need only focused Mathlib. -/

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

noncomputable def additivePhase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2*Real.pi*x:ℝ):ℂ))

theorem norm_additivePhase (x : ℝ) : ‖additivePhase x‖=1 := by
  exact Complex.norm_exp_I_mul_ofReal _

private theorem logarithmTaylor_eval (K : ℕ) (base stride w : ℝ) :
    (logarithmTaylor K base stride).eval w =
      Real.log base-∑ j∈range K,(-stride*w/base)^(j+1)/(j+1:ℝ) := by
  rw [logarithmTaylor,show Icc 1 K=Ico 1 (K+1) by
    ext j; simp only [mem_Icc,mem_Ico]; omega]
  simp only [eval_sub,eval_C,eval_finsetSum,eval_mul,eval_pow,eval_X,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show -stride*w/base=(-stride/base)*w by ring,mul_pow]
  ring

theorem logarithmTaylor_error (K : ℕ) {base stride w ρ : ℝ}
    (hbase : 0<base) (_hρ : 0≤ρ) (hhalf : ρ≤1/2) (hsmall : |stride*w/base| ≤ρ) :
    |Real.log (base+stride*w)-(logarithmTaylor K base stride).eval w|≤2*ρ^(K+1) := by
  let z : ℝ := -stride*w/base
  have hz : |z|≤ρ := by simpa only [z,neg_mul,neg_div,abs_neg] using hsmall
  have hzlt : |z|<1 := by linarith
  have hzpos : 0<1-z := by linarith [le_abs_self z]
  have hsum : base+stride*w=base*(1-z) := by dsimp only [z]; field_simp; ring
  have hlog : Real.log (base+stride*w)=Real.log base+Real.log (1-z) := by
    rw [hsum,Real.log_mul hbase.ne' hzpos.ne']
  rw [logarithmTaylor_eval,hlog]
  change |Real.log base+Real.log (1-z)-
      (Real.log base-∑ j∈range K,z^(j+1)/(j+1:ℝ))|≤_
  have he : Real.log base+Real.log (1-z)-
      (Real.log base-∑ j∈range K,z^(j+1)/(j+1:ℝ)) =
      (∑ j∈range K,z^(j+1)/(j+1:ℝ))+Real.log (1-z) := by ring
  rw [he]
  calc
    _ ≤ |z|^(K+1)/(1-|z|) := Real.abs_log_sub_add_sum_range_le hzlt K
    _ ≤ |z|^(K+1)/(1/2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 2*|z|^(K+1) := by ring
    _ ≤ _ := by gcongr

private theorem norm_exp_sub_le (u v : ℝ) :
    ‖Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ))‖ ≤ |u-v| := by
  have he : Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ)) =
      Complex.exp (Complex.I*(v:ℂ))*(Complex.exp (Complex.I*((u-v:ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]
    congr 1
    congr 1
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=u-v)

theorem logarithmic_phase_error (P : ℝ[X]) (K : ℕ) (t : ℝ)
    {base stride w ρ : ℝ} (hbase : 0<base) (hρ : 0≤ρ) (hhalf : ρ≤1/2)
    (hsmall : |stride*w/base| ≤ ρ) :
    ‖additivePhase (P.eval w)*Complex.exp (Complex.I*((-t*Real.log (base+stride*w):ℝ):ℂ)) -
      additivePhase ((P-C (t/(2*Real.pi))*logarithmTaylor K base stride).eval w)‖ ≤
      2*|t| *ρ^(K+1) := by
  have hphase : additivePhase ((P-C (t/(2*Real.pi))*logarithmTaylor K base stride).eval w) =
      additivePhase (P.eval w)*Complex.exp
        (Complex.I*((-t*(logarithmTaylor K base stride).eval w:ℝ):ℂ)) := by
    simp only [additivePhase,eval_sub,eval_C_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [hphase,← mul_sub,norm_mul,norm_additivePhase,one_mul]
  have hl := logarithmTaylor_error K hbase hρ hhalf hsmall
  calc
    _ ≤ |-t*Real.log (base+stride*w)-(-t*(logarithmTaylor K base stride).eval w)| :=
      norm_exp_sub_le _ _
    _ = |t| * |Real.log (base+stride*w)-(logarithmTaylor K base stride).eval w| := by
      rw [show -t*Real.log (base+stride*w)-(-t*(logarithmTaylor K base stride).eval w) =
        -t*(Real.log (base+stride*w)-(logarithmTaylor K base stride).eval w) by ring,
        abs_mul,abs_neg]
    _ ≤ |t| *(2*ρ^(K+1)) := mul_le_mul_of_nonneg_left hl (abs_nonneg t)
    _ = _ := by ring

theorem logarithmTaylor_natDegree (K : ℕ) (base stride : ℝ) :
    (logarithmTaylor K base stride).natDegree≤K := by
  unfold logarithmTaylor
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (mem_Icc.mp hj).2)

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

/- This expansion is `doubleWeylSum M M γ` in RationalKorobov after unfolding
the verified `OAI.V2.Vk`, `OAI.V2.V5`, and `OAI.V2.Vo`. -/
noncomputable def fourierDoubleSum {K : ℕ} (M : ℕ) (γ : Fin K → ℝ) : ℂ :=
  ∑ v : Fin M, ∑ u : Fin M, ∏ j : Fin K,
    fourier ((((u.val+1)^(j.val+1):ℕ):ℤ))
      ((γ j * ((((v.val+1)^(j.val+1):ℕ):ℤ):ℝ)):AddCircle (1:ℝ))

private theorem additivePhase_add (x y : ℝ) :
    additivePhase (x+y)=additivePhase x*additivePhase y := by
  simp only [additivePhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem additivePhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    additivePhase (∑ j ∈ s,f j)=∏ j ∈ s,additivePhase (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [additivePhase]
  | @insert j s hj hsum => rw [sum_insert hj,additivePhase_add,prod_insert hj,hsum]

theorem polynomial_phase_double_sum {K : ℕ} (M : ℕ) (P : ℝ[X])
    (hP : P.natDegree≤K) :
    (∑ v : Fin M,∑ u : Fin M,additivePhase (P.eval (((v.val+1)*(u.val+1):ℕ):ℝ))) =
      additivePhase (P.coeff 0)*fourierDoubleSum M (fun j : Fin K => P.coeff (j.val+1)) := by
  simp only [fourierDoubleSum,mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  push_cast
  rw [mul_comm ((v.val:ℝ)+1),polynomial_eval_double_shift P hP,additivePhase_add,
    additivePhase_sum]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [additivePhase,fourier_coe_apply,Complex.ofReal_one,div_one]
  congr 1
  push_cast
  ring

theorem norm_polynomial_phase_double_sum {K : ℕ} (M : ℕ) (P : ℝ[X])
    (hP : P.natDegree≤K) :
    ‖∑ v : Fin M,∑ u : Fin M,additivePhase (P.eval (((v.val+1)*(u.val+1):ℕ):ℝ))‖ =
      ‖fourierDoubleSum M (fun j : Fin K => P.coeff (j.val+1))‖ := by
  rw [polynomial_phase_double_sum M P hP,norm_mul,norm_additivePhase,one_mul]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

noncomputable def twistedCharacterProgression {q : ℕ} (χ : DirichletCharacter ℂ q)
    (start stride : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  χ ((start+stride*n:ℕ):ZMod q)*
    Complex.exp (Complex.I*((-t*Real.log ((start+stride*n:ℕ):ℝ):ℝ):ℂ))

private theorem norm_double_sum_le_of_pointwise {M : ℕ} (F G : Fin M → Fin M → ℂ)
    (e : ℝ) (h : ∀ a b,‖F a b-G a b‖≤e) :
    ‖∑ a,∑ b,F a b‖≤(M:ℝ)^2*e+‖∑ a,∑ b,G a b‖ := by
  have hdiff : ‖(∑ a,∑ b,F a b)-(∑ a,∑ b,G a b)‖≤(M:ℝ)^2*e := by
    simp_rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ a,∑ b,‖F a b-G a b‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ _a : Fin M,∑ _b : Fin M,e :=
        sum_le_sum (fun a _ => sum_le_sum (fun b _ => h a b))
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  calc
    _ = ‖((∑ a,∑ b,F a b)-(∑ a,∑ b,G a b))+(∑ a,∑ b,G a b)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hdiff le_rfl)

/-- A uniform bound for the normalized, logarithmically perturbed double Weyl sum
gives a character sum bound on a progression, with the two endpoints contributing
at most `2*M^2`. Only character values up to `M^2` past each index are used. -/
theorem norm_twistedCharacterProgression_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (start stride N M K : ℕ) (t ρ E : ℝ) (hstart : 0 < start) (hM : 0<M)
    (hρ : 0≤ρ) (hhalf : ρ≤1/2) (hscale : (stride:ℝ)*(M:ℝ)^2/(start:ℝ)≤ρ)
    (hpoly : ∀ n∈range N, ∃ A : ℂ, ∃ P : ℝ[X], ‖A‖≤1 ∧ P.natDegree≤K ∧
      (∀ w : ℕ, w≤M^2 → χ ((start+stride*(n+w):ℕ):ZMod q)=
        A*additivePhase (P.eval w)) ∧
      ‖fourierDoubleSum M (fun j : Fin K =>
        (P-C (t/(2*Real.pi))*logarithmTaylor K ((start+stride*n:ℕ):ℝ) stride).coeff
          (j.val+1))‖ ≤ (M:ℝ)^2*E) :
    ‖∑ n∈range N,twistedCharacterProgression χ start stride t n‖ ≤
      (N:ℝ)*(E+2*|t| * ρ^(K+1))+2*(M:ℝ)^2 := by
  let f := twistedCharacterProgression χ start stride t
  let taylorError := 2*|t| * ρ^(K+1)
  have hf (n : ℕ) : ‖f n‖≤1 := by
    unfold f twistedCharacterProgression
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
    exact χ.norm_le_one _
  have hbound (n : ℕ) (hn : n∈range N) :
      ‖∑ a : Fin M,∑ b : Fin M,f (n+(a.val+1)*(b.val+1))‖ ≤
        (M:ℝ)^2*(E+taylorError) := by
    obtain ⟨A,P,hA,hP,hχ,hweyl⟩ := hpoly n hn
    let base : ℝ := ((start+stride*n:ℕ):ℝ)
    let Q := P-C (t/(2*Real.pi))*logarithmTaylor K base stride
    let G (a b : Fin M) := A*additivePhase (Q.eval (((a.val+1)*(b.val+1):ℕ):ℝ))
    have hstart' : (0:ℝ) < start := by exact_mod_cast hstart
    have hbase_lower : (start:ℝ)≤base := by
      dsimp only [base]
      exact_mod_cast (show start ≤ start+stride*n by omega)
    have hbase : 0<base := hstart'.trans_le hbase_lower
    have hQ : Q.natDegree≤K := by
      dsimp only [Q]
      exact (natDegree_sub_le _ _).trans (max_le hP
        ((natDegree_C_mul_le _ _).trans (logarithmTaylor_natDegree K base stride)))
    have hG : ‖∑ a,∑ b,G a b‖≤(M:ℝ)^2*E := by
      simp only [G,← mul_sum,norm_mul,norm_polynomial_phase_double_sum M Q hQ]
      exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans hweyl
    have he (a b : Fin M) : ‖f (n+(a.val+1)*(b.val+1))-G a b‖≤taylorError := by
      let w := (a.val+1)*(b.val+1)
      have hw : w≤M^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (Nat.succ_le_of_lt a.isLt) (Nat.succ_le_of_lt b.isLt)
      have hw' : (w:ℝ)≤(M:ℝ)^2 := by exact_mod_cast hw
      have hsmall : |(stride:ℝ)*(w:ℝ)/base|≤ρ := by
        rw [abs_of_nonneg (by positivity)]
        calc
          _ ≤ (stride:ℝ)*(M:ℝ)^2/base :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by positivity)) hbase.le
          _ ≤ (stride:ℝ)*(M:ℝ)^2/(start:ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hstart' hbase_lower
          _ ≤ _ := hscale
      have harg : ((start+stride*(n+w):ℕ):ℝ)=base+(stride:ℝ)*(w:ℝ) := by
        dsimp only [base]
        push_cast
        ring
      change ‖twistedCharacterProgression χ start stride t (n+w)-
        A*additivePhase (Q.eval w)‖≤taylorError
      rw [twistedCharacterProgression,hχ w hw,harg,mul_assoc,← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans
        (logarithmic_phase_error P K t hbase hρ hhalf hsmall)
    calc
      _ ≤ (M:ℝ)^2*taylorError+‖∑ a,∑ b,G a b‖ :=
        norm_double_sum_le_of_pointwise _ G _ he
      _ ≤ (M:ℝ)^2*taylorError+(M:ℝ)^2*E := add_le_add le_rfl hG
      _ = _ := by ring
  have havg := double_shift_average f hf N M M ((M:ℝ)^2*(E+taylorError)) hbound
  rw [Nat.cast_mul,← pow_two] at havg
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(M:ℝ)^2)).mp
  exact havg.trans_eq (by ring)

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

theorem dyadic_progression_radius {k K s H N stride start : ℕ} {t : ℝ}
    (hK : 0<K) (hs : 1 ≤ s) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (hstride : stride≤2^(2*s)) (hstart : (2:ℝ)^N ≤ start) (ht : |t|≤(2:ℝ)^H) :
    let ρ := (stride:ℝ)*((2^s:ℕ):ℝ)^2/(start:ℝ)
    0≤ρ ∧ ρ≤1/2 ∧ 2*|t| * ρ^(K+1)≤2/(2:ℝ)^(2*k) := by
  let shiftSize := (stride:ℝ)*((2^s:ℕ):ℝ)^2
  have hK' : K ≤ s*K := Nat.le_mul_of_pos_left _ (by omega)
  have hNd : 4*s+1≤N := by
    by_contra! h
    have hm := Nat.mul_lt_mul_of_pos_right h hK
    rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hm
    omega
  have hstartPos : (0:ℝ) < start := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hstart
  have hshift : shiftSize≤(2:ℝ)^(4*s) := by
    have hstride' : (stride:ℝ)≤(2:ℝ)^(2*s) := by exact_mod_cast hstride
    simp only [shiftSize,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    calc
      _ ≤ (2:ℝ)^(2*s)*(2:ℝ)^(s*2) := mul_le_mul_of_nonneg_right hstride' (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hshiftPos : 0 ≤ shiftSize := by dsimp only [shiftSize]; positivity
  change 0 ≤ shiftSize/(start:ℝ) ∧ shiftSize/(start:ℝ)≤1/2 ∧ _
  refine ⟨div_nonneg hshiftPos hstartPos.le,(div_le_iff₀ hstartPos).mpr ?_,?_⟩
  · have hpow : (2:ℝ)^(4*s+1)≤(2:ℝ)^N := pow_le_pow_right₀ (by norm_num) hNd
    rw [pow_succ] at hpow
    linarith only [hpow.trans hstart,hshift]
  · have herr := dyadic_taylor_perturbation hK hsK hkH hN (by omega : 2*K≤5*(K+1))
      hshiftPos hshift hstart ht
    change 2*|t| * (shiftSize/(start:ℝ))^(K+1) ≤ _
    calc
      _ = 2*(|t| * (shiftSize/(start:ℝ))^(K+1)) := mul_assoc _ _ _
      _ ≤ 2*(1/(2:ℝ)^(2*k)) := mul_le_mul_of_nonneg_left herr (by norm_num)
      _ = _ := by ring

/-- The dyadic choice of the step and lower endpoint makes the Taylor error at
most `2/2^(2*k)` for every length of the progression block. -/
theorem norm_dyadicTwistedCharacterProgression_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {k K s H N start stride : ℕ} (length : ℕ) (t E : ℝ)
    (hK : 0<K) (hs : 1 ≤ s) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (hstride : stride≤2^(2*s)) (hstart : (2:ℝ)^N ≤ start) (ht : |t|≤(2:ℝ)^H)
    (hpoly : ∀ n∈range length, ∃ A : ℂ, ∃ P : ℝ[X], ‖A‖≤1 ∧ P.natDegree≤K ∧
      (∀ w : ℕ, w≤(2^s)^2 → χ ((start+stride*(n+w):ℕ):ZMod q)=
        A*additivePhase (P.eval w)) ∧
      ‖fourierDoubleSum (2^s) (fun j : Fin K =>
        (P-C (t/(2*Real.pi))*logarithmTaylor K ((start+stride*n:ℕ):ℝ) stride).coeff
          (j.val+1))‖ ≤ ((2^s:ℕ):ℝ)^2*E) :
    ‖∑ n∈range length,twistedCharacterProgression χ start stride t n‖ ≤
      (length:ℝ)*(E+2/(2:ℝ)^(2*k))+2*((2^s:ℕ):ℝ)^2 := by
  let ρ := (stride:ℝ)*((2^s:ℕ):ℝ)^2/(start:ℝ)
  obtain ⟨hρ,hhalf,herror⟩ := dyadic_progression_radius hK hs hsK hkH hN hstride hstart ht
  have hstartPos : 0 < start := by
    exact_mod_cast ((by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hstart)
  have hbound := norm_twistedCharacterProgression_le χ start stride length (2^s) K
    t ρ E hstartPos (by positivity) hρ hhalf le_rfl hpoly
  exact hbound.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) (by positivity)) le_rfl)

end PacketSmallRadical

end

section

/- The amplification argument below adapts the finite smoothing proof in
Conjectures.Goldbach.DyadicCellShortPrimeFloor, retaining the exact
per-coordinate collision counts before the small-coefficient estimates. -/

namespace PacketSmallRadical

open Finset OAI.V2
open scoped BigOperators Classical

noncomputable def doubleWeylSum {k : ℕ} (M N : ℕ) (γ : Fin k → ℝ) : ℂ :=
  ∑ b : Fin N, Vk k M (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))

noncomputable def collisionWeight {k : ℕ} (r M : ℕ) (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  ((Vn0 (r*M^(j.val+1)) (γ j) (2*V46 r M j)).card : ℝ) / (M:ℝ)^(j.val+1)

private theorem collision_pairs_le {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => V65 δ
      (Vo γ (f xy.1)) (Vo γ (f xy.2)))).card:ℝ) ≤
        (V33 f 0:ℝ)*∏ j, ((Vn0 (L j) (γ j) (2*δ j)).card:ℝ) := by
  let W := Fintype.piFinset (fun j => Vn0 (L j) (γ j) (2*δ j))
  have hsub : univ.filter (fun xy : ι×ι => V65 δ
      (Vo γ (f xy.1)) (Vo γ (f xy.2))) ⊆
      univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) := by
    intro xy hxy
    have hn := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (abs_le.mp (hdiff xy.1 xy.2 j)),?_⟩
    have hh := hn j
    simpa only [Vo,Pi.sub_apply,← AddCircle.coe_sub,
      ← mul_sub,← Int.cast_sub] using hh
  have hcount := (card_le_card hsub).trans (V1fv f W)
  rw [mul_comm]
  have hcard : ((univ.filter (fun xy : ι×ι => V65 δ
      (Vo γ (f xy.1)) (Vo γ (f xy.2)))).card:ℝ) ≤ (W.card:ℝ)*(V33 f 0:ℝ) := by
    exact_mod_cast hcount
  simpa only [W,Fintype.card_piFinset,Nat.cast_prod] using hcard

private theorem smoothing_moment_exact {k M : ℕ} (s : ℕ)
    (S : Finset (Fin k → ℤ)) (a : Fin M → ℂ) (γ δ : Fin k → ℝ)
    (ha : ∀ b,‖a b‖≤1) (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,
      ‖∑ b : Fin M,a b*V5 m
        (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s)) ≤
      (∏ j,2*δ j)*(V8 s k M:ℝ)*
        ∏ j, ((Vn0 (s*M^(j.val+1)) (γ j) (2*δ j)).card:ℝ) := by
  let F : (Fin s → Fin M) → Fin k → ℤ := Vb k
  let A : (Fin s → Fin M) → ℂ := fun x => ∏ i,a (x i)
  let β : (Fin s → Fin M) → Fin k → AddCircle (1:ℝ) := fun x => Vo γ (F x)
  have hA (x : Fin s → Fin M) : ‖A x‖≤1 := by
    change ‖∏ i,a (x i)‖≤1
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin s,(1:ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => ha _)
      _ = 1 := by simp
  have hh := V1rg (univ : Finset (Fin s → Fin M)) S β A δ
    (fun x _ => hA x) hδ hδhalf hphase
  have hc := collision_pairs_le F (fun j => s*M^(j.val+1)) γ δ (fun x y j => V12m x y j)
  rw [← Vxr,Vm9] at hc
  have hV : 0≤∏ j,2*δ j := prod_nonneg (fun j _ => mul_nonneg (by norm_num) (hδ j))
  have hp := mul_le_mul_of_nonneg_left hc hV
  simp only [univ_product_univ] at hh
  have hs := hh.trans hp
  have he (m : Fin k → ℤ) :
      ‖∑ x : Fin s → Fin M,A x*V5 m (β x)‖^2 =
      ‖∑ b : Fin M,a b*V5 m
        (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s) := by
    rw [show (∑ x : Fin s → Fin M,A x*V5 m (β x)) =
      (∑ b : Fin M,a b*V5 m
        (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s from
      (V1x5 s γ a m).symm]
    rw [norm_pow,← pow_mul,Nat.mul_comm s 2]
  simpa only [he,mul_assoc] using hs

private theorem amplification_exact (k M N r s : ℕ) (hr : 1≤r) (hs : 1 ≤ s)
    (γ δ : Fin k → ℝ) (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ j,2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*δ j≤1) :
    (∏ j,δ j)^2*‖doubleWeylSum M N γ‖^(2*r*s) ≤
      (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*
        (V8 r k M:ℝ)*(∏ j,2*δ j)*(V8 s k N:ℝ)*
          ∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*δ j)).card:ℝ) := by
  let α : Fin N → Fin k → AddCircle (1:ℝ) := fun b =>
    Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))
  let S := (univ : Finset (Fin r → Fin M)).image (Vb k)
  obtain ⟨ε,hε,hd⟩ := V1vh (univ : Finset (Fin N)) k M r s hr hs α
  have hm := smoothing_moment_exact s S ε γ δ (fun b => (hε b).le) hδ hδhalf (by
    intro m hm j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    have hx : |(Vb k x j:ℝ)|≤((r*M^(j.val+1):ℕ):ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast Vcc x j)]
      exact_mod_cast Vf5 x j
    have hpi : 0≤2*Real.pi*δ j := mul_nonneg (by positivity) (hδ j)
    nlinarith [mul_le_mul_of_nonneg_left hx hpi,hphase j])
  let C := (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*(V8 r k M:ℝ)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hd' :
      ‖doubleWeylSum M N γ‖^(2*r*s) ≤
        C*∑ m∈S,‖∑ b : Fin N,ε b*V5 m (α b)‖^(2*s) := by
    simpa only [doubleWeylSum, card_univ,Fintype.card_fin,C,S] using hd
  calc
    _ ≤ (∏ j,δ j)^2*(C*∑ m∈S,
          ‖∑ b : Fin N,ε b*V5 m (α b)‖^(2*s)) :=
      mul_le_mul_of_nonneg_left hd' (sq_nonneg _)
    _ = C*((∏ j,δ j)^2*∑ m∈S,
          ‖∑ b : Fin N,ε b*V5 m (α b)‖^(2*s)) := by ring
    _ ≤ C*((∏ j,2*δ j)*(V8 s k N:ℝ)*
          ∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*δ j)).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hm hC
    _ = _ := by dsimp only [C]; ring

private theorem double_moment_exact_unnormalized (k M N r s : ℕ)
    (hr : 1≤r) (hs : 1 ≤ s) (hM : 1≤M) (γ : Fin k → ℝ) :
    ‖doubleWeylSum M N γ‖^(2*r*s) ≤
      (32*(r:ℝ))^k*(M:ℝ)^(∑ j : Fin k, (j.val+1))*
        (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*
          (V8 r k M:ℝ)*(V8 s k N:ℝ)*
            ∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*V46 r M j)).card:ℝ) := by
  let δ : Fin k → ℝ := V46 r M
  let P := ∏ j,δ j
  let Q := (16*(r:ℝ))^k*(M:ℝ)^(∑ j : Fin k, (j.val+1))
  let C := (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*(V8 r k M:ℝ)
  let U := (V8 s k N:ℝ)*∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*δ j)).card:ℝ)
  have hP : 0<P := prod_pos (fun j _ => Vxt hr hM j)
  have hPQ : P*Q=1 := V1de hr hM
  have hQ : 0≤Q := by dsimp only [Q]; positivity
  have htwo : (∏ j : Fin k,2*δ j)=(2:ℝ)^k*P := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hd := amplification_exact k M N r s hr hs γ δ
    (fun j => (Vxt hr hM j).le)
    (fun j => (V1ir hr hM j).trans (by norm_num))
    (fun j => V1is hr hM j)
  have hscaled : P^2*‖doubleWeylSum M N γ‖^(2*r*s) ≤ C*((2:ℝ)^k*P)*U := by
    convert hd using 1
    dsimp only [C,U]
    rw [htwo]
    ring
  have hcancel : P*‖doubleWeylSum M N γ‖^(2*r*s) ≤ C*(2:ℝ)^k*U := by
    apply (mul_le_mul_iff_right₀ hP).mp
    convert hscaled using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hcancel hQ
  have hpw : (16*(r:ℝ))^k*(2:ℝ)^k=(32*(r:ℝ))^k := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ = Q*(P*‖doubleWeylSum M N γ‖^(2*r*s)) := by
      rw [← mul_assoc,mul_comm Q P,hPQ,one_mul]
    _ ≤ Q*(C*(2:ℝ)^k*U) := hmul
    _ = ((16*(r:ℝ))^k*(2:ℝ)^k)*(M:ℝ)^(∑ j : Fin k, (j.val+1))*C*U := by
      dsimp only [Q]
      ring
    _ = _ := by rw [hpw]; dsimp only [C,U,δ]; ring

private theorem double_moment_exact_of_mean_value {k r M : ℕ}
    (hr : 1≤r) (hM : 1≤M) (γ : Fin k → ℝ) {C ε : ℝ}
    (hJ : (V8 r k M:ℝ) ≤
      C*(M:ℝ)^(2*(r:ℝ)-((∑ j : Fin k,(j.val+1):ℕ):ℝ)+ε)) :
    ‖doubleWeylSum M M γ‖^(2*r*r) ≤
      (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*
        ∏ j, collisionWeight r M γ j := by
  let K := ∑ j : Fin k,(j.val+1)
  let e : ℝ := 2*(r:ℝ)-(K:ℝ)+ε
  let W := ∏ j, collisionWeight r M γ j
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hW0 : 0≤W := prod_nonneg (fun j _ => by unfold collisionWeight; positivity)
  have hweights :
      (∏ j, ((Vn0 (r*M^(j.val+1)) (γ j) (2*V46 r M j)).card:ℝ)) = (M:ℝ)^K*W := by
    dsimp only [K,W,collisionWeight]
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl (fun j _ => by field_simp)
  have hJ2 : (V8 r k M:ℝ)^2≤(C*(M:ℝ)^e)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2
  have hbase := double_moment_exact_unnormalized k M M r r hr hr hM γ
  have hbound :
      ‖doubleWeylSum M M γ‖^(2*r*r) ≤
      (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
        (C*(M:ℝ)^e)^2*((M:ℝ)^K*W) := by
    apply hbase.trans
    rw [hweights]
    calc
      _ = (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          (V8 r k M:ℝ)^2*((M:ℝ)^K*W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ2 (by positivity))
        (mul_nonneg (by positivity) hW0)
  apply hbound.trans_eq
  have hr2 : 2≤2*r := by omega
  have hexp : (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+2*e+(K:ℝ) =
      4*(r:ℝ)^2+2*ε := by
    dsimp only [e]
    push_cast [Nat.cast_sub hr,Nat.cast_sub hr2]
    ring
  calc
    _ = (32*(r:ℝ))^k*C^2*
        ((M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          ((M:ℝ)^e)^2*(M:ℝ)^K)*W := by ring
    _ = (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*W := by
      rw [← Real.rpow_natCast (M:ℝ) K,← Real.rpow_natCast (M:ℝ) ((r-1)*(2*r)),
        ← Real.rpow_natCast (M:ℝ) (r*(2*r-2)),← Real.rpow_natCast ((M:ℝ)^e) 2,
        ← Real.rpow_mul hM0.le]
      rw [← Real.rpow_add hM0,← Real.rpow_add hM0,← Real.rpow_add hM0,
        ← Real.rpow_add hM0]
      norm_num only [Nat.cast_ofNat]
      rw [show (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+e*2+(K:ℝ) =
          4*(r:ℝ)^2+2*ε by nlinarith only [hexp]]

theorem double_moment_exact :
    ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k →
      ∀ M : ℕ, 1≤M → ∀ γ : Fin k → ℝ,
      ‖doubleWeylSum M M γ‖^(2*Vp k*Vp k) ≤
        (32*(Vp k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
          (M:ℝ)^(4*(Vp k:ℝ)^2+(k:ℝ)^2/1024)*
            ∏ j, collisionWeight (Vp k) M γ j := by
  obtain ⟨R₀,hR⟩ := V17g
  refine ⟨R₀,?_⟩
  intro k hk M hM γ
  have hJ := hR k hk M hM
  rw [← V17r (by omega : 0<k)] at hJ
  have h := double_moment_exact_of_mean_value (V8v hk) hM γ
    (C := (R₀+k+32:ℝ)^(256*k^4)) (ε := (k:ℝ)^2/2048) hJ
  convert h using 1
  have he : 2*((k:ℝ)^2/2048)=(k:ℝ)^2/1024 := by ring
  rw [he,← pow_mul,show (256*k^4)*2=512*k^4 by omega]


theorem doubleWeylSum_le_of_collision_weights :
    ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k →
      ∀ M : ℕ, 1≤M → ∀ γ : Fin k → ℝ, ∀ d : ℝ,
      (M:ℝ)^((k:ℝ)^2/1024) * (∏ j, collisionWeight (Vp k) M γ j) ≤
        (V3s k (Vp k))^k * (2:ℝ)^d →
      ‖doubleWeylSum M M γ‖/(M:ℝ)^2 ≤
        (R₀+k+32:ℝ)^6 * (2:ℝ)^(d/((2*Vp k*Vp k:ℕ):ℝ)) := by
  obtain ⟨R₀,hmoment⟩ := double_moment_exact
  refine ⟨R₀,?_⟩
  intro k hk M hM γ d hweight
  let r := Vp k
  let p := 2*r*r
  let A := (32*(r:ℝ))^k * (R₀+k+32:ℝ)^(512*k^4)
  let D := (V3s k r)^k
  have hp : 0<p := by
    dsimp only [p]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (V8v hk)) (V8v hk)
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hA : 0≤A := by dsimp only [A]; positivity
  have hD : 0≤D := pow_nonneg (Vsi k r).le k
  have hsplit : (M:ℝ)^(4*(r:ℝ)^2+(k:ℝ)^2/1024) =
      (M:ℝ)^(2*p)*(M:ℝ)^((k:ℝ)^2/1024) := by
    have hexp : 4*(r:ℝ)^2 = ((2*p:ℕ):ℝ) := by
      dsimp only [p]
      push_cast
      ring
    rw [Real.rpow_add hM0, hexp, Real.rpow_natCast]
  have hb : ‖doubleWeylSum M M γ‖^p ≤ (A*D)*(M:ℝ)^(2*p)*(2:ℝ)^d := by
    have h := hmoment k hk M hM γ
    change ‖doubleWeylSum M M γ‖^p ≤
      A*(M:ℝ)^(4*(r:ℝ)^2+(k:ℝ)^2/1024)*(∏ j, collisionWeight r M γ j) at h
    rw [hsplit] at h
    apply h.trans
    calc
      _ = (A*(M:ℝ)^(2*p))*((M:ℝ)^((k:ℝ)^2/1024) *
          (∏ j, collisionWeight r M γ j)) := by ring
      _ ≤ (A*(M:ℝ)^(2*p))*(D*(2:ℝ)^d) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by ring
  have hroot := V1yb hp (norm_nonneg _) (mul_nonneg hA hD) hM0
    (by norm_num : (0:ℝ)<2) hb
  exact hroot.trans (mul_le_mul_of_nonneg_right (Vqe hk R₀) (by positivity))

end PacketSmallRadical

end

section

open Finset

namespace PacketSmallRadical

theorem rationalCount
    (S : Finset ℤ) (L : ℕ) (q a : ℤ) (hq : 2 * (L : ℤ) < q)
    (hcop : IsCoprime q a) (γ δ τ : ℝ) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hγ : |γ - (a : ℝ) / q| ≤ τ)
    (hS : ∀ b ∈ S, |b| ≤ (L : ℤ) ∧ ‖((γ * (b : ℝ) : ℝ) : UnitAddCircle)‖ ≤ δ) :
    (S.card : ℝ) ≤ 2 * (q : ℝ) * (δ + τ * (L : ℝ)) + 1 := by
  have hqZ : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqZ
  let C : ℝ := (q : ℝ) * (δ + τ * (L : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f : ℤ → ℤ := fun b => a * b - q * round (γ * (b : ℝ))
  have hmaps : Set.MapsTo f (S : Set ℤ) (Icc (-⌊C⌋) ⌊C⌋ : Finset ℤ) := by
    intro b hb
    have hbS : b ∈ S := hb
    obtain ⟨hbL, hbδ⟩ := hS b hbS
    have hbR : |(b : ℝ)| ≤ L := by exact_mod_cast hbL
    have heq : (f b : ℝ) = (q : ℝ) * (((a : ℝ) / q) * b - (round (γ * (b : ℝ)) : ℝ)) := by
      simp only [f, Int.cast_sub, Int.cast_mul]
      field_simp
    have hdiff : |((a : ℝ) / q - γ) * (b : ℝ)| ≤ τ * (L : ℝ) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hγ hbR (abs_nonneg _) hτ
    have hround : |γ * (b : ℝ) - (round (γ * (b : ℝ)) : ℝ)| ≤ δ := by
      rwa [UnitAddCircle.norm_eq] at hbδ
    have hsmall : |(f b : ℝ)| ≤ C := by
      rw [heq, abs_mul, abs_of_pos hqR]
      apply mul_le_mul_of_nonneg_left _ hqR.le
      calc
        _ = |(γ * (b : ℝ) - (round (γ * (b : ℝ)) : ℝ)) + ((a : ℝ) / q - γ) * b| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hround hdiff)
    have habs : (|f b| : ℤ) ≤ ⌊C⌋ := Int.le_floor.mpr (by exact_mod_cast hsmall)
    change f b ∈ Icc (-⌊C⌋) ⌊C⌋
    exact mem_Icc.mpr (abs_le.mp habs)
  have hinj : (S : Set ℤ).InjOn f := by
    intro b hb c hc he
    have hbS : b ∈ S := hb
    have hcS : c ∈ S := hc
    have hbc : |b-c| ≤ 2*(L:ℤ) := by
      calc
        _ ≤ |b| + |c| := abs_sub _ _
        _ ≤ _ := by linarith [(hS b hbS).1, (hS c hcS).1]
    have hd : q ∣ b-c := hcop.dvd_of_dvd_mul_left (by
      refine ⟨round (γ * (b : ℝ)) - round (γ * (c : ℝ)), ?_⟩
      dsimp only [f] at he
      linear_combination he)
    by_cases hnonneg : 0 ≤ b-c
    · exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt hnonneg (by
        rw [abs_of_nonneg hnonneg] at hbc
        exact hbc.trans_lt hq) hd)
    · have hnonneg' : 0 ≤ c-b := by omega
      have hbc' : c-b ≤ 2*(L:ℤ) := by
        rw [abs_sub_comm, abs_of_nonneg hnonneg'] at hbc
        exact hbc
      have hd' : q ∣ c-b := by simpa only [neg_sub] using dvd_neg.mpr hd
      exact (sub_eq_zero.mp
        (Int.eq_zero_of_dvd_of_nonneg_of_lt hnonneg' (hbc'.trans_lt hq) hd')).symm
  have hs := card_le_card_of_injOn f hmaps hinj
  have hfloor : 0 ≤ ⌊C⌋ := Int.floor_nonneg.mpr hC
  have hcard : ((Icc (-⌊C⌋) ⌊C⌋).card : ℤ) = 2*⌊C⌋+1 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring
  have hcardR : ((Icc (-⌊C⌋) ⌊C⌋).card : ℝ) = 2*(⌊C⌋ : ℤ)+1 := by exact_mod_cast hcard
  have hsR : (S.card : ℝ) ≤ (Icc (-⌊C⌋) ⌊C⌋).card := by exact_mod_cast hs
  rw [hcardR] at hsR
  linarith only [hsR, Int.floor_le C]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset OAI.V2
open scoped BigOperators Classical

theorem collisionWeight_le_of_rational_approximation {k r M : ℕ} (hr : 1≤r) (hM : 1≤M)
    (γ : Fin k → ℝ) (j : Fin k) (a q : ℤ)
    (hq : 2 * ((r*M^(j.val+1):ℕ):ℤ) < q) (hcop : IsCoprime q a)
    {τ : ℝ} (hτ : 0≤τ) (happrox : |γ j - (a:ℝ)/q| ≤ τ) :
    collisionWeight r M γ j ≤
      (2*(q:ℝ)*(2*V46 r M j + τ*((r*M^(j.val+1):ℕ):ℝ))+1)/(M:ℝ)^(j.val+1) := by
  let L : ℕ := r*M^(j.val+1)
  let δ := 2*V46 r M j
  have hδ : 0≤δ := mul_nonneg (by norm_num) (Vxt hr hM j).le
  have hcount := rationalCount (Vn0 L (γ j) δ) L q a hq hcop (γ j) δ τ
    hδ hτ happrox (by
      intro b hb
      obtain ⟨hL,hcircle⟩ := mem_filter.mp hb
      exact ⟨abs_le.mpr (mem_Icc.mp hL),hcircle⟩)
  unfold collisionWeight
  exact div_le_div_of_nonneg_right hcount (by positivity)

theorem collisionWeight_le_trivial {k r M : ℕ} (hM : 1≤M)
    (γ : Fin k → ℝ) (j : Fin k) :
    collisionWeight r M γ j ≤ 2*(r:ℝ)+1 := by
  have hpow : (1:ℝ)≤(M:ℝ)^(j.val+1) :=
    one_le_pow₀ (by exact_mod_cast hM)
  have hpos : (0:ℝ)<(M:ℝ)^(j.val+1) := by linarith
  unfold collisionWeight
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ 2*((r*M^(j.val+1):ℕ):ℝ)+1 := V1a9 _ _ _
    _ ≤ _ := by push_cast; nlinarith only [hpow]


theorem collisionWeight_prod_le_of_subset {k r M : ℕ}
    (γ : Fin k → ℝ) (S : Finset (Fin k)) {a b : ℝ}
    (hglobal : ∀ j, collisionWeight r M γ j ≤ a)
    (hsmaller : ∀ j ∈ S, collisionWeight r M γ j ≤ a*b) :
    (∏ j, collisionWeight r M γ j) ≤ a^k*b^S.card := by
  calc
    _ ≤ ∏ j : Fin k, a*(if j ∈ S then b else 1) := by
      apply prod_le_prod₀ (fun j _ => by unfold collisionWeight; positivity)
      intro j _
      by_cases hj : j ∈ S
      · simpa only [if_pos hj] using hsmaller j hj
      · simpa only [if_neg hj,mul_one] using hglobal j
    _ = _ := by
      rw [prod_mul_distrib, ← prod_filter (fun j => j ∈ S) (fun _ => b)]
      simp

end PacketSmallRadical

end

section

open Finset

namespace PacketSmallRadical

theorem shifted_numerator_eq_pow_mul_odd
    (c : ℕ → ℕ) (s j K : ℕ) (hs : 1 ≤ s) (hj : 0 < j) (hjK : j ≤ K)
    (hc : ∀ i ∈ Icc j K, 0 < c i)
    (hcval : ∀ i ∈ Icc j K, (c i).factorization 2 + i.factorization 2 + s = s*i)
    (A b z : ℤ) (hA : Odd A) (hb : Odd b) :
    ∃ u : ℤ, Odd u ∧
      (∑ i ∈ Icc j K, A * (c i : ℤ) * (i.choose j : ℤ) * b^i * z^(i-j)) =
        (2 : ℤ)^((c j).factorization 2) * u := by
  let e := (c j).factorization 2
  let v := c j / 2^e
  have hjmem : j ∈ Icc j K := mem_Icc.mpr ⟨le_rfl, hjK⟩
  have hcj := hc j hjmem
  have hv : c j = 2^e * v := (Nat.ordProj_mul_ordCompl_eq_self (c j) 2).symm
  have hvo : Odd v := by
    apply Nat.not_even_iff_odd.mp
    rw [even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hcj.ne'
  let F : ℕ → ℤ := fun i => A * (c i : ℤ) * (i.choose j : ℤ) * b^i * z^(i-j)
  have hhead : F j = (2 : ℤ)^e * (A * (v : ℤ) * b^j) := by
    have hvZ : (c j : ℤ) = (2 : ℤ)^e * (v : ℤ) := by exact_mod_cast hv
    simp only [F, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
    rw [hvZ]
    ring
  have htail : (2 : ℤ)^(e+1) ∣ ∑ i ∈ Ioc j K, F i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hji, hiK⟩ := mem_Ioc.mp hi
    have hi' : i ∈ Icc j K := mem_Icc.mpr ⟨hji.le, hiK⟩
    have hci := (hc i hi').ne'
    have hi0 : i ≠ 0 := by omega
    have hchoose0 : i.choose j ≠ 0 := (Nat.choose_pos hji.le).ne'
    have hchoose1 : (i-1).choose (j-1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hfac := congrArg (fun n : ℕ => n.factorization 2)
      (Nat.choose_mul (n := i) (k := j) (s := 1) (show 1 ≤ j by omega))
    simp only [Nat.choose_one_right, Nat.factorization_mul hchoose0 hj.ne',
      Nat.factorization_mul hi0 hchoose1, Finsupp.add_apply] at hfac
    have hgap : s*j+s ≤ s*i := by
      simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left s (show j+1 ≤ i by omega)
    have hh := hcval i hi'
    have hj' := hcval j hjmem
    have hf : e+1 ≤ ((c i)*(i.choose j)).factorization 2 := by
      rw [Nat.factorization_mul hci hchoose0, Finsupp.add_apply]
      dsimp only [e]
      omega
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero hci hchoose0)).mpr hf
    have hdZ : (2 : ℤ)^(e+1) ∣ (c i : ℤ) * (i.choose j : ℤ) := by exact_mod_cast hd
    have hm := dvd_mul_of_dvd_right hdZ A
    have hm' : (2 : ℤ)^(e+1) ∣ A*(c i : ℤ)*(i.choose j : ℤ) := by
      simpa only [mul_assoc] using hm
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm' _) _
  obtain ⟨w, hw⟩ := htail
  have hvoZ : Odd (v : ℤ) := by exact_mod_cast hvo
  refine ⟨A * (v : ℤ) * b^j + 2*w, ((hA.mul hvoZ).mul hb.pow).add_even ⟨w, by ring⟩, ?_⟩
  change (∑ i ∈ Icc j K, F i) = _
  rw [Icc_eq_cons_Ioc hjK, sum_cons, hhead, hw, pow_succ]
  ring


section

open Polynomial

theorem shiftedPolynomial_coeff_eq_odd_div
    (c : ℕ → ℕ) (s k j K : ℕ) (hs : 1 ≤ s) (hj : 0 < j) (hjK : j ≤ K)
    (hc : ∀ i ∈ Icc j K, 0 < c i)
    (hcval : ∀ i ∈ Icc j K, (c i).factorization 2 + i.factorization 2 + s = s*i)
    (he : (c j).factorization 2 ≤ k-s)
    (A b z : ℤ) (hA : Odd A) (hb : Odd b) :
    ∃ u : ℤ, Odd u ∧
      (∑ i ∈ Icc 1 K,
        C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) *
          (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ) * X)^i).coeff j =
        (u:ℝ) / (2:ℝ)^(k-s-(c j).factorization 2) := by
  obtain ⟨u, hu, hsum⟩ := shifted_numerator_eq_pow_mul_odd c s j K hs hj hjK hc hcval A b z hA hb
  refine ⟨u, hu, ?_⟩
  have hfactor : C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X = C (b:ℝ)*(X+C (z:ℝ)) := by
    rw [mul_add, ← map_mul, add_comm]
  have hsub : Icc j K ⊆ Icc 1 K := fun i hi =>
    mem_Icc.mpr ⟨(Nat.one_le_of_lt hj).trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
  let T (i : ℕ) : ℤ := A * (c i : ℤ) * (i.choose j : ℤ) * b^i * z^(i-j)
  calc
    _ = ∑ i ∈ Icc 1 K, (T i:ℝ)/(2:ℝ)^(k-s) := by
      rw [finsetSum_coeff]
      apply sum_congr rfl
      intro i hi
      rw [hfactor, coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]
      push_cast [T]
      ring
    _ = ∑ i ∈ Icc j K, (T i:ℝ)/(2:ℝ)^(k-s) := by
      symm
      apply sum_subset hsub
      intro i hi hni
      have hij : i < j := by
        by_contra! hij
        exact hni (mem_Icc.mpr ⟨hij, (mem_Icc.mp hi).2⟩)
      simp [T, Nat.choose_eq_zero_of_lt hij]
    _ = (↑(∑ i ∈ Icc j K, T i) : ℝ)/(2:ℝ)^(k-s) := by
      simp only [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by
      change (∑ i ∈ Icc j K, T i) = _ at hsum
      rw [hsum]
      push_cast
      have hpow : (2:ℝ)^(k-s) =
          (2:ℝ)^((c j).factorization 2)*(2:ℝ)^(k-s-(c j).factorization 2) := by
        rw [← pow_add, Nat.add_sub_cancel' he]
      rw [hpow]
      field_simp

end

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial OAI.V2
open scoped BigOperators Classical

theorem selected_collisionWeight_le {k K s r : ℕ}
    (hk : 72≤k) (hr0 : 0<r) (hsK : s*K≤k) (hsk : 99*k≤100*(s*K))
    (hKr : K≤r) (hr : r≤2^(k/100)) (γ : Fin K → ℝ)
    {j : Fin K} (hj : j ∈ selectedDegrees K) (a : ℤ)
    (hcop : IsCoprime ((2^(k-s*(j.val+1)+(j.val+1).factorization 2):ℕ):ℤ) a)
    {τ : ℝ} (hτ0 : 0≤τ) (hτ : τ ≤ 1/(2:ℝ)^(2*k))
    (happrox : |γ j - (a:ℝ)/((2:ℝ)^(k-s*(j.val+1)+(j.val+1).factorization 2))| ≤ τ) :
    collisionWeight r (2^s) γ j ≤ 1/(2:ℝ)^(k/8) := by
  let d := j.val+1
  let M := (2:ℕ)^s
  let m := (M:ℝ)^d
  let L := r*M^d
  let q := (2:ℕ)^(k-s*d+d.factorization 2)
  have hM : 1≤M := Nat.one_le_pow s 2 (by decide)
  have hm0 : 0 < m := by dsimp only [m]; positivity
  have hL0 : (0:ℝ)<L := by dsimp only [L]; positivity
  have hL : (L:ℝ)=(r:ℝ)*m := by simp only [L,m,Nat.cast_mul,Nat.cast_pow]
  have hLm : m≤(L:ℝ) := by
    rw [hL]
    exact le_mul_of_one_le_left hm0.le (by exact_mod_cast hr0)
  have hδ : 2*V46 r M j = 1/(8*(L:ℝ)) := by
    unfold V46
    rw [hL]
    change 2*(1/(16*(r:ℝ)*m))=1/(8*((r:ℝ)*m))
    field_simp <;> norm_num
  have hmexp : m=(2:ℝ)^(s*d) := by
    simp only [m,M,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  obtain ⟨hnear,htail,hscale⟩ := selectedDegree_rational_scales hk hr0 hj hsK hsk hKr hr hτ0 hτ
  have hnearZ : 2*(L:ℤ)<(q:ℤ) := by exact_mod_cast hnear
  have happrox' : |γ j - (a:ℝ)/(q:ℝ)|≤τ := by
    simpa only [q,Nat.cast_pow,Nat.cast_ofNat,d] using happrox
  have hbound := collisionWeight_le_of_rational_approximation hr0 hM γ j a (q:ℤ)
    hnearZ hcop hτ0 (by simpa only [Int.cast_natCast] using happrox')
  simp only [Int.cast_natCast] at hbound
  change collisionWeight r M γ j ≤
    (2*(q:ℝ)*(2*V46 r M j+τ*(L:ℝ))+1)/m at hbound
  have hδsmall : 2*V46 r M j + τ*(L:ℝ) ≤ 1/(2*m) := calc
    _ ≤ 1/(8*(L:ℝ)) + 1/(8*(L:ℝ)) := add_le_add hδ.le htail
    _ = 1/(4*(L:ℝ)) := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith)
  apply hbound.trans
  calc
    _ ≤ (2*(q:ℝ)*(1/(2*m))+1)/m :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hδsmall (by positivity)) le_rfl) hm0.le
    _ = (q:ℝ)/m^2+1/m := by field_simp <;> ring
    _ ≤ _ := by rw [hmexp]; exact hscale

theorem postnikov_collision_weight_budget
    (c : ℕ → ℕ) (k K s : ℕ) (hk : 72≤k) (hK : 240≤K)
    (hs : 1 ≤ s) (hsK : s*K≤k) (hsk : 99*k≤100*(s*K))
    (hr : Vp K ≤ 2^(k/100))
    (hc : ∀ i ∈ Icc 1 K, 0<c i)
    (hcval : ∀ i ∈ Icc 1 K, (c i).factorization 2+i.factorization 2+s=s*i)
    (A b z : ℤ) (hA : Odd A) (hb : Odd b) (γ : Fin K → ℝ)
    (hpert : ∀ j ∈ selectedDegrees K,
      |γ j - (∑ i ∈ Icc 1 K,
        C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) *
          (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i).coeff (j.val+1)| ≤ 1/(2:ℝ)^(2*k)) :
    let M := (2:ℕ)^s
    (M:ℝ)^((K:ℝ)^2/1024) * (∏ j, collisionWeight (Vp K) M γ j) ≤
      (V3s K (Vp K))^K * (2:ℝ)^(-(k:ℝ)*(K:ℝ)/300) := by
  let M := (2:ℕ)^s
  let r := Vp K
  let B := V3s K r
  have hr0 : 0<r := V8v (by omega : 2≤K)
  have hKr : K≤r := by unfold r Vp; nlinarith
  have hM : 1≤M := Nat.one_le_pow s 2 (by decide)
  have hB : (1:ℝ)≤B := by
    dsimp only [B]
    linarith only [V17l K r, Nat.cast_nonneg (α:=ℝ) r]
  have hglobal (j : Fin K) : collisionWeight r M γ j≤B :=
    (collisionWeight_le_trivial hM γ j).trans (V17l K r)
  have hgood (j : Fin K) (hj : j ∈ selectedDegrees K) :
      collisionWeight r M γ j ≤ B*(1/(2:ℝ)^(k/8)) := by
    let d := j.val+1
    have hd0 : 0<d := by dsimp only [d]; omega
    have hdK : d≤K := j.isLt
    have hsub : Icc d K ⊆ Icc 1 K := fun i hi =>
      mem_Icc.mpr ⟨hd0.trans_le (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
    have hval := hcval d (mem_Icc.mpr ⟨hd0,hdK⟩)
    have hsd : s*d≤k := (Nat.mul_le_mul_left s hdK).trans hsK
    have he : (c d).factorization 2≤k-s := by omega
    have heq : k-s-(c d).factorization 2 = k-s*d+d.factorization 2 := by omega
    obtain ⟨u, hu, hcoeff⟩ := shiftedPolynomial_coeff_eq_odd_div c s k d K hs hd0 hdK
      (fun i hi => hc i (hsub hi)) (fun i hi => hcval i (hsub hi)) he A b z hA hb
    have hq : IsCoprime ((2^(k-s*d+d.factorization 2):ℕ):ℤ) u := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (hu.isCoprime_two.pow_right : IsCoprime u ((2:ℤ)^(k-s*d+d.factorization 2))).symm
    have hh := hpert j hj
    dsimp only [d] at hcoeff heq
    rw [hcoeff,heq] at hh
    have hbnd := selected_collisionWeight_le hk hr0 hsK hsk hKr hr γ hj u hq
      (show (0:ℝ)≤1/(2:ℝ)^(2*k) by positivity) le_rfl hh
    exact hbnd.trans (le_mul_of_one_le_left (by positivity) hB)
  have hp := collisionWeight_prod_le_of_subset γ (selectedDegrees K) hglobal hgood
  exact selectedDegree_product_scaling hk hK hsK (zero_le_one.trans hB) hp


theorem postnikov_logarithmic_doubleWeylSum_le :
    ∃ R₀ : ℕ, ∀ (c : ℕ → ℕ) (k K s H N : ℕ),
      72≤k → 240≤K → 1 ≤ s → s*K≤k → 99*k≤100*(s*K) →
      Vp K≤2^(k/100) → k≤H → 200*H≤N*K →
      (∀ i ∈ Icc 1 K, 0<c i) →
      (∀ i ∈ Icc 1 K, (c i).factorization 2+i.factorization 2+s=s*i) →
      ∀ (A b z : ℤ), Odd A → Odd b →
      ∀ (stride base t : ℝ), 0 ≤ stride → stride≤(2:ℝ)^(4*s) →
      (2:ℝ)^N≤base → |t| ≤ (2:ℝ)^H →
      let M := (2:ℕ)^s
      let P : ℝ[X] := ∑ i ∈ Icc 1 K,
        C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) * (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i
      let γ : Fin K → ℝ := fun j =>
        (P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff (j.val+1)
      ‖doubleWeylSum M M γ‖/(M:ℝ)^2 ≤
        (R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/((2*Vp K*Vp K:ℕ):ℝ)) := by
  obtain ⟨R₀,hWeyl⟩ := doubleWeylSum_le_of_collision_weights
  refine ⟨R₀,?_⟩
  intro c k K s H N hk hK hs hsK hsk hr hkH hN hc hcval A b z hA hb stride base t
    hstride hstrideUpper hbase ht
  let M := (2:ℕ)^s
  let P : ℝ[X] := ∑ i ∈ Icc 1 K,
    C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) * (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i
  let γ : Fin K → ℝ := fun j =>
    (P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff (j.val+1)
  change ‖doubleWeylSum M M γ‖/(M:ℝ)^2 ≤ _
  have hM : 1≤M := Nat.one_le_pow s 2 (by decide)
  apply hWeyl K (by omega) M hM γ
  apply postnikov_collision_weight_budget c k K s hk hK hs hsK hsk hr hc hcval A b z hA hb γ
  intro j hj
  exact logarithmTaylor_phase_perturbation (by omega) hsK hkH hN P j hj
    hstride hstrideUpper hbase ht

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial OAI.V2
open scoped BigOperators

noncomputable def shiftedPostnikovPolynomial (c : ℕ → ℕ) (k K s A : ℕ) (b z : ℤ) : ℝ[X] :=
  ∑ i ∈ Icc 1 K,
    C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) * (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i

theorem shiftedPostnikovPolynomial_natDegree (c : ℕ → ℕ) (k K s A : ℕ) (b z : ℤ) :
    (shiftedPostnikovPolynomial c k K s A b z).natDegree≤K := by
  have hl : (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X).natDegree≤1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]
      omega
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  unfold shiftedPostnikovPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hpow : ((C ((b:ℝ)*(z:ℝ))+C (b:ℝ)*X)^i).natDegree ≤ i := by
    simpa only [mul_one] using natDegree_pow_le_of_le i hl
  exact (natDegree_C_mul_le _ _).trans (hpow.trans (mem_Icc.mp hi).2)

theorem addCircle_toCircle_eq_additivePhase (y : ℝ) :
    (AddCircle.toCircle (y:UnitAddCircle):ℂ)=additivePhase y := by
  rw [AddCircle.toCircle,Function.Periodic.lift_coe,Circle.coe_exp]
  unfold additivePhase
  congr 1
  push_cast
  ring

theorem fourierDoubleSum_eq_doubleWeylSum {K : ℕ} (M : ℕ) (γ : Fin K → ℝ) :
    fourierDoubleSum M γ=doubleWeylSum M M γ := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Quantitative block bound with the exact character phase formula supplied by
`Binary13.dD.ayB`. The output applies to every block length. The two coefficient
hypotheses are supplied by `Binary13.dD.TE` and `Binary13.dD.RZ`. -/
theorem postnikov_progression_block_exists_bound :
    ∃ R₀ : ℕ, ∀ (c : ℕ → ℕ) (k K s H N d start length : ℕ) (t : ℝ),
      72≤k → 240≤K → 1 ≤ s → s*K≤k → 99*k≤100*(s*K) →
      Vp K≤2^(k/100) → k≤H → 200*H≤N*K → d≤2^s → (2:ℝ)^N ≤ start →
      |t| ≤ (2:ℝ)^H →
      (∀ i ∈ Icc 1 K, 0<c i) →
      (∀ i ∈ Icc 1 K, (c i).factorization 2+i.factorization 2+s=s*i) →
      ∀ χ : DirichletCharacter ℂ (2^k*d),
      (∃ (A : ℕ) (b : ℤ), Odd A ∧ Odd b ∧ ∀ z w : ℤ,
        χ (((start:ℤ)+2^s*(d:ℤ)*(z+w):ℤ):ZMod (2^k*d)) =
          χ (start:ZMod (2^k*d)) * (AddCircle.toCircle
            (((shiftedPostnikovPolynomial c k K s A b z).eval (w:ℝ):ℝ):UnitAddCircle):ℂ)) →
      ‖∑ n∈range length,twistedCharacterProgression χ start (2^s*d) t n‖ ≤
        (length:ℝ)*((R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/((2*Vp K*Vp K:ℕ):ℝ)) +
          2/(2:ℝ)^(2*k)) + 2*((2^s:ℕ):ℝ)^2 := by
  obtain ⟨R₀,hW⟩ := postnikov_logarithmic_doubleWeylSum_le
  refine ⟨R₀,?_⟩
  intro c k K s H N d start length t hk hK hs hsK hsk hr hkH hN hd hstart ht hc hcval χ hphase
  obtain ⟨A,b,hA,hb,hphase⟩ := hphase
  let E := (R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/((2*Vp K*Vp K:ℕ):ℝ))
  have hstride : (2:ℕ)^s*d≤2^(2*s) := by
    rw [show 2*s=s+s by omega,pow_add]
    exact Nat.mul_le_mul_left _ hd
  change ‖∑ n∈range length,twistedCharacterProgression χ start (2^s*d) t n‖ ≤ _* (E+_)+_
  apply norm_dyadicTwistedCharacterProgression_le χ length t E (by omega) hs hsK hkH hN hstride hstart ht
  intro n _
  let P := shiftedPostnikovPolynomial c k K s A b (n:ℤ)
  refine ⟨χ (start:ZMod (2^k*d)),P,χ.norm_le_one _,shiftedPostnikovPolynomial_natDegree _ _ _ _ _ _ _,?_,?_⟩
  · intro w _
    have h := hphase (n:ℤ) (w:ℤ)
    simp only [addCircle_toCircle_eq_additivePhase] at h
    push_cast at h ⊢
    exact h
  · rw [fourierDoubleSum_eq_doubleWeylSum]
    have hbase : (2:ℝ)^N≤((start+2^s*d*n:ℕ):ℝ) := hstart.trans (by
      exact_mod_cast (show start ≤ start+2^s*d*n by omega))
    have hscale : ((2^s*d:ℕ):ℝ)≤(2:ℝ)^(4*s) := by
      have hstride' : ((2^s*d:ℕ):ℝ)≤(2:ℝ)^(2*s) := by exact_mod_cast hstride
      exact hstride'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h := hW c k K s H N hk hK hs hsK hsk hr hkH hN hc hcval
      (A:ℤ) b (n:ℤ) (by exact_mod_cast hA) hb _ _ t (by positivity) hscale hbase ht
    have hh := (div_le_iff₀ (by positivity : 0<((2^s:ℕ):ℝ)^2)).mp h
    simpa only [P,E,shiftedPostnikovPolynomial,Int.cast_natCast,mul_comm] using hh

end PacketSmallRadical

end

section

/- Finite splitting from the verified BinaryShiftThirteen declarations
Binary13.dD.K4, Binary13.dD.akf, and Binary13.dD.ahS. -/
namespace PacketSmallRadical

open Finset
open scoped BigOperators

theorem sum_range_mul_eq_residue_sums {E:Type*} [AddCommMonoid E] (f:ℕ→E) (M H:ℕ):
  (∑n∈range (M*H),f n)=∑a∈range M,∑j∈range H,f (a+M*j):=by
 have h:=(finProdFinEquiv (m:=H) (n:=M)).sum_comp
  (fun n:Fin (H*M)=>f n.val)
 simp only [Fintype.sum_prod_type] at h
 change (∑j:Fin H,∑a:Fin M,f (a.val+M*j.val))=∑n:Fin (H*M),f n.val at h
 calc
  _=∑n:Fin (H*M),f n.val:=by rw [Fin.sum_univ_eq_sum_range]; rw [Nat.mul_comm H M]
  _=∑j:Fin H,∑a:Fin M,f (a.val+M*j.val):=h.symm
  _=∑j:Fin H,∑a∈range M,f (a+M*j.val):=by
   apply sum_congr rfl
   intro j hj
   exact Fin.sum_univ_eq_sum_range (fun a=>f (a+M*j.val)) M
  _=∑j∈range H,∑a∈range M,f (a+M*j):=
   Fin.sum_univ_eq_sum_range (fun j=>∑a∈range M,f (a+M*j)) H
  _=_:=sum_comm
theorem norm_sum_le_of_residue_bounds (f:ℕ→ℂ) (M H:ℕ) (A:ℝ)
  (h:∀a<M, ‖∑j∈range H,f (a+M*j)‖ ≤A):
  ‖∑n∈range (M*H),f n‖ ≤(M:ℝ)*A:=by
 rw [sum_range_mul_eq_residue_sums]
 calc
  _≤∑a∈range M, ‖∑j∈range H,f (a+M*j)‖ :=norm_sum_le _ _
  _≤∑a∈range M,A:=sum_le_sum fun a ha=>h a (mem_range.mp ha)
  _=_:=by simp
theorem norm_sum_le_of_block_bounds (f:ℕ→ℂ) (T D:ℕ) (hT:0<T)
  (A:ℝ) (hA:0≤A) (hpoint:∀n, ‖f n‖ ≤1)
  (hblock:∀j, ‖∑n∈range T,f (j*T+n)‖ ≤A*T):
  ‖∑n∈range D,f n‖ ≤A*D+T:=by
 have hD:D=(D/T)*T+D %T:=by simpa only [Nat.mul_comm] using (Nat.div_add_mod D T).symm
 conv_lhs=>rw [hD,sum_range_add]
 apply (norm_add_le _ _).trans
 have hfull: ‖∑n∈range (D/T*T),f n‖ ≤A*(D/T*T:ℕ):=by
  rw [Nat.mul_comm (D/T) T,sum_range_mul_eq_residue_sums]
  rw [sum_comm]
  calc
   _≤∑j∈range (D/T), ‖∑a∈range T,f (a+T*j)‖ :=norm_sum_le _ _
   _≤∑j∈range (D/T),A*T:=by
    apply sum_le_sum
    intro j hj
    simpa only [Nat.add_comm,Nat.mul_comm] using hblock j
   _=_:=by simp; ring
 have htail: ‖∑n∈range (D %T),f ((D/T)*T+n)‖ ≤(D %T:ℕ):=by
  calc
   _≤∑n∈range (D %T), ‖f ((D/T)*T+n)‖ :=norm_sum_le _ _
   _≤∑n∈range (D %T),(1:ℝ):=sum_le_sum fun _ _=>hpoint _
   _=_:=by simp
 have a4E:((D/T*T:ℕ):ℝ)≤D:=by exact_mod_cast Nat.div_mul_le_self D T
 have a4V:((D %T:ℕ):ℝ)≤T:=by exact_mod_cast (Nat.mod_lt D hT).le
 have hmul:=mul_le_mul_of_nonneg_left a4E hA
 linarith only [hfull,htail,a4V,hmul]

/-- Combine progression blocks of length `M^3` over a contiguous interval.
The incomplete contiguous block has fewer than `stride*M^3` terms. -/
theorem norm_twistedCharacterInterval_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X D stride M : ℕ) (t E : ℝ) (hstride : 0 < stride) (hM : 0<M) (hE : 0≤E)
    (hprogression : ∀ start : ℕ, X ≤ start →
      ‖∑ n∈range (M^3),twistedCharacterProgression χ start stride t n‖ ≤
        (M:ℝ)^3*E+2*(M:ℝ)^2) :
    ‖∑ n∈range D,twistedCharacterProgression χ X 1 t n‖ ≤
      (E+2/(M:ℝ))*(D:ℝ)+((stride*M^3:ℕ):ℝ) := by
  let T := stride*M^3
  let f := twistedCharacterProgression χ X 1 t
  have hf (n : ℕ) : ‖f n‖≤1 := by
    unfold f twistedCharacterProgression
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
    exact χ.norm_le_one _
  apply norm_sum_le_of_block_bounds f T D (by dsimp only [T]; positivity)
    (E+2/(M:ℝ)) (by positivity) hf
  intro i
  have hresidue (a : ℕ) (_ : a < stride) :
      ‖∑ n∈range (M^3),f (i*T+(a+stride*n))‖ ≤ (M:ℝ)^3*E+2*(M:ℝ)^2 := by
    have hstart : X≤X+i*T+a := by omega
    simpa only [f,twistedCharacterProgression,one_mul,Nat.add_assoc] using
      hprogression (X+i*T+a) hstart
  have h := norm_sum_le_of_residue_bounds (fun n => f (i*T+n)) stride (M^3)
    ((M:ℝ)^3*E+2*(M:ℝ)^2) hresidue
  apply h.trans_eq
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  simp only [T,Nat.cast_mul,Nat.cast_pow]
  field_simp

theorem dyadic_interval_tail_ratio_le {k K s H N d X : ℕ} (hK : 0<K)
    (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K) (hd : d≤2^s)
    (hX : (2:ℝ)^N≤X) :
    (((2^s*d)*(2^s)^3:ℕ):ℝ)/(X:ℝ)≤1/(2:ℝ)^(195*s) := by
  have hN' : 200*s≤N := by
    by_contra! h
    have hm := Nat.mul_lt_mul_of_pos_right h hK
    rw [Nat.mul_assoc] at hm
    omega
  have hX' : (0:ℝ)<X := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hX
  have hTnat : (2:ℕ)^s*d*(2^s)^3≤2^(5*s) := calc
    _ ≤ 2^s*2^s*(2^s)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = (2:ℕ)^(s+s+s*3) := by rw [pow_add,pow_add,pow_mul]
    _ = _ := by congr 1; omega
  have hT : (((2^s*d)*(2^s)^3:ℕ):ℝ)≤(2:ℝ)^(5*s) := by exact_mod_cast hTnat
  have hbound : (2:ℝ)^(5*s)≤(X:ℝ)/(2:ℝ)^(195*s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hX
  calc
    _ ≤ (2:ℝ)^(5*s)/(X:ℝ) := div_le_div_of_nonneg_right hT hX'.le
    _ ≤ ((X:ℝ)/(2:ℝ)^(195*s))/(X:ℝ) := div_le_div_of_nonneg_right hbound hX'.le
    _ = _ := by field_simp


end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset
open scoped BigOperators

private theorem inv_two_pow_anti {i j : ℕ} (hij : i ≤ j) :
    1 / (2 : ℝ)^j ≤ 1 / (2 : ℝ)^i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

/-- The progression bounds imply the decay needed for every initial segment of a
    dyadic block. The last term comes from the incomplete contiguous block. -/
theorem norm_twistedCharacterInterval_le_dyadic_decay
    {k K s H N d X D : ℕ} (χ : DirichletCharacter ℂ (2^k*d)) (t E : ℝ)
    (hK : 0 < K) (hd₀ : 0 < d) (hE₀ : 0 ≤ E)
    (hsK : s*K ≤ k) (hkH : k ≤ H) (hN : 200*H ≤ N*K) (hd : d ≤ 2^s)
    (hX : (2:ℝ)^N ≤ X) (hDX : D ≤ X)
    (hEs : E ≤ 1/(2:ℝ)^(20*K)) (hs : 20*K ≤ s) (hk : 20*K ≤ 2*k)
    (hprogression : ∀ start : ℕ, X ≤ start →
      ‖∑ n∈range ((2^s:ℕ)^3), twistedCharacterProgression χ start (2^s*d) t n‖ ≤
        ((2^s:ℕ):ℝ)^3 * (E+2/(2:ℝ)^(2*k)) + 2*((2^s:ℕ):ℝ)^2) :
    ‖∑ n∈range D, twistedCharacterProgression χ X 1 t n‖ ≤
      (6/(2:ℝ)^(20*K))*(X:ℝ) := by
  have hX₀ : (0:ℝ) < X := (by positivity : 0 < (2:ℝ)^N).trans_le hX
  have hB := norm_twistedCharacterInterval_le χ X D (2^s*d) (2^s) t
    (E+2/(2:ℝ)^(2*k)) (by positivity) (by positivity) (by positivity) hprogression
  have htail := (div_le_iff₀ hX₀).mp
    (dyadic_interval_tail_ratio_le hK hsK hkH hN hd hX)
  have hSk : 20*K ≤ 195*s := hs.trans (by omega)
  have hsE : 2/(2:ℝ)^s ≤ 2/(2:ℝ)^(20*K) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hs)
  have hkE : 2/(2:ℝ)^(2*k) ≤ 2/(2:ℝ)^(20*K) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hk)
  have hE : E+2/(2:ℝ)^(2*k)+2/(((2^s:ℕ):ℝ)) ≤ 5/(2:ℝ)^(20*K) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 1/(2:ℝ)^(20*K)+2/(2:ℝ)^(20*K)+2/(2:ℝ)^(20*K) := by
        exact add_le_add (add_le_add hEs hkE) hsE
      _ = _ := by ring
  have hTail :
      ((((2^s*d)*(2^s)^3:ℕ):ℝ)) ≤ (1/(2:ℝ)^(20*K))*(X:ℝ) :=
    htail.trans (mul_le_mul_of_nonneg_right (inv_two_pow_anti hSk) hX₀.le)
  calc
    _ ≤ _ := hB
    _ ≤ (5/(2:ℝ)^(20*K))*(X:ℝ) + (1/(2:ℝ)^(20*K))*(X:ℝ) := by
      apply add_le_add _ hTail
      exact mul_le_mul hE (by exact_mod_cast hDX) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

private theorem dyadic_rpow_le_pow {j m : ℕ} {a : ℝ} (h : (j:ℝ)*a ≤ m) :
    ((2^j:ℕ):ℝ)^a ≤ (2:ℝ)^m := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (2:ℝ)^((j:ℝ)*a) := (Real.rpow_natCast_mul (by norm_num) j a).symm
    _ ≤ (2:ℝ)^(m:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = _ := Real.rpow_natCast _ _

/-- The initial blocks cost at most `2^201` per block, and decay of the
    remaining blocks cancels the loss from the real part. -/
theorem small_odd_dyadic_weight_bounds {H K N : ℕ} {σ : ℝ} (hH : 0 < H)
    (hNK : N*K ≤ 201*H) (hσ : 1-(K:ℝ)/(H:ℝ) ≤ σ) :
    ((2^N:ℕ):ℝ)^(max (1-σ) 0) ≤ (2:ℝ)^201 ∧
      (6/(2:ℝ)^(20*K))*((2^(10*H):ℕ):ℝ)^(max (1-σ) 0) ≤ 6 := by
  have hH₀ : (0:ℝ) < H := by exact_mod_cast hH
  have ha : max (1-σ) 0 ≤ (K:ℝ)/(H:ℝ) :=
    max_le (by linarith only [hσ]) (by positivity)
  have hn : (N:ℝ)*max (1-σ) 0 ≤ 201 := by
    calc
      _ ≤ (N:ℝ)*((K:ℝ)/(H:ℝ)) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = ((N:ℝ)*(K:ℝ))/(H:ℝ) := by rw [mul_div_assoc]
      _ ≤ 201 := (div_le_iff₀ hH₀).mpr (by exact_mod_cast hNK)
  have hp : ((10*H:ℕ):ℝ)*max (1-σ) 0 ≤ ((20*K:ℕ):ℝ) := by
    push_cast
    calc
      _ ≤ 10*(H:ℝ)*((K:ℝ)/(H:ℝ)) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 10*(K:ℝ) := by field_simp
      _ ≤ _ := by linarith only [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨dyadic_rpow_le_pow (m:=201) (by exact hn), ?_⟩
  calc
    _ ≤ (6/(2:ℝ)^(20*K))*(2:ℝ)^(20*K) :=
      mul_le_mul_of_nonneg_left (dyadic_rpow_le_pow hp) (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)

/-- The remainder past `2^(10*H)` is at most one, for the explicit
    truncation remainder in `Binary13.Bc.Ostmann.Dirichlet.RU`. -/
theorem small_odd_dyadic_remainder_le_one {H q : ℕ} {σ u : ℝ} (hH : 1 ≤ H)
    (hq : q ≤ 2^H) (hσ : (1:ℝ)/2 ≤ σ) (hu : u ≤ (2:ℝ)^(H+1)) :
    (q:ℝ)*(1+u/σ)*((2^(10*H):ℕ):ℝ)^(-σ) ≤ 1 := by
  have hσ₀ : 0 < σ := (by norm_num : (0:ℝ) < 1/2).trans_le hσ
  have hq' : (q:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast hq
  have hu' : u/σ ≤ (2:ℝ)^(H+2) := by
    calc
      _ ≤ (2:ℝ)^(H+1)/σ := div_le_div_of_nonneg_right hu hσ₀.le
      _ ≤ (2:ℝ)^(H+1)/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ
      _ = _ := by rw [show H+2 = H+1+1 by omega, pow_succ]; ring
  have hTop : 1+u/σ ≤ (2:ℝ)^(H+3) := by
    have hOne : (1:ℝ) ≤ (2:ℝ)^(H+2) := one_le_pow₀ (by norm_num)
    rw [show H+3 = H+2+1 by omega, pow_succ]
    linarith only [hOne, hu']
  have hPow : ((2^(10*H):ℕ):ℝ)^(-σ) ≤ 1/(2:ℝ)^(5*H) := by
    have hBase : (1:ℝ) ≤ ((2^(10*H):ℕ):ℝ) := by
      exact_mod_cast (Nat.one_le_pow (10*H) 2 (by decide))
    calc
      _ ≤ ((2^(10*H):ℕ):ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hBase (neg_le_neg hσ)
      _ = (2:ℝ)^(-((5*H:ℕ):ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num)]
        congr 1
        push_cast
        ring
      _ = _ := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hCoeff : (q:ℝ)*(1+u/σ) ≤ (2:ℝ)^H*(2:ℝ)^(H+3) :=
    (mul_le_mul_of_nonneg_left hTop (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hq' (by positivity))
  calc
    _ ≤ ((2:ℝ)^H*(2:ℝ)^(H+3))*(1/(2:ℝ)^(5*H)) :=
      mul_le_mul hCoeff hPow (by positivity) (by positivity)
    _ = (2:ℝ)^(H+(H+3))/(2:ℝ)^(5*H) := by rw [← pow_add, mul_one_div]
    _ ≤ 1 := (div_le_one₀ (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))

theorem norm_complex_le_dyadic_succ {H : ℕ} (hH : 1 ≤ H) {z : ℂ}
    (hre₀ : 0 ≤ z.re) (hre : z.re ≤ 2) (him : |z.im| ≤ (2:ℝ)^H) :
    ‖z‖ ≤ (2:ℝ)^(H+1) := by
  have h2 : (2:ℝ) ≤ (2:ℝ)^H := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hH
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hre₀] at h
  rw [pow_succ]
  linarith only [h, hre, him, h2]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset
open scoped BigOperators

private theorem norm_dyadic_weightedInterval_le_of_decay {q K X D : ℕ}
    (χ : DirichletCharacter ℂ q) (z : ℂ) (hX : 0 < X) (hD : D ≤ X) (hσ : 0 ≤ z.re)
    (hS : ∀ d ≤ X, ‖∑ n∈range d, twistedCharacterProgression χ X 1 z.im n‖ ≤
      (6/(2:ℝ)^(20*K))*(X:ℝ)) :
    ‖∑ n∈range D, χ ((X+n:ℕ):ZMod q)*((X+n:ℕ):ℂ)^(-z)‖ ≤
      (6/(2:ℝ)^(20*K))*(X:ℝ)^(1-z.re) := by
  have hX' : (X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have h := Binary13.dD.UN χ X D hX z hσ
    ((6/(2:ℝ)^(20*K))*(X:ℝ)) (by positivity) (by
      intro d hd
      simpa only [Binary13.dD.jV, twistedCharacterProgression, one_mul,
        Int.cast_natCast] using hS d (hd.trans hD))
  refine h.trans_eq ?_
  rw [show 1-z.re = -z.re+1 by ring, Real.rpow_add_one hX']
  ring

/-- Uniform (O(H)) growth from decay in the initial segments, using dyadic
    summation by parts and the truncation formula of `BinaryShiftThirteen`. -/
theorem norm_LFunction_le_of_dyadic_interval_decay
    {q H K N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (z : ℂ) (hH : 1 ≤ H) (hKH : 2*K ≤ H) (hNK : N*K ≤ 201*H)
    (hNP : N ≤ 10*H) (hq : q ≤ 2^H)
    (hre : 1-(K:ℝ)/(H:ℝ) ≤ z.re) (hre' : z.re ≤ 2) (him : |z.im| ≤ (2:ℝ)^H)
    (hS : ∀ X : ℕ, (2:ℝ)^N ≤ X → ∀ D ≤ X,
      ‖∑ n∈range D, twistedCharacterProgression χ X 1 z.im n‖ ≤
        (6/(2:ℝ)^(20*K))*(X:ℝ)) :
    ‖χ.LFunction z‖ ≤ (10*(2:ℝ)^201+62)*(H:ℝ) := by
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H from hH)
  have hKH' : (2:ℝ)*(K:ℝ) ≤ (H:ℝ) := by exact_mod_cast hKH
  have hFrac : (K:ℝ)/(H:ℝ) ≤ 1/2 :=
    (div_le_iff₀ hH₀).mpr (by linarith only [hKH'])
  have hσ : (1:ℝ)/2 ≤ z.re := by linarith only [hre, hFrac]
  have hσ₀ : 0 < z.re := (by norm_num : (0:ℝ) < 1/2).trans_le hσ
  have hnorm := norm_complex_le_dyadic_succ hH hσ₀.le hre' him
  have ⟨hhead, hrest⟩ := small_odd_dyadic_weight_bounds (show 0<H from hH) hNK hre
  have hdyadic := Binary13.dD.aiL χ (10*H) N hNP z hσ₀.le
    (6/(2:ℝ)^(20*K)) (by positivity) (by
      intro j hj _
      have hX : (2:ℝ)^N ≤ ((2^j:ℕ):ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hj
      exact norm_dyadic_weightedInterval_le_of_decay χ z (by positivity)
        le_rfl hσ₀.le (hS (2^j) hX))
  have hpoly : ‖∑ n∈Ico (1:ℕ) (2^(10*H)), χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤
      (N:ℝ)*(2:ℝ)^201+60*(H:ℝ) := by
    refine hdyadic.trans ?_
    calc
      _ ≤ (N:ℝ)*(2:ℝ)^201+6*((10*H:ℕ):ℝ) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hhead (Nat.cast_nonneg _))
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hrest (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hvZ := Binary13.dD.agj χ (10*H) z hσ₀.le
  have hRU := Binary13.Bc.Ostmann.Dirichlet.RU χ hχ hσ₀
    (show 1 ≤ (2:ℕ)^(10*H) from Nat.one_le_pow _ _ (by decide))
  have htail := hRU.trans (small_odd_dyadic_remainder_le_one hH hq hσ hnorm)
  have hN' : (N:ℝ) ≤ 10*(H:ℝ) := by exact_mod_cast hNP
  calc
    _ ≤ ‖χ.LFunction z-Binary13.Bc.Ostmann.Dirichlet.vZ χ (2^(10*H)) z‖ +
        ‖Binary13.Bc.Ostmann.Dirichlet.vZ χ (2^(10*H)) z‖ := norm_le_norm_sub_add _ _
    _ ≤ 1+((N:ℝ)*(2:ℝ)^201+60*(H:ℝ)+1) := by
      exact add_le_add htail (hvZ.trans (add_le_add hpoly le_rfl))
    _ ≤ 1+(10*(H:ℝ)*(2:ℝ)^201+60*(H:ℝ)+1) := by
      gcongr
    _ ≤ _ := by
      have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
      calc
        _ = ((10*(2:ℝ)^201+60)*(H:ℝ))+2 := by ring
        _ ≤ ((10*(2:ℝ)^201+60)*(H:ℝ))+2*(H:ℝ) := by
          exact add_le_add le_rfl (by linarith only [hH'])
        _ = _ := by ring

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/-- Convert the moment estimate to an explicit dyadic saving. The expression
\((10K+1)K\) is the moment order Vp K in the verified input. -/
theorem smallOddWeylDecay {R k K : ℕ} (hK : 128 ≤ K) (hk : K ^ 8 ≤ k)
    (hR : R + 32 ≤ K) :
    let r := (10 * K + 1) * K
    (R + K + 32 : ℝ)^6 * (2 : ℝ)^((-(k : ℝ) * (K : ℝ) / 300) / ((2 * r * r : ℕ) : ℝ))
      ≤ 1 / (2 : ℝ)^(20 * K) := by
  let r := (10 * K + 1) * K
  change (R + K + 32 : ℝ)^6 *
    (2 : ℝ)^((-(k : ℝ) * (K : ℝ) / 300) / ((2 * r * r : ℕ) : ℝ))
      ≤ 1 / (2 : ℝ)^(20 * K)
  have hPref : (R + K + 32 : ℝ) ≤ (2 : ℝ)^K := by
    exact_mod_cast smallOddMomentPrefactor_le_pow hR
  have hPrefPow : (R + K + 32 : ℝ)^6 ≤ (2 : ℝ)^((6 : ℝ) * K) := by
    calc
      _ ≤ ((2 : ℝ)^K)^6 := pow_le_pow_left₀ (by positivity) hPref 6
      _ = _ := by
        rw [← pow_mul, Nat.mul_comm K 6]
        rw [show (6 : ℝ) * (K : ℝ) = ((6 * K : ℕ) : ℝ) by simp, Real.rpow_natCast]
  have hr : 0 < r := Nat.mul_pos (by omega) (by omega)
  have hden : (0 : ℝ) < ((2 * r * r : ℕ) : ℝ) := by positivity
  have hConst : (7800 : ℝ) * ((2 * r * r : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 7800 * (2 * r * r) ≤ k from smallOddMomentExponent_le_k hK hk)
  have hExp : (-(k : ℝ) * (K : ℝ) / 300) / ((2 * r * r : ℕ) : ℝ) ≤
      -(26 * (K : ℝ)) := by
    apply (div_le_iff₀ hden).2
    have hMul := mul_le_mul_of_nonneg_right hConst (Nat.cast_nonneg (α := ℝ) K)
    nlinarith only [hMul]
  calc
    _ ≤ (2 : ℝ)^((6 : ℝ) * K) * (2 : ℝ)^(-(26 * (K : ℝ))) :=
      mul_le_mul hPrefPow (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (6 : ℝ) * K + -(26 * (K : ℝ)) = -(20 * (K : ℝ)) by ring]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show (20 : ℝ) * (K : ℝ) = ((20 * K : ℕ) : ℝ) by simp,
        Real.rpow_natCast, one_div]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

private theorem v5_eq_shiftedPostnikovPolynomial
    (k s K A : ℕ) (b z : ℤ) :
    Binary13.dD.v5 k s K A b (b*z) =
      shiftedPostnikovPolynomial (Binary13.dD.jU k s) k K s A b z := by
  unfold Binary13.dD.v5 shiftedPostnikovPolynomial
  rw [Finset.Ico_add_one_right_eq_Icc]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul]

/-- Put the verified Postnikov identity in the polynomial coordinates of the
    quantitative progression bound for every residue class. -/
theorem small_odd_shiftedPostnikov_character_formula
    {k s K d : ℕ} (hs : 2 ≤ s) (hsk : s < k) (hK : K ≤ 2^k)
    (hbudget : k ≤ (s-1)*(K+1)+1) (hd : Odd d)
    (χ : DirichletCharacter ℂ (2^k*d)) (hχ : χ.IsPrimitive) (start : ℕ) :
    ∃ (A : ℕ) (b : ℤ), Odd A ∧ Odd b ∧ ∀ z w : ℤ,
      χ (((start:ℤ)+2^s*(d:ℤ)*(z+w):ℤ):ZMod (2^k*d)) =
        χ (start:ZMod (2^k*d)) * (AddCircle.toCircle
          (((shiftedPostnikovPolynomial (Binary13.dD.jU k s) k K s A b z).eval
            (w:ℝ):ℝ):UnitAddCircle):ℂ) := by
  by_cases hunit : IsUnit (start:ZMod (2^k*d))
  · have hunit' : IsUnit (((start:ℤ)):ZMod (2^k*d)) := by
      simpa only [Int.cast_natCast] using hunit
    obtain ⟨A,b,hA,hb,hphase⟩ := Binary13.dD.ayB k s K d hs hsk hK hbudget hd χ hχ
      (start:ℤ) hunit'
    refine ⟨A,b,hA,hb,?_⟩
    intro z w
    have h := hphase z w
    rw [v5_eq_shiftedPostnikovPolynomial] at h
    simpa only [Int.cast_natCast,OAI.dL.gR.character] using h
  · refine ⟨1,1,by decide,by decide,?_⟩
    intro z w
    have hshift : ¬IsUnit (((start:ℤ)+2^s*(d:ℤ)*(z+w):ℤ):ZMod (2^k*d)) := by
      intro h
      have h₀ := (Binary13.dD.aje k s d (by omega) (by omega) (start:ℤ) (z+w)).mp h
      exact hunit (by simpa only [Int.cast_natCast] using h₀)
    rw [χ.map_nonunit hshift, χ.map_nonunit hunit, zero_mul]

private noncomputable def largeConductorGrowthConstant : ℝ :=
  10*(2:ℝ)^201+62

/-- The character bound for the large dyadic exponent is uniform over
    primitive characters with odd part bounded by a fixed power of H. -/
theorem norm_LFunction_le_large_small_odd_conductor (B : ℕ) :
    ∃ H₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H k d : ℕ, H₀ ≤ H → Odd d → d ≤ H^B →
      smallOddDegree H ^ 8 ≤ k → 2^k*d ≤ 2^H →
      ∀ [NeZero (2^k*d)] (χ : DirichletCharacter ℂ (2^k*d)),
        χ.IsPrimitive → χ ≠ 1 → ∀ z : ℂ,
          1-(smallOddDegree H:ℝ)/(H:ℝ) ≤ z.re → z.re ≤ 2 → |z.im| ≤ (2:ℝ)^H →
          ‖χ.LFunction z‖ ≤ C*(H:ℝ) := by
  obtain ⟨R₀,hBlock⟩ := postnikov_progression_block_exists_bound
  let J := max 8 (max (R₀+32) (32*B))
  refine ⟨2^(32*J),largeConductorGrowthConstant,?_,?_⟩
  · unfold largeConductorGrowthConstant
    positivity
  intro H k d hH hOdd hd hk hq inst χ hχP hχ z hRe hRe' him
  let K := smallOddDegree H
  let s := smallOddPostnikovLevel k K
  let N := smallOddHeadCutoff H K
  have hJ₈ : 8 ≤ J := le_max_left _ _
  have hJ_R : R₀+32 ≤ J := (le_max_left _ (32*B)).trans (le_max_right 8 _)
  have hJ_B : 32*B ≤ J := (le_max_right (R₀+32) _).trans (le_max_right 8 _)
  have hKmain : 2^J ≤ K := smallOddDegree_ge hH
  have hK₂₅₆ : 256 ≤ K := calc
    _ = (2:ℕ)^8 := by decide
    _ ≤ 2^J := Nat.pow_le_pow_right (by decide) hJ₈
    _ ≤ _ := hKmain
  have hK₁₂₈ : 128 ≤ K := by omega
  have hK₂₄₀ : 240 ≤ K := by omega
  have hR : R₀+32 ≤ K := (hJ_R.trans Nat.lt_two_pow_self.le).trans hKmain
  have hH' : 0 < H := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hH
  have hHB : 2^(32*max 7 (32*B)) ≤ H :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (Nat.mul_le_mul_left 32 (max_le (by omega) hJ_B))).trans hH
  have hd₀ : 0 < d := hOdd.pos
  have hds : d ≤ 2^s := smallOddOddPart_le_pow_level hd hHB hk
  have hkH : k ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_right (2^k) hd₀).trans hq)
  have hk₀ : 72 ≤ k := by
    have hKk : K ≤ k := (show K ≤ K^8 from by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 1 ≤ (8:ℕ))).trans hk
    omega
  obtain ⟨_,hsTwenty,hsLarge,hsK,hkScale⟩ := smallOddPostnikovLevel_bounds hK₁₂₈ hk
  have hsLarge' : 8*K+2 ≤ Binary13.dD.gP k K := hsLarge
  obtain ⟨hs,hsk,hKpow,_,hbudget,_,_⟩ := Binary13.dD.JE k K (by omega) hsLarge'
  obtain ⟨hH₁,hKH,hHcut,hHead,hN⟩ := smallOddHeadCutoff_bounds hK₁₂₈
    (smallOddDegree_bounds hH').1
  have hVp : OAI.V2.Vp K ≤ 2^(k/100) := smallOddMomentOrder_le hK₁₂₈ hk
  let E := (R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/
    ((2*OAI.V2.Vp K*OAI.V2.Vp K:ℕ):ℝ))
  have hE : E ≤ 1/(2:ℝ)^(20*K) := smallOddWeylDecay hK₁₂₈ hk hR
  have htwok : 20*K ≤ 2*k :=
    hsTwenty.trans ((show s < k from hsk).le.trans (by omega))
  unfold largeConductorGrowthConstant
  apply norm_LFunction_le_of_dyadic_interval_decay χ hχ z hH₁ hKH hHead hN hq hRe hRe' him
  intro X hX D hDX
  apply norm_twistedCharacterInterval_le_dyadic_decay χ z.im E (by omega) hd₀
    (by positivity) hsK hkH hHcut hds hX hDX hE hsTwenty htwok
  intro start hstart
  have hstart' : (2:ℝ)^N ≤ start := hX.trans (by exact_mod_cast hstart)
  have hP := hBlock (Binary13.dD.jU k s) k K s H N d start ((2^s:ℕ)^3) z.im
    hk₀ hK₂₄₀ (by omega) hsK hkScale hVp hkH hHcut hds hstart' him
    (fun i hi => Binary13.dD.TE k s i (by omega)
      (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans hKpow))
    (fun i hi => Binary13.dD.RZ k s i (by omega)
      (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans hKpow))
    χ (small_odd_shiftedPostnikov_character_formula hs hsk hKpow hbudget hOdd χ hχP start)
  have hLen : (((2^s:ℕ)^3:ℕ):ℝ) = (((2^s:ℕ):ℝ)^3) := Nat.cast_pow _ _
  rw [hLen] at hP
  exact hP

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/-- In the low dyadic exponent branch, the radius used for the disk keeps
    both conductor growth and the high-height growth exponent bounded. -/
theorem small_odd_low_conductor_scales
    (H k d B : ℕ) (hH : 0 < H) (hK : 3 ≤ smallOddDegree H)
    (hk : k < smallOddDegree H ^ 8) (hd₀ : 0 < d) (hd : d ≤ H^B) :
    let r := (smallOddDegree H:ℝ)/(H:ℝ)
    0 ≤ r ∧ r ≤ 1/3 ∧ ((2^k*d:ℕ):ℝ)^r ≤ Real.exp (1+64*(B:ℝ)) ∧
      r^(3/2:ℝ)*(H:ℝ) ≤ 1 := by
  let K := smallOddDegree H
  let q := 2^k*d
  let r := (K:ℝ)/(H:ℝ)
  change 0 ≤ r ∧ r ≤ 1/3 ∧ (q:ℝ)^r ≤ Real.exp (1+64*(B:ℝ)) ∧
    r^(3/2:ℝ)*(H:ℝ) ≤ 1
  have hK₀ : 0 < K := by omega
  have hK'₀ : (0:ℝ) < K := by exact_mod_cast hK₀
  have hd'₀ : (0:ℝ) < d := by exact_mod_cast hd₀
  have hH'₀ : (0:ℝ) < H := by exact_mod_cast hH
  have hq₀ : 0 < q := Nat.mul_pos (by positivity) hd₀
  have hq'₀ : (0:ℝ) < q := by exact_mod_cast hq₀
  have hr : 0 ≤ r := div_nonneg hK'₀.le hH'₀.le
  have hp (j : ℕ) (hj : j ≤ 32) : (K:ℝ)^j ≤ (H:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right hK₀ hj).trans (smallOddDegree_bounds hH).1
  have hrOneThird : r ≤ 1/3 := by
    have hKK : (3:ℝ)*(K:ℝ) ≤ (K:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hK'₀.le
    have h3 := hKK.trans (hp 2 (by decide))
    exact (div_le_iff₀ hH'₀).mpr (by linarith only [h3])
  have hlogH : Real.log H ≤ 64*(K:ℝ) := by
    have hupper : (H:ℝ) ≤ (2*(K:ℝ))^32 := by
      exact_mod_cast (smallOddDegree_bounds hH).2.le
    have hl := Real.log_le_log hH'₀ hupper
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have hlog2K := Real.log_le_sub_one_of_pos (show (0:ℝ)<2*(K:ℝ) by positivity)
    linarith only [hl, hlog2K]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [h]
  have hlogd : Real.log d ≤ (B:ℝ)*Real.log H := by
    have h := Real.log_le_log hd'₀ (show (d:ℝ)≤(H:ℝ)^B by exact_mod_cast hd)
    rwa [Real.log_pow] at h
  have hlogq : Real.log q ≤ (K:ℝ)^8+64*(B:ℝ)*(K:ℝ) := by
    have hlogq_eq : Real.log q = (k:ℝ)*Real.log 2 + Real.log d := by
      dsimp only [q]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (by positivity) hd'₀.ne', Real.log_pow]
    have hklog : (k:ℝ)*Real.log 2 ≤ (K:ℝ)^8 := by
      calc
        _ ≤ (k:ℝ)*1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using (show (k:ℝ) ≤ (K:ℝ)^8 by exact_mod_cast hk.le)
    have hdlog := hlogd.trans (mul_le_mul_of_nonneg_left hlogH (Nat.cast_nonneg (α:=ℝ) B))
    linarith only [hlogq_eq, hklog, hdlog]
  have hKlog : (K:ℝ)*Real.log q ≤ (1+64*(B:ℝ))*(H:ℝ) := by
    calc
      _ ≤ (K:ℝ)*((K:ℝ)^8+64*(B:ℝ)*(K:ℝ)) :=
        mul_le_mul_of_nonneg_left hlogq hK'₀.le
      _ = (K:ℝ)^9+(64*(B:ℝ))*(K:ℝ)^2 := by ring
      _ ≤ (H:ℝ)+(64*(B:ℝ))*(H:ℝ) := by
        exact add_le_add (hp 9 (by decide)) (mul_le_mul_of_nonneg_left (hp 2 (by decide)) (by positivity))
      _ = _ := by ring
  have hQr : (q:ℝ)^r ≤ Real.exp (1+64*(B:ℝ)) := by
    rw [Real.rpow_def_of_pos hq'₀]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hH'₀).mpr hKlog
    convert h using 1
    dsimp only [r]
    ring
  have hr3 : r^3 ≤ (1/(H:ℝ))^2 := by
    dsimp only [r]
    rw [div_pow, div_pow, one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ (H:ℝ)*(H:ℝ)^2 := mul_le_mul_of_nonneg_right (hp 3 (by decide)) (by positivity)
      _ = _ := by ring
  have hRE : r^(3/2:ℝ) ≤ 1/(H:ℝ) := by
    calc
      _ = (r^3)^(1/2:ℝ) := by rw [← Real.rpow_natCast_mul hr]; congr 1; norm_num
      _ ≤ ((1/(H:ℝ))^2)^(1/2:ℝ) := Real.rpow_le_rpow (by positivity) hr3 (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  exact ⟨hr,hrOneThird,hQr,(le_div_iff₀ hH'₀).mp hRE⟩

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset
open scoped BigOperators

theorem norm_dirichlet_truncation_le_harmonic
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) {r : ℝ} {z : ℂ}
    (hr : 0 ≤ r) (hσ : 1-r ≤ z.re) :
    ‖∑ n∈Icc 1 M, χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤ (M:ℝ)^r*(1+Real.log (M:ℝ)) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n∈Icc 1 M, (M:ℝ)^r*(n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn₁ : 1 ≤ n := (mem_Icc.mp hn).1
      have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn₁
      have hn₀ : 0 < n := hn₁
      have hnR₀ : (0:ℝ) < n := zero_lt_one.trans_le hnR
      have hnM : (n:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hn).2
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn₀, Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-z.re) :=
          mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _)
        _ ≤ (n:ℝ)^(r+(-1)) := Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hσ])
        _ = (n:ℝ)^r*(n:ℝ)⁻¹ := by rw [Real.rpow_add hnR₀, Real.rpow_neg_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnR₀.le hnM hr) (by positivity)
    _ = (M:ℝ)^r * (harmonic M:ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)

/-- For bounded height, the truncation at (q^2) has a logarithmic head
    and a bounded remainder. The premise is the explicit estimate of
    `Binary13.Bc.Ostmann.Dirichlet.RU` at this cutoff. -/
theorem norm_low_height_le_of_truncation_remainder
    {q : ℕ} (χ : DirichletCharacter ℂ q) {r T : ℝ} {z w : ℂ}
    (hq : 0 < q) (hr : 0 ≤ r) (hσ : 1-r ≤ z.re)
    (hσ₁ : (1:ℝ)/2 ≤ z.re) (hσ₂ : z.re ≤ 2) (him : |z.im| ≤ T)
    (hR : ‖w - ∑ n∈Icc 1 (q^2), χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤
        (q:ℝ)*(1+‖z‖/z.re)*((q^2:ℕ):ℝ)^(-z.re)) :
    ‖w‖ ≤ ((q:ℝ)^2)^r*(1+2*Real.log (q:ℝ))+(5+2*T) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hT : 0 ≤ T := (abs_nonneg _).trans him
  have hσ₀ : 0 < z.re := (by norm_num : (0:ℝ)<1/2).trans_le hσ₁
  have hnorm : ‖z‖ ≤ 2+T := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hσ₀.le] at h
    linarith only [h, hσ₂, him]
  have hterm : 1+‖z‖/z.re ≤ 5+2*T := by
    have hd : ‖z‖/z.re ≤ 2*‖z‖ := calc
      _ ≤ ‖z‖/(1/2:ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hσ₁
      _ = _ := by ring
    linarith only [hd, hnorm]
  have hpow : ((q^2:ℕ):ℝ)^(-z.re) ≤ (q:ℝ)⁻¹ := by
    have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q from hq)
    have hbase : (1:ℝ) ≤ ((q^2:ℕ):ℝ) := by rw [Nat.cast_pow]; exact one_le_pow₀ hq₁
    calc
      _ ≤ ((q^2:ℕ):ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg hσ₁)
      _ = (q:ℝ)^(-1:ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul hqR.le]
        congr 1
        norm_num
      _ = _ := Real.rpow_neg_one _
  have htail : ‖w - ∑ n∈Icc 1 (q^2), χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤ 5+2*T := by
    refine hR.trans ?_
    calc
      _ ≤ (q:ℝ)*(5+2*T)*(q:ℝ)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hterm hqR.le) hpow (by positivity) (by positivity)
      _ = _ := by field_simp
  have hhead := norm_dirichlet_truncation_le_harmonic χ (q^2) hr hσ
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hhead
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add htail hhead).trans_eq (add_comm _ _))

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/-- For the low dyadic exponent, the conductor loss remains bounded on
    the disk strip. Large height uses the Hurwitz zeta estimate, and
    bounded height uses the truncation at `q^2`. -/
theorem norm_LFunction_le_small_dyadic_part_conductor (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H k d : ℕ, 0 < H → 3 ≤ smallOddDegree H →
      k < smallOddDegree H ^ 8 → 0 < d → d ≤ H^B → 2^k*d ≤ 2^H →
      ∀ [NeZero (2^k*d)] (χ : DirichletCharacter ℂ (2^k*d)), χ ≠ 1 →
        ∀ z : ℂ, 1-(smallOddDegree H:ℝ)/(H:ℝ) ≤ z.re →
          z.re ≤ 2 → |z.im| ≤ (2:ℝ)^H →
          ‖χ.LFunction z‖ ≤ C*(H:ℝ)^7 := by
  obtain ⟨A,hA,hHC⟩ := AG.aHC
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  let eB := Real.exp (1+64*(B:ℝ))
  let C₁ := eB*(A*(2:ℝ)^7*Real.exp (10^9)+2)
  let C₂ := 3*eB^2+5+2*Real.exp 100
  have hC₁ : 0 < C₁ := by unfold C₁ eB; positivity
  have hC₂ : 0 < C₂ := by unfold C₂ eB; positivity
  refine ⟨C₁+C₂,add_pos hC₁ hC₂,?_⟩
  intro H k d hH hK hk hd₀ hd hq inst χ hχ z hre hre' him
  let K := smallOddDegree H
  let r := (K:ℝ)/(H:ℝ)
  let q := 2^k*d
  have hq₀ : 0 < q := Nat.mul_pos (by positivity) hd₀
  have hqR₀ : (0:ℝ) < q := by exact_mod_cast hq₀
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1≤H from hH)
  have hHpow : (H:ℝ) ≤ (H:ℝ)^7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show (1:ℕ)≤7 by decide)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [h]
  have hqR : (q:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast hq
  have hlogq : Real.log q ≤ H := by
    have h := Real.log_le_log hqR₀ hqR
    rw [Real.log_pow] at h
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α:=ℝ) H))
  obtain ⟨hr₀,hr₁,hQr,hrH⟩ := small_odd_low_conductor_scales H k d B hH hK hk hd₀ hd
  have hσ : 1-r ≤ z.re := hre
  by_cases hhi : Real.exp 100 ≤ |z.im|
  · let L := Real.log |z.im|
    have him₀ : 0 < |z.im| := (Real.exp_pos _).trans_le hhi
    have hL₁ : 100 ≤ L := by
      have h := Real.log_le_log (Real.exp_pos 100) hhi
      rwa [Real.log_exp] at h
    have hLH : L ≤ H := by
      have h := Real.log_le_log him₀ him
      rw [Real.log_pow] at h
      exact h.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α:=ℝ) H))
    have hLexp : |z.im| = Real.exp L := (Real.exp_log him₀).symm
    have hh := hHC L hL₁ q χ z r hr₀ hr₁ hσ hre' hLexp
    have hExp : Real.exp ((10^9:ℝ)*r^(3/2:ℝ)*L) ≤ Real.exp (10^9) := by
      apply Real.exp_le_exp.mpr
      have hrL : r^(3/2:ℝ)*L ≤ 1 :=
        (mul_le_mul_of_nonneg_left hLH (Real.rpow_nonneg hr₀ _)).trans hrH
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hrL
    have hLpow : (L+1)^7 ≤ (2*(H:ℝ))^7 :=
      pow_le_pow_left₀ (by linarith only [hL₁]) (by linarith only [hLH,hH₁]) _
    have hleft : A*(L+1)^7*Real.exp ((10^9:ℝ)*r^(3/2:ℝ)*L) ≤
        (A*(2:ℝ)^7*Real.exp (10^9))*(H:ℝ)^7 := by
      calc
        _ ≤ A*(2*(H:ℝ))^7*Real.exp (10^9) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLpow hA₀) hExp
            (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [mul_pow]; ring
    have hright : 1+Real.log (q:ℝ) ≤ 2*(H:ℝ)^7 :=
      (show 1+Real.log (q:ℝ) ≤ 2*(H:ℝ) by linarith only [hH₁,hlogq]).trans
        (mul_le_mul_of_nonneg_left hHpow (by norm_num))
    calc
      _ ≤ (q:ℝ)^r*(A*(L+1)^7*Real.exp ((10^9:ℝ)*r^(3/2:ℝ)*L)+1+Real.log (q:ℝ)) := hh
      _ ≤ (q:ℝ)^r*((A*(2:ℝ)^7*Real.exp (10^9)+2)*(H:ℝ)^7) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hqR₀.le _)
        calc
          _ = _ + (1+Real.log (q:ℝ)) := by ring
          _ ≤ _ := (add_le_add hleft hright).trans_eq (by ring)
      _ ≤ C₁*(H:ℝ)^7 := by
        rw [show C₁*(H:ℝ)^7 = eB*((A*(2:ℝ)^7*Real.exp (10^9)+2)*(H:ℝ)^7) by
          dsimp only [C₁]; ring]
        exact mul_le_mul_of_nonneg_right hQr (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (by positivity)
  · have him' : |z.im| ≤ Real.exp 100 := (lt_of_not_ge hhi).le
    have hσ₁ : (1:ℝ)/2 ≤ z.re := by linarith only [hσ,hr₁]
    have hσ₀ : 0 < z.re := (by norm_num : (0:ℝ)<1/2).trans_le hσ₁
    have hRU := Binary13.Bc.Ostmann.Dirichlet.RU χ hχ hσ₀
      (show 1≤q^2 from Nat.one_le_pow 2 q (by omega))
    have hSmall := norm_low_height_le_of_truncation_remainder χ hq₀ hr₀ hσ hσ₁ hre' him'
      (by simpa only [Binary13.Bc.Ostmann.Dirichlet.vZ] using hRU)
    have hQ : ((q:ℝ)^2)^r ≤ eB^2 := by
      calc
        _ = (q:ℝ)^((2:ℝ)*r) := (Real.rpow_natCast_mul hqR₀.le 2 r).symm
        _ = ((q:ℝ)^r)^2 := by
          simpa only [Nat.cast_ofNat, mul_comm (2:ℝ) r] using
            Real.rpow_mul_natCast hqR₀.le r 2
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hqR₀.le _) hQr _
    have hsum : 1+2*Real.log (q:ℝ) ≤ 3*(H:ℝ) := by linarith only [hlogq,hH₁]
    calc
      _ ≤ _ := hSmall
      _ ≤ eB^2*(3*(H:ℝ))+(5+2*Real.exp 100) := by
        apply add_le_add _ le_rfl
        calc
          _ ≤ ((q:ℝ)^2)^r*(3*(H:ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by positivity) _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ ≤ eB^2*(3*(H:ℝ))+(5+2*Real.exp 100)*(H:ℝ) := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hH₁)
      _ = C₂*(H:ℝ) := by dsimp only [C₂]; ring
      _ ≤ C₂*(H:ℝ)^7 := mul_le_mul_of_nonneg_left hHpow hC₂.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (by positivity)

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/-- A uniform primitive-character bound on the small-odd-part strip. -/
theorem norm_LFunction_le_small_odd_primitive (B : ℕ) :
    ∃ H₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H q : ℕ, H₀ ≤ H → q ≤ 2^H →
      ordCompl[2] q ≤ H^B →
      ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ z : ℂ, 1-(smallOddDegree H:ℝ)/(H:ℝ) ≤ z.re →
          z.re ≤ 2 → |z.im| ≤ (2:ℝ)^H → ‖χ.LFunction z‖ ≤ C*(H:ℝ)^7 := by
  obtain ⟨Hlarge,Clarge,hClarge,hLarge⟩ := norm_LFunction_le_large_small_odd_conductor B
  obtain ⟨Csmall,hCsmall,hSmall⟩ := norm_LFunction_le_small_dyadic_part_conductor B
  let Hbasic : ℕ := 2^(32*2)
  refine ⟨max Hlarge Hbasic,Clarge+Csmall,add_pos hClarge hCsmall,?_⟩
  intro H q hH hq hd inst χ hχP hχ z hRe hRe' hIm
  have hlargeH : Hlarge ≤ H := (le_max_left Hlarge Hbasic).trans hH
  have hbasicH : Hbasic ≤ H := (le_max_right Hlarge Hbasic).trans hH
  have hHbasic : 0 < Hbasic := Nat.pow_pos (by decide : 0 < (2:ℕ))
  have hH₀ : 0 < H := hHbasic.trans_le hbasicH
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1≤H from hH₀)
  have hK : 3 ≤ smallOddDegree H :=
    (by decide : 3 ≤ (2:ℕ)^2).trans (smallOddDegree_ge (J := 2) hbasicH)
  obtain ⟨k,d,hOdd,hqd⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne q)
  subst q
  rw [Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hOdd.not_two_dvd_nat] at hd
  by_cases hk : smallOddDegree H ^ 8 ≤ k
  · have h := hLarge H k d hlargeH hOdd hd hk hq χ hχP hχ z hRe hRe' hIm
    have hHpow : (H:ℝ) ≤ (H:ℝ)^7 := by
      simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show (1:ℕ)≤7 by decide)
    calc
      _ ≤ Clarge*(H:ℝ) := h
      _ ≤ Clarge*(H:ℝ)^7 := mul_le_mul_of_nonneg_left hHpow hClarge.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCsmall.le) (by positivity)
  · have h := hSmall H k d hH₀ hK (lt_of_not_ge hk) hOdd.pos hd hq χ hχ z hRe hRe' hIm
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hClarge.le) (by positivity))

end PacketSmallRadical

end

section

namespace PacketSmallOddResidual

open Filter
open PacketCanonicalDiscrepancy (cutoff)
open PacketResidualPrincipal (poleOddPart poleLog poleCutoff_le)
open PacketSmallRadical
open scoped Topology

theorem eventually_primitive_growth (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      growthOnLowStrip n B 7 C (fun _ χ => χ.IsPrimitive) := by
  obtain ⟨H₀,C,hC,hGrowth⟩ := norm_LFunction_le_small_odd_primitive B
  refine ⟨C,hC,?_⟩
  have hEventually := (tendsto_atTop.1 smallOddHeight_tendsto) (H₀ : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),hEventually] with n hn hH
  have hH₀ : H₀ ≤ smallOddHeight n := by exact_mod_cast hH
  intro q _ hq hOdd χ hχ hPrim s hlo hhi him
  have hqN : q ≤ n := hq.trans (poleCutoff_le n (by omega))
  have hU : poleLog n ≤ smallOddHeight n := by
    change Nat.log 2 (n+2) ≤ 8*Nat.log 2 (n+2)
    omega
  have hOddH : ordCompl[2] q ≤ smallOddHeight n ^ B :=
    hOdd.trans (Nat.pow_le_pow_left hU B)
  have hImH : (4*(n : ℝ)) ≤ (2 : ℝ)^(smallOddHeight n) := by
    have hNat : 4*n ≤ 2^(smallOddHeight n) :=
      (show 4*n ≤ 4*n+2 by omega).trans (smallOddHeight_covers_strip hn)
    exact_mod_cast hNat
  exact hGrowth (smallOddHeight n) q hH₀ (smallOddModulus_le_height hn hqN) hOddH
    χ hPrim hχ s hlo hhi (him.trans hImH)

end PacketSmallOddResidual

end

section

/-!
# The near-one strip for primitive principal and quadratic characters

The Vinogradov–Korobov comparison is adapted from the Apache-2.0 module
`Conjectures.Goldbach.BeaumontOneSidedHoleCluster` (#3797,
`8bfe19108d545d9845e3d60d950fbfdecd038435`).
The underlying Vinogradov–Korobov estimates are imported through
`Conjectures.Goldbach.DyadicCellShortPrimeFloor` (#3746).
For bounded-height nonprincipal characters the proof applies the
line lower bound and derivative estimate from
`Conjectures.Goldbach.EstermannAlmostAllPolylog` (#3615).
-/

namespace PacketSmallOddPrincipalQuadratic

open Complex DirichletCharacter Filter
open scoped Topology

/-- The numerical VK width dominates every prescribed logarithmic saving,
uniformly over any fixed polylogarithmic conductor range. -/
theorem vk_width_polylog (A K : ℕ) (c : ℝ) (hc : 0<c) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X → ∀ q H : ℝ,
      1≤q → q≤(Real.log X)^K → 1≤H → H≤4*Real.log X →
      V1l.V2j A X≤c*H^(-(2/3:ℝ))/(1+Real.log q+Real.log H) := by
  have hk : 0<(K:ℝ)+1 := by positivity
  obtain ⟨X₀,hcut⟩ := Vjs.V1vq A (c/((K:ℝ)+1)) (div_pos hc hk)
  have hLcut := Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)
  have he : ∀ᶠ X : ℝ in atTop, ∀ q H : ℝ,
      1≤q → q≤(Real.log X)^K → 1≤H → H≤4*Real.log X →
      V1l.V2j A X≤c*H^(-(2/3:ℝ))/(1+Real.log q+Real.log H) := by
    filter_upwards [eventually_ge_atTop X₀,hLcut] with X hX hL
    intro q H hq hqL hH hHL
    let L := Real.log X
    have hL' : 1≤L := hL
    have hLp : 0<L := zero_lt_one.trans_le hL'
    have hLold : L≤2*L^24 := by
      have hp : 1≤L^23 := one_le_pow₀ hL'
      have hm := mul_le_mul_of_nonneg_left hp hLp.le
      nlinarith only [hm,hLp,show L*L^23=L^24 by ring]
    have hb := hcut X hX L H hL' hLold hH hHL
    have hlogq : Real.log q≤(K:ℝ)*Real.log L := by
      calc
        _ ≤ Real.log (L^K) := Real.log_le_log (by linarith) hqL
        _ = _ := by rw [Real.log_pow]
    have hlogL : 0≤Real.log L := Real.log_nonneg hL'
    have hlogH : 0≤Real.log H := Real.log_nonneg hH
    have hden : 1+Real.log q+Real.log H ≤
        ((K:ℝ)+1)*(1+Real.log L+Real.log H) := by
      nlinarith [show 0≤(K:ℝ) by positivity,
        mul_nonneg (show 0≤(K:ℝ) by positivity) hlogH]
    have hdq : 0<1+Real.log q+Real.log H := by
      linarith [Real.log_nonneg hq]
    have hdL : 0<1+Real.log L+Real.log H := by linarith
    apply hb.trans
    rw [show (c/((K:ℝ)+1))*H^(-(2/3:ℝ))/(1+Real.log L+Real.log H) =
        c*H^(-(2/3:ℝ))/(((K:ℝ)+1)*(1+Real.log L+Real.log H)) by
      field_simp]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)) hdq hden
  exact eventually_atTop.mp he

/-- Actual high character zeros are uniformly outside any fixed
logarithmic-saving strip when the modulus is at most `log(X)^K`. -/
theorem actual_high_zero_gap_polylog (A K : ℕ) :
    ∃ T₀ : ℝ, 0<T₀ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X →
      ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log X)^K →
      ∀ (χ : DirichletCharacter ℂ q) (z : ℂ),
        T₀≤|z.im| → |z.im|≤X^2 → z.re<1 →
        DirichletCharacter.LFunction χ z=0 → z.re≤1-V1l.V2j A X := by
  obtain ⟨c,C,T₀,hc,hC,hT₀,hstrip⟩ := OAI.Vg.V1bc
  obtain ⟨X₀,hcut⟩ := vk_width_polylog A K c hc
  refine ⟨T₀,hT₀,max X₀ 2,?_⟩
  intro X hX q _ hq χ z ht htX hβ hz
  have hXX : X₀≤X := (le_max_left _ _).trans hX
  have hX2 : 2≤X := (le_max_right _ _).trans hX
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  obtain ⟨hH,hHX⟩ := Vjs.V1w7 X z.im hX2 htX
  change 1≤OAI.Vg.V96 (2*z.im) at hH
  change OAI.Vg.V96 (2*z.im)≤4*Real.log X at hHX
  have hgap := hcut X hXX (q:ℝ) (OAI.Vg.V96 (2*z.im)) hq1 hq hH hHX
  change V1l.V2j A X≤c*OAI.Vg.V36 (2*z.im)/OAI.Vg.Vcw q (2*z.im) at hgap
  by_contra hb
  have hnear : 1-V1l.V2j A X<z.re := lt_of_not_ge hb
  have hupper : z.re≤1+OAI.Vg.V36 (2*z.im)/16 := by
    have hr : 0≤OAI.Vg.V36 (2*z.im) :=
      Real.rpow_nonneg (by linarith : 0≤OAI.Vg.V96 (2*z.im)) _
    linarith
  have hn := (hstrip q χ z.im z.re ht (by linarith) hupper).1
  have he : (z.re:ℂ)+I*(z.im:ℂ)=z := by apply Complex.ext <;> simp
  rw [he] at hn
  exact hn hz

private theorem regularized_zero_data {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : Goldbach.regularizedL χ z = 0) :
    z.re < 1 ∧ χ.LFunction z = 0 := by
  have hz1 : z ≠ 1 := by
    rintro rfl
    exact Goldbach.regularizedL_ne_zero_at_one χ hz
  have hL : χ.LFunction z = 0 := by
    classical
    by_cases hχ : χ = 1
    · subst χ
      have hw : LFunctionTrivChar₁ q z = 0 := by
        simpa only [Goldbach.regularizedL, ite_true] using hz
      rw [LFunctionTrivChar₁, Function.update_of_ne hz1, mul_eq_zero] at hw
      exact hw.resolve_left (sub_ne_zero.mpr hz1)
    · simpa only [Goldbach.regularizedL, ite_eq_right hχ] using hz
  exact ⟨lt_of_not_ge fun h => LFunction_ne_zero_of_one_le_re χ (Or.inr hz1) h hL, hL⟩

private theorem bounded_principal_zero_free (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ℂ, |z.im| ≤ T → 1 - δ < z.re →
      Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) z ≠ 0 := by
  classical
  let zeros := GoldbachTwistedMellin.exceptionalZeros (1 : DirichletCharacter ℂ 1) T
  let gaps : Finset ℝ := insert (1/2) (zeros.image fun z => 1 - z.re)
  have hgaps : gaps.Nonempty := Finset.insert_nonempty _ _
  let δ := gaps.min' hgaps
  have hδle : δ ≤ 1/2 :=
    Finset.min'_le gaps (1/2) (by simp [gaps])
  have hδpos : 0 < δ := by
    have hδmem : δ ∈ gaps := Finset.min'_mem gaps hgaps
    rcases Finset.mem_insert.mp hδmem with he | he
    · rw [he]
      norm_num
    · obtain ⟨w, hw, hgap⟩ := Finset.mem_image.mp he
      have hwZero := ((GoldbachTwistedMellin.mem_exceptionalZeros
        (1 : DirichletCharacter ℂ 1) T w).mp hw).2.2
      rw [← hgap]
      exact sub_pos.mpr (regularized_zero_data _ hwZero).1
  refine ⟨δ, hδpos, hδle.trans (by norm_num), ?_⟩
  intro z hzT hzRe hz
  have hzMem : z ∈ zeros :=
    (GoldbachTwistedMellin.mem_exceptionalZeros (1 : DirichletCharacter ℂ 1) T z).mpr
      ⟨by linarith only [hδle, hzRe], hzT, hz⟩
  have hzGap : 1 - z.re ∈ gaps :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hzMem, rfl⟩)
  have hmin : δ ≤ 1 - z.re := Finset.min'_le gaps _ hzGap
  linarith only [hmin, hzRe]

/-- Siegel's line bound and a uniform derivative bound give a lower bound
for the distance of a bounded-height zero to the line `re = 1`. -/
private theorem bounded_nonprincipal_zero_gap {ε T : ℝ}
    (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2) (hT : 0 ≤ T) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ z : ℂ, |z.im| ≤ T → 1 - ε / 2 ≤ z.re → z.re < 1 → χ.LFunction z = 0 →
          c ≤ D * (1 - z.re) * (((q : ℝ) + 2) * (T + 4))^(3 * ε) := by
  obtain ⟨c, hc, hLine⟩ := OAI.LargePrimeGaps.nonprincipal_line_lower hε (by linarith)
  obtain ⟨D, hD, hDeriv⟩ := OAI.LargePrimeGaps.LFunction_deriv_norm_small_power hε hε₂
  refine ⟨c, D, hc, hD, ?_⟩
  intro q _ χ hPrim hχ z hzT hzLeft hzRight hz
  let w : ℂ := 1 + I * (z.im : ℂ)
  let W : ℝ := ((q : ℝ) + 2) * (T + 4)
  have hW : 0 < W := by dsimp [W]; positivity
  have hRe : w.re = 1 := by simp [w, Complex.mul_re]
  have hwNorm : ‖w‖ ≤ 1 + |z.im| := by
    simpa only [w, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] using (norm_add_le (1 : ℂ) (I * (z.im : ℂ)))
  have hDist : ‖w - z‖ = 1 - z.re := by
    have he : w - z = ((1 - z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hzRight.le)]
  have hzBall : z ∈ Metric.closedBall w (ε / 2) := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hDist]
    linarith only [hzLeft]
  have hwBall : w ∈ Metric.closedBall w (ε / 2) :=
    Metric.mem_closedBall_self (by positivity)
  have hDerivBall (s : ℂ) (hs : s ∈ Metric.closedBall w (ε / 2)) :
      ‖deriv χ.LFunction s‖ ≤ D * W^(2 * ε) := by
    have hsDist : ‖s - w‖ ≤ ε / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
    have hsRe : 1 - ε / 2 ≤ s.re := by
      have hh := (neg_le_abs (s - w).re).trans (Complex.abs_re_le_norm (s - w))
      rw [Complex.sub_re, hRe] at hh
      linarith only [hsDist, hh]
    have hsNorm : ‖s‖ + 2 ≤ T + 4 := by
      have hh : ‖s‖ ≤ ‖s - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (s - w) w
      linarith only [hh, hsDist, hwNorm, hzT, hε₂]
    apply (hDeriv q χ hχ s hsRe).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact mul_le_mul_of_nonneg_left hsNorm (by positivity)
  have hUpper : ‖χ.LFunction w‖ ≤ D * W^(2 * ε) * (1 - z.re) := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := χ.LFunction)
      (fun s _ => differentiable_LFunction hχ s) hDerivBall
      (convex_closedBall w (ε / 2)) hzBall hwBall
    simpa only [hz, sub_zero, hDist] using hh
  have hBase : ((q : ℝ) + 2) * (|z.im| + 2) ≤ W :=
    mul_le_mul_of_nonneg_left (by linarith only [hzT]) (by positivity)
  have hLower : c * W^(-ε) ≤ ‖χ.LFunction w‖ := by
    apply le_trans _ (hLine q χ hPrim hχ z.im)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hBase (neg_nonpos.mpr hε.le)) hc.le
  calc
    c = (c * W^(-ε)) * W^ε := by
      rw [mul_assoc, ← Real.rpow_add hW, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (D * W^(2 * ε) * (1 - z.re)) * W^ε :=
      mul_le_mul_of_nonneg_right (hLower.trans hUpper) (Real.rpow_nonneg hW.le _)
    _ = D * (1 - z.re) * (W^(2 * ε) * W^ε) := by ring
    _ = _ := by rw [← Real.rpow_add hW, show 2 * ε + ε = 3 * ε by ring]

private theorem shortHeight_le_sq {n q : ℕ} [NeZero q] (hn : 32 ≤ n) :
    PacketCorrectionPartition.shortHeight n (PacketCanonicalDiscrepancy.cutoff n) q ≤
      (n : ℝ)^2 := by
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hCut : (PacketCanonicalDiscrepancy.cutoff n : ℝ) ≤ (n : ℝ)^(2/5 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hnPos.le _)
  unfold PacketCorrectionPartition.shortHeight
  calc
    _ ≤ 32 * (n : ℝ)^(1/100 : ℝ) * (PacketCanonicalDiscrepancy.cutoff n : ℝ) :=
      div_le_self (by positivity) hq
    _ ≤ 32 * (n : ℝ)^(1/100 : ℝ) * (n : ℝ)^(2/5 : ℝ) :=
      mul_le_mul_of_nonneg_left hCut (by positivity)
    _ = 32 * (n : ℝ)^(1/100 + 2/5 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnPos]
    _ ≤ 32 * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : (1 : ℝ) ≤ n) (by norm_num : (1/100 + 2/5 : ℝ) ≤ 1)
    _ ≤ (n : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hnR hnPos.le

private theorem realGap_eq_vK (n : ℕ) :
    PacketCorrectionPartition.realGap n = V1l.V2j 986 (n : ℝ) := by
  norm_num [PacketCorrectionPartition.realGap, V1l.V2j]

private theorem log_natCast_tendsto :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem realGap_tendsto :
    Tendsto PacketCorrectionPartition.realGap atTop (𝓝 0) := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    log_natCast_tendsto).const_mul (3000 : ℝ)
  simp only [mul_zero] at ht
  convert ht using 1
  ext n
  simp only [Function.comp_def, id_eq, PacketCorrectionPartition.realGap, mul_div_assoc]

private theorem realGap_mul_sqrt_lt_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, PacketCorrectionPartition.realGap n *
      (Real.log (n : ℝ))^(1/2 : ℝ) < a := by
  have hR := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
  have ht := (hR.comp log_natCast_tendsto).const_mul (3000 : ℝ)
  simp only [mul_zero] at ht
  have hSmall : ∀ᶠ n : ℕ in atTop, 3000 *
      (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ))^(1/2 : ℝ)) < a := by
    have hh := ht.eventually (gt_mem_nhds ha)
    simpa only [Function.comp_def, Set.mem_Iio] using hh
  filter_upwards [hSmall, log_natCast_tendsto.eventually_ge_atTop (1 : ℝ)] with n hS hL
  let L := Real.log (n : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLp : 0 < L^(1/2 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hp : (L^(1/2 : ℝ))^2 = L := by
    rw [← Real.rpow_mul_natCast hLpos.le]
    norm_num
  calc
    _ = (3000 * Real.log L / (L^(1/2 : ℝ))^2) * L^(1/2 : ℝ) := by
      rw [hp]
      rfl
    _ = 3000 * (Real.log L / L^(1/2 : ℝ)) := by
      field_simp
    _ < a := hS

/-- Primitive conductors of polylogarithmic size have no regularized
zeros in the near window used by the correction partition. -/
theorem eventually_polylog_no_near_zero (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log (n : ℝ))^M →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ z : ℂ,
        PacketCorrectionPartition.near n (PacketCanonicalDiscrepancy.cutoff n) q z →
        Goldbach.regularizedL χ z ≠ 0 := by
  obtain ⟨T, hT, X₀, hHigh⟩ := actual_high_zero_gap_polylog 986 M
  obtain ⟨δ, hδ, _, hPrincipal⟩ := bounded_principal_zero_free T
  let ε : ℝ := 1 / (6 * ((M : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₂ : ε ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 6 * ((M : ℝ) + 1))).2
    nlinarith only [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨c, D, hc, hD, hLow⟩ := bounded_nonprincipal_zero_gap hε hε₂ hT.le
  let C : ℝ := 3 * (T + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  have hScale : 0 < D * C^(3 * ε) := by positivity
  have hExponent : (M : ℝ) * (3 * ε) ≤ (1/2 : ℝ) := by
    calc
      _ = ((M : ℝ) * 3) / (6 * ((M : ℝ) + 1)) := by dsimp [ε]; ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by nlinarith only [Nat.cast_nonneg (α := ℝ) M])
  have hEventuallyX := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop X₀
  have hEventuallyL := log_natCast_tendsto.eventually_ge_atTop (1 : ℝ)
  have hEventuallyδ := realGap_tendsto.eventually (gt_mem_nhds hδ)
  have hEventuallyε := realGap_tendsto.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
  have hEventuallyScale := realGap_mul_sqrt_lt_eventually (div_pos hc hScale)
  filter_upwards [eventually_ge_atTop (32 : ℕ), hEventuallyX, hEventuallyL,
    hEventuallyδ, hEventuallyε, hEventuallyScale]
    with n hn hX hL hGapδ hGapε hGapScale
  intro q _ hq χ hPrim z hNear hz
  obtain ⟨hzre, hzL⟩ := regularized_zero_data χ hz
  have hNearRe := hNear.2
  by_cases hzT : T ≤ |z.im|
  · have hUpper : |z.im| ≤ (n : ℝ)^2 := hNear.1.le.trans (shortHeight_le_sq hn)
    have hContr := hHigh (n : ℝ) hX q hq χ z hzT hUpper hzre hzL
    rw [← realGap_eq_vK n] at hContr
    exact (not_le_of_gt hNearRe) hContr
  have hzT' : |z.im| ≤ T := (lt_of_not_ge hzT).le
  by_cases hχ : χ = 1
  · subst χ
    have hqOne : q = 1 :=
      ((DirichletCharacter.isPrimitive_def _).mp hPrim).symm.trans
        DirichletCharacter.conductor_one
    subst q
    change PacketCorrectionPartition.realGap n < δ at hGapδ
    exact hPrincipal z hzT' (by linarith only [hNearRe, hGapδ]) hz
  let L := Real.log (n : ℝ)
  let W : ℝ := ((q : ℝ) + 2) * (T + 4)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hNearGap : 1 - z.re ≤ PacketCorrectionPartition.realGap n := by
    linarith only [hNearRe]
  have hGapNonneg : 0 ≤ PacketCorrectionPartition.realGap n :=
    (sub_nonneg.mpr hzre.le).trans hNearGap
  have hzLeft : 1 - ε / 2 ≤ z.re := by
    change PacketCorrectionPartition.realGap n < ε / 2 at hGapε
    linarith only [hNearGap, hGapε]
  have hBase : W ≤ C * L^M := by
    have hh : (q : ℝ) + 2 ≤ 3 * L^M := by
      have hp : 1 ≤ L^M := one_le_pow₀ hL
      linarith only [hq, hp]
    calc
      W ≤ (3 * L^M) * (T + 4) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = C * L^M := by dsimp [C]; ring
  have hPow : W^(3 * ε) ≤ C^(3 * ε) * L^(1/2 : ℝ) := calc
    _ ≤ (C * L^M)^(3 * ε) := Real.rpow_le_rpow hW hBase (by positivity)
    _ = C^(3 * ε) * L^((M : ℝ) * (3 * ε)) := by
      rw [Real.mul_rpow hC.le (pow_nonneg hLpos.le _), Real.rpow_natCast_mul hLpos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL hExponent) (Real.rpow_nonneg hC.le _)
  have hLower := hLow q χ hPrim hχ z hzT' hzLeft hzre hzL
  have hContr : c < c := calc
    c ≤ D * (1 - z.re) * W^(3 * ε) := hLower
    _ ≤ D * PacketCorrectionPartition.realGap n * (C^(3 * ε) * L^(1/2 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hNearGap hD.le) hPow
        (Real.rpow_nonneg hW _) (mul_nonneg hD.le hGapNonneg)
    _ = (PacketCorrectionPartition.realGap n * L^(1/2 : ℝ)) * (D * C^(3 * ε)) := by ring
    _ < c := (lt_div_iff₀ hScale).mp hGapScale
  exact (lt_irrefl c) hContr

private theorem quadratic_level_le_eight_oddPart {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hPrim : χ.IsPrimitive) (hχ : χ^2 = 1) :
    q ≤ 8 * PacketResidualPrincipal.poleOddPart q := by
  let k := q.factorization 2
  let d := PacketResidualPrincipal.poleOddPart q
  have hd : 0 < d := Nat.ordCompl_pos 2 (NeZero.ne q)
  have hq : 2^k * d = q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hTransport (m : ℕ) (hm : m = q) :
      ∃ ψ : DirichletCharacter ℂ m, ψ.IsPrimitive ∧ ψ.IsQuadratic := by
    subst m
    exact ⟨χ, hPrim, MulChar.isQuadratic_iff_sq_eq_one.mpr hχ⟩
  obtain ⟨ψ, hψp, hψq⟩ := hTransport _ hq
  calc
    q = 2^k * d := hq.symm
    _ ≤ 8 * d := Binary13.dD.au4 k d hd ψ hψp hψq

/-- The principal and quadratic cases of the exact near-zero obstruction
for denominators with small odd part. -/
theorem eventually_principal_or_quadratic_no_near_zero (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
      q ≤ PacketCanonicalDiscrepancy.cutoff n →
      PacketResidualPrincipal.poleOddPart q ≤ PacketResidualPrincipal.poleLog n^B →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (χ = 1 ∨ χ^2 = 1) →
      ∀ z : ℂ, PacketCorrectionPartition.near n (PacketCanonicalDiscrepancy.cutoff n) q z →
        Goldbach.regularizedL χ z ≠ 0 := by
  let C : ℝ := 16 / Real.log 2
  have hEventually := log_natCast_tendsto.eventually_ge_atTop (8 * C^B)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hEventually,
    eventually_polylog_no_near_zero (B + 1)] with n hn hBound hFree
  intro q _ _ hOdd χ hPrim hChar z hNear
  have hχ : χ^2 = 1 := hChar.elim (fun h => by simp [h]) id
  have hLevel := quadratic_level_le_eight_oddPart χ hPrim hχ
  let L := Real.log (n : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hPoleHeight : (PacketResidualPrincipal.poleLog n : ℝ) ≤ (PacketSmallRadical.smallOddHeight n : ℝ) := by
    unfold PacketResidualPrincipal.poleLog PacketSmallRadical.smallOddHeight
    exact_mod_cast (show Nat.log 2 (n + 2) ≤ 8 * Nat.log 2 (n + 2) by omega)
  have hPole : (PacketResidualPrincipal.poleLog n : ℝ) ≤ C * L :=
    hPoleHeight.trans (PacketSmallRadical.smallOddHeight_log_bounds hn).2
  have hOdd' : (PacketResidualPrincipal.poleOddPart q : ℝ) ≤ (PacketResidualPrincipal.poleLog n : ℝ)^B := by
    exact_mod_cast hOdd
  have hq : (q : ℝ) ≤ L^(B + 1) := calc
    _ ≤ 8 * (PacketResidualPrincipal.poleOddPart q : ℝ) := by exact_mod_cast hLevel
    _ ≤ 8 * (PacketResidualPrincipal.poleLog n : ℝ)^B :=
      mul_le_mul_of_nonneg_left hOdd' (by norm_num)
    _ ≤ 8 * (C * L)^B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hPole _) (by norm_num)
    _ = (8 * C^B) * L^B := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hBound (pow_nonneg hL _)
  exact hFree q hq χ hPrim z hNear

end PacketSmallOddPrincipalQuadratic

end

/-!
The nonquadratic case uses the Postnikov expansion and the Korobov double
sum in Banks and Shparlinski, arXiv:1605.07553, Sections 4 and 5.
-/
namespace PacketSmallOddResidual

open Filter

theorem eventually_noSmallNearZeros (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, noSmallNearZeros n B := by
  obtain ⟨C, hC, hGrowth⟩ := eventually_primitive_growth B
  apply eventually_noSmallNearZeros_of_character_cases B 7 hC hGrowth
  filter_upwards [PacketSmallOddPrincipalQuadratic.eventually_principal_or_quadratic_no_near_zero B]
    with n hReal
  intro q _ hq hOdd χ hPrim hSq z hz
  exact hReal q hq hOdd χ hPrim (Or.inr hSq) z hz

end PacketSmallOddResidual

end WideSmallProvider

end

section

section

/-
The half-tail bound uses the verified Taskc47543a5f4a9f338db5e8f4e theorem,
which credits Li2O0577 for the weighted transfer argument.
https://github.com/Li2O0577/goldbach-proofs/blob/8285b92599f89df7c3cbc8aba5ec45b5e0f7f3ae/research/checkpoint/packet-deep-late-levels/ChildPreview.lean

The reciprocal totient and Lorentz integral bounds adapt PacketAllRationalModelMass.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/74f8197a4168725c5773510bc8b2d6107ea647fd/lean/Conjectures/Goldbach/PacketAllRationalModelMass.lean

The geometric-sum bound adapts DeepThreeQuartersExceptionalZeroCriterion.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/62fedcd3c73ee2eb5010759cc35f0137ae5be2db/lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean
-/

namespace PacketWidePrincipal

open Finset
open scoped BigOperators

theorem sum_range_complete_blocks_add_remainder
    (f : ℕ → ℝ) (k m r : ℕ) :
    (∑ j ∈ range (k * m + r), f j) =
      (∑ i ∈ range k, ∑ j ∈ range m, f (i * m + j)) +
        ∑ j ∈ range r, f (k * m + j) := by
  have blocks (k : ℕ) :
      (∑ j ∈ range (k * m), f j) =
        ∑ i ∈ range k, ∑ j ∈ range m, f (i * m + j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
  rw [sum_range_add, blocks]

theorem card_gt_of_large_block_average
    (u : ℕ → ℝ) (k m r : ℕ) (tail : ℝ)
    (hu : ∀ i < k, u i ≤ 1) (htail : tail ≤ (r : ℝ))
    (hrem : 10000 * (r : ℝ) ≤ (↑(k * m + r) : ℝ))
    (hlarge : (4999 / 10000 : ℝ) * (↑(k * m + r) : ℝ) <
      (m : ℝ) * (∑ i ∈ range k, u i) + tail) :
    (k : ℝ) / 2000 < (((range k).filter (fun i => (999 / 2000 : ℝ) < u i)).card : ℝ) := by
  classical
  let good := (range k).filter (fun i => (999 / 2000 : ℝ) < u i)
  have hsum : (∑ i ∈ range k, u i) ≤
      (999 / 2000 : ℝ) * k + (1 - 999 / 2000 : ℝ) * (good.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ range k, ((999 / 2000 : ℝ) +
            if (999 / 2000 : ℝ) < u i then (1 - 999 / 2000 : ℝ) else 0) := by
        refine sum_le_sum fun i hi => ?_
        split_ifs with hp
        · linarith [hu i (mem_range.mp hi)]
        · linarith [le_of_not_gt hp]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [good, nsmul_eq_mul, mul_comm, sub_mul]
  change (k : ℝ) / 2000 < (good.card : ℝ)
  by_contra! hbad
  have hs : (∑ i ∈ range k, u i) ≤ (1999001 / 4000000 : ℝ) * k := by
    linarith only [hsum, hbad]
  have hweighted := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)
  simp only [Nat.cast_add, Nat.cast_mul] at hrem hlarge
  nlinarith only [hweighted, htail, hrem, hlarge,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg m)]

theorem many_large_complete_blocks_of_large_prefix
    (f : ℕ → ℝ) (k m r : ℕ) (hm : 0 < m)
    (hf : ∀ i < k * m + r, f i ≤ 1)
    (hrem : 10000 * (r : ℝ) ≤ (↑(k * m + r) : ℝ))
    (hlarge : (4999 / 10000 : ℝ) * (↑(k * m + r) : ℝ) <
      ∑ j ∈ range (k * m + r), f j) :
    (k : ℝ) / 2000 < (((range k).filter
      (fun i => (999 / 2000 : ℝ) < (∑ j ∈ range m, f (i * m + j)) / (m : ℝ))).card : ℝ) := by
  let u : ℕ → ℝ := fun i => (∑ j ∈ range m, f (i * m + j)) / (m : ℝ)
  let tail : ℝ := ∑ j ∈ range r, f (k * m + j)
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hu (i : ℕ) (hi : i < k) : u i ≤ 1 := by
    change (∑ j ∈ range m, f (i * m + j)) / (m : ℝ) ≤ 1
    apply (div_le_one hmr).mpr
    calc
      _ ≤ ∑ _j ∈ range m, (1 : ℝ) := by
        refine sum_le_sum fun j hj => hf _ ?_
        calc
          i * m + j < i * m + m := Nat.add_lt_add_left (mem_range.mp hj) (i * m)
          _ = (i + 1) * m := by rw [Nat.add_mul, one_mul]
          _ ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
          _ ≤ k * m + r := Nat.le_add_right _ _
      _ = _ := by simp
  have htail : tail ≤ (r : ℝ) := by
    calc
      tail ≤ ∑ _j ∈ range r, (1 : ℝ) :=
        sum_le_sum fun j hj => hf _ (Nat.add_lt_add_left (mem_range.mp hj) (k * m))
      _ = _ := by simp
  have hsum : (m : ℝ) * (∑ i ∈ range k, u i) =
      ∑ i ∈ range k, ∑ j ∈ range m, f (i * m + j) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp [u]
    field_simp
  have hweighted : (4999 / 10000 : ℝ) * (↑(k * m + r) : ℝ) <
      (m : ℝ) * (∑ i ∈ range k, u i) + tail := by
    rw [hsum]
    exact hlarge.trans_le (sum_range_complete_blocks_add_remainder f k m r).le
  exact card_gt_of_large_block_average u k m r tail hu htail hrem hweighted

end PacketWidePrincipal

namespace PacketWidePrincipal

open Finset
open scoped BigOperators

theorem card_large_prefix_le_card_large_short_prefix
    {ι : Type*} (grid : Finset ι) (V : ι → ℕ → ℝ)
    (shift : ℕ → ι → ι) (k m r : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hV : ∀ a ∈ grid, ∀ j < k * m + r, V a j ≤ 1)
    (hrem : 10000 * (r : ℝ) ≤ (↑(k * m + r) : ℝ))
    (hmap : ∀ i ∈ range k, Set.MapsTo (shift i) (↑grid : Set ι) (↑grid : Set ι))
    (hinj : ∀ i ∈ range k, Set.InjOn (shift i) (↑grid : Set ι))
    (hshift : ∀ i ∈ range k, ∀ a ∈ grid,
      (∑ j ∈ range m, V a (i * m + j)) = ∑ j ∈ range m, V (shift i a) j) :
    ((grid.filter (fun a => (4999 / 10000 : ℝ) * (↑(k * m + r) : ℝ) <
        ∑ j ∈ range (k * m + r), V a j)).card : ℝ) ≤
      2000 * ((grid.filter (fun a => (999 / 2000 : ℝ) * (m : ℝ) <
        ∑ j ∈ range m, V a j)).card : ℝ) := by
  classical
  let S := grid.filter (fun a => (4999 / 10000 : ℝ) * (↑(k * m + r) : ℝ) <
    ∑ j ∈ range (k * m + r), V a j)
  let T := grid.filter (fun a => (999 / 2000 : ℝ) * (m : ℝ) < ∑ j ∈ range m, V a j)
  let good (a : ι) (i : ℕ) : Prop :=
    (999 / 2000 : ℝ) < (∑ j ∈ range m, V a (i * m + j)) / (m : ℝ)
  let column (i : ℕ) := S.filter (fun a => good a i)
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrow (a : ι) (ha : a ∈ S) :
      (k : ℝ) / 2000 ≤ (((range k).filter (good a)).card : ℝ) :=
    le_of_lt (many_large_complete_blocks_of_large_prefix (V a) k m r hm
      (hV a (mem_filter.mp ha).1) hrem (mem_filter.mp ha).2)
  have hcol (i : ℕ) (hi : i ∈ range k) : (column i).card ≤ T.card := by
    apply card_le_card_of_injOn (shift i)
    · intro a ha
      have ha' := (mem_filter.mp ha).1
      have hag := (mem_filter.mp ha').1
      have hgood : good a i := (mem_filter.mp ha).2
      apply mem_filter.mpr
      constructor
      · exact hmap i hi hag
      · rw [← hshift i hi a hag]
        exact (lt_div_iff₀ hmr).mp hgood
    · intro a ha b hb hab
      exact hinj i hi ((mem_filter.mp (mem_filter.mp ha).1).1)
        ((mem_filter.mp (mem_filter.mp hb).1).1) hab
  have hcount : (S.card : ℝ) * ((k : ℝ) / 2000) ≤ (k : ℝ) * (T.card : ℝ) := by
    calc
      _ = ∑ _a ∈ S, (k : ℝ) / 2000 := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, (((range k).filter (good a)).card : ℝ) :=
        sum_le_sum hrow
      _ = ∑ i ∈ range k, ((column i).card : ℝ) := by
        simp only [column, natCast_card_filter]
        exact sum_comm
      _ ≤ ∑ _i ∈ range k, (T.card : ℝ) := by
        exact sum_le_sum fun i hi => by exact_mod_cast hcol i hi
      _ = _ := by simp [nsmul_eq_mul]
  change (S.card : ℝ) ≤ 2000 * (T.card : ℝ)
  by_contra! hbad
  have hpositive := mul_pos (sub_pos.mpr hbad) hkr
  nlinarith only [hcount, hpositive]

end PacketWidePrincipal

namespace PacketWidePrincipal

open Finset

def oddGrid (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (range Q)).filter
    (fun p => 1 < p.1 ∧ Odd p.1 ∧ p.2 < p.1 ∧ p.2.Coprime p.1)

theorem mem_oddGrid {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ oddGrid Q ↔ 1 < p.1 ∧ p.1 ≤ Q ∧ Odd p.1 ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  unfold oddGrid
  simp only [mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨hq, _⟩, h⟩
    exact ⟨h.1, hq.2, h.2⟩
  · rintro ⟨h1, hQ, ho, ha, hc⟩
    exact ⟨⟨⟨h1.le, hQ⟩, ha.trans_le hQ⟩, h1, ho, ha, hc⟩

def rationalCenter (p : ℕ × ℕ) : ℚ :=
  if h : p.1 ≠ 0 ∧ p.2.Coprime p.1 then
    Rat.mk' (p.2 : ℤ) p.1 h.1 (by simpa using h.2)
  else 0

theorem rationalCenter_den {p : ℕ × ℕ} (hp : p.1 ≠ 0) (hc : p.2.Coprime p.1) :
    (rationalCenter p).den = p.1 := by
  rw [rationalCenter, dite_eq_left ⟨hp, hc⟩]

theorem rationalCenter_num {p : ℕ × ℕ} (hp : p.1 ≠ 0) (hc : p.2.Coprime p.1) :
    (rationalCenter p).num = (p.2 : ℤ) := by
  rw [rationalCenter, dite_eq_left ⟨hp, hc⟩]

theorem rationalCenter_coe {p : ℕ × ℕ} (hp : p.1 ≠ 0) (hc : p.2.Coprime p.1) :
    ((rationalCenter p : ℚ) : ℝ) = (p.2 : ℝ) / p.1 := by
  rw [Rat.cast_def, rationalCenter_den hp hc, rationalCenter_num hp hc, Int.cast_natCast]

theorem rationalCenter_coe_grid {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) :
    ((rationalCenter p : ℚ) : ℝ) = (p.2 : ℝ) / p.1 := by
  obtain ⟨h1, _, _, _, hc⟩ := mem_oddGrid.mp hp
  exact rationalCenter_coe (by omega) hc

theorem rationalCenter_injOn_grid (Q : ℕ) :
    Set.InjOn rationalCenter (↑(oddGrid Q) : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  obtain ⟨hp1, _, _, _, hpc⟩ := mem_oddGrid.mp hp
  obtain ⟨hq1, _, _, _, hqc⟩ := mem_oddGrid.mp hq
  have hp0 : p.1 ≠ 0 := by omega
  have hq0 : q.1 ≠ 0 := by omega
  have hd := congrArg Rat.den heq
  have hn := congrArg Rat.num heq
  rw [rationalCenter_den hp0 hpc, rationalCenter_den hq0 hqc] at hd
  rw [rationalCenter_num hp0 hpc, rationalCenter_num hq0 hqc] at hn
  exact Prod.ext hd (Int.ofNat_inj.mp hn)

theorem rationalCenter_inside {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q)
    {r : ℝ} (hr : r ≤ 1 / (Q : ℝ)) :
    0 ≤ ((rationalCenter p : ℚ) : ℝ) ∧ ((rationalCenter p : ℚ) : ℝ) + r ≤ 1 := by
  obtain ⟨hq, hQ, _, ha, _⟩ := mem_oddGrid.mp hp
  rw [rationalCenter_coe_grid hp]
  have hqr : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have hQr : (p.1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have har : (p.2 : ℝ) + 1 ≤ p.1 := by exact_mod_cast (Nat.succ_le_of_lt ha)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hqr.le, ?_⟩
  calc
    _ ≤ (p.2 : ℝ) / p.1 + (1 / (p.1 : ℝ)) :=
      by exact add_le_add le_rfl (hr.trans (one_div_le_one_div_of_le hqr hQr))
    _ = ((p.2 : ℝ) + 1) / p.1 := (add_div ..).symm
    _ ≤ 1 := (div_le_one hqr).mpr har

def binaryShift (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, (2 ^ s * p.2) % p.1)

theorem residue_coprime {a q : ℕ} (h : a.Coprime q) : (a % q).Coprime q := by
  change Nat.gcd (a % q) q = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

theorem binaryShift_mapsTo (s Q : ℕ) :
    Set.MapsTo (binaryShift s) (↑(oddGrid Q) : Set (ℕ × ℕ))
      (↑(oddGrid Q) : Set (ℕ × ℕ)) := by
  intro p hp
  obtain ⟨h1, hQ, ho, ha, hc⟩ := mem_oddGrid.mp hp
  have h2 : Nat.Coprime (2 : ℕ) p.1 := Nat.coprime_two_left.mpr ho
  exact mem_oddGrid.mpr ⟨h1, hQ, ho, Nat.mod_lt _ (by omega),
    residue_coprime ((h2.pow_left s).mul_left hc)⟩

theorem binaryShift_injOn (s Q : ℕ) :
    Set.InjOn (binaryShift s) (↑(oddGrid Q) : Set (ℕ × ℕ)) := by
  rintro ⟨q, a⟩ ha ⟨r, b⟩ hb he
  obtain ⟨hqr, hm⟩ := Prod.mk.inj he
  change q = r at hqr
  subst r
  obtain ⟨_, _, ho, haq, _⟩ := mem_oddGrid.mp ha
  obtain ⟨_, _, _, hbq, _⟩ := mem_oddGrid.mp hb
  have hp : Nat.Coprime q ((2 : ℕ) ^ s) := (Nat.coprime_two_left.mpr ho).symm.pow_right s
  have hmod : (2 : ℕ) ^ s * a ≡ (2 : ℕ) ^ s * b [MOD q] := hm
  exact Prod.ext rfl ((Nat.ModEq.cancel_left_of_coprime hp hmod).eq_of_lt_of_lt haq hbq)

theorem binaryShift_coe_add_integer {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) (s : ℕ) :
    (2 : ℝ) ^ s * ((rationalCenter p : ℚ) : ℝ) =
      ((rationalCenter (binaryShift s p) : ℚ) : ℝ) + ((2 ^ s * p.2) / p.1 : ℕ) := by
  rw [rationalCenter_coe_grid hp, rationalCenter_coe_grid (binaryShift_mapsTo s Q hp)]
  have hqr : (0 : ℝ) < p.1 := by
    exact_mod_cast (show 0 < p.1 from ((mem_oddGrid.mp hp).1).trans' Nat.zero_lt_one)
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div (2 ^ s * p.2) p.1)
  push_cast at h
  change (2 : ℝ) ^ s * ((p.2 : ℝ) / p.1) =
    (((2 ^ s * p.2) % p.1 : ℕ) : ℝ) / p.1 + ((2 ^ s * p.2) / p.1 : ℕ)
  field_simp [hqr.ne']
  nlinarith only [h]

theorem half_odd_of_squarefree_even {q : ℕ} (hq : Squarefree q) (he : q % 2 = 0) :
    Odd (q / 2) := by
  by_contra hn
  have ho : q / 2 % 2 ≠ 1 := fun h => hn (Nat.odd_iff.mpr h)
  have hd : 2 * 2 ∣ q := ⟨q / 4, by omega⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp hq) 2 Nat.prime_two hd

def evenProjection (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 / 2, p.2 % (p.1 / 2))

theorem evenProjection_mem {Q r a : ℕ} (hr : 1 < r) (hQ : 2 * r ≤ Q)
    (ho : Odd r) (hc : a.Coprime (2 * r)) :
    evenProjection (2 * r, a) ∈ oddGrid Q := by
  have hcop : a.Coprime r := hc.of_dvd_right (dvd_mul_left r 2)
  have hlt : a % r < r := Nat.mod_lt _ (by omega)
  have hid : evenProjection (2 * r, a) = (r, a % r) := by
    unfold evenProjection
    have h : (2 * r) / 2 = r := by omega
    simp [h]
  rw [hid, mem_oddGrid]
  exact ⟨hr, by omega, ho, hlt, residue_coprime hcop⟩

theorem mod_odd_inj_of_lt_double {r a b : ℕ} (hro : Odd r)
    (hao : Odd a) (hbo : Odd b) (ha : a < 2 * r) (hb : b < 2 * r)
    (hmod : a % r = b % r) :
    a = b := by
  have hr : 0 < r := by
    rcases hro with ⟨u, hu⟩
    omega
  have hda : a / r < 2 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using ha)
  have hdb : b / r < 2 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hb)
  have hA := Nat.mod_add_div a r
  have hB := Nat.mod_add_div b r
  rcases hro with ⟨u, hro⟩
  rcases hao with ⟨v, hao⟩
  rcases hbo with ⟨w, hbo⟩
  have hz₁ : 0 ≤ a / r := Nat.zero_le _
  have hz₂ : 0 ≤ b / r := Nat.zero_le _
  obtain hd₁ : a / r = 0 ∨ a / r = 1 := by omega
  obtain hd₂ : b / r = 0 ∨ b / r = 1 := by omega
  rcases hd₁ with hd₁ | hd₁ <;> rcases hd₂ with hd₂ | hd₂ <;>
    rw [hd₁] at hA <;> rw [hd₂] at hB <;> simp only [mul_zero, mul_one] at hA hB <;> omega

theorem double_even_center_coe {Q r a : ℕ} (hr : 1 < r) (hQ : 2 * r ≤ Q)
    (ho : Odd r) (hc : a.Coprime (2 * r)) :
    2 * ((a : ℝ) / (2 * r : ℕ)) =
      ((rationalCenter (evenProjection (2 * r, a)) : ℚ) : ℝ) + (a / r : ℕ) := by
  rw [rationalCenter_coe_grid (evenProjection_mem hr hQ ho hc)]
  have hid : evenProjection (2 * r, a) = (r, a % r) := by
    unfold evenProjection
    have h : (2 * r) / 2 = r := by omega
    simp [h]
  rw [hid]
  change 2 * ((a : ℝ) / (2 * r : ℕ)) = ((a % r : ℕ) : ℝ) / r + (a / r : ℕ)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div a r)
  push_cast at h ⊢
  field_simp [hrR.ne']
  nlinarith only [h]

end PacketWidePrincipal

namespace PacketWidePrincipal

open Finset
open scoped BigOperators

noncomputable def cosineWave (j : ℕ) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (2 : ℝ) ^ j * t)

noncomputable def cosinePrefix (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, cosineWave j t

noncomputable def cosinePacket (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, cosineWave (j + 1) t

theorem cosineWave_add_nat (j a : ℕ) (t : ℝ) :
    cosineWave j (t + (a : ℝ)) = cosineWave j t := by
  unfold cosineWave
  rw [show 2 * Real.pi * (2 : ℝ) ^ j * (t + (a : ℝ)) =
    2 * Real.pi * (2 : ℝ) ^ j * t + ((2 ^ j * a : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast
      ring]
  rw [Real.cos_add_nat_mul_two_pi]

theorem cosinePrefix_add_nat (m a : ℕ) (t : ℝ) :
    cosinePrefix m (t + (a : ℝ)) = cosinePrefix m t := by
  unfold cosinePrefix
  exact sum_congr rfl fun j _ => cosineWave_add_nat j a t

theorem cosineWave_mul_binary (j s : ℕ) (t : ℝ) :
    cosineWave j ((2 : ℝ) ^ s * t) = cosineWave (s + j) t := by
  unfold cosineWave
  rw [pow_add]
  congr 1
  ring

theorem cosinePacket_eq_prefix_double (m : ℕ) (t : ℝ) :
    cosinePacket m t = cosinePrefix m (2 * t) := by
  unfold cosinePacket cosinePrefix
  refine sum_congr rfl fun j _ => ?_
  rw [show (2 : ℝ) * t = (2 : ℝ)^1 * t by simp,
    cosineWave_mul_binary, Nat.add_comm]

theorem cosineWave_sub_le (j : ℕ) (x y : ℝ) :
    |cosineWave j x - cosineWave j y| ≤
      (2 * Real.pi * (2 : ℝ) ^ j) * |x - y| := by
  unfold cosineWave
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 2 * Real.pi * (2 : ℝ) ^ j)]

theorem sum_two_pow_le (m : ℕ) :
    (∑ j ∈ range m, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    linarith only [ih]

theorem cosinePrefix_sub_le (m : ℕ) (x y : ℝ) :
    |cosinePrefix m x - cosinePrefix m y| ≤
      2 * Real.pi * (2 : ℝ) ^ m * |x - y| := by
  unfold cosinePrefix
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range m, |cosineWave j x - cosineWave j y| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ range m, (2 * Real.pi * (2 : ℝ) ^ j) * |x - y| :=
      sum_le_sum fun j _ => cosineWave_sub_le j x y
    _ = (2 * Real.pi * |x - y|) * (∑ j ∈ range m, (2 : ℝ) ^ j) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (2 * Real.pi * |x - y|) * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left (sum_two_pow_le m) (by positivity)
    _ = _ := by ring

theorem cosinePacket_sub_le (m : ℕ) (x y : ℝ) :
    |cosinePacket m x - cosinePacket m y| ≤
      4 * Real.pi * (2 : ℝ) ^ m * |x - y| := by
  rw [cosinePacket_eq_prefix_double, cosinePacket_eq_prefix_double]
  apply (cosinePrefix_sub_le m (2*x) (2*y)).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  rfl

theorem cosineWave_grid_shift {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) (s j : ℕ) :
    cosineWave (s + j) ((rationalCenter p : ℚ) : ℝ) =
      cosineWave j ((rationalCenter (binaryShift s p) : ℚ) : ℝ) := by
  rw [← cosineWave_mul_binary, binaryShift_coe_add_integer hp, cosineWave_add_nat]

theorem cosinePacket_eq_shifted_prefix {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) (m : ℕ) :
    cosinePacket m ((rationalCenter p : ℚ) : ℝ) =
      cosinePrefix m ((rationalCenter (binaryShift 1 p) : ℚ) : ℝ) := by
  rw [cosinePacket_eq_prefix_double]
  rw [show (2 : ℝ) * ((rationalCenter p : ℚ) : ℝ) =
      (2 : ℝ)^1 * ((rationalCenter p : ℚ) : ℝ) by ring]
  rw [binaryShift_coe_add_integer hp, cosinePrefix_add_nat]

theorem cosinePacket_eq_even_prefix {Q r a : ℕ} (hr : 1 < r) (hQ : 2 * r ≤ Q) (ho : Odd r)
    (hc : a.Coprime (2 * r)) (m : ℕ) :
    cosinePacket m ((a : ℝ) / (2 * r : ℕ)) =
      cosinePrefix m ((rationalCenter (evenProjection (2 * r, a)) : ℚ) : ℝ) := by
  rw [cosinePacket_eq_prefix_double, double_even_center_coe hr hQ ho hc, cosinePrefix_add_nat]

end PacketWidePrincipal

namespace PacketWidePrincipal

open MeasureTheory Set
open scoped BigOperators ENNReal

theorem card_mul_le_volume_real_of_disjoint_thickening
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (r : ℝ) (B : Set ℝ)
    (hr : 0 ≤ r) (hfinite : volume B ≠ ∞)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r ≤ |c i - c j|)
    (hsub : ∀ i ∈ s, Ioc (c i) (c i + r) ⊆ B) :
    (s.card : ℝ) * r ≤ volume.real B := by
  classical
  let J : ι → Set ℝ := fun i => Ioc (c i) (c i + r)
  have hd : Set.PairwiseDisjoint (↑s : Set ι) J := by
    intro i hi j hj hij
    have h := hsep i hi j hj hij
    change Disjoint (Ioc (c i) (c i + r)) (Ioc (c j) (c j + r))
    rcases le_total (c i) (c j) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      exact Ioc_disjoint_Ioc_of_le (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      exact (Ioc_disjoint_Ioc_of_le (by linarith :
        c j + r ≤ c i)).symm
  have hjB : (⋃ i ∈ s, J i) ⊆ B := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp ht
    exact hsub i hi hti
  have hJfinite : ∀ i ∈ s, volume (J i) ≠ ∞ := by
    intro i _
    simp [J]
  calc
    (s.card : ℝ) * r = volume.real (⋃ i ∈ s, J i) := by
      rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc) hJfinite]
      simp [J, hr, nsmul_eq_mul]
    _ ≤ volume.real B := measureReal_mono hjB hfinite

theorem inv_denominator_bound_sq_le_rat_cast_distance
    {D : ℕ} {a b : ℚ} (ha : a.den ≤ D) (hb : b.den ≤ D) (hab : a ≠ b) :
    (1 : ℝ) / (D : ℝ) ^ 2 ≤ |(a : ℝ) - (b : ℝ)| := by
  have hda : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hdb : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  let z : ℤ := a.num * b.den - b.num * a.den
  have heq : (a : ℝ) - (b : ℝ) = (z : ℝ) / ((a.den : ℝ) * b.den) := by
    rw [Rat.cast_def, Rat.cast_def, div_sub_div _ _ hda.ne' hdb.ne']
    simp [z, mul_comm]
  have hz : z ≠ 0 := by
    intro h
    have hc : (a : ℝ) = (b : ℝ) := by
      apply sub_eq_zero.mp
      simp [heq, h]
    exact hab (Rat.cast_injective hc)
  have habs : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  have hprod : (a.den : ℝ) * b.den ≤ (D : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    (1 : ℝ) / (D : ℝ)^2 ≤ 1 / ((a.den : ℝ) * b.den) :=
      one_div_le_one_div_of_le (mul_pos hda hdb) hprod
    _ ≤ |(z : ℝ)| / ((a.den : ℝ) * b.den) :=
      div_le_div_of_nonneg_right habs (mul_pos hda hdb).le
    _ = |(a : ℝ) - (b : ℝ)| := by
      rw [heq, abs_div, abs_of_pos (mul_pos hda hdb)]

theorem card_mul_le_superlevel_volume_real
    (s : Finset ℚ) (D : ℕ) (f : ℝ → ℝ) (r low high : ℝ)
    (hr : 0 ≤ r) (hscale : r ≤ 1 / (D : ℝ) ^ 2)
    (hden : ∀ a ∈ s, a.den ≤ D)
    (hinside : ∀ a ∈ s, 0 ≤ (a : ℝ) ∧ (a : ℝ) + r ≤ 1)
    (hcenter : ∀ a ∈ s, high < f (a : ℝ))
    (hvar : ∀ a ∈ s, ∀ t ∈ Ioc (a : ℝ) ((a : ℝ) + r),
        f (a : ℝ) - f t ≤ high - low) :
    (s.card : ℝ) * r ≤ volume.real {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ low < f t} := by
  let B : Set ℝ := {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ low < f t}
  have hBI : B ⊆ Ioc 0 1 := fun _ ht => ht.1
  have hfinite : volume B ≠ ∞ := ne_top_of_le_ne_top (by simp) (measure_mono hBI)
  apply card_mul_le_volume_real_of_disjoint_thickening s (fun a : ℚ => (a : ℝ)) r B hr hfinite
  · intro a ha b hb hab
    exact hscale.trans (inv_denominator_bound_sq_le_rat_cast_distance (hden a ha) (hden b hb) hab)
  · intro a ha t ht
    exact ⟨⟨lt_of_le_of_lt (hinside a ha).1 ht.1, ht.2.trans (hinside a ha).2⟩,
      by linarith [hcenter a ha, hvar a ha t ht]⟩

end PacketWidePrincipal

namespace PacketWidePrincipal

open Real Finset Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable def prefixSuperlevel (f : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ c < f t}

theorem prefixSuperlevel_ne_top (f : ℝ → ℝ) (c : ℝ) :
    volume (prefixSuperlevel f c) ≠ ∞ := by
  apply ne_top_of_le_ne_top (by simp : volume (Ioc (0 : ℝ) 1) ≠ ∞)
  exact measure_mono (fun _ ht => ht.1)

theorem cosinePacket_padded_lower (l m : ℕ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (l : ℝ) - 8 + cosinePrefix m u ≤
      cosinePacket (l + m) (u / (2 : ℝ) ^ (l + 1)) := by
  let v := u / (2 : ℝ) ^ (l + 1)
  have hvr : 0 ≤ v := div_nonneg hu.1.le (by positivity)
  have hv : (2 : ℝ) ^ (l + 1) * v = u := by
    dsimp [v]
    field_simp
  have hsplit : cosinePacket (l + m) v = cosinePacket l v + cosinePrefix m u := by
    unfold cosinePacket cosinePrefix
    rw [sum_range_add]
    apply congrArg (fun z : ℝ => (∑ j ∈ range l, cosineWave (j+1) v) + z)
    refine sum_congr rfl fun j _ => ?_
    rw [show l + j + 1 = (l + 1) + j by omega]
    exact (cosineWave_mul_binary j (l + 1) v).symm.trans (congrArg (cosineWave j) hv)
  have hlow (j : ℕ) : 1 - 2 * Real.pi * (2 : ℝ) ^ (j + 1) * v ≤ cosineWave (j + 1) v := by
    let x := 2 * Real.pi * (2 : ℝ) ^ (j + 1) * v
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have h := Real.abs_cos_sub_cos_le x 0
    rw [cos_zero, sub_zero, abs_of_nonneg hx] at h
    change 1 - x ≤ Real.cos x
    linarith only [h, neg_abs_le (Real.cos x - 1)]
  have hgeom : (∑ j ∈ range l, 2 * Real.pi * (2 : ℝ) ^ (j + 1) * v) ≤ 8 := by
    calc
      _ = (4 * Real.pi * v) * (∑ j ∈ range l, (2 : ℝ) ^ j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
      _ ≤ (4 * Real.pi * v) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_left (sum_two_pow_le l) (by positivity)
      _ = 2 * Real.pi * u := by
        rw [← hv, pow_succ]
        ring
      _ ≤ 8 := by
        nlinarith only [Real.pi_pos, Real.pi_lt_four, hu.2,
          mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu.2)]
  have hfirst : (l : ℝ) - 8 ≤ cosinePacket l v := by
    unfold cosinePacket
    calc
      _ ≤ (l : ℝ) - ∑ j ∈ range l, 2 * Real.pi * (2 : ℝ) ^ (j + 1) * v :=
        sub_le_sub_left hgeom _
      _ = ∑ j ∈ range l, (1 - 2 * Real.pi * (2 : ℝ) ^ (j + 1) * v) := by
        rw [sum_sub_distrib]
        simp
      _ ≤ _ := sum_le_sum fun j _ => hlow j
  change _ ≤ cosinePacket (l + m) v
  rw [hsplit]
  linarith only [hfirst]

private lemma prefix_padded_volume_le (m : ℕ)
    (hhalf : ∀ M : ℕ,
      volume.real (prefixSuperlevel (cosinePacket M) ((M : ℝ) / 2)) ≤
        2 * (21 / 25 : ℝ) ^ M) :
    volume.real (prefixSuperlevel (cosinePrefix m) ((499 / 1000 : ℝ) * m)) ≤
      4 * (2 * (21 / 25 : ℝ)) ^ 18 * (84088 / 100000 : ℝ) ^ m := by
  let j := m / 500
  let r := m % 500
  let l := j + 18
  let c : ℝ := (2 : ℝ) ^ (l + 1)
  let b : ℝ := 21 / 25
  let beta : ℝ := 84088 / 100000
  let A := prefixSuperlevel (cosinePrefix m) ((499 / 1000 : ℝ) * m)
  let B := prefixSuperlevel (cosinePacket (l + m)) (((l + m : ℕ) : ℝ) / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : 1 ≤ c := by dsimp [c]; exact one_le_pow₀ (by norm_num)
  have hm : m = 500 * j + r := by
    dsimp [j, r]
    have := Nat.mod_add_div m 500
    omega
  have hmR : (m : ℝ) = 500 * (j : ℝ) + (r : ℝ) := by exact_mod_cast hm
  have hr : (r : ℝ) < 500 := by
    exact_mod_cast (Nat.mod_lt m (by decide : 0 < 500))
  have hlR : (l : ℝ) / 2 - 8 ≥ (m : ℝ) / 1000 := by
    dsimp [l]
    push_cast
    linarith only [hmR, hr]
  have hab : (fun t : ℝ => c * t) ⁻¹' A ⊆ B := by
    intro t ht
    change c * t ∈ Ioc (0 : ℝ) 1 ∧ (499 / 1000 : ℝ) * (m : ℝ) < cosinePrefix m (c*t) at ht
    have ht0 : 0 < t := pos_of_mul_pos_right ht.1.1 hc.le
    have ht1 : t ≤ 1 := by
      have hct := mul_le_mul_of_nonneg_right hc1 ht0.le
      linarith only [ht.1.2, hct]
    have hp := cosinePacket_padded_lower l m ht.1
    change (l : ℝ) - 8 + cosinePrefix m (c*t) ≤ cosinePacket (l+m) ((c*t)/c) at hp
    have htq : (c*t)/c = t := by field_simp
    rw [htq] at hp
    refine ⟨⟨ht0, ht1⟩, ?_⟩
    push_cast
    linarith only [hp, ht.2, hlR]
  have hsub := measureReal_mono hab (prefixSuperlevel_ne_top _ _)
  have hscale : volume.real ((fun t : ℝ => c*t) ⁻¹' A) = (1/c) * volume.real A := by
    simp only [measureReal_def, Real.volume_preimage_mul_left hc.ne',
      abs_of_pos (inv_pos.mpr hc), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_pos.mpr hc).le, one_div]
  rw [hscale] at hsub
  have he₁ : volume.real A ≤ c * (2 * b ^ (l + m)) := by
    rw [mul_comm]
    apply (div_le_iff₀ hc).mp
    rw [div_eq_mul_inv, mul_comm _ c⁻¹, ← one_div]
    exact hsub.trans (hhalf (l + m))
  have hb : 0 ≤ b := by norm_num [b]
  have hbβ : b ≤ beta := by norm_num [b, beta]
  have hstep : b ^ 500 * (2*b) ≤ beta ^ 500 := by
    have h50 : b ^ 50 * (10537 / 10000 : ℝ) ≤ beta ^ 50 := by norm_num [b, beta]
    have h10 : 2 * b ≤ (10537 / 10000 : ℝ) ^ 10 := by norm_num [b]
    calc
      _ = (b ^ 50) ^ 10 * (2*b) := by rw [← pow_mul]
      _ ≤ (b ^ 50 * (10537 / 10000 : ℝ)) ^ 10 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h10 (by positivity)
      _ ≤ beta ^ 500 := by
        rw [show beta ^ 500 = (beta ^ 50) ^ 10 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by positivity) h50 _
  have hbexp : b ^ m = (b^500)^j * b^r := by
    conv_lhs => rw [hm]
    rw [pow_add, pow_mul]
  have hβexp : beta ^ m = (beta^500)^j * beta^r := by
    conv_lhs => rw [hm]
    rw [pow_add, pow_mul]
  calc
    volume.real A ≤ c * (2 * b ^ (l + m)) := he₁
    _ = 4 * (2 * b) ^ l * ((b ^ 500)^j * b^r) := by
      rw [show c = (2 : ℝ) ^ l * 2 by exact pow_succ _ _,
        pow_add b l m, hbexp, mul_pow (2 : ℝ) b]
      ring
    _ = 4 * (2 * b) ^ 18 * ((b ^ 500 * (2*b))^j * b^r) := by
      dsimp only [l]
      rw [pow_add (2 * b), mul_pow (b ^ 500)]
      ring
    _ ≤ 4 * (2 * b) ^ 18 * beta^m := by
      rw [hβexp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hstep _)
          (pow_le_pow_left₀ hb hbβ _) (by positivity) (by positivity)) (by positivity)

theorem cosinePrefix_superlevel_tail
    (hhalf : ∀ M : ℕ,
      volume.real (prefixSuperlevel (cosinePacket M) ((M : ℝ) / 2)) ≤
        2 * (21 / 25 : ℝ) ^ M)
    (m : ℕ) :
    volume.real (prefixSuperlevel (cosinePrefix m) ((499 / 1000 : ℝ) * m)) ≤
      4 * (42 / 25 : ℝ) ^ 18 * (84088 / 100000 : ℝ) ^ m := by
  have h := prefix_padded_volume_le m hhalf
  norm_num at h ⊢
  exact h

end PacketWidePrincipal

namespace PacketWidePrincipal

open Finset Set Real MeasureTheory
open scoped BigOperators ENNReal

noncomputable def poleCountBeta : ℝ := 84088 / 100000
noncomputable def poleCountConstant : ℝ := 4 * (42 / 25 : ℝ)^18

noncomputable def largeOddPrefix (Q L : ℕ) : Finset (ℕ × ℕ) :=
  (oddGrid Q).filter (fun p => (4999 / 10000 : ℝ) * (L : ℝ) <
    cosinePrefix L ((rationalCenter p : ℚ) : ℝ))

noncomputable def goodOddShort (Q m : ℕ) : Finset (ℕ × ℕ) :=
  (oddGrid Q).filter (fun p => (999 / 2000 : ℝ) * (m : ℝ) <
    cosinePrefix m ((rationalCenter p : ℚ) : ℝ))

theorem largeOddPrefix_card_le_short (Q L m : ℕ) (hm : 0 < m) (hmL : m ≤ L / 10000) :
    ((largeOddPrefix Q L).card : ℝ) ≤ 2000 * ((goodOddShort Q m).card : ℝ) := by
  let k := L / m
  let r := L % m
  have hr : r < m := Nat.mod_lt _ hm
  have hL : L = k * m + r := by
    dsimp [k, r]
    simpa only [Nat.mul_comm (L / m) m, Nat.add_comm _ (L % m)] using
      (Nat.mod_add_div L m).symm
  have hk : 0 < k := Nat.div_pos (hmL.trans (Nat.div_le_self ..)) hm
  have hsmall : (10000 : ℝ) * (r : ℝ) ≤ (↑(k * m + r) : ℝ) := by
    exact_mod_cast (show 10000 * r ≤ k * m + r from by
      rw [← hL, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mp (hr.le.trans hmL))
  have hmap (i : ℕ) (_hi : i ∈ range k) :
      Set.MapsTo (binaryShift (i*m)) (↑(oddGrid Q) : Set (ℕ × ℕ))
        (↑(oddGrid Q) : Set (ℕ × ℕ)) := binaryShift_mapsTo _ _
  have hinj (i : ℕ) (_hi : i ∈ range k) :
      Set.InjOn (binaryShift (i*m)) (↑(oddGrid Q) : Set (ℕ × ℕ)) :=
    binaryShift_injOn _ _
  have hshift (i : ℕ) (_hi : i ∈ range k) (p : ℕ × ℕ) (hp : p ∈ oddGrid Q) :
      (∑ j ∈ range m, cosineWave (i * m + j) ((rationalCenter p : ℚ) : ℝ)) =
        ∑ j ∈ range m, cosineWave j ((rationalCenter (binaryShift (i*m) p) : ℚ) : ℝ) := by
    exact sum_congr rfl fun j _ => cosineWave_grid_shift hp _ _
  have h := card_large_prefix_le_card_large_short_prefix (oddGrid Q)
    (fun p j => cosineWave j ((rationalCenter p : ℚ) : ℝ))
    (fun i => binaryShift (i*m)) k m r hk hm
    (fun p _ j _ => Real.cos_le_one _) hsmall hmap hinj hshift
  have hbig : largeOddPrefix Q L = (oddGrid Q).filter (fun p =>
      (4999/10000 : ℝ) * (↑(k*m+r):ℝ) <
        ∑ j ∈ range (k*m+r), cosineWave j ((rationalCenter p : ℚ) : ℝ)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpg, hpv⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨hpg, ?_⟩
      rw [← hL]
      exact hpv
    · intro hp
      obtain ⟨hpg, hpv⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨hpg, ?_⟩
      change _ < ∑ j ∈ range L, cosineWave j ((rationalCenter p : ℚ) : ℝ)
      rw [hL]
      exact hpv
  rw [hbig, goodOddShort]
  exact h

theorem goodOddShort_card_le (D m : ℕ) (hD : 1 ≤ D) (hm : 0 < m)
    (hscale : (2 : ℝ)^m ≤ (D : ℝ)^2/1024)
    (htail : volume.real (prefixSuperlevel (cosinePrefix m) ((499/1000 : ℝ)*m)) ≤
      poleCountConstant * poleCountBeta ^ m) :
    ((goodOddShort (2*D) m).card : ℝ) ≤
      32 * poleCountConstant * (D:ℝ)^2 * poleCountBeta^m := by
  let Q := 2*D
  let S := goodOddShort Q m
  let image := S.image rationalCenter
  let radius : ℝ := 1 / (32 * (D:ℝ)^2)
  let lo : ℝ := (499/1000 : ℝ)*m
  let hi : ℝ := (999/2000 : ℝ)*m
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hQR : (Q : ℝ) = 2 * (D : ℝ) := by dsimp [Q]; push_cast; ring
  have hρ : 0 < radius := by dsimp [radius]; positivity
  have hδ₂ : radius ≤ 1 / (Q : ℝ)^2 := by
    unfold radius
    apply one_div_le_one_div_of_le (by positivity)
    rw [hQR]
    nlinarith only [sq_nonneg (D:ℝ)]
  have hδ₁ : radius ≤ 1/(Q:ℝ) := by
    unfold radius
    apply one_div_le_one_div_of_le (by rw [hQR]; positivity)
    rw [hQR]
    nlinarith only [hDR, mul_nonneg (show (0:ℝ) ≤ (D:ℝ)-1 by linarith)
      (show (0:ℝ) ≤ (D:ℝ) by linarith)]
  have hmem {a : ℚ} (ha : a ∈ image) : ∃ p ∈ S, rationalCenter p = a :=
    mem_image.mp ha
  have hinto : ∀ p ∈ S, p ∈ oddGrid Q := fun p hp => (mem_filter.mp hp).1
  have hcard : image.card = S.card :=
    card_image_iff.mpr ((rationalCenter_injOn_grid Q).mono (fun p hp => hinto p hp))
  have hbound := card_mul_le_superlevel_volume_real image Q (cosinePrefix m)
    radius lo hi hρ.le hδ₂
  have hsep : ((image.card : ℕ) : ℝ) * radius ≤
      volume.real (prefixSuperlevel (cosinePrefix m) lo) := by
    apply hbound
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := hmem ha
      obtain ⟨hq, hqQ, _, _, hc⟩ := mem_oddGrid.mp (hinto _ hp)
      rwa [rationalCenter_den (by omega) hc]
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := hmem ha
      exact rationalCenter_inside (hinto _ hp) hδ₁
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := hmem ha
      exact (mem_filter.mp hp).2
    · intro a ha t ht
      have ht' : |(a : ℝ) - t| ≤ radius := by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
        linarith only [ht.2]
      calc
        _ ≤ |cosinePrefix m (a : ℝ) - cosinePrefix m t| := le_abs_self _
        _ ≤ 2*Real.pi*(2:ℝ)^m*|(a:ℝ)-t| := cosinePrefix_sub_le m _ _
        _ ≤ 2*Real.pi*((D:ℝ)^2/1024)*radius := by
          gcongr
        _ ≤ 8*((D:ℝ)^2/1024)*radius := by
          apply mul_le_mul_of_nonneg_right _ hρ.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith only [Real.pi_lt_four]
        _ = 1/4096 := by
          dsimp [radius]
          field_simp
          ring
        _ ≤ hi - lo := by
          dsimp [hi, lo]
          have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith only [hmr]
  have hμ := hsep.trans htail
  rw [hcard] at hμ
  dsimp only [radius] at hμ
  rw [mul_one_div] at hμ
  have hres := (div_le_iff₀ (by positivity : (0:ℝ) < 32 * (D:ℝ)^2)).mp hμ
  change (S.card : ℝ) ≤ _
  convert hres using 1
  ring

theorem dyadic_short_scale (h m : ℕ) (hh : 6 ≤ h) (hm : m ≤ 2*h - 10) :
    (2 : ℝ)^m ≤ (↑((2 : ℕ)^h) : ℝ)^2/1024 := by
  have hmono : (2:ℝ)^m ≤ (2:ℝ)^(2*h - 10) := pow_le_pow_right₀ (by norm_num) hm
  have hshift := pow_add (2:ℝ) (2*h-10) 10
  rw [Nat.sub_add_cancel (by omega : 10 ≤ 2*h)] at hshift
  have heq : (↑((2:ℕ)^h) : ℝ)^2 = (2 : ℝ)^(2*h) := by
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  rw [heq]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).mpr
  rw [hshift]
  norm_num only [show (2 : ℝ)^10 = 1024 by norm_num]
  exact mul_le_mul_of_nonneg_right hmono (by norm_num)

noncomputable def squarefreeShell (D L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc D (2*D)) ×ˢ (Finset.range (2*D))).filter (fun p =>
    p.2 < p.1 ∧ p.2.Coprime p.1 ∧ Squarefree p.1 ∧
    (4999 / 10000 : ℝ)*(L:ℝ) < cosinePacket L ((rationalCenter p : ℚ) : ℝ))

theorem mem_squarefreeShell {D L : ℕ} {p : ℕ × ℕ} :
    p ∈ squarefreeShell D L ↔ D < p.1 ∧ p.1 ≤ 2*D ∧ p.2 < p.1 ∧
      p.2.Coprime p.1 ∧ Squarefree p.1 ∧
      (4999 / 10000 : ℝ)*(L:ℝ) < cosinePacket L ((rationalCenter p : ℚ) : ℝ) := by
  unfold squarefreeShell
  simp only [mem_filter, mem_product, Finset.mem_Ioc, Finset.mem_range]
  constructor
  · rintro ⟨⟨hq, _⟩, h⟩
    exact ⟨hq.1, hq.2, h⟩
  · rintro ⟨hD, hQ, ha, hc, hs, hv⟩
    exact ⟨⟨⟨hD, hQ⟩, ha.trans_le hQ⟩, ha, hc, hs, hv⟩

theorem squarefreeShell_card_le_large_odd (D L : ℕ) (hD : 3 ≤ D) :
    ((squarefreeShell D L).card : ℝ) ≤ 2 * ((largeOddPrefix (2*D) L).card : ℝ) := by
  classical
  let S := squarefreeShell D L
  let O := S.filter (fun p => Odd p.1)
  let E := S.filter (fun p => ¬ Odd p.1)
  let T := largeOddPrefix (2*D) L
  have ho' (p : ℕ × ℕ) (hp : p ∈ O) : p ∈ oddGrid (2*D) := by
    obtain ⟨hpS, hpo⟩ := mem_filter.mp hp
    obtain ⟨hDq, hq, ha, hc, _, _⟩ := mem_squarefreeShell.mp hpS
    exact mem_oddGrid.mpr ⟨by omega, hq, hpo, ha, hc⟩
  have ho : O.card ≤ T.card := by
    apply card_le_card_of_injOn (binaryShift 1)
    · intro p hp
      have hpg := ho' p hp
      apply mem_filter.mpr
      refine ⟨binaryShift_mapsTo 1 _ hpg, ?_⟩
      rw [← cosinePacket_eq_shifted_prefix hpg]
      exact (mem_squarefreeShell.mp (mem_filter.mp hp).1).2.2.2.2.2
    · intro p hp q hq
      exact binaryShift_injOn 1 _ (ho' p hp) (ho' q hq)
  have heq (p : ℕ × ℕ) (hp : p ∈ E) : p.1 = 2*(p.1/2) := by
    have hno := (mem_filter.mp hp).2
    have hmod : p.1 % 2 = 0 := by
      by_contra h
      exact hno (Nat.odd_iff.mpr (by omega))
    omega
  have hhalf (p : ℕ × ℕ) (hp : p ∈ E) : Odd (p.1/2) := by
    have hf := (mem_squarefreeShell.mp (mem_filter.mp hp).1).2.2.2.2.1
    exact half_odd_of_squarefree_even hf (by have := heq p hp; omega)
  have he : E.card ≤ T.card := by
    apply card_le_card_of_injOn evenProjection
    · intro p hp
      obtain ⟨hDq, hq, ha, hc, hs, hv⟩ := mem_squarefreeShell.mp (mem_filter.mp hp).1
      have hqr := heq p hp
      have hr : 1 < p.1/2 := by omega
      have ho := hhalf p hp
      have hQ : 2*(p.1/2) ≤ 2*D := hqr ▸ hq
      have hco : p.2.Coprime (2*(p.1/2)) := hqr ▸ hc
      have hmem := evenProjection_mem hr hQ ho hco
      have hpc := cosinePacket_eq_even_prefix hr hQ ho hco L
      rw [← hqr] at hmem hpc
      obtain ⟨q,a⟩ := p
      change evenProjection (q,a) ∈ T
      apply mem_filter.mpr
      refine ⟨hmem, ?_⟩
      rw [← hpc]
      rw [rationalCenter_coe (by omega : q ≠ 0) hc] at hv
      exact hv
    · rintro ⟨q,a⟩ ha ⟨q',a'⟩ hb hij
      obtain ⟨hDq, _, haq, hca, _, _⟩ := mem_squarefreeShell.mp (mem_filter.mp ha).1
      obtain ⟨hDq', _, haq', hcb, _, _⟩ := mem_squarefreeShell.mp (mem_filter.mp hb).1
      have hq := heq (q,a) ha
      have hq' := heq (q',a') hb
      obtain ⟨h1,h2⟩ := Prod.mk.inj hij
      change q/2 = q'/2 at h1
      have hqeq : q = q' := by omega
      subst q'
      have hd : 2 ∣ q := ⟨q/2, hq⟩
      have hoa : Odd a := Nat.coprime_two_right.mp (hca.of_dvd_right hd)
      have hob : Odd a' := Nat.coprime_two_right.mp (hcb.of_dvd_right hd)
      exact Prod.ext rfl (mod_odd_inj_of_lt_double (hhalf (q,a) ha) hoa hob
        (by omega) (by omega) h2)
  have hsplit : O.card + E.card = S.card := by
    exact card_filter_add_card_filter_not (s := S) (fun p => Odd p.1)
  have hreal : (O.card : ℝ) + (E.card : ℝ) = S.card := by exact_mod_cast hsplit
  have hor : (O.card : ℝ) ≤ T.card := by exact_mod_cast ho
  have her : (E.card : ℝ) ≤ T.card := by exact_mod_cast he
  change (S.card : ℝ) ≤ 2*(T.card : ℝ)
  linarith only [hreal, hor, her]

theorem squarefreeShell_card_le
    (h L m : ℕ) (hh : 6 ≤ h) (hm : 0 < m)
    (hmL : m ≤ L / 10000) (hmh : m ≤ 2*h - 10)
    (hhalf : ∀ M : ℕ,
      volume.real (prefixSuperlevel (cosinePacket M) ((M : ℝ) / 2)) ≤
        2 * (21 / 25 : ℝ) ^ M) :
    ((squarefreeShell (2^h) L).card : ℝ) ≤
      (128000 * poleCountConstant) * ((2:ℝ)^h)^2 * poleCountBeta^m := by
  let D : ℕ := 2^h
  have hD : 3 ≤ D := by
    dsimp [D]
    exact (show 3 ≤ (2:ℕ)^6 by norm_num).trans (Nat.pow_le_pow_right (by decide) hh)
  have h1 := squarefreeShell_card_le_large_odd D L hD
  have h2 := largeOddPrefix_card_le_short (2*D) L m hm hmL
  have h3 := goodOddShort_card_le D m (by omega) hm (dyadic_short_scale h m hh hmh)
    (cosinePrefix_superlevel_tail hhalf m)
  apply h1.trans
  calc
    _ ≤ 2*(2000*((goodOddShort (2*D) m).card:ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 2*(2000*(32*poleCountConstant*(D:ℝ)^2*poleCountBeta^m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by norm_num)
    _ = _ := by dsimp [D]; push_cast; ring

end PacketWidePrincipal

namespace PacketWidePrincipal

open Finset Filter
open scoped BigOperators Topology

noncomputable def dyadicDamping (u h : ℕ) : ℝ :=
  min 1 ((2 : ℝ) ^ (h + 1) / (u : ℝ)^4)

theorem dyadicDamping_nonneg (u h : ℕ) : 0 ≤ dyadicDamping u h := by
  unfold dyadicDamping
  exact le_min (by norm_num) (by positivity)

theorem dyadicDamping_le_one (u h : ℕ) : dyadicDamping u h ≤ 1 := min_le_left ..

private lemma finiteGeom_le_of_lt_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ h ∈ range N, x^h) ≤ 1 / (1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx0 _)

private lemma finiteGeom_le_of_one_lt (x : ℝ) (hx : 1 < x) (N : ℕ) :
    (∑ h ∈ range N, x^h) ≤ x^N / (x-1) := by
  apply (le_div_iff₀ (sub_pos.mpr hx)).2
  rw [geom_sum_mul]
  exact sub_le_self _ (by norm_num)

theorem dyadicDamping_geom (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγ2 : 1 < 2*γ)
    (u K : ℕ) (hu : 0 < u) :
    (∑ h ∈ range K, γ^h * dyadicDamping u h) ≤
      (2/(2*γ-1) + 1/(1-γ)) * γ^(4 * Nat.log 2 u) := by
  let M := 4 * Nat.log 2 u
  let W : ℕ → ℝ := fun h => γ^h * dyadicDamping u h
  have hWu (h : ℕ) : 0 ≤ W h := mul_nonneg (pow_nonneg hγ0.le _) (dyadicDamping_nonneg _ _)
  have hU : (2 : ℝ)^M ≤ (u : ℝ)^4 := by
    dsimp [M]
    rw [Nat.mul_comm, pow_mul]
    have hnat := Nat.pow_log_le_self 2 hu.ne'
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat) 4
  have h1 (h : ℕ) : W h ≤ (2 / (2 : ℝ)^M) * (2*γ)^h := by
    calc
      W h ≤ γ^h * ((2:ℝ)^(h+1) / (u:ℝ)^4) :=
        mul_le_mul_of_nonneg_left (min_le_right ..) (pow_nonneg hγ0.le _)
      _ ≤ γ^h * ((2:ℝ)^(h+1) / (2:ℝ)^M) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hU) (pow_nonneg hγ0.le _)
      _ = _ := by rw [pow_succ (2:ℝ), mul_pow]; ring
  have h2 (h : ℕ) : W h ≤ γ^h :=
    mul_le_of_le_one_right (pow_nonneg hγ0.le _) (dyadicDamping_le_one _ _)
  have h3 : (∑ h ∈ range M, W h) ≤ (2/(2*γ-1)) * γ^M := by
    calc
      _ ≤ ∑ h ∈ range M, (2 / (2 : ℝ)^M) * (2*γ)^h := sum_le_sum fun h _ => h1 h
      _ = (2 / (2 : ℝ)^M) * (∑ h ∈ range M, (2*γ)^h) := (mul_sum ..).symm
      _ ≤ (2 / (2 : ℝ)^M) * ((2*γ)^M/(2*γ-1)) :=
        mul_le_mul_of_nonneg_left (finiteGeom_le_of_one_lt _ hγ2 _) (by positivity)
      _ = _ := by
        rw [mul_pow]
        have hpow : (2 : ℝ)^M ≠ 0 := by positivity
        have hden : 2*γ-1 ≠ 0 := (sub_pos.mpr hγ2).ne'
        field_simp
  have h4 : (∑ h ∈ range (max K M-M), W (M+h)) ≤ (1/(1-γ)) * γ^M := by
    calc
      _ ≤ ∑ h ∈ range (max K M-M), γ^(M+h) := sum_le_sum fun h _ => h2 _
      _ = γ^M * (∑ h ∈ range (max K M-M), γ^h) := by simp only [pow_add, mul_sum]
      _ ≤ γ^M * (1/(1-γ)) :=
        mul_le_mul_of_nonneg_left (finiteGeom_le_of_lt_one _ hγ0.le hγ1 _) (by positivity)
      _ = _ := mul_comm ..
  change (∑ h ∈ range K, W h) ≤ _
  calc
    _ ≤ ∑ h ∈ range (max K M), W h :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left ..)) (fun h _ _ => hWu h)
    _ = (∑ h ∈ range M, W h) + (∑ h ∈ range (max K M-M), W (M+h)) := by
      simpa only [Nat.add_sub_of_le (le_max_right K M)] using
        sum_range_add W M (max K M-M)
    _ ≤ (2/(2*γ-1))*γ^M + (1/(1-γ))*γ^M := add_le_add h3 h4
    _ = _ := by dsimp [M]; ring

theorem shiftedPolynomial_geometric_le {α γ : ℝ} (hα0 : 0 < α) (hαγ : α < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, ((h : ℝ)+2)^2 * α^h ≤ C*γ^h := by
  let r := α/γ
  have hγ0 : 0 < γ := hα0.trans hαγ
  have hr0 : 0 < r := div_pos hα0 hγ0
  have hr1 : r < 1 := (div_lt_one hγ0).2 hαγ
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max 1 B / r^2, div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (pow_pos hr0 _), fun h => ?_⟩
  have hb := hB (Set.mem_range_self (h+2))
  have hb' : ((h:ℝ)+2)^2 * r^h * r^2 ≤ max 1 B := by
    apply le_trans _ (le_max_right _ _)
    simpa only [Nat.cast_add, Nat.cast_ofNat, pow_add r, mul_assoc] using hb
  have hh := (le_div_iff₀ (pow_pos hr0 2)).2 hb'
  have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg hγ0.le h)
  convert hm using 1
  dsimp [r]
  rw [div_pow]
  have hpow : γ^h ≠ 0 := pow_ne_zero _ hγ0.ne'
  field_simp

theorem dyadicWeightedRate {β γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : γ < 1) (hγ2 : 1 < 2*γ) (hβγ : β^2 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u L K : ℕ, 0 < u → K ≤ 2*L+4 →
      (∑ h ∈ range K, ((h : ℝ)+2)^2 * β^(min (2*h-10) (L/10000)) *
        dyadicDamping u h) ≤
      C * (γ^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * β^(L/10000)) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt (sq_nonneg β) hβγ
  have hβ10 : 0 < β^10 := pow_pos hβ0 _
  obtain ⟨C0, hC0, hpoly⟩ := shiftedPolynomial_geometric_le (pow_pos hβ0 2) hβγ
  let C1 := C0/β^10 * (2/(2*γ-1) + 1/(1-γ))
  have hC1 : 0 < C1 := by
    dsimp [C1]
    exact mul_pos (div_pos hC0 hβ10) (add_pos (div_pos (by norm_num) (sub_pos.mpr hγ2))
      (div_pos (by norm_num) (sub_pos.mpr hγ1)))
  refine ⟨max C1 144, hC1.trans_le (le_max_left ..), ?_⟩
  intro u L K hu hK
  have hterm (h : ℕ) (hh : h ∈ range K) :
      ((h : ℝ)+2)^2 * β^(min (2*h-10) (L/10000)) * dyadicDamping u h ≤
      (C0/β^10) * (γ^h * dyadicDamping u h) + (6*((L:ℝ)+1))^2 * β^(L/10000) := by
    have hmin : β^(min (2*h-10) (L/10000)) ≤ β^(2*h-10) + β^(L/10000) := by
      rcases le_total (2*h-10) (L/10000) with h₁ | h₁
      · rw [min_eq_left h₁]
        exact le_add_of_nonneg_right (pow_nonneg hβ0.le _)
      · rw [min_eq_right h₁]
        exact le_add_of_nonneg_left (pow_nonneg hβ0.le _)
    have hs : β^(2*h-10) ≤ (β^2)^h / β^10 := by
      apply (le_div_iff₀ hβ10).2
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_of_le_one hβ0.le hβ1.le (by omega)
    have hfirst : ((h:ℝ)+2)^2*β^(2*h-10) ≤ C0/β^10*γ^h := by
      calc
        _ ≤ ((h:ℝ)+2)^2*((β^2)^h / β^10) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        _ = (((h:ℝ)+2)^2*(β^2)^h)/β^10 := by ring
        _ ≤ (C0*γ^h)/β^10 := div_le_div_of_nonneg_right (hpoly h) hβ10.le
        _ = _ := by ring
    have hsmall : (h:ℝ)+2 ≤ 6*((L:ℝ)+1) := by
      have hnat : h+2 ≤ 6*(L+1) := by have := mem_range.mp hh; omega
      exact_mod_cast hnat
    have hlast : ((h:ℝ)+2)^2*β^(L/10000) * dyadicDamping u h ≤
        (6*((L:ℝ)+1))^2 * β^(L/10000) := by
      apply (mul_le_of_le_one_right (by positivity) (dyadicDamping_le_one _ _)).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsmall _)
        (pow_nonneg hβ0.le _)
    calc
      _ ≤ (((h:ℝ)+2)^2 * (β^(2*h-10) + β^(L/10000))) * dyadicDamping u h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (sq_nonneg _))
          (dyadicDamping_nonneg _ _)
      _ = ((h:ℝ)+2)^2*β^(2*h-10)*dyadicDamping u h +
          ((h:ℝ)+2)^2*β^(L/10000)*dyadicDamping u h := by ring
      _ ≤ (C0/β^10*γ^h)*dyadicDamping u h + (6*((L:ℝ)+1))^2*β^(L/10000) :=
        by exact add_le_add (mul_le_mul_of_nonneg_right hfirst (dyadicDamping_nonneg _ _)) hlast
      _ = _ := by ring
  have hhead :
      C0/β^10 * (∑ h ∈ range K, γ^h * dyadicDamping u h) ≤ C1*γ^(4 * Nat.log 2 u) := by
    dsimp [C1]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (dyadicDamping_geom γ hγ0 hγ1 hγ2 u K hu) (by positivity)
  have htail : (K:ℝ) * ((6*((L:ℝ)+1))^2 * β^(L/10000))
      ≤ 144 * (((L:ℝ)+1)^3 * β^(L/10000)) := by
    have hKr : (K:ℝ) ≤ 4*((L:ℝ)+1) := by
      exact_mod_cast (show K ≤ 4*(L+1) by omega)
    apply (mul_le_mul_of_nonneg_right hKr (by positivity)).trans
    ring_nf
    rfl
  calc
    _ ≤ ∑ h ∈ range K, ((C0/β^10) * (γ^h * dyadicDamping u h) +
        (6*((L:ℝ)+1))^2 * β^(L/10000)) := sum_le_sum hterm
    _ = (C0/β^10) * (∑ h ∈ range K, γ^h * dyadicDamping u h) +
        (K:ℝ) * ((6*((L:ℝ)+1))^2 * β^(L/10000)) := by
      rw [sum_add_distrib, ← mul_sum]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply (add_le_add hhead htail).trans
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end PacketWidePrincipal

namespace PacketWidePrincipal

open Finset MeasureTheory
open scoped BigOperators

def poleMajorArcs (n U : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (U : ℝ) / ((q : ℝ) * n)}

def poleOwnedArc (n P q a : ℕ) : Set ℝ :=
  {t | |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)}

def polePacketBand (L : ℕ) : Set ℝ :=
  {t | 1/2 < cosinePacket L t / (L : ℝ)}

def poleMask (n P U L q a : ℕ) : Set ℝ :=
  poleOwnedArc n P q a ∩ (polePacketBand L \ poleMajorArcs n U)

noncomputable def polePhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def poleGeomSum (n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, polePhase ((k : ℝ)*β)

private theorem norm_polePhase (x : ℝ) : ‖polePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem polePhase_pow (j : ℕ) (β : ℝ) :
    polePhase ((j : ℝ) * β) = polePhase β ^ j := by
  unfold polePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_poleGeomSum_le (n : ℕ) (β : ℝ) : ‖poleGeomSum n β‖ ≤ n := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖polePhase ((k : ℝ)*β)‖ := norm_sum_le _ _
    _ = n := by simp [norm_polePhase]

/-- The chord bound and geometric-series argument specialize the proof of
`goldbach_geometric_sum_le_inv_twice_round_distance` in goldbach-proofs PR
2486 (revision f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f) to the central period.
The multiplicative estimate includes the offset zero. -/
theorem abs_mul_norm_poleGeomSum_le_half (n : ℕ) {β : ℝ} (hβ : |β| ≤ 1/2) :
    |β| * ‖poleGeomSum n β‖ ≤ 1/2 := by
  have harg : |Real.pi * β| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, show Real.pi / 2 = Real.pi * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left hβ Real.pi_pos.le
  have hsin : 2 * |β| ≤ |Real.sin (Real.pi * β)| := calc
    _ = 2 / Real.pi * |Real.pi * β| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin harg
  have hchord : 4 * |β| ≤ ‖polePhase β - 1‖ := by
    unfold polePhase
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * Real.pi * β) / 2 = Real.pi * β by ring, Real.norm_eq_abs, abs_mul]
    norm_num
    linarith
  have hprod : ‖poleGeomSum n β‖ * ‖polePhase β - 1‖ ≤ 2 := by
    unfold poleGeomSum
    simp_rw [polePhase_pow]
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖polePhase β ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, norm_polePhase]
  linarith only [(mul_le_mul_of_nonneg_left hchord (norm_nonneg (poleGeomSum n β))).trans hprod]

private noncomputable def lorentz (r c t : ℝ) := 1 / (r^2 + (t - c)^2)

private theorem lorentzContinuous {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Continuous (lorentz r c) := by
  unfold lorentz
  fun_prop (disch := intro t; positivity)

private theorem lorentzIntegral {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, lorentz r c t) ≤ Real.pi / r := by
  let F := fun t : ℝ => Real.arctan ((t - c) / r) / r
  have deriv (t : ℝ) : HasDerivAt F (lorentz r c t) t := by
    have h := (((Real.hasDerivAt_arctan ((t - c) / r)).comp t
      (((hasDerivAt_id t).sub_const c).div_const r)).div_const r)
    have eq : lorentz r c t = 1 / (1 + ((t - c) / r)^2) * (1 / r) / r := by
      unfold lorentz
      field_simp
    rw [eq]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    ((lorentzContinuous hr c).intervalIntegrable ..)]
  dsimp [F]
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hr.le
  have ha := Real.arctan_lt_pi_div_two ((1 - c) / r)
  have hb := Real.neg_pi_div_two_lt_arctan ((0 - c) / r)
  linarith


noncomputable def poleFunction (n q a : ℕ) (t : ℝ) : ℝ :=
  ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * poleGeomSum (n+1) (t-(a:ℝ)/q)‖^2

noncomputable def poleEnergyTerm (n P U L q a : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (poleMask n P U L q a).indicator (poleFunction n q a) t

private theorem norm_poleGeomSum_sq_le {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : |β| ≤ 1/2) :
    ‖poleGeomSum (n+1) β‖^2 ≤ 8 * lorentz (1 / (n : ℝ)) 0 β := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm := norm_poleGeomSum_le (n+1) β
  push_cast at hnorm
  have hnormSq : ‖poleGeomSum (n+1) β‖^2 ≤ (2 * (n : ℝ))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hnorm, hn1]) _
  have hdecay := pow_le_pow_left₀
    (mul_nonneg (abs_nonneg _) (norm_nonneg (poleGeomSum (n+1) β)))
    (abs_mul_norm_poleGeomSum_le_half (n+1) hβ) 2
  rw [mul_pow, sq_abs] at hdecay
  dsimp [lorentz]
  rw [sub_zero, div_pow, one_pow, mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hfirst := mul_le_mul_of_nonneg_right hnormSq
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)^2)
  rw [show (2*(n:ℝ))^2 * (1/(n:ℝ)^2) = 4 by field_simp; ring] at hfirst
  calc
    _ = ‖poleGeomSum (n+1) β‖^2 * (1/(n:ℝ)^2) + β^2 * ‖poleGeomSum (n+1) β‖^2 := by ring
    _ ≤ 4 + (1/2 : ℝ)^2 := add_le_add hfirst hdecay
    _ ≤ 8 := by norm_num

theorem cosinePacket_continuous (L : ℕ) : Continuous (cosinePacket L) := by
  unfold cosinePacket cosineWave
  fun_prop

private theorem poleMajorArcs_measurable (n U : ℕ) : MeasurableSet (poleMajorArcs n U) := by
  let Index := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ U ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
  have cover : poleMajorArcs n U = ⋃ i : Index, poleOwnedArc n U i.val.1 i.val.2 := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hQ, ha, hc⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1,
        i.property.2.2.2, hi⟩
  rw [cover]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

theorem poleMask_measurable (n P U L q a : ℕ) : MeasurableSet (poleMask n P U L q a) := by
  have hk : Continuous (fun t => cosinePacket L t / (L : ℝ)) :=
    (cosinePacket_continuous L).div_const _
  exact ((isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet).inter
    ((isOpen_lt continuous_const hk).measurableSet.diff (poleMajorArcs_measurable n U))

theorem poleFunction_continuous (n q a : ℕ) : Continuous (poleFunction n q a) := by
  unfold poleFunction poleGeomSum polePhase
  fun_prop

theorem poleTerm_integrable (n P U L q a : ℕ) :
    IntervalIntegrable ((poleMask n P U L q a).indicator (poleFunction n q a)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    ((poleFunction_continuous ..).intervalIntegrable (μ := volume) 0 1)).indicator
      (poleMask_measurable ..)

theorem poleEnergyTerm_nonneg (n P U L q a : ℕ) : 0 ≤ poleEnergyTerm n P U L q a := by
  apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
  intro t
  by_cases ht : t ∈ poleMask n P U L q a
  · rw [Set.indicator_of_mem ht]
    exact sq_nonneg _
  · rw [Set.indicator_of_notMem ht]

theorem poleEnergyTerm_eq_zero_of_not_squarefree (n P U L : ℕ) {q : ℕ} (a : ℕ)
    (hq : ¬Squarefree q) : poleEnergyTerm n P U L q a = 0 := by
  have hzero : poleFunction n q a = 0 := by
    funext t
    simp [poleFunction, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  simp [poleEnergyTerm, hzero]

theorem poleEnergyTerm_eq_zero_of_center_small (n P U L q a : ℕ) (hL : 0 < L)
    (hvar : ∀ t ∈ poleOwnedArc n P q a,
      |cosinePacket L ((a:ℝ)/q) - cosinePacket L t| ≤ (1/10000 : ℝ))
    (hsmall : cosinePacket L ((a:ℝ)/q) ≤ (4999/10000 : ℝ)*(L:ℝ)) :
    poleEnergyTerm n P U L q a = 0 := by
  have he : poleMask n P U L q a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hl : (0:ℝ) < L := by exact_mod_cast hL
    have hl1 : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hh := hvar _ ht.1
    have hhigh : (1/2 : ℝ) < cosinePacket L t / (L:ℝ) := ht.2.1
    have hh' := (lt_div_iff₀ hl).1 hhigh
    have hlam := neg_abs_le (cosinePacket L ((a:ℝ)/q) - cosinePacket L t)
    linarith only [hsmall, hh, hh', hlam, hl1]
  simp [poleEnergyTerm, he]

private theorem poleFunction_le_lorentz {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (a : ℕ)
    {t : ℝ} (ht : |t - (a:ℝ)/q| ≤ 1/2) :
    poleFunction n q a t ≤ (8/(q.totient:ℝ)^2) * lorentz (1/(n:ℝ)) ((a:ℝ)/q) t := by
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold poleFunction
  rw [norm_mul, norm_div, Complex.norm_natCast, mul_pow, div_pow]
  calc
    _ ≤ (1/(q.totient:ℝ)^2) * ‖poleGeomSum (n+1) (t-(a:ℝ)/q)‖^2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) hμ 2)
          (sq_nonneg _)) (sq_nonneg _)
    _ ≤ (1/(q.totient:ℝ)^2) * (8 * lorentz (1/(n:ℝ)) 0 (t-(a:ℝ)/q)) :=
      mul_le_mul_of_nonneg_left (norm_poleGeomSum_sq_le hn ht) (by positivity)
    _ = _ := by simp only [lorentz, sub_zero]; ring

theorem poleEnergyTerm_le {n P U L q a : ℕ} (hn : 0 < n) (hU : 0 < U)
    (hq : 0 < q) (ha : a ≤ q) (hcop : a.Coprime q)
    (hoffset : ∀ t ∈ poleOwnedArc n P q a, |t - (a:ℝ)/q| ≤ 1/2) :
    poleEnergyTerm n P U L q a ≤
      16 * Real.pi * (n:ℝ) * min 1 ((q:ℝ)/(U:ℝ)) / (q.totient:ℝ)^2 := by
  let c : ℝ := (a:ℝ)/q
  let S := poleMask n P U L q a
  let f := poleFunction n q a
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hUR : (0:ℝ) < U := Nat.cast_pos.mpr hU
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hLor (r : ℝ) (hr : 0 < r)
      (hineq : ∀ t ∈ S, lorentz (1/(n:ℝ)) c t ≤ 2*lorentz r c t) :
      poleEnergyTerm n P U L q a ≤ (16/(q.totient:ℝ)^2) * (Real.pi / r) := by
    calc
      _ ≤ ∫ t in (0:ℝ)..1, (16/(q.totient:ℝ)^2) * lorentz r c t := by
        apply intervalIntegral.integral_mono_on (by norm_num) (poleTerm_integrable ..)
          (((lorentzContinuous hr c).intervalIntegrable ..).const_mul _)
        intro t _
        change S.indicator f t ≤ _
        by_cases ht : t ∈ S
        · rw [Set.indicator_of_mem ht]
          apply (poleFunction_le_lorentz hn hq _ (hoffset _ ht.1)).trans
          exact (mul_le_mul_of_nonneg_left (hineq t ht) (by positivity :
            0 ≤ (8/(q.totient:ℝ)^2))).trans_eq (by ring)
        · rw [Set.indicator_of_notMem ht]
          unfold lorentz
          positivity
      _ = (16/(q.totient:ℝ)^2) * (∫ t in (0:ℝ)..1, lorentz r c t) :=
        intervalIntegral.integral_const_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (lorentzIntegral hr _) (by positivity)
  by_cases hqU : q ≤ U
  · let r : ℝ := (U:ℝ)/((q:ℝ)*n)
    have hr : 0 < r := by dsimp [r]; positivity
    have hineq (t : ℝ) (ht : t ∈ S) :
        lorentz (1/(n:ℝ)) c t ≤ 2*lorentz r c t := by
      have hlarge : r < |t-c| := by
        by_contra! hc
        exact ht.2.2 ⟨q, a, hq, hqU, ha, hcop, hc⟩
      have hsq := pow_le_pow_left₀ hr.le hlarge.le 2
      rw [sq_abs] at hsq
      unfold lorentz
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hsq, sq_nonneg (1/(n:ℝ))]
    apply (hLor r hr hineq).trans_eq
    rw [min_eq_right ((div_le_one hUR).2 (by exact_mod_cast hqU))]
    dsimp [r]
    field_simp
  · let r : ℝ := 1/(n:ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    have hineq (t : ℝ) (_ht : t ∈ S) :
        lorentz (1/(n:ℝ)) c t ≤ 2*lorentz r c t := by
      change lorentz r c t ≤ 2*lorentz r c t
      linarith only [show 0 ≤ lorentz r c t by unfold lorentz; positivity]
    apply (hLor r hr hineq).trans_eq
    rw [min_eq_left ((one_le_div hUR).2 (by exact_mod_cast (show U ≤ q by omega))), mul_one]
    dsimp [r]
    field_simp

end PacketWidePrincipal

namespace PacketWidePrincipal

open Set Filter Real
open scoped Topology

def poleLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

def poleLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

noncomputable def poleCutoff (exponent : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ exponent⌋₊

theorem poleLength_pos (n : ℕ) : 0 < poleLength n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem poleLog_pos (n : ℕ) : 0 < poleLog n :=
  Nat.log_pos (by decide) (by omega)

theorem poleLog_le_length {n : ℕ} (hn : 2 ≤ n) : poleLog n ≤ 2*poleLength n+2 := by
  have hn' : n ≠ 0 := by omega
  have hlog := Nat.log_mono_right (b:=2) (show n+2 ≤ n*2 by omega)
  rw [Nat.log_mul_base (by decide) hn'] at hlog
  have hlen : Nat.log 2 n / 2 ≤ poleLength n := le_max_right ..
  dsimp [poleLog]
  omega

theorem pole_log_comparison {n : ℕ} (hn : 2 ≤ n) : 1 + Real.log n ≤ 2*poleLog n := by
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn₂ : (n:ℝ) ≤ (2:ℝ)^(poleLog n+1) := by
    exact_mod_cast (show n ≤ 2^(poleLog n+1) from
      (Nat.le_add_right n 2).trans (Nat.lt_pow_succ_log_self (by decide) (n+2)).le)
  have hp := Real.log_le_log hnR hn₂
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hp
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hl' : 2 ≤ poleLog n := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hl : (2:ℝ) ≤ poleLog n := by exact_mod_cast hl'
  have hm := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ ((poleLog n : ℝ)+1))
  have hh := hp.trans hm
  linarith only [hh, hl]

theorem poleCutoff_le (exponent : ℝ) (hExponent : exponent ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    poleCutoff exponent n ≤ n := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold poleCutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR hExponent).trans_eq
    (Real.rpow_one (n:ℝ))

theorem poleLength_tendsto : Tendsto poleLength atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro a
  refine ⟨2^(2*a), fun n hn => ?_⟩
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hlen : Nat.log 2 n / 2 ≤ poleLength n := le_max_right ..
  omega

theorem poleLog_tendsto : Tendsto poleLog atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro a
  refine ⟨2^a, fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right n 2))

theorem poleDoubleLog_tendsto : Tendsto (fun n => Nat.log 2 (poleLog n)) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [((tendsto_atTop.1 poleLog_tendsto) (2^a))] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem poleShortLength_tendsto : Tendsto (fun n => poleLength n / 10000) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [((tendsto_atTop.1 poleLength_tendsto) (a*10000))] with n hn
  omega

theorem pole_ownedArc_targets (exponent : ℝ) (hExponent : exponent < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ q a : ℕ, 0 < q → ∀ t ∈ poleOwnedArc n (poleCutoff exponent n) q a,
      |t - (a:ℝ)/q| ≤ 1/2 ∧
      |cosinePacket (poleLength n) ((a:ℝ)/q) - cosinePacket (poleLength n) t| ≤ 1/10000 := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (exponent - 1 / 2) < 1 / 160000 := by
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hExponent)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [show exponent - (1 / 2 : ℝ) = -(1 / 2 - exponent) by ring]
    exact (tendsto_order.1 ht).2 _ (by norm_num)
  filter_upwards [eventually_ge_atTop 4, hsmall] with n h4 hsm q a hq t ht
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hfloor : (poleCutoff exponent n : ℝ) ≤ (n : ℝ) ^ exponent :=
    Nat.floor_le (Real.rpow_nonneg hn.le _)
  have hdist : |t-(a:ℝ)/q| ≤ (n : ℝ) ^ (exponent - 1) := by
    calc
      _ ≤ (poleCutoff exponent n : ℝ) / ((q:ℝ)*(n:ℝ)) := ht
      _ ≤ (poleCutoff exponent n : ℝ) / (n:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn (by
          simpa using mul_le_mul_of_nonneg_right hqr hn.le)
      _ ≤ (n : ℝ) ^ exponent/(n:ℝ) := div_le_div_of_nonneg_right hfloor hn.le
      _ = _ := by rw [Real.rpow_sub hn, Real.rpow_one]
  have hpow : (2:ℝ) ^ poleLength n ≤ (n:ℝ)^(1/2:ℝ) := by
    have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using h4)
    have hlen : poleLength n = Nat.log 2 n / 2 := max_eq_right (by omega)
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) hn.le).2
    rw [← pow_mul]
    exact_mod_cast (show (2:ℕ)^(poleLength n * 2) ≤ n from
      (Nat.pow_le_pow_right (by decide) (by omega : poleLength n * 2 ≤ Nat.log 2 n)).trans
        (Nat.pow_log_le_self _ (by omega : n ≠ 0)))
  constructor
  · exact (hdist.trans (Real.rpow_le_rpow_of_exponent_le hn1
      (by linarith : exponent - 1 ≤ exponent - 1 / 2))).trans (hsm.le.trans (by norm_num))
  · have hd' := hdist
    rw [abs_sub_comm] at hd'
    calc
      _ ≤ 4 * Real.pi * (2:ℝ)^poleLength n * |(a:ℝ)/q-t| :=
        cosinePacket_sub_le _ _ _
      _ ≤ 16 * (n:ℝ)^(1/2:ℝ) * (n : ℝ) ^ (exponent - 1) := by
        gcongr
        nlinarith only [Real.pi_lt_four]
      _ = 16 * (n : ℝ) ^ (exponent - 1 / 2) := by
        rw [mul_assoc, ← Real.rpow_add hn, show (1 / 2 : ℝ) + (exponent - 1) = exponent - 1 / 2 by ring]
      _ ≤ _ := by linarith only [hsm]

noncomputable def poleRate (β γ : ℝ) (n : ℕ) : ℝ :=
  1 / (poleLog n : ℝ)^4 + γ^(4 * Nat.log 2 (poleLog n)) +
    ((poleLength n : ℝ) + 1)^3 * β^(poleLength n / 10000)

theorem poleRate_eventually (β γ C : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ : 4 * γ^4 < 1) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      C * poleRate β γ n ≤ 1 / (1600000 * (1 + Real.log (n:ℝ))^2) := by
  let j : ℕ → ℕ := fun n => poleLength n / 10000
  let k : ℕ → ℕ := fun n => Nat.log 2 (poleLog n)
  have hA : Tendsto (fun n : ℕ => 1 / (poleLog n : ℝ)^2) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp poleLog_tendsto)
    simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, one_div] using ht
  have hB : Tendsto (fun n : ℕ => 4 * (4*γ^4)^(k n)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ 4*γ^4) hγ).comp
      poleDoubleLog_tendsto
    simpa only [mul_zero, Function.comp_def, k] using ht.const_mul (4:ℝ)
  have hC' : Tendsto (fun n : ℕ => (4*10000^5/β)*(↑(j n+1):ℝ)^5*β^(j n+1)) atTop (𝓝 0) := by
    have hJ : Tendsto (fun n => j n+1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(tendsto_atTop.1 poleShortLength_tendsto) b] with n hn
      exact hn.trans (Nat.le_succ _)
    have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 5 hβ0.le hβ1).comp hJ
    simpa only [mul_zero, Function.comp_def, mul_assoc] using ht.const_mul (4*10000^5/β)
  have hall := ((hA.add hB).add hC').const_mul C
  simp only [add_zero, mul_zero] at hall
  have he := (tendsto_order.1 hall).2 (1/6400000 : ℝ) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, he] with n hn he'
  have hu : (0:ℝ) < poleLog n := Nat.cast_pos.mpr (poleLog_pos n)
  have hnormalize : (poleLog n : ℝ)^2 * poleRate β γ n ≤
      1/(poleLog n : ℝ)^2 + 4*(4*γ^4)^(k n) +
        (4*10000^5/β)*(↑(j n+1):ℝ)^5*β^(j n+1) := by
    have hu2 : (poleLog n : ℝ) ≤ (2:ℝ)^(k n+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (poleLog n)).le
    have hB' : (poleLog n : ℝ)^2 * γ^(4*k n) ≤ 4*(4*γ^4)^(k n) := by
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hu2 2)
        (pow_nonneg hγ0.le _)).trans_eq
      have ht : ((2:ℝ)^(k n))^2 = (4:ℝ)^(k n) := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [pow_succ (2:ℝ), mul_pow, ht, pow_mul γ, mul_pow (4:ℝ)]
      ring
    have hul : (poleLog n : ℝ) ≤ 2*((poleLength n : ℝ)+1) := by
      have := poleLog_le_length hn
      exact_mod_cast (show poleLog n ≤ 2*(poleLength n+1) by omega)
    have hlj : (poleLength n : ℝ)+1 ≤ 10000*((↑(j n+1):ℝ)) := by
      have hnat : poleLength n + 1 ≤ 10000*(j n+1) := by dsimp [j]; omega
      exact_mod_cast hnat
    have hC'' : (poleLog n : ℝ)^2 * (((poleLength n:ℝ)+1)^3 * β^(j n)) ≤
        (4*10000^5/β)*(↑(j n+1):ℝ)^5*β^(j n+1) := by
      calc
        _ ≤ (2*((poleLength n:ℝ)+1))^2 * (((poleLength n:ℝ)+1)^3 * β^(j n)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hul _) (by positivity)
        _ = 4*((poleLength n:ℝ)+1)^5 * β^(j n) := by ring
        _ ≤ 4*(10000*(↑(j n+1):ℝ))^5 * β^(j n) := by gcongr
        _ = _ := by rw [pow_succ β]; field_simp
    unfold poleRate
    rw [mul_add, mul_add, show (poleLog n:ℝ)^2*(1/(poleLog n:ℝ)^4) = 1/(poleLog n:ℝ)^2
       by field_simp]
    exact add_le_add (add_le_add le_rfl hB') hC''
  have hM := (mul_le_mul_of_nonneg_left hnormalize hC.le).trans he'.le
  have hlog : 1+Real.log (n:ℝ) ≤ 2*(poleLog n:ℝ) := pole_log_comparison (by omega)
  have hlogp : 0 < 1+Real.log (n:ℝ) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    linarith
  have hrate0 : 0 ≤ poleRate β γ n := by unfold poleRate; positivity
  have hsq := pow_le_pow_left₀ hlogp.le hlog 2
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ C * poleRate β γ n * (1600000 * (2*(poleLog n:ℝ))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num))
        (mul_nonneg hC.le hrate0)
    _ = 6400000 * (C * ((poleLog n:ℝ)^2*poleRate β γ n)) := by ring
    _ ≤ _ := by linarith only [hM]

end PacketWidePrincipal

namespace PacketWidePrincipal

private theorem fractionProduct (S : Finset ℕ) (hs : ∀ p ∈ S, 2≤p) :
    (∏ p ∈ S, (p:ℝ)/((p:ℝ)-1)) ≤ (S.card:ℝ)+1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha := hs a (Finset.mem_insert_self ..)
    have old (p : ℕ) (hp : p∈S) := hs p (Finset.mem_insert_of_mem hp)
    have ha' : 0 < (a:ℝ)-1 := by
      have h : (2:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have notMem : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have sub : S ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨old p hp,hmax p hp⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have cr : (S.card:ℝ)+2 ≤ (a:ℝ) := by exact_mod_cast (show S.card+2≤a by omega)
    rw [Finset.prod_insert notMem,Finset.card_insert_of_notMem notMem,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left (ih old) (div_nonneg (Nat.cast_nonneg _) ha'.le)).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ha').mpr
    linarith

theorem totientLogLower (q : ℕ) (hq : 0<q) :
    (q:ℝ)/(q.totient:ℝ) ≤ (Nat.log 2 q:ℝ)+1 := by
  let S := q.primeFactors
  have hs (p : ℕ) (hp : p∈S) := (Nat.prime_of_mem_primeFactors hp).two_le
  have card : S.card ≤ Nat.log 2 q := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ _p ∈ S, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hs
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have id : (q:ℝ)/(q.totient:ℝ) = ∏ p ∈ S, (p:ℝ)/((p:ℝ)-1) := by
    rw [Finset.prod_div_distrib]
    have pos : 0 < ∏ p ∈ S, ((p:ℝ)-1) := Finset.prod_pos (fun p hp => by
      have h : (2:ℝ)≤p := by exact_mod_cast hs p hp
      linarith)
    apply (div_eq_div_iff hf.ne' pos.ne').mpr
    have formula := congrArg (fun k : ℕ => (k:ℝ)) (Nat.totient_mul_prod_primeFactors q)
    simp only [Nat.cast_mul,Nat.cast_prod] at formula
    change (q:ℝ)*_ = _*(q.totient:ℝ)
    rw [mul_comm _ (q.totient:ℝ)]
    dsimp [S]
    rw [formula]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have h := hs p hp; omega),Nat.cast_one]
  rw [id]
  exact (fractionProduct S hs).trans (by exact_mod_cast (show S.card+1≤Nat.log 2 q+1 by omega))

end PacketWidePrincipal

namespace PacketWidePrincipal

open Finset MeasureTheory Filter
open scoped BigOperators Topology

private def polePairs (P : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 P) ×ˢ (Finset.range (P+1))).filter (fun p => p.2 ≤ p.1 ∧ p.2.Coprime p.1)

private theorem mem_polePairs {P : ℕ} {p : ℕ × ℕ} :
    p ∈ polePairs P ↔ 1 ≤ p.1 ∧ p.1 ≤ P ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 := by
  simp only [polePairs, mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨h1,hP⟩,_⟩, ha,hc⟩
    exact ⟨h1,hP,ha,hc⟩
  · rintro ⟨h1,hP,ha,hc⟩
    exact ⟨⟨⟨h1,hP⟩,by omega⟩,ha,hc⟩

theorem integral_poleEnergy_eq_sum (n P U L : ℕ) :
    (∫ t in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleMask n P U L q a).indicator (poleFunction n q a) t) =
      ∑ p ∈ polePairs P, poleEnergyTerm n P U L p.1 p.2 := by
  have Hi (q : ℕ) : IntervalIntegrable
      (fun t => ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleMask n P U L q a).indicator (poleFunction n q a) t) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum
      ((Finset.range (q+1)).filter (fun a => a.Coprime q))
      (fun a _ => poleTerm_integrable n P U L q a)
  rw [intervalIntegral.integral_finsetSum (fun q _ => Hi q)]
  simp_rw [intervalIntegral.integral_finsetSum (fun a _ => poleTerm_integrable n P U L _ a)]
  rw [polePairs, Finset.sum_filter (fun p : ℕ × ℕ => p.2 ≤ p.1 ∧ p.2.Coprime p.1),
    Finset.sum_product]
  apply sum_congr rfl
  intro q hq
  rw [← Finset.sum_filter]
  have hs : (Finset.range (q+1)).filter (fun a => a.Coprime q) =
      (Finset.range (P+1)).filter (fun a => a ≤ q ∧ a.Coprime q) := by
    ext a
    have hqP := (mem_Icc.mp hq).2
    simp only [mem_filter, mem_range]
    omega
  rw [hs]
  rfl

private theorem two_pow_log_pred_bounds {q : ℕ} (hq : 1 < q) :
    (2:ℕ)^(Nat.log 2 (q-1)) < q ∧ q ≤ 2 * (2:ℕ)^(Nat.log 2 (q-1)) := by
  have hl := Nat.pow_log_le_self 2 (show q-1 ≠ 0 by omega)
  have hr := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q-1)
  rw [pow_succ, mul_comm] at hr
  constructor <;> omega

private theorem squarefreeShell_disjoint (L i j : ℕ) (hij : i ≠ j) :
    Disjoint (squarefreeShell (2^i) L) (squarefreeShell (2^j) L) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hpi,hpi',_⟩ := mem_squarefreeShell.mp hp
  obtain ⟨hpj,hpj',_⟩ := mem_squarefreeShell.mp hq
  rcases lt_or_gt_of_ne hij with h | h
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ, mul_comm] at hle
    omega
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ, mul_comm] at hle
    omega

private theorem poleEnergy_cover (n P u L K b : ℕ) (hL : 0 < L)
    (hK : Nat.log 2 P < K) (hvar : ∀ q a : ℕ, 0 < q →
      ∀ t ∈ poleOwnedArc n P q a,
        |cosinePacket L ((a:ℝ)/q) - cosinePacket L t| ≤ 1/10000) :
    (∑ p ∈ polePairs P, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
      (∑ p ∈ polePairs (2^b), poleEnergyTerm n P (u^4) L p.1 p.2) +
      ∑ h ∈ (Finset.range K).filter (fun h => b ≤ h),
        ∑ p ∈ squarefreeShell (2^h) L, poleEnergyTerm n P (u^4) L p.1 p.2 := by
  classical
  let S := (Finset.range K).filter (fun h => b ≤ h)
  let T := S.biUnion (fun h => squarefreeShell (2^h) L)
  let G := polePairs (2^b) ∪ T
  let E (p : ℕ × ℕ) := poleEnergyTerm n P (u^4) L p.1 p.2
  have hside : Disjoint (polePairs (2^b)) T := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    obtain ⟨h,hh,hph⟩ := mem_biUnion.mp hpt
    have hsix : b ≤ h := (mem_filter.mp hh).2
    have hpow : (2:ℕ)^b ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hsix
    exact (not_lt_of_ge ((mem_polePairs.mp hp).2.1.trans hpow)) (mem_squarefreeShell.mp hph).1
  have hdis : (↑S : Set ℕ).PairwiseDisjoint (fun h => squarefreeShell (2^h) L) :=
    fun i _ j _ hij => squarefreeShell_disjoint L i j hij
  have hzero (p : ℕ × ℕ) (hp : p ∈ polePairs P) (hpG : p ∉ G) : E p = 0 := by
    obtain ⟨hq,hqP,ha,hc⟩ := mem_polePairs.mp hp
    have hlarge : 2^b < p.1 := by
      by_contra! h
      exact hpG (mem_union_left _ (mem_polePairs.mpr ⟨hq,h,ha,hc⟩))
    by_cases hs : Squarefree p.1
    · by_cases hv : cosinePacket L ((p.2 : ℝ)/p.1) ≤ (4999/10000 : ℝ)*(L:ℝ)
      · exact poleEnergyTerm_eq_zero_of_center_small _ _ _ _ _ _ hL (hvar _ _ hq) hv
      · exfalso
        let h := Nat.log 2 (p.1-1)
        have hh1 : b ≤ h := Nat.le_log_of_pow_le (by decide) (by omega)
        have hh2 : h < K := (Nat.log_mono_right (b:=2) (show p.1-1 ≤ P by omega)).trans_lt hK
        have hB : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
        have hd := two_pow_log_pred_bounds (show 1 < p.1 by omega)
        have hal : p.2 < p.1 := by
          by_contra! hbad
          have he : p.2 = p.1 := by omega
          have hc' : p.1.Coprime p.1 := he ▸ hc
          have heq : p.1 = 1 := by simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] using hc'
          omega
        apply hpG
        apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨h, mem_filter.mpr ⟨mem_range.mpr hh2, hh1⟩, mem_squarefreeShell.mpr ?_⟩
        refine ⟨hd.1, hd.2, hal, hc, hs, ?_⟩
        rw [rationalCenter_coe (by omega : p.1 ≠ 0) hc]
        exact lt_of_not_ge hv
    · exact poleEnergyTerm_eq_zero_of_not_squarefree _ _ _ _ _ hs
  calc
    _ = ∑ p ∈ (polePairs P).filter (fun p => p ∈ G), E p := by
      rw [sum_filter]
      exact sum_congr rfl fun p hp => by
        by_cases hh : p ∈ G
        · rw [ite_eq_left hh]
        · rw [ite_eq_right hh]
          exact hzero p hp hh
    _ ≤ ∑ p ∈ G, E p :=
      sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
        (fun p _ _ => poleEnergyTerm_nonneg _ _ _ _ _ _)
    _ = _ := by
      dsimp only [G,T]
      rw [sum_union hside, sum_biUnion hdis]

private theorem poleEnergy_low (n P u L B : ℕ) (hn : 0 < n) (hu : 0 < u)
    (hoffset : ∀ q a : ℕ, 0 < q →
      ∀ t ∈ poleOwnedArc n P q a, |t-(a:ℝ)/q| ≤ 1/2) :
    (∑ p ∈ polePairs B, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
      ((B:ℝ)*(B+1)*(16*Real.pi*B)) * (n:ℝ) * (1/(u:ℝ)^4) := by
  have hcard : (polePairs B).card ≤ B*(B+1) := by
    unfold polePairs
    apply (card_filter_le _ _).trans
    simp [card_product, Nat.card_Icc]
  have hsingle (p : ℕ × ℕ) (hp : p ∈ polePairs B) :
      poleEnergyTerm n P (u^4) L p.1 p.2 ≤ 16*Real.pi*B*(n:ℝ)/(u:ℝ)^4 := by
    obtain ⟨hp₁,hq,ha,hc⟩ := mem_polePairs.mp hp
    have ht := poleEnergyTerm_le (L := L) hn (pow_pos hu 4) hp₁ ha hc (hoffset _ _ hp₁)
    have hqR : (p.1:ℝ) ≤ B := by exact_mod_cast hq
    have hφ : (1:ℝ) ≤ p.1.totient := by exact_mod_cast Nat.totient_pos.mpr hp₁
    have hφSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hφ 2
    have hmin : min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) ≤ B/(u:ℝ)^4 := by
      rw [Nat.cast_pow]
      exact (min_le_right ..).trans (div_le_div_of_nonneg_right hqR (by positivity))
    have hminPos : 0 ≤ min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) :=
      le_min (by norm_num) (by positivity)
    calc
      _ ≤ 16*Real.pi*(n:ℝ) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) / (p.1.totient:ℝ)^2 := ht
      _ ≤ 16*Real.pi*(n:ℝ) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) :=
        div_le_self (mul_nonneg (by positivity) hminPos) (by simpa using hφSq)
      _ ≤ 16*Real.pi*(n:ℝ) * (B/(u:ℝ)^4) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _p ∈ polePairs B, 16*Real.pi*B*(n:ℝ)/(u:ℝ)^4 := sum_le_sum hsingle
    _ = ((polePairs B).card : ℝ) * (16*Real.pi*B*(n:ℝ)/(u:ℝ)^4) := by simp [nsmul_eq_mul]
    _ ≤ ((B:ℝ)*(B+1)) * (16*Real.pi*B*(n:ℝ)/(u:ℝ)^4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

private noncomputable def highShellConstant : ℝ := 128000 * poleCountConstant * (16 * Real.pi)

private theorem poleEnergy_high_shell (n P u L h : ℕ) (hn : 0 < n) (hu : 0 < u)
    (hL : 10000 ≤ L) (hh : 6 ≤ h)
    (hoffset : ∀ q a : ℕ, 0 < q →
      ∀ t ∈ poleOwnedArc n P q a, |t-(a:ℝ)/q| ≤ 1/2)
    (hhalf : ∀ M : ℕ, volume.real (prefixSuperlevel (cosinePacket M) ((M:ℝ)/2)) ≤
      2*(21/25:ℝ)^M) :
    (∑ p ∈ squarefreeShell (2^h) L, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
      highShellConstant * (n:ℝ) *
        (((h:ℝ)+2)^2 * poleCountBeta^(min (2*h-10) (L/10000)) * dyadicDamping u h) := by
  let D : ℕ := 2^h
  let m : ℕ := min (2*h-10) (L/10000)
  let S := squarefreeShell D L
  let V := 16*Real.pi*(n:ℝ) * (((h:ℝ)+2)^2/(D:ℝ)^2) * dyadicDamping u h
  have hm : 0 < m := lt_min (by omega) (by omega)
  have hDR : (0:ℝ) < D := by dsimp [D]; positivity
  have hV : 0 ≤ V := mul_nonneg (by positivity) (dyadicDamping_nonneg _ _)
  have hsingle (p : ℕ × ℕ) (hp : p ∈ S) :
      poleEnergyTerm n P (u^4) L p.1 p.2 ≤ V := by
    obtain ⟨hp₁,hq,ha,hc,_,_⟩ := mem_squarefreeShell.mp hp
    have hpos : 0 < p.1 := by omega
    have hφ : (0:ℝ) < p.1.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
    have hpU : (p.1:ℝ) ≤ (2:ℝ)^(h+1) := by
      rw [pow_succ, mul_comm]
      dsimp [D] at hq
      exact_mod_cast hq
    have hlog : Nat.log 2 p.1 ≤ h+1 := by
      have hlog' := Nat.log_mono_right (b:=2) hq
      rw [mul_comm, ← pow_succ, Nat.log_pow (by decide)] at hlog'
      exact hlog'
    have hratio : 1/(p.1.totient:ℝ)^2 ≤ ((h:ℝ)+2)^2/(D:ℝ)^2 := by
      have htot := totientLogLower p.1 hpos
      have hDq : (D:ℝ) ≤ p.1 := by exact_mod_cast hp₁.le
      have hlogR : (Nat.log 2 p.1:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast hlog
      have hbound : (D:ℝ)/(p.1.totient:ℝ) ≤ (h:ℝ)+2 :=
        (div_le_div_of_nonneg_right hDq hφ.le).trans (htot.trans (by linarith only [hlogR]))
      have hInv : 1/(p.1.totient:ℝ) ≤ ((h:ℝ)+2)/(D:ℝ) := by
        apply (div_le_div_iff₀ hφ hDR).2
        simpa only [one_mul] using (div_le_iff₀ hφ).mp hbound
      simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by positivity) hInv 2
    have hDamp : min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) ≤ dyadicDamping u h := by
      apply min_le_min le_rfl
      rw [Nat.cast_pow]
      exact div_le_div_of_nonneg_right hpU (by positivity)
    have hDampPos : 0 ≤ min (1:ℝ) ((p.1:ℝ)/(↑(u^4):ℝ)) :=
      le_min (by norm_num) (by positivity)
    apply (poleEnergyTerm_le hn (pow_pos hu _) hpos ha.le hc (hoffset _ _ hpos)).trans
    dsimp [V]
    rw [show (16*Real.pi*(n:ℝ) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) / (p.1.totient:ℝ)^2) =
      (16*Real.pi*(n:ℝ)) * (1/(p.1.totient:ℝ)^2) * min 1 ((p.1:ℝ)/(↑(u^4):ℝ)) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hDamp hDampPos (by positivity)
  have hcard : (S.card:ℝ) ≤ (128000*poleCountConstant)*(D:ℝ)^2*poleCountBeta^m := by
    simpa only [D, S, Nat.cast_pow, Nat.cast_ofNat] using
      squarefreeShell_card_le h L m hh hm (min_le_right ..) (min_le_left ..) hhalf
  calc
    _ ≤ ∑ _p ∈ S, V := sum_le_sum hsingle
    _ = (S.card:ℝ) * V := by simp [nsmul_eq_mul]
    _ ≤ ((128000*poleCountConstant)*(D:ℝ)^2*poleCountBeta^m) * V :=
      mul_le_mul_of_nonneg_right hcard hV
    _ = _ := by
      dsimp only [V, m, highShellConstant]
      field_simp

noncomputable def poleGamma : ℝ := 70710/100000

theorem poleEnergy_eventually (exponent : ℝ)
    (hExponent : exponent < 1 / 2)
    (hhalf : ∀ M : ℕ, volume.real (prefixSuperlevel (cosinePacket M) ((M:ℝ)/2)) ≤
      2*(21/25:ℝ)^M) :
    ∃ N : ℕ, ∀ n ≥ N,
    (∫ t in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 (poleCutoff exponent n),
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleMask n (poleCutoff exponent n) ((poleLog n)^4) (poleLength n) q a).indicator
          (poleFunction n q a) t) ≤
      (n:ℝ)/(1600000*(1+Real.log (n:ℝ))^2) := by
  have hβ0 : 0 < poleCountBeta := by norm_num [poleCountBeta]
  have hβ1 : poleCountBeta < 1 := by norm_num [poleCountBeta]
  have hγ0 : 0 < poleGamma := by norm_num [poleGamma]
  have hγ1 : poleGamma < 1 := by norm_num [poleGamma]
  have hγ2 : 1 < 2*poleGamma := by norm_num [poleGamma]
  have hβγ : poleCountBeta^2 < poleGamma := by norm_num [poleCountBeta, poleGamma]
  have hγ4 : 4*poleGamma^4 < 1 := by norm_num [poleGamma]
  obtain ⟨C0,hC0,hweighted⟩ := dyadicWeightedRate hβ0 hβ1 hγ1 hγ2 hβγ
  let B : ℕ := 2^6
  let C1 : ℝ := (B:ℝ)*(B+1)*(16*Real.pi*B)
  let C2 : ℝ := highShellConstant*C0
  let C := max C1 C2
  have hCs : 0 < highShellConstant := by unfold highShellConstant poleCountConstant; positivity
  have hC1 : 0 < C1 := by dsimp [C1, B]; positivity
  have hC : 0 < C := hC1.trans_le (le_max_left ..)
  have hrate := poleRate_eventually poleCountBeta poleGamma C hβ0 hβ1 hγ0 hγ4 hC
  have hLbig := (tendsto_atTop.1 poleLength_tendsto) 10000
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1, hLbig, pole_ownedArc_targets exponent hExponent, hrate] with n hn hL htargets hrate'
  let P := poleCutoff exponent n
  let u := poleLog n
  let L := poleLength n
  let K := Nat.log 2 n+1
  have hlen0 : 0 < L := poleLength_pos n
  have hK : Nat.log 2 P < K := Nat.lt_succ_of_le (Nat.log_mono_right (poleCutoff_le exponent (by linarith only [hExponent]) n hn))
  have hK' : K ≤ 2*L+4 := by
    have hp : Nat.log 2 n / 2 ≤ L := le_max_right ..
    dsimp [K]
    omega
  have ho (q a : ℕ) (hq : 0 < q) (t : ℝ) (ht : t ∈ poleOwnedArc n P q a) :
      |t-(a:ℝ)/q| ≤ 1/2 := (htargets q a hq t ht).1
  have hv (q a : ℕ) (hq : 0 < q) (t : ℝ) (ht : t ∈ poleOwnedArc n P q a) :
      |cosinePacket L ((a:ℝ)/q)-cosinePacket L t| ≤ 1/10000 := (htargets q a hq t ht).2
  have hcover := poleEnergy_cover n P u L K 6 hlen0 hK hv
  have hlow := poleEnergy_low n P u L B hn (poleLog_pos n) ho
  let W : ℕ → ℝ := fun h =>
    ((h:ℝ)+2)^2 * poleCountBeta^(min (2*h-10) (L/10000)) * dyadicDamping u h
  have hW (h : ℕ) : 0 ≤ W h :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hβ0.le _)) (dyadicDamping_nonneg _ _)
  have hhigh : (∑ h ∈ (Finset.range K).filter (fun h => 6 ≤ h),
      ∑ p ∈ squarefreeShell (2^h) L, poleEnergyTerm n P (u^4) L p.1 p.2) ≤
        C2*(n:ℝ)*(poleGamma^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * poleCountBeta^(L/10000)) := by
    calc
      _ ≤ ∑ h ∈ (Finset.range K).filter (fun h => 6 ≤ h), highShellConstant*(n:ℝ)*W h :=
        sum_le_sum fun h hh => poleEnergy_high_shell n P u L h hn (poleLog_pos n)
          hL (mem_filter.mp hh).2 ho hhalf
      _ = highShellConstant*(n:ℝ) *
          (∑ h ∈ (Finset.range K).filter (fun h => 6 ≤ h), W h) := (mul_sum ..).symm
      _ ≤ highShellConstant*(n:ℝ) * (∑ h ∈ Finset.range K, W h) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun h _ _ => hW h)) (mul_nonneg hCs.le (Nat.cast_nonneg _))
      _ ≤ highShellConstant*(n:ℝ) *
          (C0*(poleGamma^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * poleCountBeta^(L/10000))) :=
        mul_le_mul_of_nonneg_left (hweighted u L K (poleLog_pos n) hK')
          (mul_nonneg hCs.le (Nat.cast_nonneg _))
      _ = _ := by dsimp only [C2]; ring
  rw [integral_poleEnergy_eq_sum]
  apply hcover.trans
  apply (add_le_add hlow hhigh).trans
  calc
    _ ≤ C*(n:ℝ)*(1/(u:ℝ)^4) +
        C*(n:ℝ)*(poleGamma^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * poleCountBeta^(L/10000)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (Nat.cast_nonneg _)) (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Nat.cast_nonneg _)) (by positivity))
    _ = (C * poleRate poleCountBeta poleGamma n) * (n:ℝ) := by dsimp only [poleRate, u, L]; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hrate' (Nat.cast_nonneg (α:=ℝ) n) using 1
      ring

end PacketWidePrincipal

namespace PacketWidePrincipal

open Set MeasureTheory

theorem halfTail_of_intervalTail
    (hTail : ∀ m : ℕ, (∫ t in (0 : ℝ)..1,
      if (m : ℝ) / 2 < ∑ j ∈ Finset.range m,
        Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + 1) * t)
      then (1 : ℝ) else 0) ≤ 2 * (21 / 25 : ℝ) ^ m) :
    ∀ m : ℕ, volume.real (prefixSuperlevel (cosinePacket m) ((m : ℝ) / 2)) ≤
      2 * (21 / 25 : ℝ) ^ m := by
  intro m
  let A := {t : ℝ | (m : ℝ) / 2 < cosinePacket m t}
  have hc : Continuous (cosinePacket m) := by
    unfold cosinePacket cosineWave
    fun_prop
  have hA : MeasurableSet A := measurableSet_lt measurable_const hc.measurable
  have heq : (∫ t in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) t) =
      volume.real (prefixSuperlevel (cosinePacket m) ((m : ℝ) / 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hA, setIntegral_const,
      smul_eq_mul, mul_one]
    congr 1
  rw [← heq]
  have hm := hTail m
  change (∫ t in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) t) ≤ _ at hm
  exact hm

theorem verifiedHalfTail (m : ℕ) :
    volume.real (prefixSuperlevel (cosinePacket m) ((m : ℝ) / 2)) ≤
      2 * (21 / 25 : ℝ) ^ m :=
  halfTail_of_intervalTail Conjectures.Cuts.Taskc47543a5f4a9f338db5e8f4e m

end PacketWidePrincipal


namespace PacketWidePrincipal

private theorem poleMajorArcParameter_eq (n : ℕ) :
    (poleLog n)^4 = (Nat.log 2 (n+2)^2)^2 := by
  rw [← pow_mul]
  rfl

private theorem canonical_poleFunction (n q a : ℕ) :
    poleFunction n q a = fun t : ℝ =>
      ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
        ∑ k ∈ Finset.range (n+1),
          Complex.exp (((2 * Real.pi * ((k:ℝ)*(t-(a:ℝ)/q)) : ℝ) : ℂ) * Complex.I)‖^2 :=
  rfl

end PacketWidePrincipal

/-- The pole energy bound at every fixed power of the denominator cap below one half. -/
theorem PacketMediumUpper.pole_below_sqrt (exponent : ℝ) (hExponent : exponent < 1 / 2) :
    ∃ N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let P := ⌊(n : ℝ) ^ exponent⌋₊
      let B := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)}
      let U := ((Nat.log 2 (n + 2)) ^ 2) ^ 2
      let W := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (U : ℝ) / ((q : ℝ) * n)}
      let S := fun (w : ℕ → ℂ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
        w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ({s : ℝ | |s - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ (B \ W)).indicator
            (fun s => ‖(((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              S (fun _ => (1 : ℂ)) (s - (a : ℝ) / q)‖ ^ 2) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) := by
  simpa only [PacketWidePrincipal.poleMajorArcParameter_eq, PacketWidePrincipal.poleCutoff,
    PacketWidePrincipal.poleLength, PacketWidePrincipal.poleMask, PacketWidePrincipal.poleOwnedArc,
    PacketWidePrincipal.polePacketBand, PacketWidePrincipal.poleMajorArcs,
    PacketWidePrincipal.canonical_poleFunction, PacketWidePrincipal.cosinePacket,
    PacketWidePrincipal.cosineWave, one_mul]
    using PacketWidePrincipal.poleEnergy_eventually exponent hExponent
      PacketWidePrincipal.verifiedHalfTail

end

section

open Finset MeasureTheory Filter
open scoped Topology

-- child 1 zh: 在分母至 n 的 2/7 次幂的窄弧上，控制冻结共振掩码内的 Ramanujan 主项平方能量。
-- child 1 en: Bound the squared energy of the Ramanujan pole on resonant narrow arcs up to the frozen denominator cap.
-- child 2 zh: 在全部共振窄弧上，控制冯·芒戈尔特指数和减去 Ramanujan 主项后的平方能量。
-- child 2 en: Bound the squared energy of the von Mangoldt sum after subtracting the Ramanujan pole on all resonant narrow arcs.

set_option maxHeartbeats 1800000 in
theorem PacketMediumUpper.bin_on_cap_all_heights_half_budget (cap : ℕ → ℕ)
  (pole :
    ∃ N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let P := cap n
      let B := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)}
      let U := ((Nat.log 2 (n + 2)) ^ 2) ^ 2
      let W := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (U : ℝ) / ((q : ℝ) * n)}
      let S := fun (w : ℕ → ℂ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
        w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ({s : ℝ | |s - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ (B \ W)).indicator
            (fun s => ‖(((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              S (fun _ => (1 : ℂ)) (s - (a : ℝ) / q)‖ ^ 2) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2))
  (residual :
    ∃ N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let P := cap n
      let B := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)}
      let S := fun (w : ℕ → ℂ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
        w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ({s : ℝ | |s - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ B).indicator
            (fun s => ‖S (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s - (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              S (fun _ => (1 : ℂ)) (s - (a : ℝ) / q)‖ ^ 2) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2)) :
  (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => if Nat.Prime x4 then Real.log (↑x4 : ℝ) else (0 : ℝ); have x5 : ℕ → ℝ → ℝ := fun (x5 : ℕ) (x6 : ℝ) => ‖∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x7 - if x7 ^ (3 : ℕ) ≤ x5 then x4 x7 else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x7 : ℝ) * x6)) : ℂ) * Complex.I)‖ ^ (2 : ℕ); have x6 : ℕ → ℝ := fun (x6 : ℕ) => (1 : ℝ) + Real.log (↑x6 : ℝ); have x7 : ℕ → ℝ → Set ℝ := fun (x7 : ℕ) (x8 : ℝ) => {x9 : ℝ | x9 ∉ x3 x7 (x2 x7) ∧ (1 / 2 : ℝ) < (∑ x10 ∈ Finset.range (x1 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x10 + (1 : ℕ)) * x9)) / (↑(x1 x7) : ℝ) ∧ x9 ∉ x3 x7 (x2 x7 ^ (2 : ℕ)) ∧ x8 < x5 x7 x9 ∧ x5 x7 x9 ≤ (2 : ℝ) * x8}; ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         x1 x9 / (4 : ℕ) < x12 →           x12 < Nat.log (2 : ℕ) x9 + (3 : ℕ) →             have x15 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * x6 x9 ^ (4 : ℕ));             x15 < (4 : ℝ) * (↑x9 : ℝ) ^ (2 : ℕ) → x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x9 x15 ∩ x3 x9 (cap x9)).indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ (↑x9 : ℝ) / ((200000 : ℝ) * x6 x9 ^ (2 : ℕ))) := by
  classical
  let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
  let P := cap
  let I := fun (n b q a : ℕ) => {t : ℝ |
    |t - (a : ℝ) / q| ≤ (b : ℝ) / ((q : ℝ) * n)}
  let A := fun (n b : ℕ) => {t : ℝ | ∃ q a : ℕ,
    1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧ t ∈ I n b q a}
  let R := fun (n q a : ℕ) => I n (P n) q a ∩
    ({t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range (L n),
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)} \
      A n (((Nat.log 2 (n + 2)) ^ 2) ^ 2))
  let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  let M := fun (n q a : ℕ) (t : ℝ) =>
    (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
      ∑ k ∈ Finset.range (n + 1), (1 : ℂ) * e ((k : ℝ) * (t - (a : ℝ) / q))
  let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
  let V (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range (n + 1),
    (ArithmeticFunction.vonMangoldt k : ℂ) * e ((k : ℝ) * t)
  let S (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range (n + 1),
    ((w k - if k ^ 3 ≤ n then w k else 0 : ℝ) : ℂ) * e ((k : ℝ) * t)
  let resonant (n : ℕ) := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range (L n),
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)}
  let Q (n : ℕ) := Nat.log 2 (n + 2) ^ 2
  let nums (q : ℕ) := (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  have masked_integrable {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ}
      (hf : Continuous f) : IntervalIntegrable (s.indicator f) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (hf.intervalIntegrable 0 1)).indicator hs
  have interval_measurable (n b q a : ℕ) : MeasurableSet (I n b q a) :=
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have arcs_measurable (n b : ℕ) : MeasurableSet (A n b) := by
    have cover : A n b = ⋃ i : {pr : ℕ × ℕ // 1 ≤ pr.1 ∧ pr.1 ≤ b ∧
        pr.2 ≤ pr.1 ∧ pr.2.Coprime pr.1}, I n b i.val.1 i.val.2 := by
      ext t
      constructor
      · rintro ⟨q, a, hq, hb, ha, hc, ht⟩
        exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hb, ha, hc⟩, ht⟩
      · intro ht
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
        exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1,
          i.property.2.2.1, i.property.2.2.2, hi⟩
    rw [cover]
    exact MeasurableSet.iUnion (fun i => interval_measurable n b i.val.1 i.val.2)
  have resonant_measurable (n : ℕ) : MeasurableSet (resonant n) := by
    have h : Continuous (fun t : ℝ => (∑ j ∈ Finset.range (L n),
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)) := by
      fun_prop
    exact (isOpen_lt continuous_const h).measurableSet
  have region_measurable (n q a : ℕ) : MeasurableSet (R n q a) :=
    (interval_measurable n (P n) q a).inter
      ((resonant_measurable n).diff (arcs_measurable n ((Q n) ^ 2)))
  have finite_integrable {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
      (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
      IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 := by
    have hEq : (∑ i ∈ s, f i) = (fun t => ∑ i ∈ s, f i t) := by
      funext t
      simp only [Finset.sum_apply]
    rw [← hEq]
    exact IntervalIntegrable.sum s h
  have spectral_scale : ∃ N : ℕ, ∀ n ≥ N, (16 : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    have hlog := ((Real.tendsto_log_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop (15 : ℝ))
    apply eventually_atTop.mp
    filter_upwards [hlog] with n hn
    change (15 : ℝ) ≤ Real.log (n : ℝ) at hn
    linarith only [hn]
  obtain ⟨Np, hp⟩ := pole
  obtain ⟨Nr, hr⟩ := residual
  obtain ⟨Ns, hs⟩ := spectral_scale
  refine ⟨max Np (max Nr (max Ns 1)), ?_⟩
  intro n hn _heven
  dsimp only
  intro j _hj _htop _hycap
  let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
  let band := {t : ℝ | t ∉ A n (Q n) ∧ t ∈ resonant n ∧ t ∉ A n ((Q n) ^ 2) ∧
    y < ‖S n t‖ ^ 2 ∧ ‖S n t‖ ^ 2 ≤ 2 * y} ∩ A n (P n)
  change y * (∫ t in (0 : ℝ)..1, band.indicator (fun _ => (1 : ℝ)) t) ≤
    (n : ℝ) / (200000 * (1 + Real.log (n : ℝ)) ^ 2)
  let fm (q a : ℕ) := (R n q a).indicator (fun t => ‖M n q a t‖ ^ 2)
  let residualRegion (q a : ℕ) := I n (P n) q a ∩ resonant n
  let fr (q a : ℕ) := (residualRegion q a).indicator (fun t => ‖V n t - M n q a t‖ ^ 2)
  let sumPole (t : ℝ) := ∑ q ∈ Finset.Icc 1 (P n), ∑ a ∈ nums q, fm q a t
  let sumResidual (t : ℝ) := ∑ q ∈ Finset.Icc 1 (P n), ∑ a ∈ nums q, fr q a t
  have hPole := hp n (by omega)
  have hResidual := hr n (by omega)
  change (∫ t in (0 : ℝ)..1, sumPole t) ≤
    (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) at hPole
  change (∫ t in (0 : ℝ)..1, sumResidual t) ≤
    (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) at hResidual
  have hm_cont (q a : ℕ) : Continuous (M n q a) := by
    simp only [M, e]
    fun_prop
  have hv_cont : Continuous (V n) := by
    simp only [V, e]
    fun_prop
  have hs_cont : Continuous (fun t => ‖S n t‖ ^ 2) := by
    simp only [S, e]
    fun_prop
  have hm_int : IntervalIntegrable sumPole volume 0 1 := by
    apply finite_integrable
    intro q _
    apply finite_integrable
    intro a _
    exact masked_integrable (region_measurable n q a) ((hm_cont q a).norm.pow 2)
  have hr_int : IntervalIntegrable sumResidual volume 0 1 := by
    apply finite_integrable
    intro q _
    apply finite_integrable
    intro a _
    exact masked_integrable
      ((interval_measurable n (P n) q a).inter (resonant_measurable n))
      ((hv_cont.sub (hm_cont q a)).norm.pow 2)
  have hband : MeasurableSet band :=
    ((arcs_measurable n (Q n)).compl.inter
      ((resonant_measurable n).inter ((arcs_measurable n ((Q n) ^ 2)).compl.inter
        ((isOpen_lt continuous_const hs_cont).measurableSet.inter
          (isClosed_le hs_cont continuous_const).measurableSet)))).inter
      (arcs_measurable n (P n))
  have hband_int := masked_integrable hband (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hErrSq (t : ℝ) : ‖V n t - S n t‖ ^ 2 ≤ y / 16 := by
    have hV : ‖V n t - S n t‖ ≤ 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      Conjectures.Goldbach.PacketMangoldtUniformSpectralError n (by omega) t
    have hscale : (16 : ℝ) ≤ 1 + Real.log (n : ℝ) := hs n (by omega)
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlogscale : 0 ≤ 1 + Real.log (n : ℝ) := by linarith
    have hsmall : 16 * Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := by
      calc
        _ ≤ 16 * (1 + Real.log (n : ℝ)) := by linarith
        _ ≤ (1 + Real.log (n : ℝ)) * (1 + Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hscale hlogscale
        _ = _ := (sq _).symm
    have hsqrt : 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 / 4 := by
      have hp := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (n : ℝ))
      nlinarith only [hp]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hV.trans hsqrt) 2
    rw [div_pow, mul_pow, Real.sq_sqrt hpos.le, ← pow_mul] at hsq
    have hy : (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 ≤ y :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    norm_num at hsq
    exact hsq.trans (div_le_div_of_nonneg_right hy (by norm_num))
  have hnonneg (t : ℝ) (q a : ℕ) : 0 ≤ fm q a t ∧ 0 ≤ fr q a t := by
    constructor
    · by_cases h : t ∈ R n q a
      · simp [fm, h, Set.indicator_of_mem]
      · simp [fm, h, Set.indicator_of_notMem]
    · by_cases h : t ∈ residualRegion q a
      · simp [fr, h, Set.indicator_of_mem]
      · simp [fr, h, Set.indicator_of_notMem]
  have hpoint (t : ℝ) : y * band.indicator (fun _ => (1 : ℝ)) t ≤
      4 * (sumPole t + sumResidual t) := by
    by_cases ht : t ∈ band
    · obtain ⟨q, a, hq, hP, ha, hc, hi⟩ := ht.2
      have hregion : t ∈ R n q a := ⟨hi, ht.1.2.1, ht.1.2.2.1⟩
      have hregionResidual : t ∈ residualRegion q a := ⟨hi, ht.1.2.1⟩
      have hqy : q ∈ Finset.Icc 1 (P n) := Finset.mem_Icc.mpr ⟨hq, hP⟩
      have hay : a ∈ nums q := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), hc⟩
      have hAbove : y < ‖S n t‖ ^ 2 := ht.1.2.2.2.1
      have hquarterErr : ‖V n t - S n t‖ ≤ ‖S n t‖ / 4 := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        nlinarith only [hAbove, hErrSq t]
      have htri := norm_sub_le (V n t) (V n t - S n t)
      rw [sub_sub_cancel] at htri
      have htri' := norm_add_le (V n t - M n q a t) (M n q a t)
      rw [sub_add_cancel] at htri'
      have htotal : 3 * ‖S n t‖ ≤ 4 * (‖V n t - M n q a t‖ + ‖M n q a t‖) := by
        linarith only [htri, htri', hquarterErr]
      have htotal_sq := pow_le_pow_left₀ (by positivity) htotal 2
      have hweight : y ≤ 4 * (‖M n q a t‖ ^ 2 + ‖V n t - M n q a t‖ ^ 2) := by
        nlinarith only [hAbove, htotal_sq,
          sq_nonneg (‖M n q a t‖ - ‖V n t - M n q a t‖),
          sq_nonneg ‖M n q a t‖, sq_nonneg ‖V n t - M n q a t‖]
      have hpm : ‖M n q a t‖ ^ 2 ≤ sumPole t := by
        calc
          _ = fm q a t := (Set.indicator_of_mem hregion _).symm
          _ ≤ ∑ b ∈ nums q, fm q b t := Finset.single_le_sum (fun b _ => (hnonneg t q b).1) hay
          _ ≤ _ := Finset.single_le_sum
            (fun r _ => Finset.sum_nonneg (fun b _ => (hnonneg t r b).1)) hqy
      have hpr : ‖V n t - M n q a t‖ ^ 2 ≤ sumResidual t := by
        calc
          _ = fr q a t := (Set.indicator_of_mem hregionResidual _).symm
          _ ≤ ∑ b ∈ nums q, fr q b t := Finset.single_le_sum (fun b _ => (hnonneg t q b).2) hay
          _ ≤ _ := Finset.single_le_sum
            (fun r _ => Finset.sum_nonneg (fun b _ => (hnonneg t r b).2)) hqy
      rw [Set.indicator_of_mem ht, mul_one]
      linarith only [hweight, hpm, hpr]
    · have hp0 : 0 ≤ sumPole t := Finset.sum_nonneg (fun q _ =>
        Finset.sum_nonneg (fun a _ => (hnonneg t q a).1))
      have hr0 : 0 ≤ sumResidual t := Finset.sum_nonneg (fun q _ =>
        Finset.sum_nonneg (fun a _ => (hnonneg t q a).2))
      rw [Set.indicator_of_notMem ht, mul_zero]
      exact mul_nonneg (by norm_num) (add_nonneg hp0 hr0)
  calc
    _ = ∫ t in (0 : ℝ)..1, y * band.indicator (fun _ => (1 : ℝ)) t :=
      (intervalIntegral.integral_const_mul y (band.indicator (fun _ => (1 : ℝ)))).symm
    _ ≤ ∫ t in (0 : ℝ)..1, 4 * (sumPole t + sumResidual t) :=
      intervalIntegral.integral_mono_on (by norm_num) (hband_int.const_mul y)
        ((hm_int.add hr_int).const_mul 4) (fun t _ => hpoint t)
    _ = 4 * ((∫ t in (0 : ℝ)..1, sumPole t) + ∫ t in (0 : ℝ)..1, sumResidual t) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hm_int hr_int]
    _ ≤ 4 * ((n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) +
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2)) := by
      gcongr
    _ = _ := by
      have ht : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hne : (1 : ℝ) + Real.log (n : ℝ) ≠ 0 := by
        linarith only [Real.log_nonneg ht]
      field_simp [hne] <;> ring

end

section

open Filter Finset
open scoped Topology

namespace PacketMediumExterior

noncomputable section

def cap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊

def highSeries (n : ℕ) (t : ℝ) : ℂ :=
  Binary13.q5.series n
    (fun k => Binary13.q5.primeLog k -
      if k ^ 3 ≤ n then Binary13.q5.primeLog k else 0) t

end
end PacketMediumExterior

end

section

open Filter Finset
open scoped Topology

namespace PacketWideExterior

noncomputable section

def cap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊

def highSeries (n : ℕ) (t : ℝ) : ℂ :=
  Binary13.q5.series n
    (fun k => Binary13.q5.primeLog k -
      if k ^ 3 ≤ n then Binary13.q5.primeLog k else 0) t

private theorem highSeries_eq_sub (n : ℕ) (t : ℝ) :
    highSeries n t =
      Binary13.q5.series n Binary13.q5.primeLog t -
        Binary13.q5.series (Nat.nthRoot 3 n) Binary13.q5.primeLog t := by
  let m := Nat.nthRoot 3 n
  have hroot (k : ℕ) : k ≤ m ↔ k ^ 3 ≤ n :=
    Nat.le_nthRoot_iff (by decide : (3 : ℕ) ≠ 0)
  have hm_cube : m ^ 3 ≤ n := (hroot m).mp le_rfl
  have hm : m ≤ n := by
    by_cases hz : m = 0
    · simp [hz]
    have hm_one : 1 ≤ m := by omega
    have hpow := pow_le_pow_right₀ hm_one (by decide : (1 : ℕ) ≤ 3)
    exact (by simpa only [pow_one] using hpow : m ≤ m ^ 3).trans hm_cube
  change highSeries n t =
    Binary13.q5.series n Binary13.q5.primeLog t -
      Binary13.q5.series m Binary13.q5.primeLog t
  unfold highSeries Binary13.q5.series
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  have hsub : range (m + 1) ⊆ range (n + 1) := range_mono (by omega)
  calc
    _ = ∑ k ∈ range (m + 1),
        (↑(if k ^ 3 ≤ n then Binary13.q5.primeLog k else (0 : ℝ)) : ℂ) *
          Binary13.q5.wave ((k : ℝ) * t) := by
      symm
      apply sum_subset hsub
      intro k _ hk
      have hlarge : ¬ k ^ 3 ≤ n := by
        intro hp
        exact hk (mem_range.mpr (Nat.lt_succ_of_le ((hroot k).mpr hp)))
      simp [hlarge]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      have hsmall : k ^ 3 ≤ n := (hroot k).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
      simp [hsmall]

private theorem cap_bounds {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cap n ∧ cap n ≤ n := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_zero : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
    Real.one_le_rpow hn_real (by norm_num)
  have hcap : (cap n : ℝ) ≤ (n : ℝ) := calc
    _ ≤ (n : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn_zero _)
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_real (by norm_num)
    _ = _ := Real.rpow_one _
  exact ⟨Nat.le_floor hr, by exact_mod_cast hcap⟩

private theorem scale_bound {n : ℕ} (hn : 1 ≤ n) :
    Binary13.q5.scale n (cap n) ≤ 3 * (n : ℝ) ^ (4 / 5 : ℝ) := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn_real
  let P := cap n
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast (cap_bounds hn).1
  have hp_pos : 0 < (P : ℝ) := zero_lt_one.trans_le hP
  have hfloor : (n : ℝ) ^ (2 / 5 : ℝ) < (P : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  have htwice : (n : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * (P : ℝ) := by linarith only [hfloor, hP]
  have hroot : (n : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := calc
    _ = Real.sqrt ((n : ℝ) ^ (2 / 5 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      norm_num
    _ ≤ Real.sqrt (2 * (P : ℝ)) := Real.sqrt_le_sqrt htwice
    _ = Real.sqrt 2 * Real.sqrt (P : ℝ) := Real.sqrt_mul (by norm_num) _
    _ ≤ 2 * Real.sqrt (P : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_iff).mpr (by norm_num)
  have hfactor : (n : ℝ) = (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hdiv : (n : ℝ) / Real.sqrt (P : ℝ) ≤ 2 * (n : ℝ) ^ (4 / 5 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hp_pos)).mpr
    calc
      _ = (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := hfactor
      _ ≤ (n : ℝ) ^ (4 / 5 : ℝ) * (2 * Real.sqrt (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hn_pos.le _)
      _ = _ := by ring
  have hminor : (n : ℝ) ^ (4 / 5 : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_real (by norm_num)
  change (n : ℝ) / Real.sqrt (P : ℝ) + (n : ℝ) ^ (4 / 5 : ℝ) ≤ _
  linarith only [hdiv, hminor]

theorem eventually_exterior_power {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ Binary13.q5.arcs n (cap n) →
        ‖highSeries n t‖ ^ 2 ≤ (n : ℝ) ^ (8 / 5 + δ) := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLittle := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (half_pos hδ)).bound
    (show (0 : ℝ) < 1 / 300000 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), Binary13.q5.aXR, hT.eventually hLittle]
    with n hn hv hLog
  intro t ht hOutside
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (Real.log (n : ℝ)) ^ 4 ≤ (1 / 300000 : ℝ) * (n : ℝ) ^ (δ / 2) := by
    change ‖(Real.log (n : ℝ)) ^ (4 : ℝ)‖ ≤
      (1 / 300000 : ℝ) * ‖(n : ℝ) ^ (δ / 2)‖ at hLog
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) 4),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hLog
  have hvolume (Y : ℕ) (hY : Y ≤ n) :
      ‖Binary13.q5.series Y Binary13.q5.primeLog t‖ ≤
        50000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (cap n) :=
    hv (cap n) (cap_bounds hn).1 (cap_bounds hn).2 t ht hOutside Y hY
  have hm : Nat.nthRoot 3 n ≤ n := by
    let m := Nat.nthRoot 3 n
    change m ≤ n
    have hc : m ^ 3 ≤ n := (Nat.le_nthRoot_iff (by decide : (3 : ℕ) ≠ 0)).mp le_rfl
    by_cases hz : m = 0
    · simp [hz]
    · have hm_one : 1 ≤ m := by omega
      have hpow := pow_le_pow_right₀ hm_one (by decide : (1 : ℕ) ≤ 3)
      exact (by simpa only [pow_one] using hpow : m ≤ m ^ 3).trans hc
  have hnorm : ‖highSeries n t‖ ≤ (n : ℝ) ^ (4 / 5 + δ / 2) := calc
    _ ≤ ‖Binary13.q5.series n Binary13.q5.primeLog t‖ +
        ‖Binary13.q5.series (Nat.nthRoot 3 n) Binary13.q5.primeLog t‖ := by
      rw [highSeries_eq_sub]
      exact norm_sub_le _ _
    _ ≤ 50000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (cap n) +
        50000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (cap n) := by
      exact add_le_add (hvolume n le_rfl) (hvolume _ hm)
    _ = 100000 * (Real.log (n : ℝ)) ^ 4 * Binary13.q5.scale n (cap n) := by ring
    _ ≤ 100000 * (Real.log (n : ℝ)) ^ 4 * (3 * (n : ℝ) ^ (4 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (scale_bound hn) (by positivity)
    _ = 300000 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ (4 / 5 : ℝ) := by ring
    _ ≤ 300000 * ((1 / 300000 : ℝ) * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (4 / 5 : ℝ) := by
      gcongr
    _ = _ := by rw [Real.rpow_add hn_pos]; ring
  calc
    _ ≤ ((n : ℝ) ^ (4 / 5 + δ / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = _ := by
      rw [← Real.rpow_mul_natCast hn_pos.le]
      congr 1
      ring

end

end PacketWideExterior

end

section

namespace PacketMediumAssembly

open Finset MeasureTheory
open scoped Topology

noncomputable section

def packetLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def gridCutoff (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

def spectralHeight (n j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)

def cosineAverage (n : ℕ) (t : ℝ) : ℝ :=
  (∑ r ∈ range (packetLength n),
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (packetLength n : ℝ)

def deepBin (n j : ℕ) : Set ℝ :=
  {t : ℝ | t ∉ Binary13.q5.arcs n (gridCutoff n) ∧
    (1 / 2 : ℝ) < cosineAverage n t ∧ t ∉ Binary13.q5.arcs n (gridCutoff n ^ 2) ∧
    spectralHeight n j < ‖PacketMediumExterior.highSeries n t‖ ^ 2 ∧
    ‖PacketMediumExterior.highSeries n t‖ ^ 2 ≤ 2 * spectralHeight n j}

theorem measurable_deepBin (n j : ℕ) : MeasurableSet (deepBin n j) := by
  have hcos : Continuous (cosineAverage n) := by
    unfold cosineAverage
    fun_prop
  have henergy : Continuous (fun t => ‖PacketMediumExterior.highSeries n t‖ ^ 2) := by
    unfold PacketMediumExterior.highSeries Binary13.q5.series Binary13.q5.wave
    fun_prop
  change MeasurableSet ((Binary13.q5.arcs n (gridCutoff n))ᶜ ∩
    ({t : ℝ | (1 / 2 : ℝ) < cosineAverage n t} ∩
      ((Binary13.q5.arcs n (gridCutoff n ^ 2))ᶜ ∩
        ({t : ℝ | spectralHeight n j < ‖PacketMediumExterior.highSeries n t‖ ^ 2} ∩
          {t : ℝ | ‖PacketMediumExterior.highSeries n t‖ ^ 2 ≤ 2 * spectralHeight n j}))))
  exact (Binary13.q5.Gw n _).compl.inter
    ((isOpen_lt continuous_const hcos).measurableSet.inter
      ((Binary13.q5.Gw n _).compl.inter
        ((isOpen_lt continuous_const henergy).measurableSet.inter
          (isClosed_le henergy continuous_const).measurableSet)))

private theorem indicator_intervalIntegrable {D : Set ℝ} (hD : MeasurableSet D) :
    IntervalIntegrable (D.indicator (fun _ => (1 : ℝ))) volume (0 : ℝ) 1 :=
  ⟨intervalIntegrable_const.1.indicator hD, intervalIntegrable_const.2.indicator hD⟩

theorem integral_partition (D A : Set ℝ) (hD : MeasurableSet D) (hA : MeasurableSet A) :
    (∫ t in (0 : ℝ)..1, D.indicator (fun _ => (1 : ℝ)) t) =
      (∫ t in (0 : ℝ)..1, (D ∩ A).indicator (fun _ => (1 : ℝ)) t) +
      (∫ t in (0 : ℝ)..1, (D \ A).indicator (fun _ => (1 : ℝ)) t) := by
  have hsum : D.indicator (fun _ => (1 : ℝ)) =
      fun t => (D ∩ A).indicator (fun _ => (1 : ℝ)) t +
        (D \ A).indicator (fun _ => (1 : ℝ)) t := by
    funext t
    by_cases hd : t ∈ D
    · by_cases ha : t ∈ A <;> simp [Set.indicator_apply, hd, ha]
    · simp [Set.indicator_apply, hd]
  rw [hsum, intervalIntegral.integral_add
    (indicator_intervalIntegrable (hD.inter hA))
    (indicator_intervalIntegrable (hD.diff hA))]

theorem exterior_integral_zero {n j : ℕ}
    (hpower : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ Binary13.q5.arcs n (PacketMediumExterior.cap n) →
        ‖PacketMediumExterior.highSeries n t‖ ^ 2 ≤ (n : ℝ) ^ (97 / 56 : ℝ))
    (hheight : (n : ℝ) ^ (97 / 56 : ℝ) ≤ spectralHeight n j) :
    (∫ t in (0 : ℝ)..1, (deepBin n j \ Binary13.q5.arcs n (PacketMediumExterior.cap n)).indicator
      (fun _ => (1 : ℝ)) t) = 0 := by
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      intro t ht
      apply Set.indicator_of_notMem
      intro h
      exact (not_lt_of_ge ((hpower t ht h.2).trans hheight)) h.1.2.2.2.1
    _ = 0 := by simp

end

end PacketMediumAssembly

end

open Finset Filter MeasureTheory
open scoped Topology BigOperators

theorem PacketWideExteriorUpperBand (δ : ℝ) (hδ : 0 < δ)
  (residual :     ∃ N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let P := ⌊(n : ℝ)^(2/5:ℝ)⌋₊
      let B := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)}
      let S := fun (w : ℕ → ℂ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
        w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ({s : ℝ | |s - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ B).indicator
            (fun s => ‖S (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s - (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              S (fun _ => (1 : ℂ)) (s - (a : ℝ) / q)‖ ^ 2) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2)) :
  (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x2 : ℝ))};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log (↑x8 : ℝ) else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log (↑x2 : ℝ);       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * ((↑x2 : ℝ) * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * (↑x2 : ℝ) ^ (2 : ℕ) → x15 < (↑x2 : ℝ) ^ (7 / 4 : ℝ) → (260 : ℕ) * x5 < (1000 : ℕ) * x11 → x15 < (↑x2 : ℝ) ^ (97 / 56 : ℝ) → (↑x2 : ℝ)^((8/5 : ℝ)+δ) ≤ x15 → x15 * ∫ (x20 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x21 : ℝ | x21 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x22 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x22 + (1 : ℕ)) * x21)) / (↑x5 : ℝ) ∧ x21 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x21 ∧ x9 x21 ≤ (2 : ℝ) * x15} \ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x21 : ℝ) => (1 : ℝ)) x20 ≤ (↑x2 : ℝ) / ((200000 : ℝ) * x10 ^ (2 : ℕ))) := by
  obtain ⟨Narc, harc⟩ := PacketMediumUpper.bin_on_cap_all_heights_half_budget
    PacketWideExterior.cap (PacketMediumUpper.pole_below_sqrt (2/5 : ℝ) (by norm_num)) residual
  obtain ⟨Npow, hpow⟩ := eventually_atTop.1
    (PacketWideExterior.eventually_exterior_power hδ)
  refine ⟨max Narc Npow, ?_⟩
  intro n hn heven
  dsimp only
  intro j hquarter htop hstart hupper hmiddle hleft hright hh
  let y := PacketMediumAssembly.spectralHeight n j
  let D := PacketMediumAssembly.deepBin n j
  let A := Binary13.q5.arcs n (PacketMediumExterior.cap n)
  let W := Binary13.q5.arcs n (PacketWideExterior.cap n)
  have hy : 0 ≤ y := by dsimp only [y, PacketMediumAssembly.spectralHeight]; positivity
  have hD := PacketMediumAssembly.measurable_deepBin n j
  have hA : MeasurableSet A := Binary13.q5.Gw n _
  have hW : MeasurableSet W := Binary13.q5.Gw n _
  have hs : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ D \ A → t ∈ D ∩ W := by
    intro t ht htD
    refine ⟨htD.1, ?_⟩
    by_contra hNot
    have hp := hpow n ((le_max_right Narc Npow).trans hn) t ht hNot
    have hle : ‖PacketMediumExterior.highSeries n t‖^2 ≤ y := hp.trans hh
    exact (not_lt_of_ge hle) htD.1.2.2.2.1
  have int (S : Set ℝ) (hS : MeasurableSet S) :
      IntervalIntegrable (S.indicator (fun _ => (1:ℝ))) volume (0:ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hS, intervalIntegrable_const.2.indicator hS⟩
  have hcmp : (∫ t in (0:ℝ)..1, (D \ A).indicator (fun _ => (1:ℝ)) t) ≤
      ∫ t in (0:ℝ)..1, (D ∩ W).indicator (fun _ => (1:ℝ)) t := by
    apply intervalIntegral.integral_mono_on zero_le_one (int _ (hD.diff hA)) (int _ (hD.inter hW))
    intro t ht
    by_cases hmem : t ∈ D \ A
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hs t ht hmem)]
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  have hwide : y * (∫ t in (0:ℝ)..1, (D ∩ W).indicator (fun _ => (1:ℝ)) t) ≤
      (n:ℝ) / (200000*(1+Real.log (n:ℝ))^2) :=
    harc n ((le_max_left Narc Npow).trans hn) heven j hquarter htop hupper
  change y * (∫ t in (0:ℝ)..1, (D \ A).indicator (fun _ => (1:ℝ)) t) ≤ _
  exact (mul_le_mul_of_nonneg_left hcmp hy).trans hwide

end

section

section

open Complex Finset MeasureTheory Set DirichletCharacter Goldbach GoldbachGRHWindow GoldbachSmoothing
  GoldbachTwistedMellin DeepThreeQuarters
open scoped Classical ComplexConjugate Interval

noncomputable section

namespace PacketWideContour

-- Orthogonality and continuity are from the accepted high-bins residual proof.

theorem additiveWeight_eq_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    additiveWeight a χ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) := by
  rw [weight_expansion]
  congr 1
  unfold gaussSum
  apply sum_congr rfl
  intro r _
  simp only [AddChar.mulShift_apply,starRingEnd_apply,MulChar.star_apply']
  rw [mul_comm]

theorem additiveWeight_unit_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) :
    additiveWeight (u : ZMod q) χ = additiveWeight 1 χ * χ (u : ZMod q) := by
  rw [additiveWeight_eq_gauss,additiveWeight_eq_gauss,gaussSum_mulShift_eq,inv_inv,
    AddChar.mulShift_one]
  ring

private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖^2) =
      ∑ r : A, D r * ‖f r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, sum_ite_eq]
      rw [ite_eq_left (Finset.mem_univ r)] <;> ring

private theorem character_energy_identity {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) =
      ∑ χ : DirichletCharacter ℂ q, (q.totient : ℝ) * ‖f χ * additiveWeight 1 χ‖^2 := by
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ b : (ZMod q)ˣ, conj (χ (b : ZMod q)) * ψ (b : ZMod q)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
    have he (b : ZMod q) : conj (χ b) * ψ b = (χ⁻¹ * ψ) b := by
      rw [MulChar.mul_apply, ← MulChar.star_apply', starRingEnd_apply]
    simp_rw [he]
    have hs (θ : DirichletCharacter ℂ q) :
        (∑ a : (ZMod q)ˣ, θ (a : ZMod q)) = ∑ a : ZMod q, θ a := by
      apply Fintype.sum_of_injective Units.val Units.val_injective
      · intro a ha
        exact MulChar.map_nonunit _ (fun ⟨b, hb⟩ => ha ⟨b, hb⟩)
      · intro a
        rfl
    rw [hs]
    by_cases h : χ = ψ
    · subst ψ
      rw [inv_mul_cancel, ite_eq_left rfl, MulChar.sum_one_eq_card_units,
        ZMod.card_units_eq_totient]
    · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one]
      intro hh
      apply h
      rw [← mul_left_cancel_iff (a := χ⁻¹), hh, inv_mul_cancel]
  rw [← norm_energy_of_columns (fun χ (b : (ZMod q)ˣ) => χ (b : ZMod q))
    (fun _ => (q.totient : ℝ)) (by simpa only [Complex.ofReal_natCast] using horth)
    (fun χ => f χ * additiveWeight 1 χ)]
  simp_rw [additiveWeight_unit_factor, mul_assoc]

private theorem continuous_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (s : ℂ) :
    Continuous (fun β : ℝ => transform a b β s) := by
  let g (β x : ℝ) :=
    (taper a b x : ℂ) * phase β x *
      Complex.exp ((s-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hg : Continuous g.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((s-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), g β x) :=
    continuous_parametric_integral_of_continuous hg isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(s-1) = Complex.exp ((s-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [g,density,hmax,hcp]
  ring

private theorem continuous_fixed_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a b X : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) :
    Continuous (fun β => fixedZeroTerm χ a b X β) := by
  unfold fixedZeroTerm
  exact continuous_finsetSum _ (fun z _ => (continuous_transform ha hab z).const_mul _)

private theorem additive_weight_column_mass (q : ℕ) [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, (q.totient : ℝ) * ‖additiveWeight 1 χ‖ ^ 2) =
      (q.totient : ℝ) := by
  have hone (u : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q, (1 : ℂ) * additiveWeight (u : ZMod q) χ) =
        ZMod.stdAddChar (u : ZMod q) := by
    simpa only [one_mul, mul_one, map_one, isUnit_one, if_true] using
      (additiveWeight_inversion (u : ZMod q) (1 : ZMod q))
  calc
    _ = ∑ u : (ZMod q)ˣ,
        ‖∑ χ : DirichletCharacter ℂ q, (1 : ℂ) * additiveWeight (u : ZMod q) χ‖ ^ 2 := by
      simpa only [one_mul] using (character_energy_identity (fun _ : DirichletCharacter ℂ q => 1)).symm
    _ = ∑ _ : (ZMod q)ˣ, (1 : ℝ) := by
      apply sum_congr rfl
      intro u _
      rw [hone]
      simp only [ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]
    _ = _ := by simp [ZMod.card_units_eq_totient]

private theorem character_energy_le_of_uniform_bound {q : ℕ} [NeZero q]
    (f : DirichletCharacter ℂ q → ℂ) {B : ℝ} (hf : ∀ χ, ‖f χ‖ ≤ B) :
    (∑ u : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, additiveWeight (u : ZMod q) χ * f χ‖ ^ 2) ≤
      (q.totient : ℝ) * B ^ 2 := by
  simp_rw [mul_comm (additiveWeight _ _) (f _)]
  rw [character_energy_identity]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ((q.totient : ℝ) * ‖additiveWeight 1 χ‖ ^ 2) * B ^ 2 := by
      apply sum_le_sum
      intro χ _
      calc
        _ = ((q.totient : ℝ) * ‖additiveWeight 1 χ‖ ^ 2) * ‖f χ‖ ^ 2 := by
          rw [norm_mul, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hf χ) 2) (by positivity)
    _ = _ := by rw [← sum_mul, additive_weight_column_mass]

def signedBlockError {q : ℕ} [NeZero q] (r : ZMod q) (a b : ℕ) (γ : ℝ)
    (Z : DirichletCharacter ℂ q → ℂ) : ℂ :=
  (∑ k ∈ Finset.Ioc a b, primeError r γ k) +
    ∑ χ : DirichletCharacter ℂ q, additiveWeight r χ * Z χ

-- Use the character expansion from signed_dyadic_transfer and take the numerator sum
-- before bounding the contour errors.
private theorem signed_block_energy_le {q a b n : ℕ} [NeZero q] {β B : ℝ}
    (hb : b ≤ n) (hn : 1 ≤ n) (ha : 0 < a) (hab : a+1 ≤ b) (hB : 0 ≤ B)
    (Z : DirichletCharacter ℂ q → ℂ)
    (hchr : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k * phase β k) -
        (principalFlag χ * transform a b β 1 - Z χ)‖ ≤ B) :
    (∑ u : (ZMod q)ˣ, ‖signedBlockError (u : ZMod q) a b β Z‖ ^ 2) ≤
      4 * (q : ℝ) * (2 * Real.sqrt n * Real.log n + B +
        ((b : ℝ) - a) * |β| + Real.log q) ^ 2 := by
  classical
  let I := Finset.Ioc a b
  let w := fun k : ℕ => primeLog k*phase β k
  let S := ∑ k ∈ I,phase β k
  let P := fun χ : DirichletCharacter ℂ q => ∑ k ∈ I,w k*χ (k:ZMod q)
  let e := fun χ : DirichletCharacter ℂ q => P χ - (if χ=1 then S else 0) + Z χ
  let E := 2*Real.sqrt n*Real.log n+B+((b:ℝ)-a)*|β|
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have habR : (a:ℝ) ≤ b := by exact_mod_cast (show a≤b by omega)
  have hE : 0 ≤ E := by dsimp [E];have := Real.log_nonneg hnR;have := sub_nonneg.mpr habR;positivity
  have hev (χ : DirichletCharacter ℂ q) : ‖e χ‖ ≤ E := by
    let L := ∑ k ∈ I, twistedCoefficient χ k * phase β k
    let M := principalFlag χ * transform a b β 1
    have hm : ‖M-(if χ=1 then S else 0)‖ ≤ ((b:ℝ)-a)*|β| := by
      by_cases h : χ=1
      · simpa [M,S,I,principalFlag,h] using principal_approx ha hab β
      · simpa [M,principalFlag,h] using mul_nonneg (sub_nonneg.mpr habR) (abs_nonneg β)
    have he : e χ = ((P χ-L)+(L-(M-Z χ)))+(M-(if χ=1 then S else 0)) := by dsimp [e];abel
    rw [he]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add (prime_removal χ a b n hb hn β) (hchr χ))) hm)
  let D (r : ZMod q) := ∑ k ∈ I.filter (fun k : ℕ => ¬IsUnit (k:ZMod q)),
    w k * ZMod.stdAddChar (r * (k : ZMod q))
  have hnunit (r : ZMod q) : ‖D r‖ ≤ Real.log q := by
    apply (norm_sum_le ..).trans
    simpa [I,w,norm_mul,norm_phase,ZMod.stdAddChar_apply] using primeLog_nonunit_mass_le (q:=q) I
  have hsingle (r : ZMod q) : (∑ χ : DirichletCharacter ℂ q, additiveWeight r χ*(if χ=1 then S else 0)) = S*additiveModel q r := by
    simp [mul_ite,additiveWeight_one,mul_comm]
  have heq (r : ZMod q) : signedBlockError r a b β Z =
      (∑ χ : DirichletCharacter ℂ q, additiveWeight r χ * e χ) + D r := by
    unfold signedBlockError
    rw [sum_primeError,sum_character_transfer]
    simp only [e,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib, hsingle r]
    dsimp [I,P,S,D,w]
    abel
  let W := E + Real.log q
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hA := character_energy_le_of_uniform_bound e (B := W)
    (fun χ => (hev χ).trans (le_add_of_nonneg_right hlog))
  have hD : (∑ u : (ZMod q)ˣ, ‖D (u : ZMod q)‖ ^ 2) ≤ (q.totient : ℝ) * W ^ 2 := by
    calc
      _ ≤ ∑ _ : (ZMod q)ˣ, W ^ 2 := by
        apply sum_le_sum
        intro u _
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hnunit (u : ZMod q)).trans (le_add_of_nonneg_left hE)) 2
      _ = _ := by
        simp only [sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, 2 *
        (‖∑ χ : DirichletCharacter ℂ q, additiveWeight (u : ZMod q) χ * e χ‖ ^ 2 +
          ‖D (u : ZMod q)‖ ^ 2) := by
      apply sum_le_sum
      intro u _
      rw [heq]
      have hTriangle := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (∑ χ : DirichletCharacter ℂ q, additiveWeight (u : ZMod q) χ * e χ)
          (D (u : ZMod q))) 2
      nlinarith only [hTriangle, sq_nonneg
        (‖∑ χ : DirichletCharacter ℂ q, additiveWeight (u : ZMod q) χ * e χ‖ - ‖D (u : ZMod q)‖)]
    _ = 2 * ((∑ u : (ZMod q)ˣ,
        ‖∑ χ : DirichletCharacter ℂ q, additiveWeight (u : ZMod q) χ * e χ‖ ^ 2) +
        ∑ u : (ZMod q)ˣ, ‖D (u : ZMod q)‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 4 * (q.totient : ℝ) * W ^ 2 := by linarith only [hA, hD]
    _ ≤ _ := by
      change 4 * (q.totient : ℝ) * W ^ 2 ≤ 4 * (q : ℝ) * W ^ 2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le q) (by norm_num)) (sq_nonneg _)

def canonicalBlockError {q : ℕ} [NeZero q] (r : ZMod q) (a b : ℕ) (β : ℝ) : ℂ :=
  signedBlockError r a b (2 * Real.pi * β)
    (fun χ => fixedZeroTerm χ a b a (2 * Real.pi * β))

set_option maxHeartbeats 800000 in
private theorem continuous_canonicalBlockError {q a b : ℕ} [NeZero q] (r : ZMod q)
    (ha : 0 < a) (hab : a + 1 ≤ b) : Continuous (canonicalBlockError r a b) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hAngle : Continuous (fun β : ℝ => 2 * Real.pi * β) := continuous_id.const_mul _
  have hPrime (k : ℕ) : Continuous (fun β : ℝ => primeError r (2 * Real.pi * β) k) := by
    have hPhase : Continuous (fun β : ℝ => phase (2 * Real.pi * β) (k : ℝ)) := by
      unfold phase
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hAngle.mul_const (k : ℝ))).mul_const Complex.I)
    unfold primeError
    exact ((hPhase.const_mul (primeLog k)).mul_const
      (ZMod.stdAddChar (r * (k : ZMod q)) : ℂ)).sub (hPhase.mul_const (additiveModel q r))
  have hZero (χ : DirichletCharacter ℂ q) : Continuous (fun β : ℝ =>
      additiveWeight r χ * fixedZeroTerm χ a b a (2 * Real.pi * β)) :=
    ((continuous_fixed_zero χ (X := a) haR habR).comp hAngle).const_mul _
  change Continuous (fun β : ℝ => (∑ k ∈ Finset.Ioc a b, primeError r (2 * Real.pi * β) k) +
    ∑ χ : DirichletCharacter ℂ q, additiveWeight r χ * fixedZeroTerm χ a b a (2 * Real.pi * β))
  exact (continuous_finsetSum (Finset.Ioc a b) (fun k _ => hPrime k)).add
    (continuous_finsetSum (univ : Finset (DirichletCharacter ℂ q)) (fun χ _ => hZero χ))

set_option maxHeartbeats 500000 in
theorem canonical_block_numerator_energy_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q a b : ℕ) [NeZero q], 64 ≤ n → q ≤ n →
      1 ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * a → b ≤ n →
      ∀ β : ℝ, |β| ≤ 1 / ((q : ℝ) * Real.sqrt n) →
      (∑ v : (ZMod q)ˣ, ‖canonicalBlockError (v : ZMod q) a b β‖ ^ 2) ≤
        C * (q : ℝ) * (n : ℝ) ^ (1 + 4 * d) * logScale n ^ 6 * (1 + (n : ℝ) * |β|) := by
  obtain ⟨C, hC, hmodel⟩ := fixed_dyadic_model hd hd'
  refine ⟨4 * (1500 * C + 11)^2, by positivity, ?_⟩
  intro n q a b _ hn hq ha hab hba hbn β hβ
  have hn1 : 1 ≤ n := by omega
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hanR : (a : ℝ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnPos := zero_lt_one.trans_le hnR
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let γ := 2 * Real.pi * β
  let A := (n : ℝ) ^ (1 / 2 + 2 * d)
  let L := logScale n
  let H := Real.sqrt (1 + (n : ℝ) * |β|)
  let E := A * L ^ 3 * H
  let B := C * (a : ℝ) ^ (1 / 2 + 2 * d) * (logBudget q a) ^ 2 *
    (1 + Real.sqrt (1 + 4 * |γ| * a) + Real.log (heightCut a))
  have hLA : 1 ≤ L := logScale_one hnR
  have hA : 1 ≤ A := Real.one_le_rpow hnR (by linarith only [hd])
  have hAsqrt : Real.sqrt n ≤ A := by
    dsimp only [A]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd])
  have hH : 1 ≤ H := by
    have hx : (1 : ℝ) ≤ 1 + (n : ℝ) * |β| :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg β))
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have hW : 0 ≤ 1 + Real.sqrt (1 + 4 * |γ| * (a : ℝ)) + Real.log (heightCut a) := by
    have hHeight : 1 ≤ heightCut (a : ℝ) := by
      unfold heightCut
      exact one_le_pow₀ (by linarith only [haR])
    linarith only [Real.sqrt_nonneg (1 + 4 * |γ| * (a : ℝ)), Real.log_nonneg hHeight]
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)) hW
  have hAng := angular_range hn (NeZero.pos q) hβ
  have hLogs := log_window_scale haR hanR hqR
  have hFactor : |γ| = 2 * Real.pi * |β| := by
    dsimp only [γ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) * Real.pi)]
  have hroot : Real.sqrt (1 + 4 * |γ| * (a : ℝ)) ≤ 6 * H := by
    have hUpper : 1 + 4 * |γ| * (a : ℝ) ≤ 36 * (1 + (n : ℝ) * |β|) := by
      rw [hFactor]
      have hap := mul_le_mul_of_nonneg_right hanR (abs_nonneg β)
      have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
        (show 0 ≤ (a : ℝ) * |β| by positivity)
      nlinarith only [hap, hπ, mul_nonneg (Nat.cast_nonneg n) (abs_nonneg β)]
    calc
      _ ≤ Real.sqrt (36 * (1 + (n : ℝ) * |β|)) := Real.sqrt_le_sqrt hUpper
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (36 : ℝ))]; norm_num [H]
  have hosc : 1 + Real.sqrt (1 + 4 * |γ| * (a : ℝ)) + Real.log (heightCut a) ≤ 15 * L * H := by
    have hLeft : L ≤ L * H := le_mul_of_one_le_right (by positivity) hH
    have hRight : H ≤ L * H := le_mul_of_one_le_left (by positivity) hLA
    have hOne : 1 ≤ L * H := one_le_mul_of_one_le_of_one_le hLA hH
    have hHeightLog : Real.log (heightCut a) ≤ 8 * L := hLogs.2
    nlinarith only [hroot, hHeightLog, hLeft, hRight, hOne]
  have hlogB : (logBudget q a)^2 ≤ (10 * L)^2 := by
    have h0 : 0 ≤ logBudget q a := by
      unfold logBudget
      linarith only [logHeight_ge_one q (heightCut a)]
    exact pow_le_pow_left₀ h0 hLogs.1 2
  have hBM : B ≤ (1500 * C) * E := by
    unfold B E
    calc
      _ ≤ C * A * (10 * L)^2 * (15 * L * H) := by
        apply mul_le_mul
        · apply mul_le_mul _ hlogB (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hanR (by linarith only [hd])) hC.le
        · exact hosc
        · exact hW
        · positivity
      _ = _ := by ring
  have hL3 : L ≤ L ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hLA (by decide : (1 : ℕ) ≤ 3)
  have hH1 : 1 ≤ L ^ 3 * H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLA) hH
  have hLtoE : L ≤ E := by
    unfold E
    calc
      _ ≤ L ^ 3 := hL3
      _ ≤ A * L ^ 3 := le_mul_of_one_le_left (by positivity) hA
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hH
  have hprime : 2 * Real.sqrt n * Real.log n ≤ 2 * E := by
    unfold E
    calc
      _ ≤ 2 * A * L ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAsqrt (by norm_num))
          ((log_le_scale hnR).trans hL3) (Real.log_nonneg hnR) (by positivity)
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (show 0 ≤ A * L ^ 3 by positivity) hH) (by norm_num : (0 : ℝ) ≤ 2)
  have hdisc : ((b : ℝ) - a) * |γ| ≤ 8 * E := by
    have hspan : (b : ℝ) - a ≤ n :=
      sub_le_self _ (Nat.cast_nonneg a) |>.trans (by exact_mod_cast hbn)
    have h8 : (q : ℝ) * |γ| * (n : ℝ) ≤ 8 * Real.sqrt n := hAng.2
    calc
      _ ≤ (n : ℝ) * |γ| := mul_le_mul_of_nonneg_right hspan (abs_nonneg _)
      _ ≤ (q : ℝ) * ((n : ℝ) * |γ|) := le_mul_of_one_le_left (by positivity) hq1
      _ = (q : ℝ) * |γ| * (n : ℝ) := by ring
      _ ≤ _ := h8
      _ ≤ 8 * A := mul_le_mul_of_nonneg_left hAsqrt (by norm_num)
      _ ≤ _ := by
        have hAE : A ≤ E := by
          unfold E
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) hH1
        exact mul_le_mul_of_nonneg_left hAE (by norm_num)
  have hnonunit : Real.log (q : ℝ) ≤ E :=
    ((Real.log_le_log (zero_lt_one.trans_le hq1) hqR).trans (log_le_scale hnR)).trans hLtoE
  have hsigned := signed_block_energy_le hbn hn1 (by omega : 0 < a) hab hB
    (fun χ => fixedZeroTerm χ a b a γ)
    (fun χ => hmodel q χ a b a γ haR le_rfl
      (by exact_mod_cast hab) (by exact_mod_cast hba) hAng.1)
  have hsc : 0 ≤ 2 * Real.sqrt n * Real.log n + B +
      ((b : ℝ) - a) * |γ| + Real.log q := by
    have hlogn := Real.log_nonneg hnR
    have hlogq := Real.log_nonneg hq1
    have habR : (a : ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
    positivity
  have hS : 2 * Real.sqrt n * Real.log n + B + ((b : ℝ) - a) * |γ| + Real.log q ≤
      (1500 * C + 11) * E := by
    nlinarith only [hprime, hBM, hdisc, hnonunit]
  have hA2 : A ^ 2 = (n : ℝ) ^ (1 + 4 * d) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast hnPos.le]
    congr 1 <;> norm_num <;> ring
  have hH2 : H ^ 2 = 1 + (n : ℝ) * |β| := Real.sq_sqrt (by positivity)
  have hE2 : E ^ 2 = (n : ℝ) ^ (1 + 4 * d) * L ^ 6 * (1 + (n : ℝ) * |β|) := by
    unfold E
    rw [mul_pow, mul_pow, hA2, hH2, ← pow_mul] <;> norm_num
  calc
    _ ≤ _ := hsigned
    _ ≤ 4 * (q : ℝ) * ((1500 * C + 11) * E)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsc hS 2) (by positivity)
    _ = _ := by rw [mul_pow, hE2]; ring

set_option maxHeartbeats 400000 in
/-- Integrating the exact deterministic contour remainder over the common frequency interval. -/
theorem canonical_block_numerator_band_energy_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q a b : ℕ) [NeZero q], 64 ≤ n →
      1 ≤ a → a + 1 ≤ b → b + 1 ≤ 2 * a → b ≤ n →
      ∀ P : ℝ, (q : ℝ) ≤ P → P ≤ Real.sqrt n →
      (∫ β in (-(P / ((q : ℝ) * n)))..(P / ((q : ℝ) * n)),
        ∑ v : (ZMod q)ˣ, ‖canonicalBlockError (v : ZMod q) a b β‖ ^ 2) ≤
        C * (n : ℝ) ^ (4 * d) * logScale n ^ 6 * (P + P ^ 2 / q) := by
  obtain ⟨C, hC, hpoint⟩ := canonical_block_numerator_energy_le hd hd'
  refine ⟨2 * C, by positivity, ?_⟩
  intro n q a b _ hn ha hab hba hbn P hq hP
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos := zero_lt_one.trans_le hnR
  have hqPos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hP0 : 0 ≤ P := hqPos.le.trans hq
  have hqN : q ≤ n := by
    exact_mod_cast (hq.trans (hP.trans (Real.sqrt_le_self_iff.mpr (Or.inr hnR))))
  let R := P / ((q : ℝ) * n)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRmax : R ≤ 1 / ((q : ℝ) * Real.sqrt n) := by
    dsimp only [R]
    refine (div_le_div_of_nonneg_right hP (by positivity)).trans_eq ?_
    have hRoot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hnPos
    apply (div_eq_div_iff (mul_ne_zero hqPos.ne' hnPos.ne')
      (mul_ne_zero hqPos.ne' hRoot.ne')).2
    calc
      _ = (q : ℝ) * (Real.sqrt n)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hnPos.le, one_mul]
  let factor := C * (q : ℝ) * (n : ℝ) ^ (1 + 4 * d) * logScale n ^ 6
  have hfactor : 0 ≤ factor := by dsimp only [factor]; positivity
  have hcont :
      Continuous (fun β : ℝ => ∑ v : (ZMod q)ˣ, ‖canonicalBlockError (v : ZMod q) a b β‖ ^ 2) :=
    continuous_finsetSum _ (fun v _ => (continuous_canonicalBlockError (v : ZMod q)
      (by omega : 0 < a) hab).norm.pow 2)
  change (∫ β in (-R)..R, ∑ v : (ZMod q)ˣ, ‖canonicalBlockError (v : ZMod q) a b β‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ _β in (-R)..R, factor * (1 + (n : ℝ) * R) := by
      apply intervalIntegral.integral_mono_on (neg_le_self hR)
        (hcont.intervalIntegrable _ _) intervalIntegrable_const
      intro β hβ
      have hβR : |β| ≤ R := abs_le.mpr hβ
      refine (hpoint n q a b hn hqN ha hab hba hbn β (hβR.trans hRmax)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add (le_rfl : (1 : ℝ) ≤ 1)
        (mul_le_mul_of_nonneg_left hβR hnPos.le)) hfactor
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [R, factor]
      rw [Real.rpow_add hnPos, Real.rpow_one]
      field_simp [hnPos.ne', hqPos.ne'] <;> ring

end PacketWideContour

namespace PacketWideContour

open Finset MeasureTheory
open scoped Classical Interval

private theorem prefixBlocks_length_le_log (m : ℕ) : (prefixBlocks m).length ≤ Nat.log 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · rw [prefixBlocks, dite_eq_left hm]
      exact Nat.zero_le _
    · have hbig : 2 ≤ m := by omega
      rw [prefixBlocks, dite_eq_right hm, List.length_cons,
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) hbig]
      exact Nat.succ_le_succ (ih (m / 2) (Nat.div_lt_self (by omega) (by decide)))

private theorem prefix_decomposition (m : ℕ) :
    ∃ k ≤ 3, ∀ (f : ℕ → ℂ) (z : ℕ × ℕ → ℂ),
      (∑ j ∈ Finset.Ioc 0 (m + 2), f j) + ((prefixBlocks m).map z).sum =
        (∑ j ∈ Finset.Ioc 0 k, f j) +
          ((prefixBlocks m).map (fun p => (∑ j ∈ Finset.Ioc p.1 p.2, f j) + z p)).sum := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · refine ⟨m + 2, by omega, ?_⟩
      intro f z
      have hnil : prefixBlocks m = [] := by rw [prefixBlocks, dite_eq_left hm]
      simp only [hnil, List.map_nil, List.sum_nil, add_zero]
    · obtain ⟨k, hk, hsmall⟩ := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨k, hk, ?_⟩
      intro f z
      have hcons : prefixBlocks m = (m / 2 + 2, m + 2) :: prefixBlocks (m / 2) := by
        rw [prefixBlocks, dite_eq_right hm]
      simp only [hcons, List.map_cons, List.sum_cons]
      rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le (m / 2 + 2))
        (by omega : m / 2 + 2 ≤ m + 2)]
      calc
        _ = ((∑ j ∈ Finset.Ioc 0 (m / 2 + 2), f j) + ((prefixBlocks (m / 2)).map z).sum) +
            ((∑ j ∈ Finset.Ioc (m / 2 + 2) (m + 2), f j) + z (m / 2 + 2, m + 2)) := by abel
        _ = _ := by rw [hsmall f z]; abel

def prefixErrorAtResidue {q : ℕ} [NeZero q] (n : ℕ) (r : ZMod q) (β : ℝ) : ℂ :=
  (∑ j ∈ Finset.Ioc 0 n, primeError r (2 * Real.pi * β) j) + canonicalCorrection n r β

def prefixNumeratorError (n q a : ℕ) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    prefixErrorAtResidue n (a : ZMod q) β

theorem prefixNumeratorError_eq {q : ℕ} [NeZero q] (n a : ℕ) (ha : a.Coprime q) (β : ℝ) :
    prefixNumeratorError n q a β =
      weightedSum n primeWeight ((a : ℝ) / q + β) - rationalModel n q β +
        canonicalCorrection n (a : ZMod q) β := by
  rw [prefixNumeratorError, dif_neg (NeZero.ne q), prefixErrorAtResidue, primeError_prefix_eq a n ha]

def arcRadius (P n q : ℕ) : ℝ := (P : ℝ) / ((q : ℝ) * n)

private theorem continuous_primeWindow {q : ℕ} [NeZero q] (r : ZMod q) (S : Finset ℕ) :
    Continuous (fun β : ℝ => ∑ j ∈ S, primeError r (2 * Real.pi * β) j) := by
  have hAngle : Continuous (fun β : ℝ => 2 * Real.pi * β) := continuous_id.const_mul _
  apply continuous_finsetSum
  intro j _
  have hPhase : Continuous (fun β : ℝ => phase (2 * Real.pi * β) (j : ℝ)) := by
    unfold phase
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hAngle.mul_const (j : ℝ))).mul_const Complex.I)
  unfold primeError
  exact ((hPhase.const_mul (primeLog j)).mul_const
    (ZMod.stdAddChar (r * (j : ZMod q)) : ℂ)).sub (hPhase.mul_const (additiveModel q r))

private theorem interval_energy_sum_le {ι υ : Type*} [Fintype ι] [Fintype υ]
    (F : ι → υ → ℝ → ℂ) (hF : ∀ i u, Continuous (F i u)) {R : ℝ} (hR : 0 ≤ R) :
    (∑ u : υ, ∫ β in (-R)..R, ‖∑ i : ι, F i u β‖ ^ 2) ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, ∫ β in (-R)..R, ∑ u : υ, ‖F i u β‖ ^ 2 := by
  let G (i : ι) (u : υ) (β : ℝ) := ‖F i u β‖ ^ 2
  have hMode (i : ι) : Continuous (fun β : ℝ => ∑ u : υ, G i u β) :=
    continuous_finsetSum _ (fun u _ => (hF i u).norm.pow 2)
  have hSum (u : υ) : Continuous (fun β : ℝ => ‖∑ i : ι, F i u β‖ ^ 2) :=
    (continuous_finsetSum _ (fun i _ => hF i u)).norm.pow 2
  have hModes : Continuous (fun β : ℝ => (Fintype.card ι : ℝ) * ∑ i : ι, ∑ u : υ, G i u β) :=
    (continuous_finsetSum _ (fun i _ => hMode i)).const_mul _
  have hSums : Continuous (fun β : ℝ => ∑ u : υ, ‖∑ i : ι, F i u β‖ ^ 2) :=
    continuous_finsetSum _ (fun u _ => hSum u)
  rw [← intervalIntegral.integral_finsetSum (fun u _ => (hSum u).intervalIntegrable _ _)]
  calc
    _ ≤ ∫ β in (-R)..R, (Fintype.card ι : ℝ) * ∑ i : ι, ∑ u : υ, G i u β := by
      apply intervalIntegral.integral_mono_on (neg_le_self hR)
        (hSums.intervalIntegrable _ _) (hModes.intervalIntegrable _ _)
      intro β _
      calc
        _ ≤ ∑ u : υ, (Fintype.card ι : ℝ) * ∑ i : ι, G i u β := by
          apply sum_le_sum
          intro u _
          calc
            _ ≤ (∑ i : ι, ‖F i u β‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ _ := by
              simpa only [Finset.card_univ, G] using
                (sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => ‖F i u β‖))
        _ = _ := by rw [← mul_sum, sum_comm]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun i _ => (hMode i).intervalIntegrable _ _)] <;> rfl

set_option maxHeartbeats 800000 in
theorem prefix_unit_band_energy_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q P : ℕ) [NeZero q], 64 ≤ n → q ≤ P →
      (P : ℝ) ≤ Real.sqrt n →
      (∑ v : (ZMod q)ˣ, ∫ β in (-(arcRadius P n q))..(arcRadius P n q),
        ‖prefixErrorAtResidue n (v : ZMod q) β‖ ^ 2) ≤
        C * (n : ℝ) ^ (4 * d) * logScale n ^ 8 * ((P : ℝ) + (P : ℝ)^2 / q) := by
  obtain ⟨C, hC, hblock⟩ := canonical_block_numerator_band_energy_le hd hd'
  refine ⟨9 * (C + 288), by positivity, ?_⟩
  intro n q P _ hn hq hP
  have hn₂ : 2 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos := zero_lt_one.trans_le hnR
  have hqPos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqR : (q : ℝ) ≤ P := by exact_mod_cast hq
  let R := arcRadius P n q
  have hR : 0 ≤ R := by dsimp [R, arcRadius]; positivity
  obtain ⟨k, hk, hsplit⟩ := prefix_decomposition (n - 2)
  let blocks := prefixBlocks (n - 2)
  let ι := Option (Fin blocks.length)
  let base (v : (ZMod q)ˣ) (β : ℝ) : ℂ :=
    ∑ j ∈ Finset.Ioc 0 k, primeError (v : ZMod q) (2 * Real.pi * β) j
  let part (i : ι) (v : (ZMod q)ˣ) (β : ℝ) : ℂ :=
    match i with
    | none => base v β
    | some j => canonicalBlockError (v : ZMod q) blocks[j.val].1 blocks[j.val].2 β
  have hBaseCont (v : (ZMod q)ˣ) : Continuous (base v) := continuous_primeWindow _ _
  have hFit (j : Fin blocks.length) : blocks[j.val] ∈ prefixBlocks (n - 2) :=
    List.getElem_mem j.isLt
  have hPart (i : ι) (v : (ZMod q)ˣ) : Continuous (part i v) := by
    cases i with
    | none => exact hBaseCont v
    | some j =>
      obtain ⟨ha, hab, _, _⟩ := prefixBlocks_valid (hFit j)
      exact continuous_canonicalBlockError _ (by omega) hab
  have heq (v : (ZMod q)ˣ) (β : ℝ) : prefixErrorAtResidue n (v : ZMod q) β =
      ∑ i : ι, part i v β := by
    let f := fun j : ℕ => primeError (v : ZMod q) (2 * Real.pi * β) j
    let z := fun p : ℕ × ℕ => ∑ χ : DirichletCharacter ℂ q, additiveWeight (v : ZMod q) χ *
      fixedZeroTerm χ p.1 p.2 p.1 (2 * Real.pi * β)
    have h := hsplit f z
    rw [Nat.sub_add_cancel hn₂] at h
    change (∑ j ∈ Finset.Ioc 0 n, f j) + (blocks.map z).sum =
      ∑ i : Option (Fin blocks.length), part i v β
    rw [h, Fintype.sum_option, ← List.ofFn_getElem_eq_map, List.sum_ofFn] <;> rfl
  let L := logScale n
  let W := (n : ℝ) ^ (4 * d) * L^6 * ((P : ℝ) + (P : ℝ)^2 / q)
  have hL : 1 ≤ L := logScale_one hnR
  have hXd : 1 ≤ (n : ℝ) ^ (4 * d) := Real.one_le_rpow hnR (by positivity)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hPW : (P : ℝ) ≤ W := by
    have hA : 1 ≤ (n : ℝ) ^ (4 * d) * L^6 := one_le_mul_of_one_le_of_one_le hXd (one_le_pow₀ hL)
    calc
      _ ≤ (P : ℝ) + (P : ℝ)^2 / q := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hA
  have hBaseEnergy : (∫ β in (-R)..R, ∑ v : (ZMod q)ˣ, ‖base v β‖^2) ≤ 288 * W := by
    have hcont : Continuous (fun β : ℝ => ∑ v : (ZMod q)ˣ, ‖base v β‖^2) :=
      continuous_finsetSum _ (fun v _ => (hBaseCont v).norm.pow 2)
    calc
      _ ≤ ∫ _β in (-R)..R, (q : ℝ) * (12 : ℝ)^2 := by
        apply intervalIntegral.integral_mono_on (neg_le_self hR)
          (hcont.intervalIntegrable _ _) intervalIntegrable_const
        intro β _
        calc
          _ ≤ ∑ _v : (ZMod q)ˣ, (12 : ℝ)^2 := by
            apply sum_le_sum
            intro v _
            exact pow_le_pow_left₀ (norm_nonneg _) (primeError_small (v : ZMod q) _ k hk) 2
          _ ≤ _ := by
            simp only [sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (by norm_num)
      _ = 288 * (P : ℝ) / n := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [R, arcRadius]
        field_simp [hqPos.ne', hnPos.ne'] <;> ring
      _ ≤ 288 * (P : ℝ) := div_le_self (by positivity) hnR
      _ ≤ _ := mul_le_mul_of_nonneg_left hPW (by norm_num)
  have hEach (i : ι) : (∫ β in (-R)..R, ∑ v : (ZMod q)ˣ, ‖part i v β‖^2) ≤ (C + 288) * W := by
    cases i with
    | none =>
      exact hBaseEnergy.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) hW)
    | some j =>
      obtain ⟨ha, hab, hba, hbn⟩ := prefixBlocks_valid (hFit j)
      have h := hblock n q blocks[j.val].1 blocks[j.val].2 hn ha hab hba
        (hbn.trans (le_of_eq (Nat.sub_add_cancel hn₂))) P hqR hP
      refine h.trans ?_
      change C * (n : ℝ) ^ (4 * d) * L^6 * ((P : ℝ) + (P : ℝ)^2 / q) ≤ (C + 288) * W
      calc
        _ = C * W := by dsimp only [W]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC]) hW
  let count : ℝ := Fintype.card ι
  have hcount : count ≤ 3 * L := by
    change ((Fintype.card (Option (Fin blocks.length))) : ℝ) ≤ 3 * L
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hLen : (blocks.length : ℝ) ≤ (Nat.log 2 (n - 2) : ℝ) := by
      exact_mod_cast prefixBlocks_length_le_log (n - 2)
    exact (add_le_add hLen (le_rfl : (1 : ℝ) ≤ 1)).trans (dyadic_count_le (by omega : 4 ≤ n))
  have hcount0 : 0 ≤ count := by dsimp only [count]; positivity
  change (∑ v : (ZMod q)ˣ, ∫ β in (-R)..R, ‖prefixErrorAtResidue n (v : ZMod q) β‖ ^ 2) ≤ _
  simp_rw [heq]
  calc
    _ ≤ count * ∑ i : ι, ∫ β in (-R)..R, ∑ v : (ZMod q)ˣ, ‖part i v β‖^2 :=
      interval_energy_sum_le part hPart hR
    _ ≤ count * ∑ _i : ι, ((C + 288) * W) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hEach i)) hcount0
    _ = ((C + 288) * W) * count^2 := by
      simp only [sum_const, Finset.card_univ, nsmul_eq_mul, count]
      ring
    _ ≤ ((C + 288) * W) * (3 * L)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcount0 hcount 2) (by positivity)
    _ = _ := by dsimp only [W, L]; ring

private theorem sum_reduced {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := mem_filter.mp hr
    let hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hu.unit, Finset.mem_univ _, by rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp hrange)]⟩
  · intro u _
    rfl

private theorem sum_closed_labels_le (q : ℕ) (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) (he : f q = f 0) :
    (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), f a) ≤
      2 * ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a := by
  rw [sum_filter, sum_range_succ, ← sum_filter]
  by_cases hq : q.Coprime q
  · have hq1 : q = 1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hq
    rw [ite_eq_left hq, he]
    have hm : 0 ∈ (range q).filter (fun a => a.Coprime q) := by simp [hq1]
    have h := single_le_sum (fun a _ => hf a) hm
    linarith only [h]
  · rw [ite_eq_right hq, add_zero]
    have hs : 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      sum_nonneg (fun a _ => hf a)
    linarith only [hs]

private theorem sum_arc_factor_le (P : ℕ) :
    (∑ q ∈ Finset.Icc 1 P, ((P : ℝ) + (P : ℝ)^2 / q)) ≤
      (P : ℝ)^2 * (2 + Real.log P) := by
  have hCard : (Finset.Icc 1 P).card = P := by simp [Nat.card_Icc]
  have hInv : (harmonic P : ℝ) = ∑ q ∈ Finset.Icc 1 P, ((q : ℝ)⁻¹) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = (P : ℝ)^2 + (P : ℝ)^2 * (harmonic P : ℝ) := by
      simp only [div_eq_mul_inv, sum_add_distrib, sum_const, hCard, nsmul_eq_mul, ← mul_sum, ← hInv]
      ring
    _ ≤ (P : ℝ)^2 + (P : ℝ)^2 * (1 + Real.log P) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log P) (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 700000 in
/-- Summed canonical contour energy on all symmetric rational arcs for an initial prime sum. -/
theorem prime_prefix_contour_energy_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ n P : ℕ, 64 ≤ n → (P : ℝ) ≤ Real.sqrt n →
      (∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ β in (-(arcRadius P n q))..(arcRadius P n q), ‖prefixNumeratorError n q a β‖ ^ 2) ≤
        C * (n : ℝ) ^ (4 * d) * logScale n ^ 9 * (P : ℝ)^2 := by
  obtain ⟨C, hC, hUnit⟩ := prefix_unit_band_energy_le hd hd'
  refine ⟨6 * C, by positivity, ?_⟩
  intro n P hn hP
  by_cases hP0 : P = 0
  · subst P
    simp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPR : (P : ℝ) ≤ n := hP.trans (Real.sqrt_le_self_iff.mpr (Or.inr hnR))
  let L := logScale n
  have hL : 1 ≤ L := logScale_one hnR
  have hlog : 2 + Real.log (P : ℝ) ≤ 3 * L := by
    have h := (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hP0) hPR).trans (log_le_scale hnR)
    linarith only [h, hL]
  let base := 2 * C * (n : ℝ) ^ (4 * d) * L^8
  have hbase : 0 ≤ base := by dsimp only [base]; positivity
  have hqBound (q : ℕ) (hq : q ∈ Finset.Icc 1 P) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ β in (-(arcRadius P n q))..(arcRadius P n q), ‖prefixNumeratorError n q a β‖ ^ 2) ≤
        base * ((P : ℝ) + (P : ℝ)^2 / q) := by
    obtain ⟨hq₁, hqP⟩ := Finset.mem_Icc.mp hq
    letI : NeZero q := ⟨by omega⟩
    let R := arcRadius P n q
    let f (a : ℕ) := ∫ β in (-R)..R, ‖prefixNumeratorError n q a β‖^2
    have hf (a : ℕ) : 0 ≤ f a := intervalIntegral.integral_nonneg_of_forall
      (neg_le_self (by dsimp only [R, arcRadius]; positivity)) (fun _ => sq_nonneg _)
    have he : f q = f 0 := by simp only [f, prefixNumeratorError, dif_neg (NeZero.ne q),
      ZMod.natCast_self, Nat.cast_zero]
    calc
      _ ≤ 2 * ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
        sum_closed_labels_le q f hf he
      _ = 2 * ∑ v : (ZMod q)ˣ, ∫ β in (-R)..R, ‖prefixErrorAtResidue n (v : ZMod q) β‖^2 := by
        rw [sum_reduced f]
        simp only [f, prefixNumeratorError, dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
      _ ≤ 2 * (C * (n : ℝ) ^ (4 * d) * L^8 * ((P : ℝ) + (P : ℝ)^2 / q)) :=
        mul_le_mul_of_nonneg_left (hUnit n q P hn hqP hP) (by norm_num)
      _ = _ := by dsimp only [base]; ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 P, base * ((P : ℝ) + (P : ℝ)^2 / q) := sum_le_sum hqBound
    _ = base * ∑ q ∈ Finset.Icc 1 P, ((P : ℝ) + (P : ℝ)^2 / q) := by rw [mul_sum]
    _ ≤ base * ((P : ℝ)^2 * (2 + Real.log P)) :=
      mul_le_mul_of_nonneg_left (sum_arc_factor_le P) hbase
    _ ≤ base * ((P : ℝ)^2 * (3 * L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)) hbase
    _ = _ := by dsimp only [base, L]; ring

end PacketWideContour

namespace PacketWideContour

open Finset MeasureTheory Set GoldbachGRHWindow
open scoped Classical Interval

private theorem phase_radians (t : ℝ) (k : ℕ) :
    phase (2 * Real.pi * t) k =
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  rw [show 2 * Real.pi * t * (k : ℝ) = 2 * Real.pi * ((k : ℝ) * t) by ring]

private theorem norm_mangoldt_sub_prime (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
      weightedSum n primeWeight t‖ ≤ 2 * Real.sqrt n * Real.log n := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hχ (k : ℕ) : χ (k : ZMod 1) = 1 := by
    rw [Subsingleton.elim (k : ZMod 1) (1 : ZMod 1), map_one]
  have hRange : range (n + 1) = insert 0 (Finset.Ioc 0 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hprime :
      (∑ k ∈ Finset.Ioc 0 n, (primeLog k * phase (2 * Real.pi * t) k) * χ (k : ZMod 1)) =
        weightedSum n primeWeight t := by
    rw [weightedSum, hRange, sum_insert (by simp)]
    simp only [primeWeight, Nat.not_prime_zero, ite_false, Complex.ofReal_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro k _
    simp only [hχ, mul_one, phase_radians, primeLog]
  have hΛ :
      (∑ k ∈ Finset.Ioc 0 n, twistedCoefficient χ k * phase (2 * Real.pi * t) k) =
        weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t := by
    rw [weightedSum, hRange, sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro k _
    simp only [twistedCoefficient, Pi.mul_apply, hχ, one_mul, phase_radians]
  rw [← hprime, ← hΛ, norm_sub_rev]
  exact prime_removal χ 0 n n le_rfl hn (2 * Real.pi * t)

/- The pole model with the constant Fourier coefficient included. -/
noncomputable def fullPole (n q : ℕ) (β : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * weightedSum n (fun _ => 1) β

private theorem norm_fullPole_sub_model (n q a : ℕ) [NeZero q] (ha : a.Coprime q) (β : ℝ) :
    ‖fullPole n q β - rationalModel n q β‖ ≤ 1 := by
  have hI : Finset.Ioc 0 n = Finset.Icc 1 n := by ext k; simp [Nat.lt_iff_add_one_le]
  have hRange : range (n + 1) = insert 0 (Finset.Ioc 0 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hsum : weightedSum n (fun _ => 1) β = 1 + positiveGeometricSum n β := by
    rw [weightedSum, hRange, sum_insert (by simp), hI, positiveGeometricSum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      Complex.ofReal_one, one_mul, geometricPhase]
  have hcoef : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
    rw [← additiveModel_eq_moebius (a : ZMod q) ((ZMod.isUnit_iff_coprime ..).mpr ha)]
    exact norm_unit_model (a : ZMod q)
  unfold fullPole rationalModel
  rw [hsum, mul_add, mul_one, add_sub_cancel_right]
  exact hcoef

theorem continuous_canonical_correction {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q) :
    Continuous (canonicalCorrection n v) := by
  let term (p : ℕ × ℕ) (β : ℝ) :=
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ *
      fixedZeroTerm χ p.1 p.2 p.1 (2 * Real.pi * β)
  have hterm (p : ℕ × ℕ) (hp : p ∈ prefixBlocks (n-2)) : Continuous (term p) := by
    obtain ⟨ha, hab, _, _⟩ := prefixBlocks_valid hp
    have haR : 0 < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    have habR : (p.1 : ℝ)+1 ≤ p.2 := by exact_mod_cast hab
    exact continuous_finsetSum _ (fun χ _ => ((continuous_fixed_zero χ (X := p.1) haR habR).comp
      (by fun_prop : Continuous (fun β : ℝ => 2*Real.pi*β))).const_mul _)
  have hlist (s : List (ℕ × ℕ)) (hs : ∀ p ∈ s, Continuous (term p)) :
      Continuous (fun β => (s.map (fun p => term p β)).sum) := by
    induction s with
    | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (hs p (List.mem_cons_self)).add
          (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))
  exact hlist _ hterm

theorem weighted_integral_le (n P : ℕ) (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (mask : ℕ → ℕ → Set ℝ) (f : ℕ → ℕ → ℝ → ℝ)
    (hm : ∀ q a, MeasurableSet (mask q a)) (hf : ∀ q a, Continuous (f q a))
    (hRadius : ∀ q ∈ Finset.Icc 1 P, ∀ a t, t ∈ mask q a →
      |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n))
    (hBound : ∀ q ∈ Finset.Icc 1 P, ∀ a t, t ∈ mask q a → f q a t ≤ B) :
    (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (f q a) t) ≤ 4 * (P : ℝ) ^ 2 / n * B := by
  let G (q a : ℕ) := (mask q a).indicator (f q a)
  let S (q : ℕ) := (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  have hG (q a : ℕ) : IntervalIntegrable (G q a) volume (0 : ℝ) 1 := by
    exact ⟨((hf q a).intervalIntegrable _ _).1.indicator (hm q a),
      ((hf q a).intervalIntegrable _ _).2.indicator (hm q a)⟩
  have hSingle (q : ℕ) (hq : q ∈ Finset.Icc 1 P) (a : ℕ) :
      (∫ t in (0 : ℝ)..1, G q a t) ≤ 2 * ((P : ℝ) / ((q : ℝ) * n)) * B := by
    let c := (a : ℝ) / q
    let r := (P : ℝ) / ((q : ℝ) * n)
    let I := Set.Icc (c - r) (c + r)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hmask : Ioc (0 : ℝ) 1 ∩ mask q a ⊆ I := by
      intro t ht
      have habs := abs_le.mp (hRadius q hq a t ht.2)
      exact ⟨by dsimp [c, r] at *; linarith only [habs.1],
        by dsimp [c, r] at *; linarith only [habs.2]⟩
    have hvol : volume.real I = 2 * r := by
      unfold I Measure.real
      rw [Real.volume_Icc, ENNReal.toReal_ofReal]
      · ring
      · linarith only [hr]
    have hcmp : IntervalIntegrable ((mask q a).indicator (fun _ => B)) volume (0 : ℝ) 1 :=
      ⟨intervalIntegrable_const.1.indicator (hm q a), intervalIntegrable_const.2.indicator (hm q a)⟩
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, (mask q a).indicator (fun _ => B) t := by
        apply intervalIntegral.integral_mono_on zero_le_one (hG q a) hcmp
        intro t _
        by_cases ht : t ∈ mask q a
        · simpa [G, Set.indicator_of_mem ht] using hBound q hq a t ht
        · simp [G, Set.indicator_of_notMem ht]
      _ = volume.real (Ioc (0 : ℝ) 1 ∩ mask q a) * B := by
        rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (hm q a),
          setIntegral_const, smul_eq_mul]
      _ ≤ _ := by
        rw [← hvol]
        exact mul_le_mul_of_nonneg_right (measureReal_mono hmask (by dsimp [I]; simp)) hB
  have hGroup (q : ℕ) (hq : q ∈ Finset.Icc 1 P) :
      (∑ a ∈ S q, ∫ t in (0 : ℝ)..1, G q a t) ≤ (4 * (P : ℝ) / n) * B := by
    have hqN := (Finset.mem_Icc.mp hq).1
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hqN)
    have hcard : (S q).card ≤ 2 * q := calc
      _ ≤ q + 1 := (Finset.card_filter_le (Finset.range (q + 1)) (fun a : ℕ => a.Coprime q)).trans_eq
        (Finset.card_range _)
      _ ≤ _ := by omega
    calc
      _ ≤ ∑ _a ∈ S q, 2 * ((P : ℝ) / ((q : ℝ) * n)) * B :=
        Finset.sum_le_sum fun a _ => hSingle q hq a
      _ = ((S q).card : ℝ) * (2 * ((P : ℝ) / ((q : ℝ) * n)) * B) := by
        simp [nsmul_eq_mul]
      _ ≤ ((2 * q : ℕ) : ℝ) * (2 * ((P : ℝ) / ((q : ℝ) * n)) * B) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by push_cast; field_simp; ring
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, G q a t) ≤ _
  have hsum (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ S q, G q a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (S q) (fun a _ => hG q a)
  rw [intervalIntegral.integral_finsetSum (fun q _ => hsum q)]
  simp_rw [intervalIntegral.integral_finsetSum (fun a _ => hG _ a)]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 P, (4 * (P : ℝ) / n) * B :=
      Finset.sum_le_sum hGroup
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring

private theorem shifted_mask_energy_le {M : Set ℝ} (hM : MeasurableSet M)
    (F : ℝ → ℂ) (hF : Continuous F) (c : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hShift : ∀ t ∈ M, |t - c| ≤ R) :
    (∫ t in (0 : ℝ)..1, M.indicator (fun u => ‖F (u - c)‖ ^ 2) t) ≤
      ∫ β in (-R)..R, ‖F β‖ ^ 2 := by
  let g (u : ℝ) := ‖F u‖ ^ 2
  have hc : c - R ≤ c + R := by linarith only [hR]
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ M ⊆ Set.Icc (c - R) (c + R) := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hShift x hx.2)
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hcont : Continuous (fun u : ℝ => g (u-c)) :=
    (hF.norm.pow 2).comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hM]
  change (∫ t in Set.Ioc (0 : ℝ) 1 ∩ M, g (t-c)) ≤ _
  calc
    _ ≤ ∫ t in Set.Icc (c-R) (c+R), g (t-c) :=
      setIntegral_mono_set hcont.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    _ = ∫ β in (-R)..R, g β := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc]
      have h := intervalIntegral.integral_comp_add_right (f := g) (a := c-R) (b := c+R) (-c)
      rw [show c-R + -c = -R by ring, show c+R + -c = R by ring] at h
      simpa only [sub_eq_add_neg] using h

private theorem interval_integrable_mask {M : Set ℝ} (hM : MeasurableSet M)
    {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable (M.indicator f) volume (0 : ℝ) 1 :=
  ⟨(h.intervalIntegrable 0 1).1.indicator hM, (h.intervalIntegrable 0 1).2.indicator hM⟩

set_option maxHeartbeats 600000 in
theorem masked_energy_le_shifted_band_plus_error (n P : ℕ) (hn : 0 < n)
    (D F : ℕ → ℕ → ℝ → ℂ) (mask : ℕ → ℕ → Set ℝ)
    (hD : ∀ q a, Continuous (D q a)) (hF : ∀ q a, Continuous (F q a))
    (hm : ∀ q a, MeasurableSet (mask q a))
    (hRadius : ∀ q ∈ Finset.Icc 1 P, ∀ a t, t ∈ mask q a →
      |t - (a : ℝ) / q| ≤ arcRadius P n q)
    {B : ℝ} (hB : 0 ≤ B)
    (hError : ∀ q ∈ Finset.Icc 1 P, ∀ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
      ∀ t ∈ mask q a, ‖D q a t - F q a (t - (a : ℝ) / q)‖ ≤ B) :
    (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (fun t => ‖D q a t‖ ^ 2) t) ≤
      2 * (∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        ∫ β in (-(arcRadius P n q))..(arcRadius P n q), ‖F q a β‖ ^ 2) +
      (8 * (P : ℝ) ^ 2 / n) * B^2 := by
  let S (q : ℕ) := (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  let G (q a : ℕ) := (mask q a).indicator (fun t => ‖D q a t‖ ^ 2)
  let J (q a : ℕ) := (mask q a).indicator (fun t => ‖F q a (t - (a : ℝ) / q)‖ ^ 2)
  let E (q a : ℕ) := (mask q a).indicator (fun _ => B^2)
  let T (q a : ℕ) := ∫ β in (-(arcRadius P n q))..(arcRadius P n q), ‖F q a β‖^2
  have hGint (q a : ℕ) : IntervalIntegrable (G q a) volume (0 : ℝ) 1 :=
    interval_integrable_mask (hm q a) ((hD q a).norm.pow 2)
  have hEint (q a : ℕ) : IntervalIntegrable (E q a) volume (0 : ℝ) 1 :=
    interval_integrable_mask (hm q a) continuous_const
  have hJint (q a : ℕ) : IntervalIntegrable (J q a) volume (0 : ℝ) 1 :=
    interval_integrable_mask (hm q a)
      (((hF q a).norm.pow 2).comp (continuous_id.sub continuous_const))
  have hOne (q : ℕ) (hq : q ∈ Finset.Icc 1 P) (a : ℕ) (ha : a ∈ S q) :
      (∫ t in (0 : ℝ)..1, G q a t) ≤ 2 * (T q a + ∫ t in (0 : ℝ)..1, E q a t) := by
    have hBand := shifted_mask_energy_le (hm q a) (F q a) (hF q a) ((a : ℝ) / q)
      (by unfold arcRadius; positivity) (hRadius q hq a)
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, 2 * (J q a t + E q a t) := by
        apply intervalIntegral.integral_mono_on zero_le_one (hGint q a)
          ((hJint q a).add (hEint q a) |>.const_mul _)
        intro t _
        by_cases ht : t ∈ mask q a
        · simp only [G, J, E, Set.indicator_of_mem ht]
          have hTri := norm_add_le (D q a t - F q a (t - (a : ℝ) / q)) (F q a (t - (a : ℝ) / q))
          rw [sub_add_cancel] at hTri
          have hNorm := hTri.trans (add_le_add (hError q hq a ha t ht) le_rfl)
          have hs := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
          nlinarith only [hs, sq_nonneg (‖F q a (t - (a : ℝ) / q)‖ - B)]
        · simp only [G, J, E, Set.indicator_of_notMem ht, add_zero, mul_zero, le_refl]
      _ = 2 * ((∫ t in (0 : ℝ)..1, J q a t) + ∫ t in (0 : ℝ)..1, E q a t) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hJint q a) (hEint q a)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hBand le_rfl) (by norm_num)
  have hE := weighted_integral_le n P hn (sq_nonneg B) mask (fun _ _ _ => B^2) hm
    (fun _ _ => continuous_const) (fun q hq a t ht => hRadius q hq a t ht) (fun _ _ _ _ _ => le_rfl)
  have sumIntegral (K : ℕ → ℕ → ℝ → ℝ)
      (hK : ∀ q a, IntervalIntegrable (K q a) volume (0 : ℝ) 1) :
      (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, K q a t) =
        ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, ∫ t in (0 : ℝ)..1, K q a t := by
    have hRow (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ S q, K q a t) volume (0 : ℝ) 1 := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum (S q) (fun a _ => hK q a)
    rw [intervalIntegral.integral_finsetSum (fun q _ => hRow q)]
    simp_rw [intervalIntegral.integral_finsetSum (fun a _ => hK _ a)]
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, E q a t) ≤ _ at hE
  rw [sumIntegral E hEint] at hE
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, G q a t) ≤
    2 * (∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, T q a) + (8 * (P : ℝ)^2 / n) * B^2
  rw [sumIntegral G hGint]
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, 2 * (T q a + ∫ t in (0 : ℝ)..1, E q a t) :=
      sum_le_sum (fun q hq => sum_le_sum (fun a ha => hOne q hq a ha))
    _ = 2 * (∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, T q a) +
        2 * (∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, ∫ t in (0 : ℝ)..1, E q a t) := by
      simp only [mul_add, sum_add_distrib, ← mul_sum]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ 2 * (4 * (P : ℝ)^2 / n * B^2) :=
          mul_le_mul_of_nonneg_left hE (by norm_num)
        _ = _ := by ring

def correctionAtNumerator (n q a : ℕ) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    canonicalCorrection n (a : ZMod q) β

def mangoldtDiscrepancy (n q a : ℕ) (t : ℝ) : ℂ :=
  weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
    fullPole n q (t - (a : ℝ) / q) + correctionAtNumerator n q a (t - (a : ℝ) / q)

private theorem continuous_correctionAtNumerator (n q a : ℕ) :
    Continuous (correctionAtNumerator n q a) := by
  change Continuous (fun β => correctionAtNumerator n q a β)
  by_cases hq : q = 0
  · simp only [correctionAtNumerator, dite_eq_left hq]
    exact continuous_const
  · letI : NeZero q := ⟨hq⟩
    simpa only [correctionAtNumerator, dite_eq_right hq] using
      continuous_canonical_correction n (a : ZMod q)

private theorem continuous_prefixNumeratorError (n q a : ℕ) :
    Continuous (prefixNumeratorError n q a) := by
  change Continuous (fun β => prefixNumeratorError n q a β)
  by_cases hq : q = 0
  · simp only [prefixNumeratorError, dite_eq_left hq]
    exact continuous_const
  · letI : NeZero q := ⟨hq⟩
    simp only [prefixNumeratorError, dite_eq_right hq, prefixErrorAtResidue]
    exact (continuous_primeWindow (a : ZMod q) (Finset.Ioc 0 n)).add
      (continuous_canonical_correction n (a : ZMod q))

private theorem continuous_mangoldtDiscrepancy (n q a : ℕ) :
    Continuous (mangoldtDiscrepancy n q a) := by
  have hSum (weights : ℕ → ℝ) : Continuous (weightedSum n weights) := by
    unfold weightedSum
    exact continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hPole : Continuous (fullPole n q) := by
    unfold fullPole
    exact (hSum _).const_mul _
  have hShift : Continuous (fun t : ℝ => t - (a : ℝ) / q) := continuous_id.sub continuous_const
  exact ((hSum _).sub (hPole.comp hShift)).add ((continuous_correctionAtNumerator n q a).comp hShift)

set_option maxHeartbeats 650000 in
/-- The entire contour remainder on any measurable masks contained in the rational arcs. -/
theorem mangoldt_masked_contour_energy_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 64 ≤ n → (P : ℝ) ≤ Real.sqrt n →
      ∀ (mask : ℕ → ℕ → Set ℝ), (∀ q a, MeasurableSet (mask q a)) →
      (∀ q ∈ Finset.Icc 1 P, ∀ a t, t ∈ mask q a → |t - (a : ℝ) / q| ≤ arcRadius P n q) →
      (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          (mask q a).indicator (fun t => ‖mangoldtDiscrepancy n q a t‖^2) t) ≤
        C * (n : ℝ) ^ (4 * d) * logScale n ^ 9 * (P : ℝ)^2 := by
  obtain ⟨C,hC,hPrime⟩ := prime_prefix_contour_energy_le hd hd'
  refine ⟨2 * C + 72, by positivity, ?_⟩
  intro n P hn hP mask hm hRadius
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnPos := zero_lt_one.trans_le hnR
  have hLog0 := Real.log_nonneg hnR
  let B := 2 * Real.sqrt n * Real.log n + 1
  let L := logScale n
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : 1 ≤ L := logScale_one hnR
  have hDiscrepancy (q : ℕ) (hq : q ∈ Finset.Icc 1 P) (a : ℕ)
      (ha : a ∈ (range (q+1)).filter (fun a => a.Coprime q)) (t : ℝ) :
      ‖mangoldtDiscrepancy n q a t -
        prefixNumeratorError n q a (t - (a : ℝ) / q)‖ ≤ B := by
    have hq₁ := (Finset.mem_Icc.mp hq).1
    letI : NeZero q := ⟨by omega⟩
    have hcop := (Finset.mem_filter.mp ha).2
    let β := t - (a : ℝ) / q
    have ht : (a : ℝ) / q + β = t := by dsimp only [β]; ring
    change ‖mangoldtDiscrepancy n q a t - prefixNumeratorError n q a β‖ ≤ B
    rw [prefixNumeratorError_eq n a hcop, ht, mangoldtDiscrepancy]
    simp only [correctionAtNumerator, dite_eq_right (NeZero.ne q)]
    change ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
      fullPole n q β + canonicalCorrection n (a : ZMod q) β -
      (weightedSum n primeWeight t - rationalModel n q β + canonicalCorrection n (a : ZMod q) β)‖ ≤ B
    have he : weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
      fullPole n q β + canonicalCorrection n (a : ZMod q) β -
      (weightedSum n primeWeight t - rationalModel n q β + canonicalCorrection n (a : ZMod q) β) =
      (weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t - weightedSum n primeWeight t) -
      (fullPole n q β - rationalModel n q β) := by abel
    rw [he]
    exact (norm_sub_le ..).trans (add_le_add (norm_mangoldt_sub_prime n hn1 t)
      (norm_fullPole_sub_model n q a hcop β))
  have h := masked_energy_le_shifted_band_plus_error n P (by omega)
    (mangoldtDiscrepancy n) (prefixNumeratorError n) mask
    (continuous_mangoldtDiscrepancy n) (continuous_prefixNumeratorError n) hm hRadius hB
    (fun q hq a ha t _ => hDiscrepancy q hq a ha t)
  have hScale : B ≤ 3 * Real.sqrt n * L := by
    have hRoot : 1 ≤ Real.sqrt n := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnR
    have h := mul_le_mul_of_nonneg_left (log_le_scale hnR) (Real.sqrt_nonneg n)
    have hOne := one_le_mul_of_one_le_of_one_le hRoot hL
    change 2 * Real.sqrt n * Real.log n + 1 ≤ 3 * Real.sqrt n * L
    nlinarith only [h, hOne]
  have hBsq : B^2 ≤ 9 * (n : ℝ) * L^2 := calc
    _ ≤ (3 * Real.sqrt n * L)^2 := pow_le_pow_left₀ hB hScale 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hnPos.le]; ring
  have hError : (8 * (P : ℝ)^2 / n) * B^2 ≤
      72 * (n : ℝ)^(4*d) * L^9 * (P : ℝ)^2 := by
    have hM : (L^2 : ℝ) ≤ (n : ℝ)^(4*d) * L^9 := calc
      _ ≤ L^9 := pow_le_pow_right₀ hL (by decide : (2 : ℕ) ≤ 9)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hnR (by positivity))
    calc
      _ ≤ (8 * (P : ℝ)^2 / n) * (9 * (n : ℝ) * L^2) :=
        mul_le_mul_of_nonneg_left hBsq (by positivity)
      _ = (72 * (P : ℝ)^2) * L^2 := by field_simp [hnPos.ne'] <;> ring
      _ ≤ (72 * (P : ℝ)^2) * ((n : ℝ)^(4*d) * L^9) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  refine h.trans ?_
  have hPrimeBound := hPrime n P hn hP
  calc
    _ ≤ 2 * (C * (n : ℝ)^(4*d) * L^9 * (P : ℝ)^2) +
        72 * (n : ℝ)^(4*d) * L^9 * (P : ℝ)^2 :=
      (add_le_add (mul_le_mul_of_nonneg_left hPrimeBound (by norm_num)) hError)
    _ = _ := by dsimp only [L]; ring

end PacketWideContour

open Filter
open scoped Topology

namespace PacketWideContour

set_option maxHeartbeats 550000 in
/-- The contour term on the wider cap fits any fixed fraction of the frozen budget. -/
theorem mangoldt_masked_contour_wide_eventually_le {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      let P := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      ∀ (mask : ℕ → ℕ → Set ℝ), (∀ q a, MeasurableSet (mask q a)) →
        (∀ q ∈ Finset.Icc 1 P, ∀ a t, t ∈ mask q a → |t - (a : ℝ) / q| ≤ arcRadius P n q) →
        (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
            (mask q a).indicator (fun t => ‖mangoldtDiscrepancy n q a t‖ ^ 2) t) ≤
          A * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C,hC,hContour⟩ := mangoldt_masked_contour_energy_le
    (show (0 : ℝ) < 1 / 100 by norm_num) (show (1 / 100 : ℝ) ≤ 1 / 8 by norm_num)
  let D : ℝ := (3 : ℝ)^9 * (2 : ℝ)^2
  have hD : 0 < D := by unfold D; positivity
  have hLittle := (isLittleO_log_rpow_rpow_atTop (11 : ℝ)
    (show (0 : ℝ) < 4 / 25 by norm_num)).bound (div_pos hA (mul_pos hC hD))
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (64 : ℕ),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually hLittle] with n hn hLog hSmall
  dsimp only
  intro mask hm hRadius
  let x : ℝ := n
  let P : ℕ := ⌊x ^ (2 / 5 : ℝ)⌋₊
  let U : ℝ := 1 + Real.log x
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast (show 1 ≤ n by omega)
  have hx0 := zero_lt_one.trans_le hx
  have hP : (P : ℝ) ≤ x^(2/5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hPsqrt : (P : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact hP.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hP2 : (P : ℝ)^2 ≤ x^(4/5 : ℝ) := calc
    _ ≤ (x^(2/5 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2
    _ = _ := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hLog0 : 0 ≤ Real.log x := zero_le_one.trans hLog
  have hU : 0 < U := by dsimp only [U]; linarith only [hLog]
  have hLogScale : logScale x ≤ 3 * Real.log x := by
    unfold logScale
    rw [Real.log_mul (by norm_num) hx0.ne']
    have hTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hTwo
    linarith only [hTwo, hLog]
  have hUlog : U ≤ 2 * Real.log x := by dsimp only [U]; linarith only [hLog]
  have hLogs : logScale x^9 * U^2 ≤ D * (Real.log x)^11 := calc
    _ ≤ (3*Real.log x)^9 * (2*Real.log x)^2 :=
      mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (logScale_one hx)) hLogScale _)
        (pow_le_pow_left₀ hU.le hUlog _) (by positivity) (by positivity)
    _ = _ := by dsimp only [D]; ring
  have hSmall' : (Real.log x)^11 ≤ A / (C*D) * x^(4/25 : ℝ) := by
    change ‖(Real.log x)^(11 : ℝ)‖ ≤ A / (C*D) * ‖x^(4/25 : ℝ)‖ at hSmall
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hLog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hSmall
  have hRaw := hContour n P hn hPsqrt mask hm hRadius
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
    ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
      (mask q a).indicator (fun t => ‖mangoldtDiscrepancy n q a t‖^2) t) ≤ A*x/U^2
  apply (le_div_iff₀ (pow_pos hU _)).mpr
  calc
    _ ≤ (C * x^(4*(1/100) : ℝ) * logScale x^9 * (P : ℝ)^2) * U^2 :=
      mul_le_mul_of_nonneg_right hRaw (sq_nonneg _)
    _ ≤ (C * x^(4*(1/100) : ℝ) * logScale x^9 * x^(4/5 : ℝ)) * U^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP2
          (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hx0.le _))
            (pow_nonneg (zero_le_one.trans (logScale_one hx)) _))) (sq_nonneg _)
    _ = (C * (x^(4*(1/100) : ℝ) * x^(4/5 : ℝ))) * (logScale x^9*U^2) := by ring
    _ = (C * x^(21/25 : ℝ)) * (logScale x^9*U^2) := by
      rw [← Real.rpow_add hx0]
      norm_num
    _ ≤ (C * x^(21/25 : ℝ)) * (D * (Real.log x)^11) :=
      mul_le_mul_of_nonneg_left hLogs (by positivity)
    _ ≤ (C * x^(21/25 : ℝ)) * (D * (A / (C*D) * x^(4/25 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSmall' hD.le) (by positivity)
    _ = A * (x^(21/25 : ℝ) * x^(4/25 : ℝ)) := by field_simp [hC.ne',hD.ne'] <;> ring
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num [Real.rpow_one]

end PacketWideContour

end
end

namespace PacketNarrowContour

noncomputable abbrev fullPole := PacketWideContour.fullPole

end PacketNarrowContour

section
open Finset Filter MeasureTheory Set GoldbachTwistedMellin DeepThreeQuarters
open scoped Classical Topology Interval
noncomputable section

namespace PacketCanonicalDiscrepancy

def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(2/5 : ℝ)⌋₊

def resonantMask (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ)/q| ≤ (cutoff n : ℝ) / ((q : ℝ) * (n : ℝ))} ∩
  {t : ℝ | (1/2 : ℝ) <
    (∑ j ∈ range (length n), Real.cos (2 * Real.pi * (2 : ℝ)^(j+1) * t)) / (length n : ℝ)}

def correction (n q a : ℕ) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    canonicalCorrection n (a : ZMod q) β

def discrepancy (n q a : ℕ) (t : ℝ) : ℂ :=
  weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
    PacketNarrowContour.fullPole n q (t - (a : ℝ)/q) + correction n q a (t - (a : ℝ)/q)

def energy (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 (cutoff n),
    ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      (resonantMask n q a).indicator (fun t => ‖discrepancy n q a t‖^2) t

theorem measurable_resonantMask (n q a : ℕ) : MeasurableSet (resonantMask n q a) := by
  unfold resonantMask
  refine MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const) ?_
  refine measurableSet_lt measurable_const (Continuous.measurable ?_)
  refine (continuous_finsetSum _ (fun j _ => ?_)).div_const _
  fun_prop

-- Adapted from GoldbachCorrectionBands.continuous_mellin_band in BinaryShiftExceptionUnion.
private theorem continuous_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (s : ℂ) :
    Continuous (fun β : ℝ => transform a b β s) := by
  let g (β x : ℝ) :=
    (taper a b x : ℂ) * phase β x *
      Complex.exp ((s-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hg : Continuous g.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((s-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), g β x) :=
    continuous_parametric_integral_of_continuous hg isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(s-1) = Complex.exp ((s-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [g,density,hmax,hcp]
  ring

private theorem continuous_fixed_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a b X : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) :
    Continuous (fun β => fixedZeroTerm χ a b X β) := by
  unfold fixedZeroTerm
  exact continuous_finsetSum _ (fun z _ => (continuous_transform ha hab z).const_mul _)

theorem continuous_canonical_correction {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q) :
    Continuous (canonicalCorrection n v) := by
  let term (p : ℕ × ℕ) (β : ℝ) :=
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ *
      fixedZeroTerm χ p.1 p.2 p.1 (2 * Real.pi * β)
  have hterm (p : ℕ × ℕ) (hp : p ∈ prefixBlocks (n-2)) : Continuous (term p) := by
    obtain ⟨ha, hab, _, _⟩ := prefixBlocks_valid hp
    have haR : 0 < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    have habR : (p.1 : ℝ)+1 ≤ p.2 := by exact_mod_cast hab
    exact continuous_finsetSum _ (fun χ _ => ((continuous_fixed_zero χ (X := p.1) haR habR).comp
      (by fun_prop : Continuous (fun β : ℝ => 2*Real.pi*β))).const_mul _)
  have hlist (s : List (ℕ × ℕ)) (hs : ∀ p ∈ s, Continuous (term p)) :
      Continuous (fun β => (s.map (fun p => term p β)).sum) := by
    induction s with
    | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (hs p (List.mem_cons_self)).add
          (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))
  exact hlist _ hterm

theorem continuous_correction (n q a : ℕ) : Continuous (correction n q a) := by
  change Continuous (fun β => correction n q a β)
  by_cases hq : q = 0
  · simp only [correction,dite_eq_left hq]
    exact continuous_const
  · let _ : NeZero q := ⟨hq⟩
    simpa only [correction,dite_eq_right hq] using continuous_canonical_correction n (a : ZMod q)

private theorem continuous_weighted_sum (n : ℕ) (w : ℕ → ℝ) :
    Continuous (weightedSum n w) := by
  unfold weightedSum
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)

theorem continuous_discrepancy (n q a : ℕ) : Continuous (discrepancy n q a) := by
  have hshift : Continuous (fun t : ℝ => t - (a : ℝ)/q) := by fun_prop
  have hfull : Continuous (PacketNarrowContour.fullPole n q) := by
    unfold PacketNarrowContour.fullPole
    exact (continuous_weighted_sum n _).const_mul _
  exact ((continuous_weighted_sum n _).sub (hfull.comp hshift)).add
    ((continuous_correction n q a).comp hshift)

theorem energy_eventually_le {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, energy n ≤ A * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  filter_upwards [PacketWideContour.mangoldt_masked_contour_wide_eventually_le hA] with n h
  exact h (resonantMask n) (measurable_resonantMask n) (fun q _ a t ht => ht.1)

end PacketCanonicalDiscrepancy
end
end

section
open Finset

namespace PacketFiniteModeEnergy

open MeasureTheory
open scoped BigOperators

theorem square_sum_integral_le {ι κ : Type*}
    (modes : Finset ι) (arcs : Finset κ)
    (mask : κ → Set ℝ) (f : ι → κ → ℝ → ℂ)
    (hMask : ∀ a, MeasurableSet (mask a)) (hContinuous : ∀ i a, Continuous (f i a)) :
    (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator
      (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2) t) ≤
      (modes.card : ℝ) * ∑ i ∈ modes,
        ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator (fun u => ‖f i a u‖ ^ 2) t := by
  let modeTerm (i : ι) (a : κ) := (mask a).indicator (fun u => ‖f i a u‖ ^ 2)
  let summedTerm (a : κ) := (mask a).indicator (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2)
  have hMasked (a : κ) (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable ((mask a).indicator g) volume (0 : ℝ) 1 := by
    exact ⟨(hg.intervalIntegrable _ _).1.indicator (hMask a),
      (hg.intervalIntegrable _ _).2.indicator (hMask a)⟩
  have hModeTerm (i : ι) (a : κ) : IntervalIntegrable (modeTerm i a) volume (0 : ℝ) 1 := by
    unfold modeTerm
    exact hMasked a _ ((hContinuous i a).norm.pow 2)
  have hSummedTerm (a : κ) : IntervalIntegrable (summedTerm a) volume (0 : ℝ) 1 := by
    have h : Continuous (fun u => ∑ i ∈ modes, f i a u) := by
      fun_prop
    exact hMasked a _ (h.norm.pow 2)
  have hMode (i : ι) :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hModeTerm i a)
  have hSummed :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, summedTerm a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hSummedTerm a)
  have hModes :
      IntervalIntegrable (fun t => ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum modes (fun i _ => hMode i)
  have hPoint (a : κ) (t : ℝ) :
      summedTerm a t ≤ (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t := by
    by_cases ht : t ∈ mask a
    · simp only [summedTerm, modeTerm, Set.indicator_of_mem ht]
      calc
        _ ≤ (∑ i ∈ modes, ‖f i a t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ _ := sq_sum_le_card_mul_sum_sq
    · simp [summedTerm, modeTerm, Set.indicator_of_notMem ht]
  change (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, summedTerm a t) ≤
    (modes.card : ℝ) * ∑ i ∈ modes, ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, modeTerm i a t
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (modes.card : ℝ) * ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t := by
      apply intervalIntegral.integral_mono_on zero_le_one hSummed (hModes.const_mul _)
      intro t _
      calc
        _ ≤ ∑ a ∈ arcs, (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t :=
          Finset.sum_le_sum fun a _ => hPoint a t
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => hMode i)]

end PacketFiniteModeEnergy
end

section
open Complex Finset Filter DirichletCharacter Goldbach GoldbachTwistedMellin
open scoped Classical Topology Interval
noncomputable section

namespace PacketCorrectionPartition

def shortHeight (n P r : ℕ) : ℝ := 32 * (n : ℝ)^(1/100 : ℝ) * (P : ℝ) / (r : ℝ)

def realGap (n : ℕ) : ℝ := 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

def near (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ 1-realGap n < z.re

def far (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ z.re ≤ 1-realGap n

def high (n P r : ℕ) (z : ℂ) : Prop :=
  shortHeight n P r ≤ |z.im|

def blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) : Finset ℂ :=
  (exceptionalZeros χ (heightCut (p.1 : ℝ))).filter (keep χ.conductor)

theorem mem_blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (z : ℂ) :
    z ∈ blockZerosOn χ p keep ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (p.1 : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  rw [blockZerosOn,mem_filter,mem_exceptionalZeros]
  tauto

theorem blockZerosOn_re_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (z : ℂ) (hz : z ∈ blockZerosOn χ p keep) :
    z.re ≤ 1 := by
  have h := (mem_blockZerosOn χ p keep z).mp hz
  exact le_of_not_gt (fun hgt => regularizedL_ne_zero_right χ hgt h.2.2.1)

theorem blockZerosOn_subset_global {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (keep : ℕ → ℂ → Prop) :
    blockZerosOn χ p keep ⊆ blockZerosOn χ (n,n) keep := by
  obtain ⟨_,hab,_,hbn⟩ := prefixBlocks_valid hp
  have hpn : p.1 ≤ n := by omega
  have hH : heightCut (p.1 : ℝ) ≤ heightCut (n : ℝ) := by
    unfold heightCut
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpn) (by norm_num)) 8
  intro z hz
  obtain ⟨hre,him,hzero,hkeep⟩ := (mem_blockZerosOn χ p keep z).mp hz
  exact (mem_blockZerosOn χ (n,n) keep z).mpr ⟨hre,him.trans hH,hzero,hkeep⟩

def blockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  ∑ z ∈ blockZerosOn χ p keep, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z

def correctionOn {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  ((prefixBlocks (n-2)).map fun p =>
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * blockTermOn χ p keep β).sum

theorem fixedZeroTerm_eq_three {q : ℕ} [NeZero q] (n P : ℕ)
    (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) (β : ℝ) :
    fixedZeroTerm χ p.1 p.2 p.1 (2 * Real.pi * β) =
      blockTermOn χ p (near n P) β + blockTermOn χ p (far n P) β +
        blockTermOn χ p (high n P) β := by
  let S := exceptionalZeros χ (heightCut (p.1 : ℝ))
  let w (z : ℂ) := (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z
  let low (z : ℂ) := |z.im| < shortHeight n P χ.conductor
  let right (z : ℂ) := 1-realGap n < z.re
  have hsplit := Finset.sum_filter_add_sum_filter_not S low w
  have hsplitLow := Finset.sum_filter_add_sum_filter_not (S.filter low) right w
  have h := calc
    (∑ z ∈ S, w z) = (∑ z ∈ S.filter low, w z) +
        ∑ z ∈ S.filter (fun z => ¬low z), w z := hsplit.symm
    _ = ((∑ z ∈ (S.filter low).filter right, w z) +
        ∑ z ∈ (S.filter low).filter (fun z => ¬right z), w z) +
        ∑ z ∈ S.filter (fun z => ¬low z), w z := by rw [hsplitLow]
  have hnear : (S.filter low).filter right = blockZerosOn χ p (near n P) := by
    ext z
    simp only [mem_filter,blockZerosOn,S,low,right,near]
    tauto
  have hfar : (S.filter low).filter (fun z => ¬right z) = blockZerosOn χ p (far n P) := by
    ext z
    simp only [mem_filter,blockZerosOn,S,low,right,far,not_lt]
    tauto
  have hhigh : S.filter (fun z => ¬low z) = blockZerosOn χ p (high n P) := by
    ext z
    simp only [mem_filter,blockZerosOn,S,low,high,not_lt]
  rw [hnear,hfar,hhigh] at h
  simpa only [fixedZeroTerm,blockTermOn,S,w] using h

/- Partition the exact dyadic canonical correction at conductor-dependent heights. -/
theorem canonicalCorrection_eq_three {q : ℕ} [NeZero q] (n P : ℕ) (v : ZMod q) (β : ℝ) :
    canonicalCorrection n v β =
      correctionOn n v (near n P) β + correctionOn n v (far n P) β +
        correctionOn n v (high n P) β := by
  unfold canonicalCorrection correctionOn
  simp_rw [fixedZeroTerm_eq_three n P,mul_add,Finset.sum_add_distrib,List.sum_map_add]

-- The Euler factors and orders below follow the same proofs as
-- FixedModulusZeroClassSquare and BinaryShiftExceptionUnion.
private theorem euler_factor_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.re) :
    1 - χ (p : ZMod q) * (p : ℂ)^(-z) ≠ 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hre : (-z).re < 0 := by simpa only [neg_re,neg_neg_iff_pos] using hz
  have hpw : ‖(p : ℂ)^(-z)‖ < 1 := by
    rw [norm_natCast_cpow_of_re_ne_zero _ hre.ne]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hre
  have h := (mul_le_of_le_one_left (norm_nonneg ((p : ℂ)^(-z)))
    (χ.norm_le_one (p : ZMod q))).trans_lt hpw
  intro he
  have hh : χ (p : ZMod q) * (p : ℂ)^(-z) = 1 := (sub_eq_zero.mp he).symm
  rw [← norm_mul,hh,norm_one] at h
  exact (lt_irrefl (1 : ℝ)) h

private theorem regularized_changeLevel_coeff {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (χ : DirichletCharacter ℂ r) {z : ℂ} (hz : z ≠ 1) :
    regularizedL (changeLevel hr χ) z =
      regularizedL χ z * (∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ)^(-z))) := by
  have h := LFunction_changeLevel hr χ (Or.inr hz)
  by_cases hχ : χ = 1
  · subst χ
    rw [changeLevel_one] at h ⊢
    simp only [regularizedL,ite_true,LFunctionTrivChar₁,Function.update_of_ne hz]
    change (z - 1) * LFunction (1 : DirichletCharacter ℂ q) z = _
    rw [h,LFunctionTrivChar,mul_assoc]
  · have hq : changeLevel hr χ ≠ 1 := hχ ∘ (changeLevel_eq_one_iff hr).mp
    simpa only [regularizedL,hχ,hq,ite_false] using h

theorem regularized_primitive_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {z : ℂ} (hz : 0 < z.re) :
    regularizedL χ z = 0 ↔ regularizedL χ.primitiveCharacter z = 0 := by
  by_cases hz1 : z = 1
  · subst z
    simp only [Goldbach.regularizedL_ne_zero_at_one]
  · have hF : (∏ p ∈ q.primeFactors,
        (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ)^(-z))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr
        (fun p hp => euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hz)
    have he := regularized_changeLevel_coeff χ.conductor_dvd_level χ.primitiveCharacter hz1
    rw [changeLevel_primitiveCharacter χ] at he
    rw [he,mul_eq_zero,or_iff_left hF]

theorem regularized_primitive_order {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {z : ℂ} (hz : 0 < z.re) :
    analyticOrderNatAt (regularizedL χ) z =
      analyticOrderNatAt (regularizedL χ.primitiveCharacter) z := by
  by_cases hz1 : z = 1
  · subst z
    have h {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) :
        analyticOrderAt (regularizedL ψ) 1 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (Goldbach.regularizedL_ne_zero_at_one ψ))
    unfold analyticOrderNatAt
    rw [h χ,h χ.primitiveCharacter]
  · let F (s : ℂ) := ∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ)^(-s))
    have hF : F z ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun p hp => euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hz)
    have hFA : AnalyticAt ℂ F z := by
      apply Finset.analyticAt_fun_prod
      intro p hp
      have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hc : AnalyticAt ℂ (fun s : ℂ => (p : ℂ)^(-s)) z := by
        simp_rw [Complex.cpow_def_of_ne_zero hp₀]
        fun_prop
      exact analyticAt_const.sub (analyticAt_const.mul hc)
    have hEq : regularizedL χ =ᶠ[𝓝 z] fun s => regularizedL χ.primitiveCharacter s * F s := by
      filter_upwards [eventually_ne_nhds hz1] with s hs
      simpa only [changeLevel_primitiveCharacter χ] using
        regularized_changeLevel_coeff χ.conductor_dvd_level χ.primitiveCharacter hs
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr hEq]
    change (analyticOrderAt (regularizedL χ.primitiveCharacter * F) z).toNat = _
    rw [analyticOrderAt_mul (analytic_regularizedL χ.primitiveCharacter z (Set.mem_univ z)) hFA,
      hFA.analyticOrderAt_eq_zero.mpr hF,add_zero]

theorem blockZerosOn_eq_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) :
    blockZerosOn χ p keep = blockZerosOn χ.primitiveCharacter p keep := by
  have hc : χ.primitiveCharacter.conductor = χ.conductor := χ.primitiveCharacter_isPrimitive
  ext z
  rw [mem_blockZerosOn,mem_blockZerosOn,hc]
  constructor
  · rintro ⟨hre,him,hzero,hkeep⟩
    exact ⟨hre,him,(regularized_primitive_zero_iff χ ((by norm_num : (0 : ℝ) < 1/2).trans hre)).mp
      hzero,hkeep⟩
  · rintro ⟨hre,him,hzero,hkeep⟩
    exact ⟨hre,him,(regularized_primitive_zero_iff χ ((by norm_num : (0 : ℝ) < 1/2).trans hre)).mpr
      hzero,hkeep⟩

theorem blockTermOn_eq_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) :
    blockTermOn χ p keep β = blockTermOn χ.primitiveCharacter p keep β := by
  unfold blockTermOn
  apply sum_congr (blockZerosOn_eq_primitive χ p keep)
  intro z hz
  have hRe := (mem_blockZerosOn χ.primitiveCharacter p keep z).mp hz |>.1
  have hpos : 0 < z.re := (show (0 : ℝ) < 1/2 by norm_num).trans hRe
  exact congrArg (fun k : ℕ => (k : ℂ) * _) (regularized_primitive_order χ hpos)

def primitiveBlockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  blockTermOn χ.primitiveCharacter p keep β

/- This uses the original character's additive coefficient and the primitive zero profile. -/
theorem correctionOn_eq_primitive_profiles {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) (β : ℝ) :
    correctionOn n v keep β = ((prefixBlocks (n-2)).map fun p =>
      ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * primitiveBlockTermOn χ p keep β).sum := by
  have h (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) :
      blockTermOn χ p keep β = primitiveBlockTermOn χ p keep β := by
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact blockTermOn_eq_primitive χ p keep β
  simp_rw [correctionOn,h]

def primitiveTag {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

theorem primitiveTag_injective (q : ℕ) :
    Function.Injective (primitiveTag (q := q)) := by
  let recover (x : Σ r : ℕ, DirichletCharacter ℂ r) : DirichletCharacter ℂ q :=
    if h : x.1 ∣ q then changeLevel h x.2 else 1
  have h : Function.LeftInverse recover primitiveTag := by
    intro χ
    simp only [recover,primitiveTag,dite_eq_left χ.conductor_dvd_level,changeLevel_primitiveCharacter]
  exact h.injective

-- This inversion of the conductor tag follows GoldbachConductorRegroup.
private theorem changeLevel_cast {r s q : ℕ} (h : r = s) (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) :
    changeLevel hs (cast (congrArg (DirichletCharacter ℂ) h) χ) = changeLevel hr χ := by
  subst s
  rfl

private theorem primitiveTag_changeLevel {r q : ℕ} [NeZero q] (h : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (hp : ψ.IsPrimitive) :
    primitiveTag (changeLevel h ψ) = (⟨r,ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) := by
  let χ := changeLevel h ψ
  have hc : χ.conductor = r := (conductor_changeLevel ψ h).trans hp
  change (⟨χ.conductor,χ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r,ψ⟩
  refine Sigma.ext hc ?_
  have hh : cast (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter = ψ := by
    apply changeLevel_injective (R := ℂ) h
    calc
      _ = changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
        changeLevel_cast hc χ.conductor_dvd_level h χ.primitiveCharacter
      _ = χ := changeLevel_primitiveCharacter χ
      _ = _ := rfl
  exact (cast_heq (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter).symm.trans (heq_of_eq hh)

theorem sum_by_conductor {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
  classical
  let S := q.divisors.sigma fun r => (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive)
  have hsum : (∑ x ∈ S, F x.1 x.2) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
    simp only [S,Finset.sum_sigma]
  rw [← hsum]
  refine Finset.sum_bij (fun χ _ => primitiveTag χ) ?_ ?_ ?_ ?_
  · intro χ _
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  · intro χ _ ψ _ h
    exact primitiveTag_injective q h
  · rintro ⟨r,ψ⟩ hx
    obtain ⟨hr,hp⟩ := Finset.mem_sigma.mp hx
    let h := (Nat.mem_divisors.mp hr).1
    exact ⟨changeLevel h ψ,mem_univ _,primitiveTag_changeLevel h ψ (mem_filter.mp hp).2⟩
  · intro χ _
    rfl

/- Regroup the selected arc moduli into multiples of each primitive conductor. -/
theorem sum_moduli_by_conductor {A : Type*} [AddCommMonoid A]
    (P : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 P)
    (F : ℕ → (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ q ∈ S, ∑ χ : DirichletCharacter ℂ q, F q χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ Finset.Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), ∑ q ∈ S.filter (fun q => r ∣ q), F q r ψ := by
  classical
  let U (r : ℕ) := (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)
  have hdiv (q : ℕ) (hq : q ∈ S) :
      q.divisors = (Finset.Icc 1 P).filter (fun r => r ∣ q) := by
    obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hq)
    have hq0 : 0 < q := hq1
    ext r
    simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · intro hr
      exact ⟨⟨Nat.pos_of_dvd_of_pos hr.1 hq0,(Nat.le_of_dvd hq0 hr.1).trans hqP⟩,hr.1⟩
    · intro hr
      exact ⟨hr.2,hq0.ne'⟩
  calc
    _ = ∑ q ∈ S, ∑ r ∈ Finset.Icc 1 P, if r ∣ q then ∑ ψ ∈ U r, F q r ψ else 0 := by
      apply sum_congr rfl
      intro q hq
      let _ : NeZero q := ⟨by
        have := (Finset.mem_Icc.mp (hS hq)).1
        omega⟩
      rw [sum_by_conductor q (F q),hdiv q hq,Finset.sum_filter]
    _ = ∑ r ∈ Finset.Icc 1 P, ∑ q ∈ S.filter (fun q => r ∣ q), ∑ ψ ∈ U r, F q r ψ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ = _ := by
      exact sum_congr rfl (fun r _ => Finset.sum_comm)

theorem weighted_moduli_energy_le (P : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 P)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (hF : ∀ r ψ, 0 ≤ F r ψ)
    (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hw : ∀ r ∈ Finset.Icc 1 P, (∑ q ∈ S.filter (fun q => r ∣ q), w q r) ≤ C) :
    (∑ q ∈ S, ∑ χ : DirichletCharacter ℂ q,
      w q χ.conductor * F χ.conductor χ.primitiveCharacter) ≤
      C * (∑ r ∈ Finset.Icc 1 P,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive), F r ψ) := by
  rw [sum_moduli_by_conductor P S hS (fun q r ψ => w q r * F r ψ)]
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro ψ _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hw r hr) (hF r ψ)

/- The powers one and two give the denominator costs for the character energy
and the individually counted resonant centers, respectively. -/
theorem multiple_weight_le (P r j : ℕ) (hr : 0 < r) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 P) :
    (∑ q ∈ S.filter (fun q => r ∣ q),
      ((q : ℝ) / (q.totient : ℝ))^j * ((r : ℝ) / (q : ℝ))) ≤
      (4 * Real.log ((P+2 : ℕ) : ℝ))^j * (1 + Real.log (P : ℝ)) := by
  let C := (4 * Real.log ((P+2 : ℕ) : ℝ))^j
  let Q := S.filter (fun q => r ∣ q)
  have hC : 0 ≤ C := by
    have hP : (1 : ℝ) ≤ ((P+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ P+2 by omega)
    exact pow_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hP)) j
  have hsub : Q ⊆ (Finset.Icc 1 P).image (fun k => r*k) := by
    intro q hq
    obtain ⟨hqS,hqdiv⟩ := mem_filter.mp hq
    obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hqS)
    obtain ⟨k,rfl⟩ := hqdiv
    have hk : 1 ≤ k := by
      by_contra! hh
      have h0 : k = 0 := by omega
      simp [h0] at hq1
    exact mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,(Nat.le_mul_of_pos_left k hr).trans hqP⟩,rfl⟩
  have hinj : Function.Injective (fun k : ℕ => r*k) := fun _ _ h => mul_left_cancel₀ hr.ne' h
  change (∑ q ∈ Q, ((q : ℝ) / (q.totient : ℝ))^j * ((r : ℝ) / (q : ℝ))) ≤
    C * (1 + Real.log (P : ℝ))
  calc
    _ ≤ ∑ q ∈ Q, C * (((q/r : ℕ) : ℝ)⁻¹) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hqS,hqdiv⟩ := mem_filter.mp hq
      obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hqS)
      have hratio := DeepThreeQuarters.totient_ratio_le_four_log q hq1
      have hlog : 4*Real.log ((q+2 : ℕ) : ℝ) ≤ 4*Real.log ((P+2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hqP 2))
          (by norm_num)
      have hp : ((q : ℝ) / (q.totient : ℝ))^j ≤ C :=
        pow_le_pow_left₀ (by positivity) (hratio.trans hlog) j
      obtain ⟨k,rfl⟩ := hqdiv
      have hk : 0 < k := by
        by_contra! hh
        have h0 : k = 0 := by omega
        simp [h0] at hq1
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have he : (r : ℝ) / ((r*k : ℕ) : ℝ) = (k : ℝ)⁻¹ := by
        push_cast
        field_simp [hrR,hkR]
      rw [he,Nat.mul_div_cancel_left k hr]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ ∑ q ∈ (Finset.Icc 1 P).image (fun k => r*k), C * (((q/r : ℕ) : ℝ)⁻¹) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = C * (harmonic P : ℝ) := by
      rw [Finset.sum_image hinj.injOn]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Nat.mul_div_cancel_left _ hr, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log P) hC

theorem additiveWeight_eq_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    additiveWeight a χ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) := by
  rw [weight_expansion]
  congr 1
  unfold gaussSum
  apply sum_congr rfl
  intro r _
  simp only [AddChar.mulShift_apply,starRingEnd_apply,MulChar.star_apply']
  rw [mul_comm]

theorem additiveWeight_unit_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) :
    additiveWeight (u : ZMod q) χ = additiveWeight 1 χ * χ (u : ZMod q) := by
  rw [additiveWeight_eq_gauss,additiveWeight_eq_gauss,gaussSum_mulShift_eq,inv_inv,
    AddChar.mulShift_one]
  ring

/- A conductor-sensitive Gauss bound applies with the original modulus totient. -/
theorem additiveWeight_sq_le_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a)
    (hGauss : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor) :
    ‖additiveWeight a χ‖^2 ≤ (χ.conductor : ℝ) / (q.totient : ℝ)^2 := by
  obtain ⟨u,rfl⟩ := ha
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hnorm : ‖additiveWeight (u : ZMod q) χ‖ ≤
      Real.sqrt χ.conductor / (q.totient : ℝ) := calc
    _ = ‖additiveWeight 1 χ‖ * ‖χ (u : ZMod q)‖ := by
      rw [additiveWeight_unit_factor,norm_mul]
    _ ≤ ‖additiveWeight 1 χ‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ _ := by
      rw [additiveWeight_eq_gauss,AddChar.mulShift_one,norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hGauss hφ.le
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

open MeasureTheory

-- The continuity proof for the unfiltered discrepancy works with any fixed zero filter.
theorem continuous_block_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (z : ℂ) :
    Continuous (fun β : ℝ => transform a b β z) := by
  let f (β x : ℝ) := (taper a b x : ℂ) * phase β x *
    Complex.exp ((z-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hf : Continuous f.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((z-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), f β x) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(z-1) = Complex.exp ((z-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [f,density,hmax,hcp]
  ring

theorem continuous_blockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (ha : 1 ≤ p.1) (hab : p.1+1 ≤ p.2) (keep : ℕ → ℂ → Prop) :
    Continuous (blockTermOn χ p keep) := by
  have haR : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have habR : (p.1 : ℝ)+1 ≤ p.2 := by exact_mod_cast hab
  change Continuous (fun β => blockTermOn χ p keep β)
  unfold blockTermOn
  exact continuous_finsetSum _ (fun ρ _ => ((continuous_block_transform haR habR ρ).comp
    (by fun_prop : Continuous (fun β : ℝ => 2 * Real.pi * β))).const_mul _)

theorem continuous_correctionOn {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) : Continuous (correctionOn n v keep) := by
  let term (p : ℕ × ℕ) (β : ℝ) :=
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * blockTermOn χ p keep β
  have hterm (p : ℕ × ℕ) (hp : p ∈ prefixBlocks (n-2)) : Continuous (term p) := by
    obtain ⟨ha,hab,_,_⟩ := prefixBlocks_valid hp
    exact continuous_finsetSum _ (fun χ _ => (continuous_blockTermOn χ p ha hab keep).const_mul _)
  have hlist (s : List (ℕ × ℕ)) (hs : ∀ p ∈ s, Continuous (term p)) :
      Continuous (fun β => (s.map (fun p => term p β)).sum) := by
    induction s with
    | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (hs p List.mem_cons_self).add (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))
  exact hlist _ hterm

def arcPart (n q a : ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    correctionOn n (a : ZMod q) keep β

theorem continuous_arcPart (n q a : ℕ) (keep : ℕ → ℂ → Prop) :
    Continuous (arcPart n q a keep) := by
  change Continuous (fun β => arcPart n q a keep β)
  by_cases hq : q = 0
  · simp only [arcPart,dite_eq_left hq]
    exact continuous_const
  · let _ : NeZero q := ⟨hq⟩
    simpa only [arcPart,dite_eq_right hq] using continuous_correctionOn n (a : ZMod q) keep

theorem correction_eq_arcParts (n P q a : ℕ) (β : ℝ) :
    PacketCanonicalDiscrepancy.correction n q a β =
      arcPart n q a (near n P) β + arcPart n q a (far n P) β + arcPart n q a (high n P) β := by
  by_cases hq : q = 0
  · simp only [PacketCanonicalDiscrepancy.correction,arcPart,dite_eq_left hq,add_zero]
  · let _ : NeZero q := ⟨hq⟩
    simpa only [PacketCanonicalDiscrepancy.correction,arcPart,dite_eq_right hq] using
      canonicalCorrection_eq_three n P (a : ZMod q) β

def largeDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (PacketCanonicalDiscrepancy.cutoff n)).filter
    (fun q => Nat.log 2 (n+2)^B < q / 2^(q.factorization 2))

def maskedEnergy (n : ℕ) (Q : Finset ℕ) (f : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    (PacketCanonicalDiscrepancy.resonantMask n q a).indicator
      (fun u => ‖f q a (u - (a : ℝ)/q)‖^2) t

private def selectPart (n P : ℕ) (i : Fin 3) : ℕ → ℂ → Prop :=
  if i = 0 then near n P else if i = 1 then far n P else high n P

set_option maxHeartbeats 900000 in
/- A square-energy budget for the three exact pieces, on any selected denominator set. -/
theorem correction_energy_le_parts (n P : ℕ) (Q : Finset ℕ) :
    maskedEnergy n Q (PacketCanonicalDiscrepancy.correction n) ≤
      3 * (maskedEnergy n Q (fun q a => arcPart n q a (near n P)) +
        maskedEnergy n Q (fun q a => arcPart n q a (far n P)) +
        maskedEnergy n Q (fun q a => arcPart n q a (high n P))) := by
  classical
  let labels : Finset (Σ _ : ℕ, ℕ) :=
    Q.sigma fun q => (range (q+1)).filter (fun a => a.Coprime q)
  let mask (p : Σ _ : ℕ, ℕ) := PacketCanonicalDiscrepancy.resonantMask n p.1 p.2
  let f (i : Fin 3) (p : Σ _ : ℕ, ℕ) (t : ℝ) :=
    arcPart n p.1 p.2 (selectPart n P i) (t - (p.2 : ℝ)/p.1)
  have hcont (i : Fin 3) (p : Σ _ : ℕ, ℕ) : Continuous (f i p) :=
    (continuous_arcPart n p.1 p.2 (selectPart n P i)).comp (by fun_prop)
  have hsum (p : Σ _ : ℕ, ℕ) (t : ℝ) :
      (∑ i ∈ (univ : Finset (Fin 3)), f i p t) =
        PacketCanonicalDiscrepancy.correction n p.1 p.2 (t - (p.2 : ℝ)/p.1) := by
    rw [Fin.sum_univ_three,correction_eq_arcParts n P]
    simp [f,selectPart]
  have h :=
    PacketFiniteModeEnergy.square_sum_integral_le (univ : Finset (Fin 3)) labels mask f
      (fun p => PacketCanonicalDiscrepancy.measurable_resonantMask n p.1 p.2) hcont
  have hmode (i : Fin 3) :
      (∫ t in (0 : ℝ)..1, ∑ p ∈ labels, (mask p).indicator (fun u => ‖f i p u‖^2) t) =
        maskedEnergy n Q (fun q a => arcPart n q a (selectPart n P i)) := by
    simp only [maskedEnergy,labels,mask, f, Finset.sum_sigma]
  simp_rw [hsum,hmode] at h
  simp only [labels,mask,Finset.sum_sigma,Finset.card_univ,Fintype.card_fin,Fin.sum_univ_three] at h
  simpa [maskedEnergy,selectPart] using h

end PacketCorrectionPartition
end
end

section
open Complex Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin
open scoped Classical Topology
noncomputable section

namespace PacketResidualPrincipal

def poleLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

def poleOddPart (q : ℕ) : ℕ := q / 2^(q.factorization 2)

end PacketResidualPrincipal

namespace PacketNearModeExpansion

private theorem prefixBlocks_head_not_mem {m : ℕ} (hm : 2 ≤ m) :
    (m / 2 + 2, m + 2) ∉ prefixBlocks (m / 2) := by
  intro h
  have hp := (prefixBlocks_valid h).2.2.2
  dsimp at hp
  have hh := Nat.div_lt_self (by omega : 0 < m) (by decide : 1 < 2)
  omega

theorem sum_prefixBlocks_toFinset {α : Type*} [AddCommMonoid α] (m : ℕ) (f : (ℕ × ℕ) → α) :
    ((prefixBlocks m).map f).sum = ∑ p ∈ (prefixBlocks m).toFinset, f p := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · rw [prefixBlocks, dite_eq_left hm]
      simp
    · have hbig : 2 ≤ m := by omega
      have hhead : (m / 2 + 2, m + 2) ∉ (prefixBlocks (m / 2)).toFinset :=
        fun h => prefixBlocks_head_not_mem hbig (List.mem_toFinset.mp h)
      rw [prefixBlocks, dite_eq_right hm, List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert hhead, ih (m/2) (Nat.div_lt_self (by omega) (by decide))]

end PacketNearModeExpansion

namespace PacketSmallOddResidual
open PacketCanonicalDiscrepancy PacketCorrectionPartition
open PacketResidualPrincipal (poleLog poleOddPart)

def smallDenominators (n B : ℕ) : Finset ℕ :=
  (Icc 1 (cutoff n)).filter (fun q => poleOddPart q ≤ poleLog n ^ B)

/-- The analytic input is nonvanishing for primitive conductors that can occur
in the selected denominators, at the exact near-one zeros of the correction. -/
def noSmallNearZeros (n B : ℕ) : Prop :=
  ∀ (r : ℕ) [NeZero r], r ≤ cutoff n → poleOddPart r ≤ poleLog n ^ B →
    ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ z : ℂ, near n (cutoff n) r z → regularizedL χ z ≠ 0

theorem near_arcPart_eq_zero {n B q : ℕ}
    (hq : q ∈ smallDenominators n B) (hFree : noSmallNearZeros n B)
    (a : ℕ) (β : ℝ) : arcPart n q a (near n (cutoff n)) β = 0 := by
  obtain ⟨hqI, hOdd⟩ := mem_filter.mp hq
  obtain ⟨hqPos, hqCap⟩ := mem_Icc.mp hqI
  have hq₀ : q ≠ 0 := (show 0 < q from hqPos).ne'
  let _ : NeZero q := ⟨hq₀⟩
  rw [arcPart, dite_eq_right hq₀, correctionOn_eq_primitive_profiles,
    PacketNearModeExpansion.sum_prefixBlocks_toFinset]
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro χ _
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hDiv := χ.conductor_dvd_level
  have hCap := (Nat.le_of_dvd (NeZero.pos q) hDiv).trans hqCap
  have hOddDiv : poleOddPart χ.conductor ∣ poleOddPart q :=
    Nat.ordCompl_dvd_ordCompl_of_dvd hDiv 2
  have hOddCap :=
    (Nat.le_of_dvd (show 0 < poleOddPart q from Nat.ordCompl_pos 2 hq₀) hOddDiv).trans hOdd
  have hEmpty : blockZerosOn χ.primitiveCharacter p (near n (cutoff n)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hPrim := χ.primitiveCharacter_isPrimitive
    obtain ⟨_,_,hZero,hNear⟩ := (mem_blockZerosOn χ.primitiveCharacter p (near n (cutoff n)) z).mp hz
    rw [(DirichletCharacter.isPrimitive_def χ.primitiveCharacter).mp hPrim] at hNear
    exact hFree χ.conductor hCap hOddCap χ.primitiveCharacter hPrim z hNear hZero
  simp only [primitiveBlockTermOn, blockTermOn, hEmpty, sum_empty, mul_zero]

theorem near_maskedEnergy_eq_zero {n B : ℕ} (hFree : noSmallNearZeros n B) :
    maskedEnergy n (smallDenominators n B) (fun q a => arcPart n q a (near n (cutoff n))) = 0 := by
  unfold maskedEnergy
  have hZero (t : ℝ) : (∑ q ∈ smallDenominators n B,
      ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (resonantMask n q a).indicator
          (fun u => ‖arcPart n q a (near n (cutoff n)) (u - (a : ℝ)/q)‖^2) t) = 0 := by
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a _
    have hArc (u : ℝ) := near_arcPart_eq_zero hq hFree a (u - (a : ℝ)/q)
    simp [hArc]
  simp_rw [hZero]
  exact intervalIntegral.integral_zero

end PacketSmallOddResidual
end
end

section

namespace PacketLargeOddResidual

open Finset Filter MeasureTheory
open DeepThreeQuarters (weightedSum)
open PacketCanonicalDiscrepancy
open scoped Topology

noncomputable section

def largeOddDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (cutoff n)).filter
    (fun q => (Nat.log 2 (n + 2)) ^ B < q / 2 ^ (q.factorization 2))

def correctionAt (n q a : ℕ) (t : ℝ) : ℂ :=
  correction n q a (t - (a : ℝ) / q)

def residualAt (n q a : ℕ) (t : ℝ) : ℂ :=
  weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
    PacketNarrowContour.fullPole n q (t - (a : ℝ) / q)

private def maskedDenominatorSquare (n : ℕ) (f : ℕ → ℕ → ℝ → ℂ)
    (q : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
    (resonantMask n q a).indicator (fun u => ‖f q a u‖ ^ 2) t

def squareEnergyOver (n : ℕ) (denominators : Finset ℕ) (f : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ denominators, maskedDenominatorSquare n f q t

private theorem squareEnergy_integrable (n : ℕ) (denominators : Finset ℕ)
    (f : ℕ → ℕ → ℝ → ℂ) (hf : ∀ q a, Continuous (f q a)) :
    IntervalIntegrable (fun t => ∑ q ∈ denominators, maskedDenominatorSquare n f q t) volume
      (0 : ℝ) 1 := by
  have hTerm (q a : ℕ) :
      IntervalIntegrable ((resonantMask n q a).indicator (fun u => ‖f q a u‖ ^ 2)) volume
        (0 : ℝ) 1 := by
    have h : IntervalIntegrable (fun u => ‖f q a u‖ ^ 2) volume (0 : ℝ) 1 :=
      ((hf q a).norm.pow 2).intervalIntegrable _ _
    exact ⟨h.1.indicator (measurable_resonantMask n q a), h.2.indicator (measurable_resonantMask n q a)⟩
  have hSum (q : ℕ) : IntervalIntegrable (maskedDenominatorSquare n f q) volume (0 : ℝ) 1 := by
    unfold maskedDenominatorSquare
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum
      ((Finset.range (q + 1)).filter fun a => a.Coprime q) (fun a _ => hTerm q a)
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum denominators (fun q _ => hSum q)

theorem residual_energy_le_on (n : ℕ) (selected : Finset ℕ)
    (hSub : selected ⊆ Finset.Icc 1 (cutoff n)) :
    squareEnergyOver n selected (residualAt n) ≤
      2 * (energy n + squareEnergyOver n selected (correctionAt n)) := by
  let all := Finset.Icc 1 (cutoff n)
  have hCorrection (q a : ℕ) : Continuous (correctionAt n q a) :=
    (continuous_correction n q a).comp (continuous_id.sub continuous_const)
  have hResidualEq (q a : ℕ) (t : ℝ) :
      residualAt n q a t = discrepancy n q a t - correctionAt n q a t := by
    simp [discrepancy, residualAt, correctionAt]
  have hResidual (q a : ℕ) : Continuous (residualAt n q a) := by
    have heq : residualAt n q a = discrepancy n q a - correctionAt n q a :=
      funext (hResidualEq q a)
    rw [heq]
    exact (continuous_discrepancy n q a).sub (hCorrection q a)
  have hTerm (q a : ℕ) (t : ℝ) :
      (resonantMask n q a).indicator (fun u => ‖residualAt n q a u‖ ^ 2) t ≤
        2 * ((resonantMask n q a).indicator (fun u => ‖discrepancy n q a u‖ ^ 2) t +
          (resonantMask n q a).indicator (fun u => ‖correctionAt n q a u‖ ^ 2) t) := by
    by_cases ht : t ∈ resonantMask n q a
    · simp only [Set.indicator_of_mem ht, hResidualEq]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      nlinarith only [sq_nonneg (‖discrepancy n q a t‖ - ‖correctionAt n q a t‖)]
    · simp [Set.indicator_of_notMem ht]
  let error (t : ℝ) := ∑ q ∈ all, maskedDenominatorSquare n (discrepancy n) q t
  let zero (t : ℝ) := ∑ q ∈ selected, maskedDenominatorSquare n (correctionAt n) q t
  have hErrorInt : IntervalIntegrable error volume (0 : ℝ) 1 :=
    squareEnergy_integrable n all _ (continuous_discrepancy n)
  have hZeroInt : IntervalIntegrable zero volume (0 : ℝ) 1 :=
    squareEnergy_integrable n selected _ hCorrection
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 2 * (error t + zero t) := by
      apply intervalIntegral.integral_mono_on zero_le_one (squareEnergy_integrable n selected _ hResidual)
        ((hErrorInt.add hZeroInt).const_mul 2)
      intro t _
      have hPoint (q : ℕ) :
          maskedDenominatorSquare n (residualAt n) q t ≤
            2 * (maskedDenominatorSquare n (discrepancy n) q t +
              maskedDenominatorSquare n (correctionAt n) q t) := by
        unfold maskedDenominatorSquare
        calc
          _ ≤ ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), _ :=
            Finset.sum_le_sum fun a _ => hTerm q a t
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hError :
          (∑ q ∈ selected, maskedDenominatorSquare n (discrepancy n) q t) ≤ error t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSub
        intro q _ _
        apply Finset.sum_nonneg
        intro a _
        by_cases ha : t ∈ resonantMask n q a
        · rw [Set.indicator_of_mem ha]
          exact sq_nonneg _
        · rw [Set.indicator_of_notMem ha]
      calc
        _ ≤ ∑ q ∈ selected, 2 * (maskedDenominatorSquare n (discrepancy n) q t +
              maskedDenominatorSquare n (correctionAt n) q t) :=
          Finset.sum_le_sum fun q _ => hPoint q
        _ = 2 * ((∑ q ∈ selected, maskedDenominatorSquare n (discrepancy n) q t) + zero t) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hErrorInt hZeroInt]
      rfl

open PacketCorrectionPartition
open PacketSmallOddResidual (smallDenominators noSmallNearZeros near_maskedEnergy_eq_zero)

theorem split_masked_energy (n B : ℕ) (f : ℕ → ℕ → ℝ → ℂ)
    (hf : ∀ q a, Continuous (f q a)) :
    maskedEnergy n (Icc 1 (cutoff n)) f =
      maskedEnergy n (largeDenominators n B) f + maskedEnergy n (smallDenominators n B) f := by
  classical
  let I := Icc 1 (cutoff n)
  let L := largeDenominators n B
  let S := smallDenominators n B
  let g (q a : ℕ) (t : ℝ) := f q a (t - (a : ℝ) / q)
  have hint (Q : Finset ℕ) : IntervalIntegrable
      (fun t => ∑ q ∈ Q, maskedDenominatorSquare n g q t) volume 0 1 :=
    squareEnergy_integrable n Q g (fun q a => (hf q a).comp (by fun_prop))
  have hSmall : I.filter (fun q => ¬ Nat.log 2 (n+2)^B < q / 2^(q.factorization 2)) = S := by
    ext q
    change q ∈ I.filter (fun q => ¬ Nat.log 2 (n+2)^B < q / 2^(q.factorization 2)) ↔
      q ∈ I.filter (fun q => q / 2^(q.factorization 2) ≤ Nat.log 2 (n+2)^B)
    simp only [Finset.mem_filter, not_lt]
  have hSplit : (fun t => ∑ q ∈ I, maskedDenominatorSquare n g q t) =
      fun t => (∑ q ∈ L, maskedDenominatorSquare n g q t) +
        ∑ q ∈ S, maskedDenominatorSquare n g q t := by
    funext t
    rw [← hSmall]
    exact (Finset.sum_filter_add_sum_filter_not I
      (fun q => Nat.log 2 (n+2)^B < q / 2^(q.factorization 2))
      (fun q => maskedDenominatorSquare n g q t)).symm
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ I, maskedDenominatorSquare n g q t) =
    (∫ t in (0 : ℝ)..1, ∑ q ∈ L, maskedDenominatorSquare n g q t) +
      (∫ t in (0 : ℝ)..1, ∑ q ∈ S, maskedDenominatorSquare n g q t)
  rw [hSplit, intervalIntegral.integral_add (hint L) (hint S)]


set_option maxHeartbeats 600000 in
theorem wideResidual_of_corrections
    (hLarge : ∃ B : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
      maskedEnergy n (largeDenominators n B)
        (fun q a => arcPart n q a (near n (cutoff n))) ≤
          A * (n : ℝ) / (1 + Real.log (n : ℝ))^2)
    (hSmall : ∀ B : ℕ, ∀ᶠ n : ℕ in atTop, noSmallNearZeros n B)
    (hFar : ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
      maskedEnergy n (Icc 1 (cutoff n))
        (fun q a => arcPart n q a (far n (cutoff n))) ≤
          A * (n : ℝ) / (1 + Real.log (n : ℝ))^2)
    (hHigh : ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
      maskedEnergy n (Icc 1 (cutoff n))
        (fun q a => arcPart n q a (high n (cutoff n))) ≤
          A * (n : ℝ) / (1 + Real.log (n : ℝ))^2) :
    ∃ N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let P := ⌊(n : ℝ)^(2/5:ℝ)⌋₊
      let B := {t : ℝ | (1 / 2 : ℝ) < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)}
      let S := fun (w : ℕ → ℂ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
        w k * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ({s : ℝ | |s - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)} ∩ B).indicator
            (fun s => ‖S (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s - (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              S (fun _ => (1 : ℂ)) (s - (a : ℝ) / q)‖ ^ 2) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨B, hB⟩ := hLarge
  let A : ℝ := 1/32000000
  have hA : 0 < A := by norm_num [A]
  have hAll : ∀ᶠ n : ℕ in atTop,
      squareEnergyOver n (Icc 1 (cutoff n)) (residualAt n) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ))^2) := by
    filter_upwards [hB A hA, hSmall B, hFar A hA, hHigh A hA, energy_eventually_le hA] with n hl hs hf hh hc
    let Q := Icc 1 (cutoff n)
    let M := A * (n : ℝ) / (1 + Real.log (n : ℝ))^2
    have hNear : maskedEnergy n Q (fun q a => arcPart n q a (near n (cutoff n))) ≤ M := by
      change maskedEnergy n (Icc 1 (cutoff n)) (fun q a => arcPart n q a (near n (cutoff n))) ≤ M
      rw [split_masked_energy n B _ (fun q a => continuous_arcPart n q a (near n (cutoff n))),
        near_maskedEnergy_eq_zero hs, add_zero]
      exact hl
    have hCorrection : squareEnergyOver n Q (correctionAt n) ≤ 3 * (M + M + M) :=
      (correction_energy_le_parts n (cutoff n) Q).trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hNear hf) hh) (by norm_num))
    calc
      _ ≤ 2 * (energy n + squareEnergyOver n Q (correctionAt n)) :=
        residual_energy_le_on n Q (fun _ h => h)
      _ ≤ 2 * (M + 3 * (M + M + M)) :=
        mul_le_mul_of_nonneg_left (add_le_add hc hCorrection) (by norm_num)
      _ = _ := by dsimp only [M, A]; rw [div_mul_eq_div_div]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp hAll
  refine ⟨N, fun n hn => ?_⟩
  simpa only [squareEnergyOver, maskedDenominatorSquare, resonantMask, length, cutoff, residualAt,
    PacketNarrowContour.fullPole, PacketWideContour.fullPole, weightedSum, Complex.ofReal_one] using hN n hn

end
end PacketLargeOddResidual
end

section

namespace PacketGaussBound

open Complex Finset
open scoped BigOperators

-- Gauss sum argument adapted from B13BilateralVaughanReduction at
-- 6a93e700fcd050321ea9f79da363efe72497de57 under the repository license.

noncomputable section

def additivePhase (x : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * x)

theorem additivePhase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  dsimp [additivePhase]
  rw [circleMap_zero_mul, one_mul, mul_add]

theorem sum_natCast_range_eq_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q] (f : ZMod q → R) :
    ∑ u ∈ range q, f (u : ZMod q) = ∑ z : ZMod q, f z := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun u _ => (u : ZMod q))
  · simp
  · intro u uMember v vMember equal
    have valEqual := congrArg ZMod.val equal
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp uMember),
      Nat.mod_eq_of_lt (mem_range.mp vMember)] using valEqual
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro u _
    rfl


section

open scoped Classical

namespace DyadicMixedB4GaussLift

noncomputable section

theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (d f : ℕ) (F : ℕ → R) :
    ∑ x ∈ range (d * f), F x = ∑ j ∈ range f, ∑ a ∈ range d, F (d * j + a) := by
  induction f with
  | zero => simp
  | succ f ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem stdAddChar_nat_fraction {q : ℕ} [NeZero q] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod q) = additivePhase ((k : ℝ) / q) := by
  rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
  unfold additivePhase
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  push_cast
  congr 1
  ring

theorem stdAddChar_mul_nat_fraction {q : ℕ} [NeZero q] (k a : ℕ) :
    ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) = additivePhase ((k : ℝ) * a / q) := by
  rw [← Nat.cast_mul, stdAddChar_nat_fraction, Nat.cast_mul]

set_option maxHeartbeats 600000 in
theorem sum_phase_fraction_eq_if_dvd {q : ℕ} [NeZero q] (k : ℕ) :
    (∑ a ∈ range q, additivePhase ((k : ℝ) * a / q)) = if q ∣ k then (q : ℂ) else 0 := by
  simp_rw [← stdAddChar_mul_nat_fraction]
  rw [sum_natCast_range_eq_zmod (fun z => ZMod.stdAddChar ((k : ZMod q) * z))]
  simp_rw [mul_comm (k : ZMod q)]
  rw [AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have zeroIff : (k : ZMod q) = 0 ↔ q ∣ k := by rw [ZMod.natCast_eq_zero_iff]
  by_cases divides : q ∣ k
  · simp [divides, zeroIff.mpr divides]
  · have nonzero : (k : ZMod q) ≠ 0 := fun zero => divides (zeroIff.mp zero)
    simp [divides, nonzero]

theorem gaussSum_as_fraction_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod d)) =
      ∑ a ∈ range d, χ (a : ZMod d) * additivePhase ((k : ℝ) * a / d) := by
  unfold gaussSum
  rw [← sum_natCast_range_eq_zmod]
  simp_rw [AddChar.mulShift_apply, stdAddChar_mul_nat_fraction]

set_option maxHeartbeats 600000 in
theorem lift_gaussSum {d f : ℕ} [NeZero d] [NeZero f]
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    (∑ u ∈ range (d * f), χ (u : ZMod d) * additivePhase ((k : ℝ) * u / ((d : ℝ) * f))) =
      if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
  have dNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have fNonzero : (f : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne f
  rw [sum_range_blocks, Finset.sum_comm]
  have liftEntry (a j : ℕ) :
      χ ((d * j + a : ℕ) : ZMod d) * additivePhase ((k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f)) =
        (χ (a : ZMod d) * additivePhase ((k : ℝ) * a / ((d : ℝ) * f))) *
          additivePhase ((k : ℝ) * j / f) := by
    have angle : (k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f) =
        (k : ℝ) * a / ((d : ℝ) * f) + (k : ℝ) * j / f := by
      push_cast
      field_simp
      ring
    rw [angle, additivePhase_add, ← mul_assoc]
    have same : ((d * j + a : ℕ) : ZMod d) = (a : ZMod d) := by push_cast; simp
    rw [same]
  simp_rw [liftEntry, ← mul_sum, sum_phase_fraction_eq_if_dvd]
  by_cases divisible : f ∣ k
  · simp only [ite_eq_left divisible, ← Finset.sum_mul, gaussSum_as_fraction_sum]
    rw [mul_comm _ (f : ℂ)]
    apply congrArg (fun z : ℂ => (f : ℂ) * z)
    refine sum_congr rfl fun a _ => ?_
    have h : (k : ℝ) = ((k / f : ℕ) : ℝ) * f := by
      exact_mod_cast (Nat.div_mul_cancel divisible).symm
    have sameAngle : (k : ℝ) * a / ((d : ℝ) * f) = (((k / f : ℕ) : ℝ)) * a / d := by
      conv_lhs => rw [h]
      field_simp
    rw [sameAngle]
  · simp [divisible]

end
end DyadicMixedB4GaussLift

end

section

open Finset ArithmeticFunction DyadicMixedB4GaussLift
open scoped ArithmeticFunction.Moebius Classical

namespace DyadicMixedB4MoebiusGauss

noncomputable section

def moebiusComplex (m : ℕ) : ℂ := (μ m : ℂ)

theorem norm_moebiusComplex_le_one (m : ℕ) : ‖moebiusComplex m‖ ≤ 1 := by
  rw [moebiusComplex, Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := m))

theorem moebius_coprime_indicator {M : ℕ} (MPositive : 0 < M) (u : ℕ) :
    (∑ e ∈ M.divisors.filter (fun e => e ∣ u), moebiusComplex e) =
      if u.Coprime M then (1 : ℂ) else 0 := by
  let g := u.gcd M
  have gPositive : 0 < g := Nat.gcd_pos_of_pos_right u MPositive
  have divisorsEquality : M.divisors.filter (fun e => e ∣ u) = g.divisors := by
    ext e
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨eDividesM, _⟩, eDividesU⟩
      exact ⟨Nat.dvd_gcd eDividesU eDividesM, gPositive.ne'⟩
    · rintro ⟨eDividesG, _⟩
      exact ⟨⟨eDividesG.trans (Nat.gcd_dvd_right u M), MPositive.ne'⟩,
        eDividesG.trans (Nat.gcd_dvd_left u M)⟩
  have convolution : (∑ e ∈ g.divisors, μ e) = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta]
  rw [divisorsEquality]
  simp_rw [moebiusComplex, ← Int.cast_sum, convolution]
  change (((1 : ArithmeticFunction ℤ) g : ℤ) : ℂ) = if g = 1 then (1 : ℂ) else 0
  by_cases one : g = 1
  · simp [one]
  · simp [one]

theorem changeLevel_nat_indicator {d M : ℕ} (dDivides : d ∣ M) (χ : DirichletCharacter ℂ d)
    (u : ℕ) : DirichletCharacter.changeLevel dDivides χ (u : ZMod M) =
      (if u.Coprime M then (1 : ℂ) else 0) * χ (u : ZMod d) := by
  by_cases coprime : u.Coprime M
  · rw [ite_eq_left coprime, one_mul]
    have same := DirichletCharacter.changeLevel_eq_cast_of_dvd χ dDivides (ZMod.unitOfCoprime u coprime)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dDivides] at same
    exact same
  · rw [ite_eq_right coprime, zero_mul]
    exact MulChar.map_nonunit _ (fun unit => coprime ((ZMod.isUnit_iff_coprime u M).mp unit))

theorem sum_filter_dvd_range {R : Type*} [AddCommMonoid R] {e M : ℕ}
    (ePositive : 0 < e) (eDivides : e ∣ M) (F : ℕ → R) :
    (∑ u ∈ (range M).filter (fun u => e ∣ u), F u) = ∑ v ∈ range (M / e), F (e * v) := by
  have quotient : e * (M / e) = M := Nat.mul_div_cancel' eDivides
  symm
  apply sum_bij (s := range (M / e)) (t := (range M).filter (fun u => e ∣ u)) (fun v _ => e * v)
  · intro v vMember
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right e v⟩
    rw [← quotient]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp vMember) ePositive
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_left ePositive eq
  · intro u uMember
    obtain ⟨uRange, v, h⟩ := mem_filter.mp uMember
    refine ⟨v, mem_range.mpr ?_, h.symm⟩
    have prodLt : e * v < e * (M / e) := h ▸ quotient.symm ▸ mem_range.mp uRange
    exact Nat.lt_of_mul_lt_mul_left prodLt
  · intro v _
    rfl

theorem sum_inducedGauss_moebius {d M : ℕ} [NeZero M] (dDivides : d ∣ M)
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M)) =
      ∑ e ∈ M.divisors, moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) * additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) := by
  rw [gaussSum_as_fraction_sum]
  calc
    _ = ∑ u ∈ range M, ∑ e ∈ M.divisors.filter (fun e => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [changeLevel_nat_indicator, ← moebius_coprime_indicator (NeZero.pos M), mul_assoc, sum_mul]
    _ = ∑ e ∈ M.divisors, ∑ u ∈ (range M).filter (fun u => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      simp_rw [sum_filter]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun e eMember => ?_
      have eDivides := (Nat.mem_divisors.mp eMember).1
      have ePositive := Nat.pos_of_mem_divisors eMember
      have eNonzero : (e : ℝ) ≠ 0 := by exact_mod_cast ePositive.ne'
      have MNonzero : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
      have quotientNonzero : ((M / e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast quotientPositive.ne'
      have quotient : (M : ℝ) = e * ((M / e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' eDivides).symm
      rw [sum_filter_dvd_range ePositive eDivides, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have scales : (k : ℝ) * (e * v : ℕ) / M = (k : ℝ) * v / ((M / e : ℕ) : ℝ) := by
        push_cast
        rw [quotient]
        field_simp
      rw [scales, Nat.cast_mul, map_mul]
      ring

end
end DyadicMixedB4MoebiusGauss

end

section

open Finset DyadicMixedB4GaussLift DyadicMixedB4MoebiusGauss
open scoped Classical

namespace DyadicMixedB4ImprimitiveBound

noncomputable section

theorem norm_primitive_gauss_shift_le {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (primitive : χ.IsPrimitive) (x : ZMod d) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift x)‖ ≤ Real.sqrt d := by
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar primitive, norm_mul,
    DirichletCharacter.norm_gaussSum_stdAddChar primitive]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (DirichletCharacter.norm_le_one _ _)

theorem conductor_cofactor {M d e : ℕ} [NeZero d] [NeZero M] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (coprime : e.Coprime d) :
    0 < M / e / d ∧ d * (M / e / d) = M / e ∧ e * (d * (M / e / d)) = M := by
  have eDivides := (Nat.mem_divisors.mp eMember).1
  have ePositive := Nat.pos_of_mem_divisors eMember
  have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
  have joint : e * d ∣ M := coprime.mul_dvd_of_dvd_of_dvd eDivides dDivides
  have dividesQuotient : d ∣ M / e := (Nat.dvd_div_iff_mul_dvd eDivides).mpr (by simpa [mul_comm] using joint)
  have quotient := Nat.mul_div_cancel' dividesQuotient
  exact ⟨Nat.div_pos (Nat.le_of_dvd quotientPositive dividesQuotient) (NeZero.pos d), quotient,
    by rw [quotient, Nat.mul_div_cancel' eDivides]⟩

theorem norm_induced_gauss_term {M d e : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (k : ℕ) {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) :
    ‖moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) *
         additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ)))‖ ≤
      if e.Coprime d ∧ (M / e / d) ∣ k then ((M / e / d : ℕ) : ℝ) * Real.sqrt d else 0 := by
  by_cases coprime : e.Coprime d
  · obtain ⟨fPositive, hFactor, _⟩ := conductor_cofactor dDivides eMember coprime
    let f := M / e / d
    let _ : NeZero f := ⟨fPositive.ne'⟩
    have liftIdentity : (∑ v ∈ range (M / e), χ (v : ZMod d) *
       additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) =
        if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
      convert lift_gaussSum (f := f) χ k using 1
      rw [show (M / e : ℕ) = d * f from hFactor.symm, Nat.cast_mul]
    rw [liftIdentity]
    by_cases divides : f ∣ k
    · have divides' : (M / e / d) ∣ k := divides
      have relevant : e.Coprime d ∧ (M / e / d) ∣ k := ⟨coprime, divides'⟩
      simp only [ite_eq_left divides, ite_eq_left relevant, norm_mul, Complex.norm_natCast]
      have factor : ‖moebiusComplex e‖ * ‖χ (e : ZMod d)‖ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
          (by simpa only [mul_one] using norm_moebiusComplex_le_one e)
      refine (mul_le_of_le_one_left (by positivity) factor).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_primitive_gauss_shift_le primitive _) (Nat.cast_nonneg _)
    · have divides' : ¬(M / e / d) ∣ k := divides
      simp [divides, divides']
  · have valZero : χ (e : ZMod d) = 0 := MulChar.map_nonunit _
      (fun h => coprime ((ZMod.isUnit_iff_coprime e d).mp h))
    simp [coprime, valZero]

theorem norm_induced_gauss_le {M d : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M))‖ ≤
      Real.sqrt d * ∑ f ∈ k.divisors.filter (fun f => d * f ∣ M), (f : ℝ) := by
  let cof (e : ℕ) := M / e / d
  let support := M.divisors.filter (fun e => e.Coprime d ∧ cof e ∣ k)
  let bound := k.divisors.filter (fun f => d * f ∣ M)
  have imageSubset : support.image cof ⊆ bound := by
    intro f member
    obtain ⟨e, eMember, rfl⟩ := mem_image.mp member
    obtain ⟨divisor, coprime, divides⟩ := mem_filter.mp eMember
    obtain ⟨_, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨divides, kPositive.ne'⟩,
      ⟨e, by rw [mul_comm]; exact identity.symm⟩⟩
  have injectiveOn : Set.InjOn cof (support : Set ℕ) := by
    intro e eMember e' e'Member same
    obtain ⟨divisor, coprime, _⟩ := mem_filter.mp eMember
    obtain ⟨divisor', coprime', _⟩ := mem_filter.mp e'Member
    obtain ⟨fPositive, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    obtain ⟨_, _, identity'⟩ := conductor_cofactor dDivides divisor' coprime'
    change e * (d * cof e) = M at identity
    change e' * (d * cof e') = M at identity'
    rw [← same] at identity'
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (NeZero.pos d) fPositive) (identity.trans identity'.symm)
  have sumBound : (∑ e ∈ support, (cof e : ℝ)) ≤ ∑ f ∈ bound, (f : ℝ) := by
    rw [← sum_image injectiveOn]
    exact sum_le_sum_of_subset_of_nonneg imageSubset fun _ _ _ => Nat.cast_nonneg _
  rw [sum_inducedGauss_moebius]
  refine (norm_sum_le _ _).trans ?_
  have boundTerms := sum_le_sum (s := M.divisors)
    (fun e member => norm_induced_gauss_term dDivides member k primitive)
  refine boundTerms.trans ?_
  change (∑ e ∈ M.divisors, if e.Coprime d ∧ cof e ∣ k then (cof e : ℝ) * Real.sqrt d else 0) ≤
    Real.sqrt d * ∑ f ∈ bound, (f : ℝ)
  rw [← sum_filter, ← sum_mul, mul_comm (Real.sqrt d)]
  exact mul_le_mul_of_nonneg_right sumBound (Real.sqrt_nonneg _)

end
end DyadicMixedB4ImprimitiveBound
end

open DyadicMixedB4ImprimitiveBound

theorem norm_dirichlet_gauss_induced {r q : ℕ} [NeZero r] [NeZero q] (rDivides : r ∣ q)
    (χ : DirichletCharacter ℂ r) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel rDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod q))‖ ≤
      Real.sqrt χ.conductor * ∑ f ∈ k.divisors.filter (fun f => χ.conductor * f ∣ q), (f : ℝ) := by
  have conductorNonzero : χ.conductor ≠ 0 := fun zero => NeZero.ne r
    (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp zero)
  let _ : NeZero χ.conductor := ⟨conductorNonzero⟩
  have inductionBound := norm_induced_gauss_le (χ.conductor_dvd_level.trans rDivides)
    χ.primitiveCharacter_isPrimitive k kPositive
  rw [DirichletCharacter.changeLevel_trans χ.primitiveCharacter χ.conductor_dvd_level rDivides,
    DirichletCharacter.changeLevel_primitiveCharacter] at inductionBound
  exact inductionBound

theorem norm_dirichlet_gauss_standard {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  have induced := norm_dirichlet_gauss_induced (dvd_refl r) χ 1 (by decide)
  have onlyOne : ((1 : ℕ).divisors.filter (fun f => χ.conductor * f ∣ r)) = {1} := by
    ext f
    simp only [Nat.divisors_one, mem_filter, mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, by simpa only [mul_one] using χ.conductor_dvd_level⟩
  rw [onlyOne] at induced
  simpa [DirichletCharacter.changeLevel_self, AddChar.mulShift_one] using induced


end
end PacketGaussBound

end

section

open Complex Finset MeasureTheory DirichletCharacter Goldbach GoldbachTwistedMellin
open PacketCorrectionPartition
open PacketCanonicalDiscrepancy (cutoff measurable_resonantMask resonantMask)
open scoped Classical ComplexConjugate Interval

noncomputable section
namespace PacketCanonicalCharacterEnergy

def radius (P n q : ℕ) : ℝ := (P : ℝ) / ((q : ℝ) * (n : ℝ))

def bandEnergy (f : ℝ → ℂ) (R : ℝ) : ℝ := ∫ β in (-R)..R, ‖f β‖^2

theorem bandEnergy_nonneg (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ bandEnergy f R :=
  intervalIntegral.integral_nonneg_of_forall (neg_le_self hR) (fun _ => sq_nonneg _)

theorem bandEnergy_mono (f : ℝ → ℂ) (hf : Continuous f) {R S : ℝ}
    (hR : 0 ≤ R) (hRS : R ≤ S) : bandEnergy f R ≤ bandEnergy f S := by
  rw [bandEnergy, bandEnergy, intervalIntegral.integral_of_le (neg_le_self hR),
    intervalIntegral.integral_of_le (neg_le_self (hR.trans hRS))]
  exact setIntegral_mono_set ((hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ hx => ⟨(neg_le_neg hRS).trans_lt hx.1, hx.2.trans hRS⟩))

private theorem masked_integral_le_band (n q a : ℕ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, (resonantMask n q a).indicator (fun u => ‖f (u-(a : ℝ)/q)‖^2) t) ≤
      bandEnergy f (radius (cutoff n) n q) := by
  let c := (a : ℝ)/q
  let R := radius (cutoff n) n q
  let g (u : ℝ) := ‖f u‖^2
  have hR : 0 ≤ R := by dsimp [R, radius]; positivity
  have hc : c-R ≤ c+R := by linarith only [hR]
  have hT : Set.Ioc (0 : ℝ) 1 ∩ resonantMask n q a ⊆ Set.Icc (c-R) (c+R) := by
    intro x hx
    have hab : |x-c| ≤ R := hx.2.1
    obtain ⟨hl, hu⟩ := abs_le.mp hab
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hcont : Continuous (fun u : ℝ => g (u-c)) :=
    (hf.norm.pow 2).comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_resonantMask ..)]
  change (∫ t in Set.Ioc (0 : ℝ) 1 ∩ resonantMask n q a, g (t-c)) ≤ _
  calc
    _ ≤ ∫ t in Set.Icc (c-R) (c+R), g (t-c) :=
      setIntegral_mono_set hcont.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hT)
    _ = bandEnergy f R := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc]
      have hShift := intervalIntegral.integral_comp_add_right (f := g) (a := c-R) (b := c+R) (-c)
      rw [show c-R + -c = -R by ring, show c+R + -c = R by ring] at hShift
      simpa only [sub_eq_add_neg, bandEnergy, g] using hShift

/- Character orthogonality follows the verified GoldbachMajorEnergy proof in
Conjectures/Goldbach/BinaryShiftExceptionUnion.lean. -/
private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖^2) =
      ∑ r : A, D r * ‖f r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, sum_ite_eq]
      rw [if_pos (mem_univ r)] <;> ring

private theorem character_energy_identity {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) =
      ∑ χ : DirichletCharacter ℂ q, (q.totient : ℝ) * ‖f χ * additiveWeight 1 χ‖^2 := by
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ b : (ZMod q)ˣ, conj (χ (b : ZMod q)) * ψ (b : ZMod q)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
    have he (b : ZMod q) : conj (χ b) * ψ b = (χ⁻¹ * ψ) b := by
      rw [MulChar.mul_apply, ← MulChar.star_apply', starRingEnd_apply]
    simp_rw [he]
    have hs (θ : DirichletCharacter ℂ q) :
        (∑ a : (ZMod q)ˣ, θ (a : ZMod q)) = ∑ a : ZMod q, θ a := by
      apply Fintype.sum_of_injective Units.val Units.val_injective
      · intro a ha
        exact MulChar.map_nonunit _ (fun ⟨b, hb⟩ => ha ⟨b, hb⟩)
      · intro a
        rfl
    rw [hs]
    by_cases h : χ = ψ
    · subst ψ
      rw [inv_mul_cancel, ite_eq_left rfl, MulChar.sum_one_eq_card_units,
        ZMod.card_units_eq_totient]
    · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one]
      intro hh
      apply h
      rw [← mul_left_cancel_iff (a := χ⁻¹), hh, inv_mul_cancel]
  rw [← norm_energy_of_columns (fun χ (b : (ZMod q)ˣ) => χ (b : ZMod q))
    (fun _ => (q.totient : ℝ)) (by simpa only [Complex.ofReal_natCast] using horth)
    (fun χ => f χ * additiveWeight 1 χ)]
  simp_rw [additiveWeight_unit_factor, mul_assoc]

private theorem character_energy_le {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ) / q.totient * ‖f χ‖^2 := by
  rw [character_energy_identity]
  apply sum_le_sum
  intro χ _
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hg := PacketGaussBound.norm_dirichlet_gauss_standard χ⁻¹
  rw [conductor_inv] at hg
  have h := additiveWeight_sq_le_conductor χ (isUnit_one : IsUnit (1 : ZMod q)) hg
  rw [norm_mul, mul_pow]
  calc
    _ ≤ (q.totient : ℝ) * (‖f χ‖^2 * ((χ.conductor : ℝ) / (q.totient : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hφ.le
    _ = _ := by field_simp [hφ.ne']

private theorem sum_reduced {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := mem_filter.mp hr
    let hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hu.unit, mem_univ _, by rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp hrange)]⟩
  · intro u _
    rfl

def arcProfile (_n q a : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ)
    (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ χ : DirichletCharacter ℂ q,
      F χ.conductor χ.primitiveCharacter β * additiveWeight (a : ZMod q) χ

theorem arcProfile_continuous (n q a : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    Continuous (arcProfile n q a F) := by
  unfold arcProfile
  by_cases hq : q = 0
  · simp only [dif_pos hq]
    exact continuous_const
  · haveI : NeZero q := ⟨hq⟩
    simp only [dif_neg hq]
    exact continuous_finsetSum _ (fun χ _ => (hF _ _).mul_const _)

private theorem arcProfile_closed_numerators_le (n q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)) ≤
      2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q),
        bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)) := by
  let f (a : ℕ) := bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)
  have hnonneg (a : ℕ) : 0 ≤ f a :=
    bandEnergy_nonneg _ (by unfold radius; positivity)
  have hcast : arcProfile n q q F = arcProfile n q 0 F := by
    funext β
    simp only [arcProfile, ZMod.natCast_self, Nat.cast_zero]
  simp only [f] at hnonneg
  change (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), f a) ≤
    2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a)
  rw [sum_filter, sum_range_succ, ← sum_filter]
  by_cases hq : q.Coprime q
  · have hq1 : q = 1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hq
    have hfq : f q = f 0 := by simp only [f, hcast]
    rw [if_pos hq, hfq]
    have hm : 0 ∈ (range q).filter (fun a => a.Coprime q) := by simp [hq1]
    have hone : f 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      single_le_sum (fun a _ => hnonneg a) hm
    linarith only [hone]
  · rw [if_neg hq, add_zero]
    have hs : 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      sum_nonneg (fun a _ => hnonneg a)
    linarith only [hs]

private theorem reduced_band_le (n q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)) ≤
      ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
        bandEnergy (F χ.conductor χ.primitiveCharacter) (radius (cutoff n) n q) := by
  let R := radius (cutoff n) n q
  let A (a : (ZMod q)ˣ) (t : ℝ) := ‖arcProfile n q (a : ZMod q).val F t‖^2
  let V (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ((χ.conductor : ℝ)/q.totient) * ‖F χ.conductor χ.primitiveCharacter t‖^2
  have hA (a : (ZMod q)ˣ) : IntervalIntegrable (A a) volume (-R) R :=
    ((arcProfile_continuous n q (a : ZMod q).val F hF).norm.pow 2).intervalIntegrable _ _
  have hV (χ : DirichletCharacter ℂ q) : IntervalIntegrable (V χ) volume (-R) R :=
    (((hF χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).intervalIntegrable _ _
  rw [sum_reduced]
  simp only [bandEnergy, ← intervalIntegral.integral_const_mul]
  change (∑ a : (ZMod q)ˣ, (∫ β in (-R)..R, A a β)) ≤
    ∑ χ : DirichletCharacter ℂ q, (∫ β in (-R)..R, V χ β)
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hA a),
    ← intervalIntegral.integral_finsetSum (fun χ _ => hV χ)]
  have hR : 0 ≤ R := by dsimp [R, radius]; positivity
  apply intervalIntegral.integral_mono_on (neg_le_self hR)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset ((ZMod q)ˣ)) (fun a _ => hA a)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset (DirichletCharacter ℂ q))
      (fun χ _ => hV χ)
  · intro β _
    have he (a : (ZMod q)ˣ) : arcProfile n q (a : ZMod q).val F β =
        ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter β *
          additiveWeight (a : ZMod q) χ := by
      simp only [arcProfile, dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
    simpa only [A,V,he] using character_energy_le (fun χ => F χ.conductor χ.primitiveCharacter β)

def modulusCost (P : ℕ) : ℝ := (4 * Real.log ((P+2 : ℕ) : ℝ)) * (1 + Real.log (P : ℝ))

set_option maxHeartbeats 800000 in
theorem primitive_energy_le (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hQ : Q ⊆ Icc 1 (cutoff n)) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ)
    (hF : ∀ r ψ, Continuous (F r ψ)) :
    maskedEnergy n Q (fun q a => arcProfile n q a F) ≤
      2 * modulusCost (cutoff n) *
        (∑ r ∈ Icc 1 (cutoff n), ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive), bandEnergy (F r ψ) (radius (cutoff n) n r)) := by
  let P := cutoff n
  let A (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)
  let W (q a : ℕ) (t : ℝ) := (resonantMask n q a).indicator
    (fun u => ‖arcProfile n q a F (u-(a : ℝ)/q)‖^2) t
  have hW (q a : ℕ) : IntervalIntegrable (W q a) volume (0 : ℝ) 1 := by
    have hc : Continuous (fun t : ℝ => arcProfile n q a F (t - (a : ℝ)/q)) :=
      (arcProfile_continuous n q a F hF).comp (continuous_id.sub continuous_const)
    have h := (hc.norm.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator (measurable_resonantMask ..), h.2.indicator (measurable_resonantMask ..)⟩
  have hA (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ A q, W q a t) volume (0 : ℝ) 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (A q) (fun a _ => hW q a)
  have hweight (r : ℕ) (hr : r ∈ Icc 1 P) :
      (∑ q ∈ Q.filter (fun q => r ∣ q), (r : ℝ)/q.totient) ≤ modulusCost P := by
    have he (q : ℕ) (hq : q ∈ Q.filter (fun q => r ∣ q)) :
        (r : ℝ)/q.totient = ((q : ℝ)/(q.totient : ℝ))^1 * ((r : ℝ)/q) := by
      have hq0 : 0 < q := (mem_Icc.mp (hQ (mem_filter.mp hq).1)).1
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
      field_simp [hqR, hφ] <;> ring
    rw [sum_congr rfl he]
    exact multiple_weight_le P r 1 (mem_Icc.mp hr).1 Q hQ |>.trans_eq (by simp [modulusCost])
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ A q, W q a t) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun q _ => hA q)]
  calc
    _ ≤ ∑ q ∈ Q, ∑ a ∈ A q, bandEnergy (arcProfile n q a F) (radius P n q) := by
      apply sum_le_sum
      intro q _
      rw [intervalIntegral.integral_finsetSum (fun a _ => hW q a)]
      exact sum_le_sum (fun a _ => masked_integral_le_band n q a _ (arcProfile_continuous n q a F hF))
    _ ≤ ∑ q ∈ Q, 2 * ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
          bandEnergy (F χ.conductor χ.primitiveCharacter) (radius P n q) := by
      apply sum_le_sum
      intro q hq
      haveI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
      exact (arcProfile_closed_numerators_le n q F).trans
        (mul_le_mul_of_nonneg_left (reduced_band_le n q F hF) (by norm_num))
    _ ≤ 2 * ∑ q ∈ Q, ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
          bandEnergy (F χ.conductor χ.primitiveCharacter) (radius P n χ.conductor) := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      haveI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro χ _
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrR : 0 < (χ.conductor : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      have hrq : (χ.conductor : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      have hrad : radius P n q ≤ radius P n χ.conductor :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg P) (mul_pos hrR hnR)
          (mul_le_mul_of_nonneg_right hrq hnR.le)
      exact mul_le_mul_of_nonneg_left
        (bandEnergy_mono _ (hF χ.conductor χ.primitiveCharacter)
          (by unfold radius; positivity) hrad) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact weighted_moduli_energy_le P Q hQ
        (fun r ψ => bandEnergy (F r ψ) (radius P n r))
        (fun r ψ => bandEnergy_nonneg _ (by unfold radius; positivity))
        (fun q r => (r : ℝ)/q.totient) (modulusCost P) hweight


/- The primitive block profile includes the correction's exact taper and multiplicities. -/
def blockProfile (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (r : ℕ)
    (ψ : DirichletCharacter ℂ r) : ℝ → ℂ :=
  if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    blockTermOn ψ p keep

theorem continuous_blockProfile {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) (keep : ℕ → ℂ → Prop)
    (r : ℕ) (ψ : DirichletCharacter ℂ r) :
    Continuous (blockProfile p keep r ψ) := by
  unfold blockProfile
  by_cases hr : r = 0
  · simp only [dif_pos hr]
    exact continuous_const
  · haveI : NeZero r := ⟨hr⟩
    rw [dif_neg hr]
    obtain ⟨ha,hab,_,_⟩ := prefixBlocks_valid hp
    exact continuous_blockTermOn ψ p ha hab keep

def prefixBlock (n : ℕ) (i : Fin (prefixBlocks (n-2)).length) : ℕ × ℕ :=
  (prefixBlocks (n-2))[i.val]

theorem prefixBlock_mem (n : ℕ) (i : Fin (prefixBlocks (n-2)).length) :
    prefixBlock n i ∈ prefixBlocks (n-2) :=
  List.getElem_mem i.isLt

def primitiveBlockBudget (n : ℕ) (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  ∑ r ∈ Icc 1 (cutoff n), ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive), bandEnergy (blockProfile p keep r ψ) (radius (cutoff n) n r)

theorem arcPart_eq_prefixBlocks (n q a : ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) :
    arcPart n q a keep β = ∑ i : Fin (prefixBlocks (n-2)).length,
      arcProfile n q a (blockProfile (prefixBlock n i) keep) β := by
  by_cases hq : q = 0
  · simp only [arcPart, arcProfile, dif_pos hq, sum_const_zero]
  · haveI : NeZero q := ⟨hq⟩
    rw [arcPart, dif_neg hq, correctionOn_eq_primitive_profiles, ← List.ofFn_getElem_eq_map,
      List.sum_ofFn]
    apply sum_congr rfl
    intro i _
    simp only [arcProfile, dif_neg hq]
    apply sum_congr rfl
    intro χ _
    rw [blockProfile, dif_neg χ.conductor_ne_zero, mul_comm]
    rfl

/- The exact resonant square energy is bounded by primitive block energies on
symmetric bands of radius cutoff divided by conductor and target integer. -/
theorem maskedEnergy_le_primitive_blocks (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hQ : Q ⊆ Icc 1 (cutoff n)) (keep : ℕ → ℂ → Prop) :
    maskedEnergy n Q (fun q a => arcPart n q a keep) ≤
      2 * modulusCost (cutoff n) * ((prefixBlocks (n-2)).length : ℝ) *
        ∑ i : Fin (prefixBlocks (n-2)).length, primitiveBlockBudget n (prefixBlock n i) keep := by
  let L := (prefixBlocks (n-2)).length
  let S : Finset (Σ _ : ℕ, ℕ) := Q.sigma fun q => (range (q+1)).filter (fun a => a.Coprime q)
  let f (i : Fin L) (a : Σ _ : ℕ, ℕ) (t : ℝ) :=
    arcProfile n a.1 a.2 (blockProfile (prefixBlock n i) keep) (t - (a.2 : ℝ)/a.1)
  have hf (i : Fin L) (a : Σ _ : ℕ, ℕ) : Continuous (f i a) :=
    (arcProfile_continuous n a.1 a.2 _ (continuous_blockProfile (prefixBlock_mem n i) keep)).comp
      (continuous_id.sub continuous_const)
  have he (a : Σ _ : ℕ, ℕ) (t : ℝ) :
      (∑ i : Fin L, f i a t) = arcPart n a.1 a.2 keep (t - (a.2 : ℝ)/a.1) :=
    (arcPart_eq_prefixBlocks n a.1 a.2 keep _).symm
  have h := PacketFiniteModeEnergy.square_sum_integral_le (univ : Finset (Fin L)) S
    (fun a => resonantMask n a.1 a.2) f (fun a => measurable_resonantMask n a.1 a.2) hf
  simp only [he, S, sum_sigma, card_univ, Fintype.card_fin] at h
  calc
    _ ≤ (L : ℝ) * ∑ i : Fin L,
        maskedEnergy n Q (fun q a => arcProfile n q a (blockProfile (prefixBlock n i) keep)) := h
    _ ≤ (L : ℝ) * ∑ i : Fin L,
        (2 * modulusCost (cutoff n)) * primitiveBlockBudget n (prefixBlock n i) keep := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i _
      exact primitive_energy_le n hn Q hQ _ (continuous_blockProfile (prefixBlock_mem n i) keep)
    _ = _ := by rw [← mul_sum]; ring

end PacketCanonicalCharacterEnergy
end

end

section

open Finset Filter GoldbachTwistedMellin
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition
open scoped Topology

noncomputable section

namespace PacketCanonicalCharacterEnergy

private theorem prefixBlocks_length_le_log (m : ℕ) : (prefixBlocks m).length ≤ Nat.log 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · rw [prefixBlocks, dite_eq_left hm]
      exact Nat.zero_le _
    · have hbig : 2 ≤ m := by omega
      rw [prefixBlocks, dite_eq_right hm, List.length_cons,
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) hbig]
      exact Nat.succ_le_succ (ih (m / 2) (Nat.div_lt_self (by omega) (by decide)))

theorem log_add_two_le_log_scale {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n+2 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₂]
  have h := Real.log_le_log (by positivity : 0 < ((n+2 : ℕ) : ℝ))
    (show ((n+2 : ℕ) : ℝ) ≤ 2*(n : ℝ) by push_cast; linarith only [hn₂])
  rw [Real.log_mul (by norm_num) hn₀.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem binaryLog_le_log_scale {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 (n+2) : ℝ) ≤ (1+Real.log (n : ℝ)) / Real.log 2 := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpow : (2 : ℝ) ^ Nat.log 2 (n+2) ≤ ((n+2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
  have h := (Real.log_le_log (by positivity) hpow).trans (log_add_two_le_log_scale hn)
  rw [Real.log_pow] at h
  exact (le_div_iff₀ h₂).mpr h

private theorem cutoff_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ cutoff n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPow : (1 : ℝ) ≤ (n : ℝ)^(2/5 : ℝ) :=
    Real.one_le_rpow hn₁ (by norm_num)
  unfold cutoff
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact hPow

private theorem modulusCost_cutoff_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ modulusCost (cutoff n) ∧ modulusCost (cutoff n) ≤ 4*(1+Real.log (n : ℝ))^2 := by
  have hP : cutoff n ≤ n := by
    have hOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (2/5 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one (n : ℝ))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPc : (1 : ℝ) ≤ cutoff n := by exact_mod_cast cutoff_pos_of_two_le hn
  have hPlog := Real.log_le_log (zero_lt_one.trans_le hPc) (by exact_mod_cast hP : (cutoff n : ℝ) ≤ n)
  have hP₂ : ((cutoff n + 2 : ℕ) : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hP 2
  have hP₂log := (Real.log_le_log (by positivity) hP₂).trans (log_add_two_le_log_scale hn)
  have hlog₀ := Real.log_nonneg hPc
  have hlog₂ : 0 ≤ Real.log ((cutoff n + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ cutoff n + 2 by omega))
  have hlogN := Real.log_nonneg hn₁
  unfold modulusCost
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (4*(1+Real.log (n : ℝ)))*(1+Real.log (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP₂log (by norm_num))
        (add_le_add le_rfl hPlog) (by positivity) (by positivity)
    _ = _ := by ring

private theorem maskedEnergy_le_of_blockBudget {n : ℕ} (hn : 2 ≤ n) (Q : Finset ℕ)
    (hQ : Q ⊆ Icc 1 (cutoff n)) (keep : ℕ → ℂ → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hBlock : ∀ p ∈ prefixBlocks (n-2), primitiveBlockBudget n p keep ≤ E) :
    maskedEnergy n Q (fun q a => arcPart n q a keep) ≤
      (8/(Real.log 2)^2) * (1+Real.log (n : ℝ))^4 * E := by
  let L := (prefixBlocks (n-2)).length
  let U := 1+Real.log (n : ℝ)
  have hL : (L : ℝ) ≤ U / Real.log 2 := by
    have hNat : L ≤ Nat.log 2 (n+2) :=
      (prefixBlocks_length_le_log _).trans (Nat.log_mono_right (by omega))
    exact (show (L : ℝ) ≤ (Nat.log 2 (n+2) : ℝ) by exact_mod_cast hNat).trans
      (binaryLog_le_log_scale hn)
  have hsum : (∑ i : Fin L, primitiveBlockBudget n (prefixBlock n i) keep) ≤ (L : ℝ) * E := by
    calc
      _ ≤ ∑ _i : Fin L, E := sum_le_sum fun i _ => hBlock _ (prefixBlock_mem n i)
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨hMod₀, hMod⟩ := modulusCost_cutoff_bounds hn
  calc
    _ ≤ 2 * modulusCost (cutoff n) * (L : ℝ) *
        ∑ i : Fin L, primitiveBlockBudget n (prefixBlock n i) keep :=
      maskedEnergy_le_primitive_blocks n (by omega) Q hQ keep
    _ ≤ 2 * modulusCost (cutoff n) * (L : ℝ) * ((L : ℝ) * E) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * modulusCost (cutoff n) * (L : ℝ)^2 * E := by ring
    _ ≤ 2*(4*U^2)*(U/Real.log 2)^2*E := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hMod (by norm_num))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2) (by positivity) (by positivity)) hE
    _ = _ := by dsimp only [U]; ring

theorem maskedEnergy_eventually_le_of_blockBudget
    (Q : ℕ → Finset ℕ) (hQ : ∀ n, Q n ⊆ Icc 1 (cutoff n))
    (keep : ℕ → ℕ → ℂ → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hBlock : ∀ᶠ n : ℕ in atTop, ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (keep n) ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^7) :
    ∀ (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
      maskedEnergy n (Q n) (fun q a => arcPart n q a (keep n)) ≤ ε*(n : ℝ)/(1+Real.log (n : ℝ))^2 := by
  intro ε hε
  let D : ℝ := 8/(Real.log 2)^2
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hThreshold := (tendsto_atTop.1 hLog) (D*C/ε)
  filter_upwards [hBlock, hThreshold, eventually_ge_atTop (2 : ℕ)] with n hblk ht hn
  let U := 1+Real.log (n : ℝ)
  have hU : 0 < U := by
    dsimp only [U]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))]
  have hBound := maskedEnergy_le_of_blockBudget hn (Q n) (hQ n) (keep n)
    (show 0 ≤ C * (n : ℝ)/U^7 by positivity) hblk
  have hCoeff : D*C ≤ ε*U := by
    have hz : D*C/ε ≤ U := ht.trans (by dsimp only [U]; linarith)
    exact ((div_le_iff₀ hε).mp hz).trans_eq (mul_comm _ _)
  calc
    _ ≤ _ := hBound
    _ = (D*C) * (n : ℝ) / U^3 := by
      change D*U^4*(C*(n : ℝ)/U^7) = _
      rw [show 7 = 4+3 by decide, pow_add]
      field_simp
    _ ≤ (ε*U) * (n : ℝ) / U^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg _))
        (by positivity)
    _ = _ := by
      change (ε*U)*(n : ℝ)/U^3 = ε*(n : ℝ)/U^2
      field_simp [hU.ne']

end PacketCanonicalCharacterEnergy

end

end

section

open Complex Filter Finset Goldbach GoldbachTwistedMellin OAI.Ostmann
open scoped Classical Topology

noncomputable section
namespace PacketWidePrimitiveDensity

abbrev CharacterTag (Q : ℕ) := Σ r : Fin Q, DirichletCharacter ℂ (r.val + 1)
abbrev ZeroTag (Q : ℕ) := Σ _ : CharacterTag Q, ℂ

def nonprincipalFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  @Finset.filter (CharacterTag Q) (fun i => i.2.IsPrimitive ∧ i.2 ≠ 1)
    (fun _ => Classical.propDecidable _) univ

theorem mem_nonprincipalFamily {Q : ℕ} {i : CharacterTag Q} :
    i ∈ nonprincipalFamily Q ↔ i.2.IsPrimitive ∧ i.2 ≠ 1 := by
  simp [nonprincipalFamily]

def primitiveFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  univ.filter (fun i => i.2.IsPrimitive)

def selectedNonprincipal (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (nonprincipalFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

def selected (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (primitiveFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

theorem mem_selected {Q : ℕ} {F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ}
    {i : ZeroTag Q} : i ∈ selected Q F ↔ i.1.2.IsPrimitive ∧ i.2 ∈ F _ i.1.2 := by
  simp [selected, primitiveFamily]

def order {Q : ℕ} (i : ZeroTag Q) : ℝ :=
  analyticOrderNatAt (regularizedL i.1.2) i.2

theorem selected_filter_re (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (σ : ℝ) :
    (selected Q F).filter (fun i => σ ≤ i.2.re) =
      selected Q (fun r χ => (F r χ).filter (fun z => σ ≤ z.re)) := by
  ext i
  simp only [mem_filter, mem_selected, and_assoc]

private def familyCharacter {Q : ℕ} (i : ↥(nonprincipalFamily Q)) :
    PrimitiveComplexCharacter :=
  ⟨i.val.1.val + 1, Nat.succ_pos _, i.val.2,
    (mem_nonprincipalFamily.mp i.property).1, (mem_nonprincipalFamily.mp i.property).2⟩

private theorem familyCharacter_injective (Q : ℕ) :
    Function.Injective (familyCharacter (Q := Q)) := by
  intro i j h
  have hr : i.val.1 = j.val.1 :=
    Fin.ext (Nat.add_right_cancel (congrArg PrimitiveComplexCharacter.modulus h))
  have hchar := congrArg
    (fun χ : PrimitiveComplexCharacter => (⟨χ.modulus, χ.character⟩ :
      Σ r : ℕ, DirichletCharacter ℂ r)) h
  exact Subtype.ext (Sigma.ext hr (Sigma.mk.inj_iff.mp hchar).2)

/- Each analytic multiplicity index of a chosen zero yields a distinct Ostmann index.
The injection adapts `GoldbachScaledDensity.densityZeros_order_le_ostmann_count`
to an arbitrary finite selection. -/
theorem nonprincipal_order_le_ostmann {Q : ℕ} (i : ↥(nonprincipalFamily Q))
    {σ T : ℝ} (hσ : 0 < σ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL i.val.2 z = 0) :
    (∑ z ∈ S, analyticOrderNatAt (regularizedL i.val.2) z) ≤
      (V1 (familyCharacter i)).count σ T := by
  let m := fun z : ℂ => analyticOrderNatAt (regularizedL i.val.2) z
  let F := S.attach.sigma (fun z => range (m z.val))
  let χ := familyCharacter i
  have hχ : i.val.2 ≠ 1 := (mem_nonprincipalFamily.mp i.property).2
  have hL : χ.L = i.val.2.LFunction := rfl
  have he : χ.L = regularizedL i.val.2 := by
    simpa only [regularizedL, ite_eq_right hχ] using hL
  let packed (p : ↥F) : V2o χ := by
    obtain ⟨hre, _, hzero⟩ := hS p.val.1.val p.val.1.property
    have hz' : i.val.2.LFunction p.val.1.val = 0 := by
      simpa only [regularizedL, ite_eq_right hχ] using hzero
    have hre' : p.val.1.val.re < 1 := lt_of_not_ge fun h =>
      i.val.2.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h hz'
    refine ⟨⟨p.val.1.val, p.val.2⟩, ⟨hσ.trans_le hre, hre', by rw [hL, hz']⟩, ?_⟩
    rw [he]
    exact mem_range.mp (mem_sigma.mp p.property).2
  let index (p : ↥F) := (V37 χ).symm (packed p)
  have hIndex (p : ↥F) : (V1 χ).zeros (index p) = p.val.1.val := by
    change ((V37 χ) ((V37 χ).symm (packed p))).val.1 = _
    rw [Equiv.apply_symm_apply]
  have hInj : Function.Injective index := by
    intro p p' hp
    have hh := congrArg Subtype.val ((V37 χ).symm.injective hp : packed p = packed p')
    change (p.val.1.val, p.val.2) = (p'.val.1.val, p'.val.2) at hh
    apply Subtype.ext
    refine Sigma.ext (Subtype.ext (congrArg Prod.fst hh)) ?_
    exact heq_of_eq (congrArg Prod.snd hh)
  have hCard : F.card = ((Finset.univ : Finset ↥F).card) := by simp
  calc
    _ = F.card := by simp only [F, card_sigma, card_range, m, Finset.sum_attach]
    _ = (Finset.univ : Finset ↥F).card := hCard
    _ ≤ _ := by
      unfold ComplexZeroEnumeration.count
      apply card_le_card_of_injOn index
      · intro p _
        obtain ⟨hre, him, _⟩ := hS p.val.1.val p.val.1.property
        refine mem_filter.mpr ⟨(ComplexZeroEnumeration.V2r (V1 χ) T _).mpr ?_, ?_⟩
        · rwa [hIndex]
        · rwa [hIndex]
      · intro p _ p' _ h
        exact hInj h

/- The raw verified density bound on a finite selection of regularized zeros of
primitive nonprincipal characters, including analytic multiplicities. -/
theorem nonprincipal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(3*(1-σ)/(2-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C, hC, hCount⟩ := OAI.Ostmann.V1f0
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let g : (↥(nonprincipalFamily Q)) ↪ PrimitiveComplexCharacter :=
    ⟨familyCharacter, familyCharacter_injective Q⟩
  let K := (nonprincipalFamily Q).attach.map g
  have hK : ∀ χ ∈ K, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, _, rfl⟩ := mem_map.mp hχ
    exact i.val.1.isLt
  refine le_trans ?_ (hCount Q hQ T σ hT hσ hσ1 K hK)
  rw [selectedNonprincipal, Finset.sum_sigma, show K = (nonprincipalFamily Q).attach.map g from rfl,
    Finset.sum_map, ← Finset.sum_attach (s := nonprincipalFamily Q)]
  apply sum_le_sum
  intro i _
  obtain ⟨hprim, hne⟩ := mem_nonprincipalFamily.mp i.property
  have hh := nonprincipal_order_le_ostmann i (show 0 < σ by linarith only [hσ]) _
    (hF _ i.val.2 i.val.1.isLt hprim hne)
  change (∑ z ∈ F (i.val.1.val+1) i.val.2,
    (analyticOrderNatAt (regularizedL i.val.2) z : ℝ)) ≤
      ((V1 (familyCharacter i)).count σ T : ℝ)
  exact_mod_cast hh

theorem nonprincipal_count_affine :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * (T + 1))^((12/5 + 1/1000)*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := aY.gO.aRB
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let S := selectedNonprincipal Q F
  have hmem (i : ↥S) : i.val.1 ∈ nonprincipalFamily Q ∧ i.val.2 ∈ F _ i.val.1.2 :=
    mem_sigma.mp i.property
  let pack (i : ↥S) : PrimitiveComplexCharacter × ℂ :=
    (familyCharacter ⟨i.val.1, (hmem i).1⟩, i.val.2)
  have hinj : Function.Injective pack := by
    intro i j hij
    have hfirst := familyCharacter_injective Q (congrArg Prod.fst hij)
    exact Subtype.ext
      (Sigma.ext (congrArg Subtype.val hfirst) (heq_of_eq (congrArg Prod.snd hij)))
  let emb : ↥S ↪ PrimitiveComplexCharacter × ℂ := ⟨pack, hinj⟩
  let R := S.attach.map emb
  have hdata (i : ↥S) :
      σ ≤ i.val.2.re ∧ |i.val.2.im| ≤ T ∧ regularizedL i.val.1.2 i.val.2 = 0 := by
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2
  have hL (i : ↥S) : (pack i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    rw [regularizedL, ite_eq_right hne]
  have huz (i : ↥S) : i.val.2.re ≤ 1 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    have hz : i.val.1.2.LFunction i.val.2 = 0 := by
      simpa only [regularizedL, ite_eq_right hne] using (hdata i).2.2
    exact (lt_of_not_ge fun hr => i.val.1.2.LFunction_ne_zero_of_one_le_re (Or.inl hne) hr hz).le
  have hRmod : ∀ x ∈ R, x.1.modulus ≤ Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.val.1.1.isLt
  have hRim : ∀ x ∈ R, |x.2.im| ≤ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (hdata i).2.1
  have hRre : ∀ x ∈ R, σ ≤ x.2.re ∧ x.2.re ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨(hdata i).1, huz i⟩
  have hRzero : ∀ x ∈ R, x.1.L x.2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (pack i).1.L i.val.2 = 0
    rw [hL]
    exact (hdata i).2.2
  have hsum : (∑ i ∈ S, order i) = ∑ x ∈ R, d7.multiplicity x := by
    rw [show R = S.attach.map emb from rfl, Finset.sum_map, ← Finset.sum_attach (s := S)]
    apply Finset.sum_congr rfl
    intro i _
    change (analyticOrderNatAt (regularizedL i.val.1.2) i.val.2 : ℝ) =
      (analyticOrderNatAt (pack i).1.L i.val.2 : ℝ)
    rw [hL]
  have hExp : aY.gO.exponent σ ≤ (12/5 + 1/1000)*(1-σ) := by
    unfold aY.gO.exponent
    split_ifs with h
    · linarith only [h]
    · nlinarith only [hσ1]
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX : 1 ≤ (Q : ℝ)^2 * (T+1) := by
    have hQsq : 1 ≤ (Q : ℝ)^2 := by
      nlinarith only [hQreal, sq_nonneg ((Q : ℝ) - 1)]
    calc
      _ = 1 * (1 : ℝ) := by ring
      _ ≤ (Q : ℝ)^2 * (T+1) :=
        mul_le_mul hQsq (by linarith only [hT]) zero_le_one (sq_nonneg _)
  change (∑ i ∈ S, order i) ≤ _
  rw [hsum]
  exact (hCount Q hQ T (by linarith only [hT]) σ hσ hσ1 R hRmod hRim hRre hRzero).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hExp)
      (zero_le_one.trans hC))

theorem nonprincipal_count_capped :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * (T + 1))^(min 1 ((12/5 + 1/1000)*(1-σ))) *
          (1 + Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C₁, hC₁, hFast⟩ := nonprincipal_count_affine
  obtain ⟨C₂, hC₂, hBase⟩ := nonprincipal_count
  refine ⟨C₁+C₂, by linarith only [hC₁,hC₂], ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let X := (Q : ℝ)^2 * (T+1)
  let X₀ := (Q : ℝ)^2 * T
  let u := (12/5+1/1000 : ℝ)*(1-σ)
  let u₀ := 3*(1-σ)/(2-σ)
  let ℓ := Real.log ((Q : ℝ)*T)
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTpos : 1 ≤ T := by linarith only [hT]
  have hℓ : 0 ≤ ℓ := by
    apply Real.log_nonneg
    simpa only [one_mul] using
      mul_le_mul hQreal hTpos zero_le_one (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  have hX₀ : 1 ≤ X₀ := by
    have hQsq : 1 ≤ (Q : ℝ)^2 := by nlinarith only [hQreal, sq_nonneg ((Q : ℝ)-1)]
    simpa only [one_mul] using mul_le_mul hQsq hTpos zero_le_one (sq_nonneg (Q : ℝ))
  have hXstep : X₀ ≤ X := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hX : 1 ≤ X := hX₀.trans hXstep
  change _ ≤ (C₁+C₂) * X^(min 1 u) * (1+ℓ)^13
  by_cases hu : u ≤ 1
  · rw [min_eq_right hu]
    have hpow : 1 ≤ (1+ℓ)^13 := by
      exact one_le_pow₀ (by linarith only [hℓ])
    calc
      _ ≤ C₁ * X^u := hFast Q hQ hT hσ hσ1 F hF
      _ ≤ (C₁+C₂) * X^u := mul_le_mul_of_nonneg_right (by linarith only [hC₂])
        (Real.rpow_nonneg (zero_le_one.trans hX) _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hu))]
    have hu₀nonneg : 0 ≤ u₀ :=
      div_nonneg (by linarith only [hσ1]) (by linarith only [hσ1])
    have hu₀le : u₀ ≤ 1 := by
      apply (div_le_iff₀ (by linarith only [hσ1] : 0 < (2:ℝ)-σ)).mpr
      linarith only [hσ]
    have hpow : X₀^u₀ ≤ X^(1:ℝ) :=
      (Real.rpow_le_rpow (zero_le_one.trans hX₀) hXstep hu₀nonneg).trans
        (Real.rpow_le_rpow_of_exponent_le hX hu₀le)
    calc
      _ ≤ C₂ * X₀^u₀ * ℓ^13 := hBase Q hQ hT hσ hσ1 F hF
      _ ≤ (C₁+C₂)*X^(1:ℝ)*(1+ℓ)^13 := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith only [hC₁]) hpow
            (Real.rpow_nonneg (zero_le_one.trans hX₀) _) (by linarith only [hC₁,hC₂])
        · exact pow_le_pow_left₀ hℓ (by linarith) _
        · exact pow_nonneg hℓ _
        · exact mul_nonneg (by linarith only [hC₁,hC₂]) (Real.rpow_nonneg (zero_le_one.trans hX) _)

private theorem principal_zero_mem {z : ℂ}
    (hre : 0 < z.re) (hz : regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    z ∈ Vx.V59 := by
  have h1 : z ≠ 1 := fun he =>
    regularizedL_ne_zero_at_one (1 : DirichletCharacter ℂ 1) (he ▸ hz)
  have hzeta : riemannZeta z = 0 := by
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne h1] at hz
    change (z-1)*(1:DirichletCharacter ℂ 1).LFunction z = 0 at hz
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h1)
  exact ⟨hre, lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hzeta), hzeta⟩

private theorem principal_order_eq {z : ℂ} (h1 : z ≠ 1) :
    analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z =
      analyticOrderNatAt riemannZeta z := by
  have he : regularizedL (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 z]
      (fun s : ℂ => (s-1)*riemannZeta s) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (Set.mem_compl_singleton_iff.mp hw)]
    change (w-1)*(1:DirichletCharacter ℂ 1).LFunction w = _
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hAn : AnalyticAt ℂ (fun w : ℂ => w-1) z := analyticAt_id.sub analyticAt_const
  have hZ : AnalyticAt ℂ riemannZeta z := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    exact differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)
  have hm := hAn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hAn hZ, hm, zero_add]

/- The multiplicity injection from
`GoldbachPrincipalDensity.regularized_principal_finite_count_three`. -/
private theorem principal_order_le_of_tag_count {σ T E : ℝ} (hσ : 0 < σ)
    (hCount : ∀ U : Finset Vx.V1o, (∀ t ∈ U, σ ≤ t.val.1.re) →
      (∀ t ∈ U, |t.val.1.im| ≤ T) → (U.card : ℝ) ≤ E)
    (S : Finset ℂ) (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
      regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤ E := by
  let m (z : ℂ) := analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z
  let D := S.attach.sigma (fun z => range (m z.1))
  let f (t : D) : Vx.V1o := ⟨(t.1.1.1,t.1.2),
    principal_zero_mem (hσ.trans_le (hS t.1.1.1 t.1.1.2).1)
      (hS t.1.1.1 t.1.1.2).2.2, by
    have hm := mem_range.mp (mem_sigma.mp t.2).2
    rw [← principal_order_eq (fun h => regularizedL_ne_zero_at_one
      (1 : DirichletCharacter ℂ 1) (h ▸ (hS t.1.1.1 t.1.1.2).2.2))]
    exact hm⟩
  have hf : Function.Injective f := by
    intro s t he
    have hv := congrArg Subtype.val he
    have hz : s.1.1=t.1.1 := Subtype.ext (congrArg Prod.fst hv)
    have hn : s.1.2=t.1.2 := congrArg Prod.snd hv
    exact Subtype.ext (Sigma.ext hz (heq_of_eq hn))
  let U := D.attach.image f
  have hCount' := hCount U
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).1)
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).2.1)
  have hCard : (U.card : ℝ) = ∑ z ∈ S, (m z : ℝ) := by
    rw [show U = D.attach.image f from rfl, card_image_of_injective _ hf, card_attach, card_sigma]
    simp only [card_range, Nat.cast_sum]
    exact sum_attach S (fun z : ℂ => (m z : ℝ))
  rw [← hCard]
  exact hCount'

/- The finite regularized principal count from the certified zeta density theorem. -/
theorem principal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(3*(1-σ)) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨C, hC, ?_⟩
  intro σ T hT hlo hhi S hS
  exact principal_order_le_of_tag_count (by linarith only [hlo]) (hCount T σ hT hlo hhi) S hS

/- The zeta count capped by the total multiplicity through the given height. -/
theorem principal_count_capped :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(min 1 (3*(1-σ))) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := principal_count
  let D : ℝ := (39/Real.log (14/13))*(Real.log 2)⁻¹^12
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C+D, by positivity, ?_⟩
  intro σ T hT hσ hσ1 S hS
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hLogT := Real.log_nonneg (show 1 ≤ T by linarith only [hT])
  by_cases h : 3*(1-σ) ≤ 1
  · rw [min_eq_right h]
    exact (hCount hT hσ hσ1 S hS).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (Real.rpow_nonneg hT0 _)) (pow_nonneg hLogT _))
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h)), Real.rpow_one]
    have hLinear : (∑ z ∈ S,
        (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        (39/Real.log (14/13))*T*Real.log T := by
      apply principal_order_le_of_tag_count (by linarith only [hσ]) _ S hS
      intro U hU hUT
      exact Vam.Vdt T hT U (fun t ht => hσ.trans (hU t ht)) hUT
    have hLog := OAI.Ostmann.Vka (Real.log T)
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT)
    refine hLinear.trans ?_
    calc
      (39/Real.log (14/13))*T*Real.log T ≤
          (39/Real.log (14/13))*T*((Real.log 2)⁻¹^12*(Real.log T)^13) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = D*T*(Real.log T)^13 := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) hT0) (pow_nonneg hLogT _)

def fiberSum {A : Type*} [AddCommMonoid A]
    (P : (r : ℕ) → DirichletCharacter ℂ r → Prop) (r : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) : A :=
  if h : r = 0 then 0 else
    letI : NeZero r := ⟨h⟩
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (P r), ∑ z ∈ F r χ, w r χ z

theorem family_sum_eq {A : Type*} [AddCommMonoid A] (Q : ℕ)
    (P : (r : ℕ) → DirichletCharacter ℂ r → Prop)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i ∈ ((univ : Finset (CharacterTag Q)).filter (fun i => P (i.1.val+1) i.2)).sigma
      (fun i => F (i.1.val+1) i.2), w _ i.1.2 i.2) =
    ∑ r ∈ Icc 1 Q, fiberSum P r F w := by
  let f (r : ℕ) := fiberSum P r F w
  calc
    _ = ∑ r : Fin Q, f (r.val+1) := by
      rw [sum_sigma]
      simp only [sum_filter, Fintype.sum_sigma, f, fiberSum, Nat.succ_ne_zero, dite_false]
    _ = _ := by
      refine sum_bij (fun r _ => r.val+1) ?_ ?_ ?_ ?_
      · intro r _
        exact mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩
      · intro r _ s _ h
        exact Fin.ext (Nat.add_right_cancel h)
      · intro r hr
        obtain ⟨hr₁, hrQ⟩ := mem_Icc.mp hr
        exact ⟨⟨r-1, by omega⟩, mem_univ _, by dsimp; omega⟩
      · intro r _
        rfl

/- Rewrite the exact selected primitive tags as a sum over positive integer conductors. -/
theorem selected_sum_eq {A : Type*} [AddCommMonoid A] (Q : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i ∈ selected Q F, w _ i.1.2 i.2) =
      ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive) r F w :=
  family_sum_eq Q (fun _ χ => χ.IsPrimitive) F w

private theorem fiberSum_eq_split {A : Type*} [AddCommMonoid A] {r : ℕ} (hr : 1 ≤ r)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    fiberSum (fun _ χ => χ.IsPrimitive) r F w =
      fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w +
        if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0 := by
  have hr0 : r ≠ 0 := by omega
  letI : NeZero r := ⟨hr0⟩
  simp only [fiberSum, dite_eq_right hr0]
  by_cases he : r = 1
  · subst r
    have hchars : (univ : Finset (DirichletCharacter ℂ 1)).filter (fun χ => χ.IsPrimitive) = {1} := by
      ext χ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => DirichletCharacter.level_one χ, fun h => by
        rw [h]
        exact DirichletCharacter.isPrimitive_one_level_one⟩
    have hnone : (univ : Finset (DirichletCharacter ℂ 1)).filter
        (fun χ => χ.IsPrimitive ∧ χ ≠ 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro χ hχ
      exact (mem_filter.mp hχ).2.2 (DirichletCharacter.level_one χ)
    rw [hchars, hnone, sum_singleton, sum_empty, zero_add, ite_eq_left rfl]
  · rw [ite_eq_right he, add_zero]
    congr 1
    ext χ
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hp => ⟨hp, ?_⟩, And.left⟩
    intro hc
    exact he (((DirichletCharacter.isPrimitive_def χ).mp hp).symm.trans
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mp hc))

private theorem selected_count_split (Q : ℕ) (hQ : 1 ≤ Q)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    (∑ i ∈ selected Q F, order i) =
      (∑ i ∈ selectedNonprincipal Q F, order i) +
        ∑ z ∈ F 1 1, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) := by
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    analyticOrderNatAt (regularizedL χ) z
  have hnon : (∑ i ∈ selectedNonprincipal Q F, w _ i.1.2 i.2) =
      ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w :=
    family_sum_eq Q (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) F w
  have hone : (∑ r ∈ Icc 1 Q, if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0) =
      ∑ z ∈ F 1 1, w 1 1 z := by
    calc
      _ = if (1 : ℕ) = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0 :=
        sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hQ⟩)
          (fun _ _ hne => ite_eq_right hne)
      _ = _ := ite_eq_left rfl
  change (∑ i ∈ selected Q F, w _ i.1.2 i.2) =
    (∑ i ∈ selectedNonprincipal Q F, w _ i.1.2 i.2) + ∑ z ∈ F 1 1, w 1 1 z
  calc
    _ = ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive) r F w := selected_sum_eq Q F w
    _ = ∑ r ∈ Icc 1 Q, (fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w +
      if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0) :=
      sum_congr rfl fun r hr => fiberSum_eq_split (mem_Icc.mp hr).1 F w
    _ = (∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w) +
        ∑ z ∈ F 1 1, w 1 1 z := by
      rw [sum_add_distrib, hone]
    _ = _ := congrArg (fun v : ℝ => v + ∑ z ∈ F 1 1, w 1 1 z) hnon.symm

def shortHeight (X : ℝ) (P R : ℕ) : ℝ :=
  32 * X^(1/100 : ℝ) * (P : ℝ) / (R : ℝ)

theorem short_height_geometry {X : ℝ} {P R Q : ℕ}
    (hX : 1 ≤ X) (hP : (P : ℝ) ≤ X^(2/5:ℝ)) (hR : 1 ≤ R)
    (hRP : R ≤ P) (hQP : Q ≤ P) (hQR : Q ≤ 2*R) :
    2 ≤ shortHeight X P R ∧
      (Q:ℝ)^2*(shortHeight X P R+1) ≤ 65 * X^(81/100:ℝ) ∧
      shortHeight X P R ≤ 32 * X^(41/100:ℝ) := by
  let U := X^(1/100:ℝ)
  let T := shortHeight X P R
  have hX0 := zero_lt_one.trans_le hX
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 := zero_lt_one.trans_le hR1
  have hRP' : (R:ℝ) ≤ P := by exact_mod_cast hRP
  have hQP' : (Q:ℝ) ≤ P := by exact_mod_cast hQP
  have hQR' : (Q:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast hQR
  have hU : 1 ≤ U := Real.one_le_rpow hX (by norm_num)
  have hUP1 : (P:ℝ) ≤ U*(P:ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg P) hU
  have hT : 2 ≤ T := by
    change (2:ℝ) ≤ 32 * U * (P:ℝ) / (R:ℝ)
    apply (le_div_iff₀ hR0).mpr
    linarith only [hUP1, hRP', hR0]
  have hSqRatio : (Q:ℝ)^2/(R:ℝ) ≤ 2*(P:ℝ) := by
    apply (div_le_iff₀ hR0).mpr
    have h := mul_le_mul hQR' hQP' (Nat.cast_nonneg (α:=ℝ) Q) (by positivity)
    nlinarith only [h]
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) Q) hQP' 2
  have hUP : (P:ℝ)^2 ≤ U*(P:ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) hU
  refine ⟨hT, ?_, ?_⟩
  · have hExp : U * (X^(2/5:ℝ))^2 = X^(81/100:ℝ) := by
      dsimp only [U]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
      congr 1
      norm_num
    change (Q:ℝ)^2 * (32*U*(P:ℝ)/(R:ℝ)+1) ≤ _
    calc
      _ = (32*U*(P:ℝ))*((Q:ℝ)^2/(R:ℝ)) + (Q:ℝ)^2 := by ring
      _ ≤ (32*U*(P:ℝ))*(2*(P:ℝ)) + (P:ℝ)^2 :=
        (add_le_add (mul_le_mul_of_nonneg_left hSqRatio (by positivity)) hSq)
      _ ≤ 65 * (U*(P:ℝ)^2) := by nlinarith only [hUP]
      _ ≤ 65 * (U*(X^(2/5:ℝ))^2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2) (zero_le_one.trans hU)) (by norm_num)
      _ = _ := by rw [hExp]
  · change 32*U*(P:ℝ)/(R:ℝ) ≤ _
    calc
      _ ≤ 32*U*(P:ℝ) := div_le_self (by positivity) hR1
      _ ≤ 32*U*X^(2/5:ℝ) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by
        rw [mul_assoc, show U * X^(2/5:ℝ) = X^(41/100:ℝ) by
          dsimp only [U]
          rw [← Real.rpow_add hX0]
          congr 1
          norm_num]


private theorem rescale_density_box {C K p X Z B v : ℝ}
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hp : 0 ≤ p) (hX : 1 ≤ X)
    (hZ : 1 ≤ Z) (hZB : Z ≤ B) (hB : B ≤ K*X^p) (hv : 0 ≤ v) (hv₂ : v ≤ 2) :
    C * B^(min 1 v) * (1+Real.log Z)^13 ≤
      (C*K^2*(1+Real.log K+p)^13) * (1+Real.log X)^13 * X^(p*v) := by
  have hX0 := zero_lt_one.trans_le hX
  have hK0 := zero_lt_one.trans_le hK
  have h1B := hZ.trans hZB
  have hlogX := Real.log_nonneg hX
  have hlogK := Real.log_nonneg hK
  have hlogZ := Real.log_nonneg hZ
  have hpow : B^(min 1 v) ≤ K^2 * X^(p*v) := by
    calc
      _ ≤ B^v := Real.rpow_le_rpow_of_exponent_le h1B (min_le_right _ _)
      _ ≤ (K*X^p)^v := Real.rpow_le_rpow (zero_le_one.trans h1B) hB hv
      _ = K^v * X^(p*v) := by
        rw [Real.mul_rpow hK0.le (Real.rpow_nonneg hX0.le _), ← Real.rpow_mul hX0.le]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hK (by simpa using hv₂)
  have hlogs : Real.log Z ≤ Real.log K + p*Real.log X := by
    calc
      _ ≤ Real.log (K*X^p) := Real.log_le_log (zero_lt_one.trans_le hZ) (hZB.trans hB)
      _ = _ := by
        rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hX0 _).ne', Real.log_rpow hX0]
  have hsum : 1+Real.log Z ≤ (1+Real.log K+p)*(1+Real.log X) := by
    nlinarith only [hlogs,hp,hlogX,hlogK,mul_nonneg hlogK hlogX]
  calc
    _ ≤ (C*(K^2 * X^(p*v))) * (((1+Real.log K+p)*(1+Real.log X))^13) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC)
        (pow_le_pow_left₀ (by linarith only [hlogZ]) hsum 13)
        (pow_nonneg (by linarith only [hlogZ]) 13) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem selected_short_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 2 ≤ X → ∀ (P R Q : ℕ),
      (P : ℝ) ≤ X^(2/5 : ℝ) → 1 ≤ R → R ≤ P → 1 ≤ Q → Q ≤ P → Q ≤ 2*R →
      ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 1 →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ shortHeight X P R ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤
        C * (1+Real.log X)^13 * X^((39/20 : ℝ)*(1-σ)) := by
  obtain ⟨C₁, hC₁, hCount₁⟩ := nonprincipal_count_capped
  obtain ⟨C₂, hC₂, hCount₂⟩ := principal_count_capped
  let K₁ := C₁ * (65:ℝ)^2 * (1+Real.log 65 + 81/100)^13
  let K₂ := C₂ * (32:ℝ)^2 * (1+Real.log 32 + 41/100)^13
  have hD₁ : 0 < (1+Real.log 65 + 81/100 : ℝ) := by
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 65)]
  have hD₂ : 0 < (1+Real.log 32 + 41/100 : ℝ) := by
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)]
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  refine ⟨K₁+K₂, add_pos hK₁ hK₂, ?_⟩
  intro X hX P R Q hP hR hRP hQ hQP hQR σ hσ hσ1 F hF
  let T := shortHeight X P R
  let B := (Q:ℝ)^2 * (T+1)
  let v₁ := (12/5+1/1000 : ℝ)*(1-σ)
  let v₂ := 3*(1-σ)
  have hX1 : 1 ≤ X := by linarith only [hX]
  have hX0 := zero_lt_one.trans_le hX1
  obtain ⟨hT, hB, hTmax⟩ := short_height_geometry hX1 hP hR hRP hQP hQR
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hZ : 1 ≤ (Q:ℝ)*T := one_le_mul_of_one_le_of_one_le hQ1 hT1
  have hZB : (Q:ℝ)*T ≤ B := by
    have hQsq : (Q:ℝ) ≤ (Q:ℝ)^2 := by
      calc
        _ = (Q:ℝ)*1 := (mul_one _).symm
        _ ≤ (Q:ℝ)*(Q:ℝ) := mul_le_mul_of_nonneg_left hQ1 (Nat.cast_nonneg Q)
        _ = _ := (pow_two _).symm
    exact mul_le_mul hQsq (by linarith) (by linarith only [hT]) (sq_nonneg _)
  have hv₁ : 0 ≤ v₁ := by dsimp only [v₁]; nlinarith only [hσ1]
  have hv₁₂ : v₁ ≤ 2 := by dsimp only [v₁]; linarith only [hσ]
  have hv₂ : 0 ≤ v₂ := by dsimp only [v₂]; linarith only [hσ1]
  have hv₂₂ : v₂ ≤ 2 := by dsimp only [v₂]; linarith only [hσ]
  have hE₁ : (81/100 : ℝ)*v₁ ≤ (39/20 : ℝ)*(1-σ) := by
    dsimp only [v₁]
    linarith only [hσ1]
  have hE₂ : (41/100 : ℝ)*v₂ ≤ (39/20 : ℝ)*(1-σ) := by
    dsimp only [v₂]
    linarith only [hσ1]
  have hnon := hCount₁ Q hQ hT hσ hσ1 F
    (fun r _ χ hr hp _ z hz => hF r χ hr hp z hz)
  have hpr := hCount₂ hT hσ hσ1 (F 1 1)
    (hF 1 1 hQ DirichletCharacter.isPrimitive_one_level_one)
  have hle₁ : (∑ i ∈ selectedNonprincipal Q F, order i) ≤
      K₁ * (1+Real.log X)^13 * X^((39/20:ℝ)*(1-σ)) := by
    have hscaled := rescale_density_box (zero_le_one.trans hC₁) (by norm_num : (1:ℝ) ≤ 65)
      (by norm_num : (0:ℝ) ≤ 81/100) hX1 hZ hZB hB hv₁ hv₁₂
    exact (hnon.trans hscaled).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hE₁) (mul_nonneg hK₁.le (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hX1)) _)))
  have hle₂ : (∑ z ∈ F 1 1, (analyticOrderNatAt
        (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
      K₂ * (1+Real.log X)^13 * X^((39/20:ℝ)*(1-σ)) := by
    have hlogT := Real.log_nonneg hT1
    have hle : (Real.log T)^13 ≤ (1+Real.log T)^13 :=
      pow_le_pow_left₀ hlogT (by linarith) 13
    have hscaled := rescale_density_box hC₂.le (by norm_num : (1:ℝ) ≤ 32)
      (by norm_num : (0:ℝ) ≤ 41/100) hX1 hT1 (le_refl T) hTmax hv₂ hv₂₂
    exact (hpr.trans (mul_le_mul_of_nonneg_left hle (by positivity))).trans
      (hscaled.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hE₂) (mul_nonneg hK₂.le (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hX1)) _))))
  rw [selected_count_split Q hQ F]
  exact (add_le_add hle₁ hle₂).trans_eq (by ring)

theorem selected_count_mixed :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤ C *
        (((Q : ℝ)^2*(T+1))^(min 1 ((12/5+1/1000)*(1-σ))) + T^(min 1 (3*(1-σ)))) *
        (1+Real.log ((Q:ℝ)*T))^13 := by
  obtain ⟨C₁, hC₁, hCount₁⟩ := nonprincipal_count_capped
  obtain ⟨C₂, hC₂, hCount₂⟩ := principal_count_capped
  have hC₁pos := zero_lt_one.trans_le hC₁
  refine ⟨C₁+C₂, add_pos hC₁pos hC₂, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let X := ((Q:ℝ)^2*(T+1))^(min 1 ((12/5+1/1000)*(1-σ)))
  let Y := T^(min 1 (3*(1-σ)))
  let L := 1+Real.log ((Q:ℝ)*T)
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQT : T ≤ (Q:ℝ)*T := le_mul_of_one_le_left (by linarith only [hT]) hQ1
  have hLogT := Real.log_nonneg hT1
  have hLog := Real.log_le_log (zero_lt_one.trans_le hT1) hQT
  have hL : Real.log T ≤ L := by dsimp only [L]; linarith only [hLog]
  have hLp : 0 ≤ L := hLogT.trans hL
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hNon := hCount₁ Q hQ hT hσ hσ1 F
    (fun r _ χ hr hp _ z hz => hF r χ hr hp z hz)
  have hPr := hCount₂ hT hσ hσ1 (F 1 1)
    (hF 1 1 hQ DirichletCharacter.isPrimitive_one_level_one)
  have h₁ := hNon.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hC₂.le) hX) (pow_nonneg hLp 13))
  have h₂ := hPr.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁pos.le) hY)
    (pow_le_pow_left₀ hLogT hL 13) (pow_nonneg hLogT 13) (mul_nonneg (by positivity) hY))
  rw [selected_count_split Q hQ F]
  change _ ≤ (C₁+C₂)*(X+Y)*L^13
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end PacketWidePrimitiveDensity

namespace PacketWideFarMoment

open Finset

-- The three tail lemmas below use the proof from GoldbachExceptionalTail in the
-- verified community module Conjectures.Goldbach.BinaryShiftExceptionUnion.
theorem laplace_tail_of_measured_count {ι : Type*} (S : Finset ι) (height c : ι → ℝ)
    {a L C : ℝ} (ha : a < 1) (hC : 0 ≤ C) (hc : ∀ j ∈ S, 0 ≤ c j)
    (hcount : ∀ b ≥ L, (∑ j ∈ S.filter (fun j => height j ≤ b), c j) ≤ C * Real.exp (a*b)) :
    (∑ j ∈ S.filter (fun j => L ≤ height j), c j * Real.exp (-height j)) ≤
      C * Real.exp (a + (a-1)*L) / (1 - Real.exp (a-1)) := by
  classical
  let T := S.filter (fun j => L ≤ height j)
  let bin (j : ι) : ℕ := ⌊height j - L⌋₊
  let B := T.image bin
  let r := Real.exp (a-1)
  let A := C * Real.exp (a+(a-1)*L)
  have hA : 0 ≤ A := mul_nonneg hC (Real.exp_pos _).le
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmap : (T : Set ι).MapsTo bin B := fun j hj => mem_image_of_mem _ hj
  have hbin (k : ℕ) (j : ι) (hj : j ∈ T.filter (fun j => bin j = k)) :
      L + (k : ℝ) ≤ height j ∧ height j ≤ L + k + 1 := by
    obtain ⟨hjT, hk⟩ := mem_filter.mp hj
    have hjL := (mem_filter.mp hjT).2
    have h₀ : (bin j : ℝ) ≤ height j - L := Nat.floor_le (sub_nonneg.mpr hjL)
    have h₁ : height j - L < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hk] at h₀ h₁
    exact ⟨by linarith, by linarith⟩
  have hmass (k : ℕ) : (∑ j ∈ T.filter (fun j => bin j = k), c j) ≤
      C * Real.exp (a*(L+k+1)) := by
    have hsub : T.filter (fun j => bin j = k) ⊆ S.filter (fun j => height j ≤ L+k+1) := by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (hbin k j hj).2⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hc j (mem_filter.mp hj).1)).trans
      (hcount _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hgeom := hasSum_geometric_of_lt_one hr₀ hr₁
  change (∑ j ∈ T, c j * Real.exp (-height j)) ≤ A/(1-r)
  calc
    _ = ∑ k ∈ B, ∑ j ∈ T.filter (fun j => bin j = k), c j * Real.exp (-height j) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ B, A * r^k := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ j ∈ T.filter (fun j => bin j = k), c j * Real.exp (-(L+k)) := by
          apply sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hbin k j hj).1))
            (hc j (mem_filter.mp (mem_filter.mp hj).1).1)
        _ = (∑ j ∈ T.filter (fun j => bin j = k), c j) * Real.exp (-(L+k)) := by
          rw [sum_mul]
        _ ≤ (C * Real.exp (a*(L+k+1))) * Real.exp (-(L+k)) :=
          mul_le_mul_of_nonneg_right (hmass k) (Real.exp_pos _).le
        _ = A * r^k := by
          dsimp only [A,r]
          simp only [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ = A * ∑ k ∈ B, r^k := by rw [mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← hgeom.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hgeom.summable.sum_le_tsum _ (fun _ _ => by positivity)) hA

theorem measured_density_sum_le {ι : Type*} (S : Finset ι) (b c : ι → ℝ) {X d H a K : ℝ}
    (hX : 1 < X) (hdH : d ≤ H) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hK : 0 ≤ K)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hstrip : ∀ i ∈ S, 1-H ≤ b i ∧ b i ≤ 1-d)
    (hdensity : ∀ h ∈ Set.Icc d H,
      (∑ i ∈ S.filter (fun i => 1 - h ≤ b i), c i) ≤ K * X^(2*a*h)) :
    (∑ i ∈ S, c i * X^(2*b i-1)) ≤
      (K*Real.exp a/(1-Real.exp (a-1))) * X^(1-2*(1-a)*d) := by
  classical
  let g : ℝ := 2 * Real.log X
  have hg : 0 < g := mul_pos (by norm_num) (Real.log_pos hX)
  have hXp : 0 < X := zero_lt_one.trans hX
  let gapHeight (i : ι) := (1-b i) * g
  have hL (i : ι) (hi : i ∈ S) : d*g ≤ gapHeight i :=
    mul_le_mul_of_nonneg_right (by linarith [(hstrip i hi).2]) hg.le
  have hfilter : S.filter (fun i => d*g ≤ gapHeight i) = S := Finset.filter_eq_self.mpr hL
  have hcount (t : ℝ) (ht : d*g ≤ t) :
      (∑ i ∈ S.filter (fun i => gapHeight i ≤ t), c i) ≤ K * Real.exp (a*t) := by
    let h := min H (t/g)
    have hdh : d ≤ h := le_min hdH ((le_div_iff₀ hg).mpr ht)
    have hhH : h ≤ H := min_le_left _ _
    have hsub : S.filter (fun i => gapHeight i ≤ t) ⊆ S.filter (fun i => 1-h ≤ b i) := by
      intro i hi
      obtain ⟨hiS, hgap⟩ := mem_filter.mp hi
      have hratio : 1-b i ≤ t/g := (le_div_iff₀ hg).mpr hgap
      have hi' : 1 - b i ≤ h := le_min (by linarith [(hstrip i hiS).1]) hratio
      exact mem_filter.mpr ⟨hiS, by linarith⟩
    have hmass := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hc i (mem_filter.mp hi).1)
    refine hmass.trans ((hdensity h ⟨hdh, hhH⟩).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hK
    rw [Real.rpow_def_of_pos hXp]
    apply Real.exp_le_exp.mpr
    have hht : h * g ≤ t := (le_div_iff₀ hg).mp (min_le_right _ _)
    have hpp := mul_le_mul_of_nonneg_left hht ha₀
    dsimp only [g] at hpp
    nlinarith only [hpp]
  have ht := laplace_tail_of_measured_count S gapHeight c ha₁ hK hc hcount
  rw [hfilter] at ht
  have he (i : ι) : X^(2*b i-1) = X * Real.exp (-gapHeight i) := by
    calc
      _ = Real.exp (Real.log X - gapHeight i) := by
        rw [Real.rpow_def_of_pos hXp]
        congr 1
        dsimp only [gapHeight,g]
        ring
      _ = _ := by rw [Real.exp_sub, Real.exp_log hXp, Real.exp_neg, div_eq_mul_inv]
  have hE : X * Real.exp ((a-1)*(d*g)) = X^(1-2*(1-a)*d) := by
    rw [Real.rpow_def_of_pos hXp]
    calc
      _ = Real.exp (Real.log X) * Real.exp ((a-1)*(d*g)) := by rw [Real.exp_log hXp]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [g]
        ring
  calc
    _ = X * ∑ i ∈ S, c i * Real.exp (-gapHeight i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [he]; ring
    _ ≤ X * (K * Real.exp (a+(a-1)*(d*g))/(1-Real.exp (a-1))) :=
      mul_le_mul_of_nonneg_left ht hXp.le
    _ = (K*Real.exp a/(1-Real.exp (a-1))) * (X * Real.exp ((a-1)*(d*g))) := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [hE]

theorem logarithmic_gap_factor {X c a : ℝ} (hX : 1 < X) :
    X^(1-2*(1-a)*(c*Real.log (Real.log X)/Real.log X)) =
      X * (Real.log X)^(-2*(1-a)*c) := by
  have hp := Real.log_pos hX
  have hx0 := zero_lt_one.trans hX
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hp]
  calc
    _ = Real.exp (Real.log X + Real.log (Real.log X) * (-2*(1-a)*c)) := by
      congr 1
      field_simp
      ring
    _ = _ := by rw [Real.exp_add, Real.exp_log hx0]

set_option maxRecDepth 2048 in
/- A density exponent of \(39/20\) and a gap of \(3000\log\log x/\log x\)
give a whole-strip weighted moment of order \(x/(1+\log x)^{137}\). -/
theorem moment_bound_of_density {ι : Type*} {C : ℝ} (hC : 0 ≤ C)
    (S : Finset ι) (b c : ι → ℝ) {X : ℝ} :
      1 ≤ Real.log X → 1 < X →
      let d := 3000 * Real.log (Real.log X) / Real.log X
      d ≤ 1/2 →
      (∀ i ∈ S, 0 ≤ c i) →
      (∀ i ∈ S, 1/2 ≤ b i ∧ b i ≤ 1-d) →
      (∀ h ∈ Set.Icc d (1/2 : ℝ),
        (∑ i ∈ S.filter (fun i => 1-h ≤ b i), c i) ≤
          C*(1+Real.log X)^13*X^((39/20 : ℝ)*h)) →
      (∑ i ∈ S, c i * X^(2*b i-1)) ≤
        (C * Real.exp (39/40) / (1 - Real.exp (39/40-1)) * (2 : ℝ)^150) *
          X / (1+Real.log X)^137 := by
  classical
  let M : ℝ := C * Real.exp (39/40) / (1 - Real.exp (39/40-1))
  have hDen : 0 < 1 - Real.exp (39/40-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hC (Real.exp_pos _).le) hDen.le
  intro hlog hX d hd hc hs hdensity
  have h0 : 0 < Real.log X := zero_lt_one.trans_le hlog
  have hScale : 0 < 1 + Real.log X := by linarith only [hlog]
  have hm := measured_density_sum_le S b c hX hd
    (show 0 ≤ (39/40 : ℝ) by norm_num) (by norm_num : (39/40 : ℝ) < 1)
    (show 0 ≤ C*(1+Real.log X)^13 by positivity) hc
    (fun i hi => ⟨by linarith only [(hs i hi).1], (hs i hi).2⟩)
    (fun h hh => by simpa only [show 2 * (39/40 : ℝ) = 39/20 by norm_num] using hdensity h hh)
  have hg : X^(1-2*(1-(39/40 : ℝ))*d) = X * ((Real.log X)^150)⁻¹ := by
    change X^(1-2*(1-(39/40 : ℝ))*(3000*Real.log (Real.log X)/Real.log X)) = _
    rw [logarithmic_gap_factor hX, show -2*(1-(39/40 : ℝ))*3000 = -((150 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h0.le, Real.rpow_natCast]
  have hInv : (Real.log X ^ 150)⁻¹ ≤ (2 : ℝ)^150 / (1+Real.log X)^150 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos h0 _) (pow_pos hScale _), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hScale.le (by linarith only [hlog]) _
  rw [hg] at hm
  refine hm.trans ?_
  calc
    _ = (M * (1+Real.log X)^13 * X) * (Real.log X ^ 150)⁻¹ := by
      dsimp [M]
      ring
    _ ≤ (M * (1+Real.log X)^13 * X) * ((2 : ℝ)^150 / (1+Real.log X)^150) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by
      let U := 1+Real.log X
      let K : ℝ := (2 : ℝ)^150
      change (M * U^13 * X) * (K / U^150) = M * K * X / U^137
      have hSplit := (pow_add U 13 137).symm
      rw [show (13 : ℕ) + 137 = 150 by decide] at hSplit
      have hReassoc (m u x k : ℝ) : m * u * x * k = u * (m * k * x) := by ring
      rw [← hSplit, mul_div_assoc', hReassoc M (U^13) X K]
      exact mul_div_mul_left (M * K * X) (U^137) (pow_ne_zero 13 hScale.ne')

end PacketWideFarMoment

end

open Complex Finset Filter Goldbach GoldbachTwistedMellin
open scoped Topology Classical

noncomputable section

namespace PacketWideCanonicalFar

open PacketWidePrimitiveDensity

def cutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

theorem cutoff_le_power (n : ℕ) : (cutoff n : ℝ) ≤ (n:ℝ)^(2/5:ℝ) := by
  unfold cutoff
  exact Nat.floor_le (by positivity)

theorem cutoff_le (n : ℕ) (hn : 1 ≤ n) : cutoff n ≤ n := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (2/5:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one (n:ℝ))

abbrev shortHeight (n P r : ℕ) : ℝ :=
  PacketWidePrimitiveDensity.shortHeight (n:ℝ) P r

def realGap (n : ℕ) : ℝ := 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

def far (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ z.re ≤ 1-realGap n

def blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) : Finset ℂ :=
  (exceptionalZeros χ (heightCut (p.1 : ℝ))).filter (keep χ.conductor)

theorem mem_blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (z : ℂ) :
    z ∈ blockZerosOn χ p keep ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (p.1 : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  rw [blockZerosOn,mem_filter,mem_exceptionalZeros]
  tauto

def globalSelection (n : ℕ) (keep : ℕ → ℂ → Prop)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if hr : r = 0 then ∅ else
    letI : NeZero r := ⟨hr⟩
    blockZerosOn χ (n,n) keep

theorem mem_globalSelection {n r : ℕ} [NeZero r] (keep : ℕ → ℂ → Prop)
    (χ : DirichletCharacter ℂ r) (z : ℂ) : z ∈ globalSelection n keep r χ ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (n : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  unfold globalSelection
  rw [dite_eq_right (NeZero.ne r), mem_blockZerosOn]

theorem realGap_eventually_small :
    ∀ᶠ n : ℕ in atTop, 0 ≤ realGap n ∧ realGap n ≤ 1/2 := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (tendsto_atTop.1 hlog) 1
  have ht : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hGap : Tendsto realGap atTop (𝓝 0) := by
    have h := (ht.comp hlog).const_mul (3000 : ℝ)
    change Tendsto (fun n : ℕ => 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0)
    simpa only [Function.comp_apply, mul_div_assoc, mul_zero] using h
  filter_upwards [hl, (tendsto_order.1 hGap).2 (1/2) (by norm_num)] with n hl hn
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl)) (zero_le_one.trans hl), hn.le⟩

def farSelection (n P R : ℕ) (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  globalSelection n (fun s z => R ≤ s ∧ far n P s z) r χ

theorem farSelection_geometry {n P R r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hR : 1 ≤ R) (hχ : χ.IsPrimitive) {z : ℂ} (hz : z ∈ farSelection n P R r χ) :
    (1/2 : ℝ) < z.re ∧ z.re ≤ 1-realGap n ∧ |z.im| ≤ shortHeight n P R ∧
      regularizedL χ z = 0 := by
  obtain ⟨hre, _, hzero, hr, him, hgap⟩ := (mem_globalSelection _ χ z).mp hz
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hr him
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (zero_lt_one.trans_le hR)
  have hrr : (R : ℝ) ≤ r := by exact_mod_cast hr
  have hh : shortHeight n P r ≤ shortHeight n P R :=
    div_le_div_of_nonneg_left (by positivity) hR0 hrr
  exact ⟨hre, hgap, him.le.trans hh, hzero⟩

theorem canonical_far_order_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P R Q : ℕ), 2 ≤ n →
      (P:ℝ) ≤ (n:ℝ)^(2/5:ℝ) → 1 ≤ R → R ≤ P → 1 ≤ Q → Q ≤ P → Q ≤ 2*R →
      ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 1 →
      (∑ i ∈ (selected Q (farSelection n P R)).filter (fun i => σ ≤ i.2.re), order i) ≤
        C*(1+Real.log (n:ℝ))^13*(n:ℝ)^((39/20:ℝ)*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := selected_short_count
  refine ⟨C, hC, ?_⟩
  intro n P R Q hn hP hR hRP hQ hQP hQR σ hσ hσ1
  rw [selected_filter_re]
  exact hCount (by exact_mod_cast hn : (2:ℝ) ≤ n) P R Q hP hR hRP hQ hQP hQR hσ hσ1 _
    (by
      intro r _ χ _ hχ z hz
      obtain ⟨hz, hσz⟩ := mem_filter.mp hz
      obtain ⟨_, _, him, hzero⟩ := farSelection_geometry hR hχ hz
      exact ⟨hσz, him, hzero⟩)

def blockMoment (n : ℕ) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  ∑ z ∈ blockZerosOn χ p keep, (analyticOrderNatAt (regularizedL χ) z : ℝ) *
    (n : ℝ)^(2*z.re-1)

def globalMoment (n : ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  ∑ r ∈ Icc 1 (cutoff n),
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
      if hr : r = 0 then 0 else
        letI : NeZero r := ⟨hr⟩
        blockMoment n χ (n,n) keep

def dyadicConductorIndices (P : ℕ) : Finset ℕ := range (Nat.log 2 P + 1)

def dyadicConductorLower (k : ℕ) : ℕ := 2^k

def dyadicConductorCap (P k : ℕ) : ℕ := min P (2^(k+1)-1)

private def farWeight (n r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
  (analyticOrderNatAt (regularizedL χ) z : ℝ) * (n : ℝ)^(2*z.re-1)

def farBinMoment (n P k : ℕ) : ℝ :=
  ∑ i ∈ selected (dyadicConductorCap P k) (farSelection n P (dyadicConductorLower k)),
    order i * (n : ℝ)^(2*i.2.re-1)

theorem dyadicConductor_geometry {P k : ℕ} (hP : 1 ≤ P) (hk : k ∈ dyadicConductorIndices P) :
    1 ≤ dyadicConductorLower k ∧ dyadicConductorLower k ≤ P ∧
      1 ≤ dyadicConductorCap P k ∧ dyadicConductorCap P k ≤ P ∧
      dyadicConductorCap P k ≤ 2*dyadicConductorLower k := by
  have hk' : k ≤ Nat.log 2 P := by
    simpa only [dyadicConductorIndices, mem_range, Nat.lt_succ_iff] using hk
  have hR : 1 ≤ dyadicConductorLower k := by
    unfold dyadicConductorLower
    exact Nat.two_pow_pos k
  have hRP : dyadicConductorLower k ≤ P := by
    change 2^k ≤ P
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt hP))
  have hCap1 : 1 ≤ 2^(k+1)-1 := by
    rw [pow_succ]
    change 1 ≤ 2^k at hR
    omega
  refine ⟨hR,hRP,le_min hP hCap1,min_le_left _ _,?_⟩
  calc
    dyadicConductorCap P k ≤ 2^(k+1)-1 := min_le_right _ _
    _ ≤ 2*dyadicConductorLower k := by unfold dyadicConductorLower; rw [pow_succ]; omega

theorem global_farMoment_le_dyadic (n : ℕ) :
    globalMoment n (far n (cutoff n)) ≤
      ∑ k ∈ dyadicConductorIndices (cutoff n), farBinMoment n (cutoff n) k := by
  let P := cutoff n
  let g (r : ℕ) : ℝ :=
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
      if hr : r = 0 then 0 else
        letI : NeZero r := ⟨hr⟩
        blockMoment n χ (n,n) (far n P)
  have hmaps (r : ℕ) (hr : r ∈ Icc 1 P) : Nat.log 2 r ∈ dyadicConductorIndices P := by
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hr).2))
  calc
    _ = ∑ r ∈ Icc 1 P, g r := rfl
    _ = ∑ k ∈ dyadicConductorIndices P, ∑ r ∈ (Icc 1 P).filter (fun r => Nat.log 2 r = k), g r :=
      (sum_fiberwise_of_maps_to hmaps g).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      let S := (Icc 1 P).filter (fun r => Nat.log 2 r = k)
      let R := dyadicConductorLower k
      let Q := dyadicConductorCap P k
      let F := farSelection n P R
      let f (r : ℕ) := fiberSum (fun _ χ => χ.IsPrimitive) r F (farWeight n)
      have hsub : S ⊆ Icc 1 Q := by
        intro r hr
        obtain ⟨hrI, hrlog⟩ := mem_filter.mp hr
        obtain ⟨hr₁,hrP⟩ := mem_Icc.mp hrI
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
        rw [hrlog] at hlt
        exact mem_Icc.mpr ⟨hr₁, le_min hrP (by omega)⟩
      have hf (r : ℕ) (_ : r ∈ Icc 1 Q) (_ : r ∉ S) : 0 ≤ f r := by
        unfold f fiberSum
        split_ifs
        · exact le_rfl
        · apply sum_nonneg
          intro χ _
          apply sum_nonneg
          intro z _
          unfold farWeight
          positivity
      have he (r : ℕ) (hr : r ∈ S) : g r = f r := by
        obtain ⟨hrI, hrlog⟩ := mem_filter.mp hr
        have hr0 : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hrI).1
        letI : NeZero r := ⟨hr0⟩
        have hR : R ≤ r := by
          unfold R dyadicConductorLower
          rw [← hrlog]
          exact Nat.pow_log_le_self 2 hr0
        simp only [g, f, fiberSum, dite_eq_right hr0, F, farSelection, globalSelection]
        apply sum_congr rfl
        intro χ hχ
        have hc : χ.conductor = r :=
          (DirichletCharacter.isPrimitive_def χ).mp (mem_filter.mp hχ).2
        have hZ : blockZerosOn χ (n,n) (fun s z => R ≤ s ∧ far n P s z) =
            blockZerosOn χ (n,n) (far n P) := by
          ext z
          simp only [mem_blockZerosOn, hc, hR, true_and]
        simp only [hZ, blockMoment, farWeight]
      calc
        _ = ∑ r ∈ S, f r := sum_congr rfl he
        _ ≤ ∑ r ∈ Icc 1 Q, f r := sum_le_sum_of_subset_of_nonneg hsub hf
        _ = _ := by
          symm
          simpa only [farBinMoment, order, farWeight, f, F, R, Q] using
            selected_sum_eq Q F (farWeight n)

private theorem dyadicConductor_count_le {n : ℕ} (hn : 2 ≤ n) (hP : 1 ≤ cutoff n) :
    ((dyadicConductorIndices (cutoff n)).card : ℝ) ≤ 2*(1+Real.log (n:ℝ)) := by
  let P := cutoff n
  have hPn : P ≤ n := cutoff_le n (by omega)
  have hpow : (2 : ℝ)^Nat.log 2 P ≤ (n:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show P ≠ 0 by omega)).trans hPn
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 P) hpow
  rw [Real.log_pow] at hlog
  have hLog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hh := mul_le_mul_of_nonneg_left hLog2
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 P))
  simp only [dyadicConductorIndices, card_range, Nat.cast_add, Nat.cast_one]
  change (Nat.log 2 P : ℝ) + 1 ≤ _
  linarith only [hlog,hh]

theorem global_farMoment_eventually_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      globalMoment n (far n (cutoff n)) ≤ C*(n:ℝ)/(1+Real.log (n:ℝ))^8 := by
  obtain ⟨C,hC,hCount⟩ := canonical_far_order_count
  -- The moment estimate has a constant independent of the finite index type.
  let D' := (C * Real.exp (39/40) / (1-Real.exp (39/40-1))) * (2:ℝ)^150
  have hDen : 0 < 1-Real.exp (39/40-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hD' : 0 ≤ D' := by unfold D'; positivity
  refine ⟨2*D', by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), (tendsto_atTop.1 hlog) 1, realGap_eventually_small]
    with n hn hLn hgap
  let P := cutoff n
  let scale := 1+Real.log (n:ℝ)
  have hnR : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : 1 ≤ scale := by unfold scale; linarith only [hLn]
  have hs0 := zero_lt_one.trans_le hs
  have hP : 1 ≤ P := by
    change 1 ≤ ⌊(n:ℝ)^(2/5:ℝ)⌋₊
    have hRpow := Real.one_le_rpow hnR.le (show (0 : ℝ) ≤ 2/5 by norm_num)
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hRpow)
  have hpow : scale^9 ≤ scale^137 := pow_le_pow_right₀ hs (by decide)
  have hBin (k : ℕ) (hk : k ∈ dyadicConductorIndices P) :
      farBinMoment n P k ≤ D'*(n:ℝ)/scale^9 := by
    let R := dyadicConductorLower k
    let Q := dyadicConductorCap P k
    let S := selected Q (farSelection n P R)
    have hgeom : 1 ≤ R ∧ R ≤ P ∧ 1 ≤ Q ∧ Q ≤ P ∧ Q ≤ 2*R :=
      dyadicConductor_geometry hP hk
    obtain ⟨hR,hRP,hQ,hQP,hQR⟩ := hgeom
    have hPcap : (P : ℝ) ≤ (n:ℝ)^(2/5:ℝ) := cutoff_le_power n
    have hRe (i : ZeroTag Q) (hi : i ∈ S) :
        (1/2:ℝ) ≤ i.2.re ∧ i.2.re ≤ 1-realGap n := by
      obtain ⟨hχ,hz⟩ := mem_selected.mp hi
      obtain ⟨hlo,hhi,_,_⟩ := farSelection_geometry hR hχ hz
      exact ⟨hlo.le,hhi⟩
    have hN (d : ℝ) (hd : d ∈ Set.Icc (realGap n) (1/2:ℝ)) :
        (∑ i ∈ S.filter (fun i => 1-d ≤ i.2.re), order i) ≤
          C*scale^13*(n:ℝ)^((39/20:ℝ)*d) := by
      have hh := hCount n P R Q hn hPcap hR hRP hQ hQP hQR (σ := 1-d)
        (by linarith only [hd.2]) (by linarith only [hgap.1,hd.1])
      simpa only [S, scale, sub_sub_cancel] using hh
    -- Instantiate the explicitly uniform moment constant with the zero tags of this bin.
    have hb := PacketWideFarMoment.moment_bound_of_density (C := C) hC.le
      S (fun i => i.2.re) order hLn hnR hgap.2
      (fun i _ => by unfold order; positivity) hRe hN
    calc
      _ ≤ D'*(n:ℝ)/scale^137 := hb
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hs0 9) hpow
  calc
    _ ≤ ∑ k ∈ dyadicConductorIndices P, farBinMoment n P k := global_farMoment_le_dyadic n
    _ ≤ ∑ _k ∈ dyadicConductorIndices P, D'*(n:ℝ)/scale^9 := sum_le_sum hBin
    _ = ((dyadicConductorIndices P).card:ℝ)*(D'*(n:ℝ)/scale^9) := by simp [nsmul_eq_mul]
    _ ≤ (2*scale)*(D'*(n:ℝ)/scale^9) :=
      mul_le_mul_of_nonneg_right (dyadicConductor_count_le hn hP) (by positivity)
    _ = _ := by
      change 2*scale*(D'*(n:ℝ)/scale^9) = 2*D'*(n:ℝ)/scale^8
      rw [show 9 = 8+1 by decide, pow_add, pow_one]
      field_simp [hs0.ne'] <;> ring

end PacketWideCanonicalFar

end

noncomputable section

open Complex Finset Filter Goldbach GoldbachTwistedMellin
open PacketWidePrimitiveDensity
open scoped Classical Topology

namespace PacketWideCanonicalHigh

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊

def shortHeight (n P r : ℕ) : ℝ := 32 * (n : ℝ)^(1/100 : ℝ) * (P : ℝ) / (r : ℝ)

def realGap (n : ℕ) : ℝ := 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

def near (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ 1-realGap n < z.re

def far (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ z.re ≤ 1-realGap n

def high (n P r : ℕ) (z : ℂ) : Prop :=
  shortHeight n P r ≤ |z.im|

def blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) : Finset ℂ :=
  (exceptionalZeros χ (heightCut (p.1 : ℝ))).filter (keep χ.conductor)

theorem mem_blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (z : ℂ) :
    z ∈ blockZerosOn χ p keep ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (p.1 : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  rw [blockZerosOn,mem_filter,mem_exceptionalZeros]
  tauto

theorem blockZerosOn_re_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (z : ℂ) (hz : z ∈ blockZerosOn χ p keep) :
    z.re ≤ 1 := by
  have h := (mem_blockZerosOn χ p keep z).mp hz
  exact le_of_not_gt (fun hgt => regularizedL_ne_zero_right χ hgt h.2.2.1)

theorem blockZerosOn_subset_global {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (keep : ℕ → ℂ → Prop) :
    blockZerosOn χ p keep ⊆ blockZerosOn χ (n,n) keep := by
  obtain ⟨_,hab,_,hbn⟩ := prefixBlocks_valid hp
  have hpn : p.1 ≤ n := by omega
  have hH : heightCut (p.1 : ℝ) ≤ heightCut (n : ℝ) := by
    unfold heightCut
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpn) (by norm_num)) 8
  intro z hz
  obtain ⟨hre,him,hzero,hkeep⟩ := (mem_blockZerosOn χ p keep z).mp hz
  exact (mem_blockZerosOn χ (n,n) keep z).mpr ⟨hre,him.trans hH,hzero,hkeep⟩

def globalSelection (n : ℕ) (keep : ℕ → ℂ → Prop)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if hr : r = 0 then ∅ else
    letI : NeZero r := ⟨hr⟩
    blockZerosOn χ (n,n) keep

theorem mem_globalSelection {n r : ℕ} [NeZero r] (keep : ℕ → ℂ → Prop)
    (χ : DirichletCharacter ℂ r) (z : ℂ) : z ∈ globalSelection n keep r χ ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (n : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  unfold globalSelection
  rw [dite_eq_right (NeZero.ne r), mem_blockZerosOn]

/- The common conductor and absolute-ordinate bin index of a high zero. -/
def dyadicIndex (r : ℕ) (z : ℂ) : ℕ × ℕ :=
  (Nat.log 2 r, Nat.log 2 ⌊|z.im|⌋₊)

def binConductorCap (P : ℕ) (i : ℕ × ℕ) : ℕ := min P (2 * 2^i.1)

def binHeightCap (i : ℕ × ℕ) : ℝ := 2 * (2 : ℝ)^i.2

def binWeight (P : ℕ) (i : ℕ × ℕ) : ℝ :=
  (P : ℝ) / ((2 : ℝ)^i.1 * (2 : ℝ)^i.2)

def binDensityBase (P : ℕ) (i : ℕ × ℕ) : ℝ :=
  (binConductorCap P i : ℝ)^2 * (binHeightCap i + 1)

def dyadicBins (n P : ℕ) : Finset (ℕ × ℕ) :=
  range (Nat.log 2 P + 1) ×ˢ range (Nat.log 2 ⌊heightCut (n : ℝ)⌋₊ + 1)

theorem shortHeight_ge_one {n P r : ℕ} (hn : 1 ≤ n) (hr : 0 < r) (hrP : r ≤ P) :
    1 ≤ shortHeight n P r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hP : (r : ℝ) ≤ P := by exact_mod_cast hrP
  have hu := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1/100)
  unfold shortHeight
  apply (le_div_iff₀ hrR).mpr
  rw [one_mul]
  exact hP.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hu]))

theorem dyadicIndex_geometry {r : ℕ} (hr : 0 < r) (z : ℂ) (hz : 1 ≤ |z.im|) :
    2^(dyadicIndex r z).1 ≤ r ∧ r < 2 * 2^(dyadicIndex r z).1 ∧
      (2 : ℝ)^(dyadicIndex r z).2 ≤ |z.im| ∧ |z.im| < binHeightCap (dyadicIndex r z) := by
  have h1 := Nat.pow_log_le_self 2 hr.ne'
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  have hf : 1 ≤ ⌊|z.im|⌋₊ := Nat.le_floor (by simpa using hz)
  have h3 := Nat.pow_log_le_self 2 (show ⌊|z.im|⌋₊ ≠ 0 by omega)
  have h4 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊|z.im|⌋₊
  have h3R : (2 : ℝ)^(Nat.log 2 ⌊|z.im|⌋₊) ≤ (⌊|z.im|⌋₊ : ℝ) := by exact_mod_cast h3
  have h4R : (⌊|z.im|⌋₊ : ℝ) + 1 ≤ (2 : ℝ)^(Nat.log 2 ⌊|z.im|⌋₊+1) := by
    exact_mod_cast (Nat.succ_le_of_lt h4)
  refine ⟨h1, ?_, h3R.trans (Nat.floor_le (abs_nonneg _)), ?_⟩
  · simpa only [dyadicIndex, Nat.succ_eq_add_one, pow_succ'] using h2
  · unfold binHeightCap dyadicIndex
    rw [← pow_succ']
    exact (Nat.lt_floor_add_one _).trans_le h4R

theorem dyadicIndex_mem_dyadicBins {n P r : ℕ} (hrP : r ≤ P) {z : ℂ}
    (hz : |z.im| ≤ heightCut (n : ℝ)) : dyadicIndex r z ∈ dyadicBins n P := by
  apply mem_product.mpr
  refine ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩
  · change Nat.log 2 r < Nat.log 2 P + 1
    exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hrP)
  · change Nat.log 2 ⌊|z.im|⌋₊ < Nat.log 2 ⌊heightCut (n : ℝ)⌋₊ + 1
    exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Nat.floor_mono hz))

theorem dyadicIndex_conductor_le_cap {P r : ℕ} (hr : 0 < r) (hrP : r ≤ P) {z : ℂ}
    (hz : 1 ≤ |z.im|) : r ≤ binConductorCap P (dyadicIndex r z) :=
  le_min hrP (dyadicIndex_geometry hr z hz).2.1.le

theorem binWeight_pos {P : ℕ} (hP : 0 < P) (i : ℕ × ℕ) : 0 < binWeight P i := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  unfold binWeight
  positivity

theorem binHeightCap_ge_two (i : ℕ × ℕ) : 2 ≤ binHeightCap i := by
  unfold binHeightCap
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

theorem dyadicIndex_density_bases {n P r : ℕ} (hn : 1 ≤ n) (hr : 0 < r)
    (hrP : r ≤ P) (hP : (P : ℝ) ≤ (n : ℝ)^(2/5 : ℝ))
    {z : ℂ} (hz : high n P r z) :
    binWeight P (dyadicIndex r z) ≤ 8 * (n : ℝ)^(-(1/100 : ℝ)) ∧
      binWeight P (dyadicIndex r z) * binDensityBase P (dyadicIndex r z) ≤
        12 * (n : ℝ)^(4/5 : ℝ) ∧
      binWeight P (dyadicIndex r z) * binHeightCap (dyadicIndex r z) ≤
        8 * (n : ℝ)^(2/5 : ℝ) := by
  let i := dyadicIndex r z
  let R : ℝ := (2 : ℝ)^i.1
  let H : ℝ := (2 : ℝ)^i.2
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hH1 : 1 ≤ H := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hH : 0 < H := zero_lt_one.trans_le hH1
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hγ := (shortHeight_ge_one hn hr hrP).trans hz
  obtain ⟨hrl,hru,_,hHu⟩ := dyadicIndex_geometry hr z hγ
  have hRl : R ≤ (r : ℝ) := by
    change (2 : ℝ)^(dyadicIndex r z).1 ≤ (r : ℝ)
    exact_mod_cast hrl
  have hRu : (r : ℝ) ≤ 2 * R := by
    change (r : ℝ) ≤ 2 * (2 : ℝ)^(dyadicIndex r z).1
    exact_mod_cast hru.le
  have hγu : |z.im| ≤ 2 * H := hHu.le
  have hRP : R ≤ (P : ℝ) := hRl.trans (by exact_mod_cast hrP)
  have hphase : 32 * (n : ℝ)^(1/100 : ℝ) * (P : ℝ) ≤ (r : ℝ) * |z.im| := by
    have hh := (div_le_iff₀ hrR).mp (show 32 * (n : ℝ)^(1/100 : ℝ) * (P : ℝ) / (r : ℝ)
      ≤ |z.im| from hz)
    exact hh.trans_eq (mul_comm ..)
  have hprod : (r : ℝ) * |z.im| ≤ 4 * (R*H) := calc
    _ ≤ (2*R) * (2*H) := mul_le_mul hRu hγu (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have hsmall : (n : ℝ)^(1/100 : ℝ) * (P : ℝ) ≤ R*H := by
    nlinarith only [hphase.trans hprod, mul_nonneg hR.le hH.le]
  have hu := Real.rpow_pos_of_pos hn0 (1/100 : ℝ)
  have hweight : binWeight P i ≤ ((n : ℝ)^(1/100 : ℝ))⁻¹ := by
    change (P : ℝ) / (R*H) ≤ _
    rw [← one_div]
    apply (le_div_iff₀ hu).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_one (mul_pos hR hH)).mpr (by simpa only [mul_comm] using hsmall)
  have hQ : (binConductorCap P i : ℝ) ≤ 2 * R := by
    change ((min P (2 * 2^i.1) : ℕ) : ℝ) ≤ 2 * (2 : ℝ)^i.1
    exact_mod_cast min_le_right P (2 * 2^i.1)
  have hQsq : (binConductorCap P i : ℝ)^2 ≤ (2*R)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  have hPsq : (P : ℝ)^2 ≤ (n : ℝ)^(4/5 : ℝ) := calc
    _ ≤ ((n : ℝ)^(2/5 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP _
    _ = _ := by rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  refine ⟨hweight.trans ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hn0.le]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hHeight : 2 * H + 1 ≤ 3 * H := by linarith only [hH1]
    change ((P : ℝ)/(R*H)) * ((binConductorCap P i : ℝ)^2 * (2*H+1)) ≤ _
    calc
      _ ≤ ((P : ℝ)/(R*H)) * ((2*R)^2 * (3*H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hQsq hHeight (by positivity) (by positivity)) (by positivity)
      _ = 12*((P : ℝ)*R) := by field_simp [hR.ne', hH.ne'] <;> ring
      _ ≤ 12*(P : ℝ)^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRP (Nat.cast_nonneg _))
          (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hPsq (by norm_num)
  · change ((P : ℝ)/(R*H)) * (2*H) ≤ _
    calc
      _ = 2 * ((P : ℝ)/R) := by field_simp [hR.ne', hH.ne'] <;> ring
      _ ≤ 2 * (P : ℝ) :=
        mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg _) hR1) (by norm_num)
      _ ≤ _ := by nlinarith only [hP, Nat.cast_nonneg (α := ℝ) P]

private theorem binaryLog_le_log_div {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ)^(Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h

theorem dyadicBins_card_le {n P : ℕ} (hn : 1 ≤ n) (hP : 0 < P) (hPn : P ≤ n) :
    ((dyadicBins n P).card : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * (1 + 16 * (Real.log 2)⁻¹) * (1 + Real.log (n : ℝ))^2 := by
  let B := ⌊heightCut (n : ℝ)⌋₊
  let L := 1+Real.log (n : ℝ)
  let d := (Real.log 2)⁻¹
  have hd : 0 ≤ d := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hnL := Real.log_nonneg hnR
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hPR : (P : ℝ) ≤ n := by exact_mod_cast hPn
  have hT : 1 ≤ heightCut (n : ℝ) := by linarith only [heightCut_ge hnR]
  have hB : 1 ≤ B := Nat.le_floor (by simpa using hT)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hBT : (B : ℝ) ≤ heightCut (n : ℝ) := Nat.floor_le (zero_le_one.trans hT)
  have hlog : logScale (n : ℝ) ≤ 2*L := by
    rw [logScale, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
    dsimp [L]
    linarith only [hnL, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hTlog : Real.log (heightCut (n : ℝ)) ≤ 16*L := by
    have h := (log_window_scale (q := 1) hnR le_rfl (by simpa using hnR)).2
    linarith only [h, hlog]
  have hcl : (Nat.log 2 P : ℝ)+1 ≤ (1+d)*L := calc
    _ ≤ Real.log (P : ℝ) / Real.log 2 + 1 := by
      exact add_le_add (binaryLog_le_log_div hP) (le_refl (1 : ℝ))
    _ ≤ Real.log (n : ℝ)*d+1 := by
      rw [div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_right (Real.log_le_log hP0 hPR) hd)
        (le_refl (1 : ℝ))
    _ ≤ _ := by dsimp [L]; nlinarith only [hnL, hd]
  have hhl : (Nat.log 2 B : ℝ)+1 ≤ (1+16*d)*L := calc
    _ ≤ Real.log (B : ℝ) / Real.log 2 + 1 := by
      exact add_le_add (binaryLog_le_log_div hB) (le_refl (1 : ℝ))
    _ ≤ (16*L)*d+1 := by
      rw [div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((Real.log_le_log hB0 hBT).trans hTlog) hd) (le_refl (1 : ℝ))
    _ ≤ _ := by dsimp [L]; nlinarith only [hnL, hd]
  rw [dyadicBins, card_product, card_range, card_range]
  push_cast
  calc
    _ ≤ ((1+d)*L)*((1+16*d)*L) := mul_le_mul hcl hhl (by positivity)
        (mul_nonneg (add_nonneg zero_le_one hd) (add_nonneg zero_le_one hnL))
    _ = _ := by dsimp [L,d]; ring

def highTags (n : ℕ) : Finset (ZeroTag (cutoff n)) :=
  selected (cutoff n) (globalSelection n (high n (cutoff n)))

def tagConductor {P : ℕ} (i : ZeroTag P) : ℕ := i.1.1.val + 1

def index {P : ℕ} (i : ZeroTag P) : ℕ × ℕ := dyadicIndex (tagConductor i) i.2

def exactWeight (P : ℕ) (i : ZeroTag P) : ℝ :=
  (P : ℝ) / ((tagConductor i : ℝ) * |i.2.im|)

theorem canonical_cutoff_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cutoff n ∧ cutoff n ≤ n ∧ (cutoff n : ℝ) ≤ (n : ℝ)^(2/5 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (cutoff n : ℝ) ≤ (n : ℝ)^(2/5 : ℝ) := by
    unfold cutoff
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpositive : 1 ≤ cutoff n := by
    unfold cutoff
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 2/5)
  refine ⟨hpositive,?_,hpow⟩
  unfold cutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (2/5 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one (n : ℝ))

private theorem highTag_geometry {n : ℕ} (hn : 1 ≤ n) {i : ZeroTag (cutoff n)}
    (hi : i ∈ highTags n) :
    0 < tagConductor i ∧ tagConductor i ≤ cutoff n ∧
      (1/2 : ℝ) < i.2.re ∧ i.2.re ≤ 1 ∧
      1 ≤ |i.2.im| ∧ |i.2.im| ≤ heightCut (n : ℝ) ∧ high n (cutoff n) (tagConductor i) i.2 := by
  have hr : 0 < tagConductor i := Nat.succ_pos _
  have hrP : tagConductor i ≤ cutoff n := i.1.1.isLt
  obtain ⟨hχ,hz⟩ := mem_selected.mp hi
  obtain ⟨hre, him, _, hhi⟩ := (mem_globalSelection _ i.1.2 i.2).mp hz
  rw [(DirichletCharacter.isPrimitive_def i.1.2).mp hχ] at hhi
  have hz' : i.2 ∈ blockZerosOn i.1.2 (n,n) (high n (cutoff n)) := by
    simpa only [globalSelection, dif_neg (NeZero.ne (i.1.1.val+1))] using hz
  have hRe := blockZerosOn_re_le_one i.1.2 (n,n) (high n (cutoff n)) i.2 hz'
  exact ⟨hr,hrP,hre,hRe,(shortHeight_ge_one hn hr hrP).trans hhi,him,hhi⟩

private theorem selected_order_reduce {P Q : ℕ} (hQP : Q ≤ P)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (hEmpty : ∀ r > Q, ∀ χ, F r χ = ∅) :
    (∑ i ∈ selected P F, order i) = ∑ i ∈ selected Q F, order i := by
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    analyticOrderNatAt (regularizedL χ) z
  change (∑ i ∈ selected P F, w _ i.1.2 i.2) = ∑ i ∈ selected Q F, w _ i.1.2 i.2
  rw [selected_sum_eq P F w, selected_sum_eq Q F w]
  symm
  apply sum_subset
  · intro r hr
    exact mem_Icc.mpr ⟨(mem_Icc.mp hr).1, (mem_Icc.mp hr).2.trans hQP⟩
  · intro r hr hnot
    have hgt : Q < r := lt_of_not_ge fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hr).1,h⟩)
    have hr0 : r ≠ 0 := Nat.ne_of_gt (show 0 < r from (mem_Icc.mp hr).1)
    rw [fiberSum, dite_eq_right hr0]
    simp only [hEmpty r hgt, sum_empty, sum_const_zero]

theorem highTag_index_mem {n : ℕ} (hn : 1 ≤ n) {i : ZeroTag (cutoff n)}
    (hi : i ∈ highTags n) : index i ∈ dyadicBins n (cutoff n) := by
  obtain ⟨_, hrP, _, _, _, him, _⟩ := highTag_geometry hn hi
  exact dyadicIndex_mem_dyadicBins hrP him

theorem highTag_exactWeight_le {n : ℕ} (hn : 1 ≤ n) {i : ZeroTag (cutoff n)}
    (hi : i ∈ highTags n) : exactWeight (cutoff n) i ≤ binWeight (cutoff n) (index i) := by
  obtain ⟨hr, _, _, _, him, _, _⟩ := highTag_geometry hn hi
  obtain ⟨hR, _, hH, _⟩ := dyadicIndex_geometry hr i.2 him
  have hR' : (2 : ℝ)^(index i).1 ≤ (tagConductor i : ℝ) := by exact_mod_cast hR
  have hH' : (2 : ℝ)^(index i).2 ≤ |i.2.im| := hH
  unfold exactWeight binWeight
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact mul_le_mul hR' hH' (by positivity) (by positivity)

/-- The two density bases share the weight on each nonempty canonical high box. -/
theorem nonempty_box_density_bases {n : ℕ} (hn : 1 ≤ n) (k : ℕ × ℕ)
    (hk : ((highTags n).filter (fun i => index i = k)).Nonempty) :
    0 < binWeight (cutoff n) k ∧
      1 ≤ binDensityBase (cutoff n) k ∧ 1 ≤ binHeightCap k ∧
      binWeight (cutoff n) k ≤ 8 * (n : ℝ)^(-(1/100 : ℝ)) ∧
      binWeight (cutoff n) k * binDensityBase (cutoff n) k ≤ 12 * (n : ℝ)^(4/5 : ℝ) ∧
      binWeight (cutoff n) k * binHeightCap k ≤ 8 * (n : ℝ)^(2/5 : ℝ) := by
  obtain ⟨hP, _, hPpow⟩ := canonical_cutoff_bounds hn
  obtain ⟨i, hi⟩ := hk
  obtain ⟨hr, hrP, _, _, _, _, hHigh⟩ := highTag_geometry hn (mem_filter.mp hi).1
  have hEq : dyadicIndex (tagConductor i) i.2 = k := (mem_filter.mp hi).2
  have h := dyadicIndex_density_bases hn hr hrP hPpow hHigh
  rw [hEq] at h
  have hQ : 1 ≤ binConductorCap (cutoff n) k :=
    le_min hP (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  have hQR : (1 : ℝ) ≤ binConductorCap (cutoff n) k := by exact_mod_cast hQ
  have hT : 1 ≤ binHeightCap k := (by norm_num : (1 : ℝ) ≤ 2).trans (binHeightCap_ge_two k)
  have hY : 1 ≤ binDensityBase (cutoff n) k := by
    unfold binDensityBase
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQR) (by linarith only [hT])
  exact ⟨binWeight_pos hP k, hY, hT, h.1, h.2.1, h.2.2⟩

set_option maxHeartbeats 900000 in
/-- The exact multiplicity count in one canonical high box. -/
theorem highBin_order_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ × ℕ),
      ((highTags n).filter (fun i => index i = k)).Nonempty →
      ∀ {b : ℝ}, b ∈ Set.Icc (0 : ℝ) (1/2) →
      (∑ i ∈ ((highTags n).filter (fun i => index i = k)).filter (fun i => 1-i.2.re ≤ b), order i) ≤
        C * (1+Real.log (n : ℝ))^13 *
          ((binDensityBase (cutoff n) k)^(min 1 ((12/5+1/1000)*b)) +
            (binHeightCap k)^(min 1 (3*b))) := by
  obtain ⟨C,hC,hDensity⟩ := selected_count_mixed
  refine ⟨C*21^13, by positivity, ?_⟩
  intro n hn k hk b hb
  let P := cutoff n
  let Q := binConductorCap P k
  let T := binHeightCap k
  let L := 1+Real.log (n : ℝ)
  let F (r : ℕ) (χ : DirichletCharacter ℂ r) :=
    (globalSelection n (high n P) r χ).filter (fun z => r ≤ Q ∧ dyadicIndex r z = k ∧ 1-z.re ≤ b)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hP,hPn,_⟩ := canonical_cutoff_bounds hn1
  have hQ : 1 ≤ Q := by
    exact le_min hP (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  have hQP : Q ≤ P := min_le_left ..
  have hT : 2 ≤ T := binHeightCap_ge_two k
  obtain ⟨i,hi⟩ := hk
  obtain ⟨hr,hrP,_,_,hγ,hγU,_⟩ := highTag_geometry hn1 (mem_filter.mp hi).1
  have hik := (mem_filter.mp hi).2
  have hTbound : T ≤ 2*heightCut (n : ℝ) := by
    have hH := (dyadicIndex_geometry hr i.2 hγ).2.2.1
    change dyadicIndex (tagConductor i) i.2 = k at hik
    rw [hik] at hH
    exact mul_le_mul_of_nonneg_left (hH.trans hγU) (by norm_num)
  have hQn : Q ≤ n := hQP.trans hPn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hnR]
  have hT0 : 0 < T := (by norm_num : (0 : ℝ) < 2).trans_le hT
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hAbs : |heightCut (n : ℝ)| = heightCut (n : ℝ) := abs_of_nonneg (by unfold heightCut; positivity)
  have hlog : Real.log ((Q : ℝ)*T) ≤ 20*L := by
    have hArg : (Q : ℝ)*T ≤ 2*(Q : ℝ)*(2+|heightCut (n : ℝ)|) := by
      rw [hAbs]
      calc
        _ ≤ (Q : ℝ)*(2*heightCut (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hTbound (Nat.cast_nonneg _)
        _ ≤ _ := by nlinarith only [Nat.cast_nonneg (α := ℝ) Q]
    have hLe := Real.log_le_log (mul_pos (zero_lt_one.trans_le hQR) hT0) hArg
    change Real.log ((Q : ℝ)*T) ≤ logHeight Q (heightCut (n : ℝ)) at hLe
    haveI : NeZero Q := ⟨Nat.ne_of_gt (show 0 < Q from hQ)⟩
    have hB := (log_window_scale (q := Q) hnR le_rfl (by exact_mod_cast hQn)).1
    have hLs : logScale (n : ℝ) ≤ 2*L := by
      rw [logScale, Real.log_mul (by norm_num) (zero_lt_one.trans_le hnR).ne']
      dsimp [L]
      linarith only [Real.log_nonneg hnR, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold logBudget at hB
    linarith only [hLe,hB,hLs]
  have hlog0 : 0 ≤ Real.log ((Q : ℝ)*T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR (by linarith only [hT]))
  have he : ((highTags n).filter (fun i => index i = k)).filter (fun i => 1-i.2.re ≤ b) =
      selected P F := by
    ext j
    simp only [highTags, mem_filter, mem_selected, F]
    constructor
    · rintro ⟨⟨⟨hχ,hz⟩,hj⟩,hbj⟩
      have hjS : j ∈ highTags n := mem_selected.mpr ⟨hχ,hz⟩
      obtain ⟨hjr,hjrP,_,_,hjγ,_,_⟩ := highTag_geometry hn1 hjS
      change dyadicIndex (tagConductor j) j.2 = k at hj
      have hcap := dyadicIndex_conductor_le_cap hjr hjrP hjγ
      rw [hj] at hcap
      exact ⟨hχ,hz,hcap,hj,hbj⟩
    · rintro ⟨hχ,hz,_,hj,hbj⟩
      exact ⟨⟨⟨hχ,hz⟩,hj⟩,hbj⟩
  have hEmpty (r : ℕ) (hr : r > Q) (χ : DirichletCharacter ℂ r) : F r χ = ∅ := by
    simp [F, not_le.mpr hr]
  have hCount := hDensity Q hQ (σ := 1-b) hT
    (by linarith only [hb.2]) (by linarith only [hb.1]) F (by
      intro r _ χ hrQ hχ z hz
      obtain ⟨hzG,_,hzBin,hzb⟩ := mem_filter.mp hz
      obtain ⟨_,_,hzL,hzHigh⟩ := (mem_globalSelection _ χ z).mp hzG
      have hrP' := hrQ.trans hQP
      rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hzHigh
      have hzγ := (shortHeight_ge_one hn1 (NeZero.pos r) hrP').trans hzHigh
      have hOrd := (dyadicIndex_geometry (NeZero.pos r) z hzγ).2.2.2
      rw [hzBin] at hOrd
      exact ⟨by linarith only [hzb], hOrd.le, hzL⟩)
  rw [show 1-(1-b) = b by ring] at hCount
  rw [he, selected_order_reduce hQP F hEmpty]
  let W := (binDensityBase P k)^(min 1 ((12/5+1/1000)*b)) +
    (binHeightCap k)^(min 1 (3*b))
  have hW : 0 ≤ W := by
    unfold W binDensityBase binHeightCap
    positivity
  calc
    _ ≤ C * W * (1 + Real.log ((Q : ℝ)*T))^13 := hCount
    _ ≤ C * W * (21*L)^13 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hW)
      exact pow_le_pow_left₀ (by linarith only [hlog0]) (by linarith only [hlog,hL]) _
    _ = _ := by rw [mul_pow]; dsimp only [P, L, W]; ring

end PacketWideCanonicalHigh

open Finset
open scoped BigOperators

namespace PacketWideHighMoment

theorem capped_density_power_le {X G Y K d s a c : ℝ}
    (hX : 1 ≤ X) (hG₀ : 0 ≤ G) (hY : 1 ≤ Y) (hK : 0 < K) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hsc : c*s ≤ 2) (hgap : a+1/100 ≤ c)
    (hG : G ≤ K * X^(-(1/100 : ℝ))) (hGY : G * Y ≤ K * X^a) :
    G * X^(1-2*d) * Y^(min 1 (s*d)) ≤ K * X^(99/100 : ℝ) := by
  by_cases hzero : G = 0
  · simpa [hzero] using (mul_nonneg hK.le (Real.rpow_nonneg (by linarith only [hX]) (99/100)) :
      (0 : ℝ) ≤ K * X^(99/100 : ℝ))
  let t := min (1 : ℝ) (s*d)
  have ht0 : 0 ≤ t := le_min zero_le_one (mul_nonneg hs hd)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htd : t ≤ s*d := min_le_right _ _
  have hct : c*t ≤ 2*d := by
    calc
      _ ≤ c*(s*d) := mul_le_mul_of_nonneg_left htd hc
      _ = (c*s)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsc hd
  have hX₀ := zero_lt_one.trans_le hX
  have hY₀ := zero_lt_one.trans_le hY
  have hGpos : 0 < G := lt_of_le_of_ne hG₀ (Ne.symm hzero)
  have hXlog := Real.log_nonneg hX
  have hGlog := Real.log_le_log hGpos hG
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hX₀ _).ne', Real.log_rpow hX₀] at hGlog
  have hGYlog := Real.log_le_log (mul_pos hGpos hY₀) hGY
  rw [Real.log_mul hGpos.ne' hY₀.ne', Real.log_mul hK.ne' (Real.rpow_pos_of_pos hX₀ _).ne',
    Real.log_rpow hX₀] at hGYlog
  change G * X^(1-2*d) * Y^t ≤ _
  calc
    _ ≤ G * X^(1-c*t) * Y^t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hct]))
          hG₀) (Real.rpow_nonneg hY₀.le _)
    _ ≤ _ := by
      apply (Real.log_le_log_iff (mul_pos
        (mul_pos hGpos (Real.rpow_pos_of_pos hX₀ _)) (Real.rpow_pos_of_pos hY₀ _))
        (mul_pos hK (Real.rpow_pos_of_pos hX₀ _))).mp
      rw [Real.log_mul (mul_pos hGpos (Real.rpow_pos_of_pos hX₀ _)).ne'
        (Real.rpow_pos_of_pos hY₀ _).ne',
        Real.log_mul hGpos.ne' (Real.rpow_pos_of_pos hX₀ _).ne',
        Real.log_mul hK.ne' (Real.rpow_pos_of_pos hX₀ _).ne',
        Real.log_rpow hX₀, Real.log_rpow hY₀, Real.log_rpow hX₀]
      have hLeft := mul_le_mul_of_nonneg_left hGlog (sub_nonneg.mpr ht1)
      have hRight := mul_le_mul_of_nonneg_left hGYlog ht0
      have hEnd := mul_nonneg (sub_nonneg.mpr hgap) (mul_nonneg ht0 hXlog)
      nlinarith only [hLeft, hRight, hEnd]

theorem high_moment_le_of_count {ι : Type*} (S : Finset ι) (d w : ι → ℝ)
    {X G Y K C s a c : ℝ} (hX : 1 ≤ X) (hG₀ : 0 ≤ G) (hY : 1 ≤ Y)
    (hK : 0 < K) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hsc : c*s ≤ 2) (hgap : a+1/100 ≤ c)
    (hG : G ≤ K * X^(-(1/100 : ℝ))) (hGY : G*Y ≤ K * X^a)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ 1/2) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hCount : ∀ b ∈ Set.Icc (0 : ℝ) (1/2), (∑ i ∈ S.filter (fun i => d i ≤ b), w i) ≤
      C * Y^(min 1 (s*b))) :
    G * (∑ i ∈ S, w i * X^(1-2*d i)) ≤ 501 * C * K * X^(124/125 : ℝ) := by
  classical
  let bin (i : ι) := ⌊1000 * d i⌋₊
  let top (k : ℕ) : ℝ := min (1/2) (((k : ℝ)+1)/1000)
  have hmaps : (S : Set ι).MapsTo bin (range 501) := by
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := hd i hi
    apply mem_range.mpr
    have h := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) hi₀)
    have h50 : (bin i : ℝ) ≤ (500 : ℕ) := by
      change (bin i : ℝ) ≤ 500
      dsimp only [bin]
      linarith only [h, hi₁]
    exact Nat.lt_succ_of_le (by exact_mod_cast h50)
  have hTerm (k : ℕ) :
      (∑ i ∈ S.filter (fun i => bin i = k), w i * X^(1-2*d i)) ≤
        (C * Y^(min 1 (s*top k))) * X^(1-2*top k+1/500) := by
    have htop0 : 0 ≤ top k := le_min (by norm_num) (by positivity)
    have htop1 : top k ≤ 1/2 := min_le_left _ _
    have hloc (i : ι) (hi : i ∈ S.filter (fun i => bin i = k)) :
        d i ≤ top k ∧ top k ≤ d i + 1/1000 := by
      obtain ⟨hiS,hik⟩ := mem_filter.mp hi
      obtain ⟨hi₀,hi₁⟩ := hd i hiS
      have hFloor := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) hi₀)
      have hCeil := Nat.lt_floor_add_one (1000 * d i)
      change (bin i : ℝ) ≤ 1000*d i at hFloor
      change 1000*d i < (bin i : ℝ)+1 at hCeil
      rw [hik] at hFloor hCeil
      exact ⟨le_min hi₁ (by linarith only [hCeil]),
        (min_le_right (1/2 : ℝ) _).trans (by linarith only [hFloor])⟩
    have hSub : S.filter (fun i => bin i = k) ⊆ S.filter (fun i => d i ≤ top k) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (hloc i hi).1⟩
    calc
      _ ≤ ∑ i ∈ S.filter (fun i => bin i = k), w i * X^(1-2*top k+1/500) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [(hloc i hi).2]))
          (hw i (mem_filter.mp hi).1)
      _ = (∑ i ∈ S.filter (fun i => bin i = k), w i) * X^(1-2*top k+1/500) := by
        rw [sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hX) _)
        exact (sum_le_sum_of_subset_of_nonneg hSub (fun i hi _ => hw i (mem_filter.mp hi).1)).trans
          (hCount _ ⟨htop0,htop1⟩)
  have hX₀ := zero_lt_one.trans_le hX
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc
    _ ≤ ∑ k ∈ range 501, C * K * X^(124/125 : ℝ) := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ G * ((C * Y^(min 1 (s*top k))) * X^(1-2*top k+1/500)) :=
          mul_le_mul_of_nonneg_left (hTerm k) hG₀
        _ = (C * X^(1/500 : ℝ)) * (G * X^(1-2*top k) * Y^(min 1 (s*top k))) := by
          rw [Real.rpow_add hX₀]
          ring
        _ ≤ (C * X^(1/500 : ℝ)) * (K * X^(99/100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (capped_density_power_le hX hG₀ hY hK
            (le_min (by norm_num) (by positivity) : 0 ≤ top k) hs hc hsc hgap hG hGY)
            (mul_nonneg hC (Real.rpow_nonneg hX₀.le _))
        _ = _ := by
          rw [show (124/125 : ℝ) = 1/500 + 99/100 by norm_num, Real.rpow_add hX₀]
          ring
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem high_moment_le_of_mixed_count {ι : Type*} (S : Finset ι) (d w : ι → ℝ)
    {X G Y₁ Y₂ K C s₁ s₂ a₁ a₂ c₁ c₂ : ℝ}
    (hX : 1 ≤ X) (hG₀ : 0 ≤ G) (hY₁ : 1 ≤ Y₁) (hY₂ : 1 ≤ Y₂) (hK : 0 < K) (hC : 0 ≤ C)
    (hs₁ : 0 ≤ s₁) (hc₁ : 0 ≤ c₁) (hsc₁ : c₁*s₁ ≤ 2) (hgap₁ : a₁+1/100 ≤ c₁)
    (hs₂ : 0 ≤ s₂) (hc₂ : 0 ≤ c₂) (hsc₂ : c₂*s₂ ≤ 2) (hgap₂ : a₂+1/100 ≤ c₂)
    (hG : G ≤ K * X^(-(1/100 : ℝ))) (hGY₁ : G*Y₁ ≤ K * X^a₁) (hGY₂ : G*Y₂ ≤ K * X^a₂)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ 1/2) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hCount : ∀ b ∈ Set.Icc (0 : ℝ) (1/2), (∑ i ∈ S.filter (fun i => d i ≤ b), w i) ≤
      C * (Y₁^(min 1 (s₁*b)) + Y₂^(min 1 (s₂*b)))) :
    G * (∑ i ∈ S, w i * X^(1-2*d i)) ≤ 1002 * C * K * X^(124/125 : ℝ) := by
  classical
  let density (b : ℝ) := Y₁^(min 1 (s₁*b)) + Y₂^(min 1 (s₂*b))
  let bin (i : ι) := ⌊1000 * d i⌋₊
  let top (k : ℕ) : ℝ := min (1/2) (((k : ℝ)+1)/1000)
  have hmaps : (S : Set ι).MapsTo bin (range 501) := by
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := hd i hi
    apply mem_range.mpr
    have h := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) hi₀)
    have h50 : (bin i : ℝ) ≤ (500 : ℕ) := by
      change (bin i : ℝ) ≤ 500
      dsimp only [bin]
      linarith only [h, hi₁]
    exact Nat.lt_succ_of_le (by exact_mod_cast h50)
  have hTerm (k : ℕ) :
      (∑ i ∈ S.filter (fun i => bin i = k), w i * X^(1-2*d i)) ≤
        (C * density (top k)) * X^(1-2*top k+1/500) := by
    have htop0 : 0 ≤ top k := le_min (by norm_num) (by positivity)
    have htop1 : top k ≤ 1/2 := min_le_left _ _
    have hloc (i : ι) (hi : i ∈ S.filter (fun i => bin i = k)) :
        d i ≤ top k ∧ top k ≤ d i + 1/1000 := by
      obtain ⟨hiS,hik⟩ := mem_filter.mp hi
      obtain ⟨hi₀,hi₁⟩ := hd i hiS
      have hFloor := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) hi₀)
      have hCeil := Nat.lt_floor_add_one (1000 * d i)
      change (bin i : ℝ) ≤ 1000*d i at hFloor
      change 1000*d i < (bin i : ℝ)+1 at hCeil
      rw [hik] at hFloor hCeil
      exact ⟨le_min hi₁ (by linarith only [hCeil]),
        (min_le_right (1/2 : ℝ) _).trans (by linarith only [hFloor])⟩
    have hSub : S.filter (fun i => bin i = k) ⊆ S.filter (fun i => d i ≤ top k) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (hloc i hi).1⟩
    calc
      _ ≤ ∑ i ∈ S.filter (fun i => bin i = k), w i * X^(1-2*top k+1/500) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [(hloc i hi).2]))
          (hw i (mem_filter.mp hi).1)
      _ = (∑ i ∈ S.filter (fun i => bin i = k), w i) * X^(1-2*top k+1/500) := by
        rw [sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hX) _)
        exact (sum_le_sum_of_subset_of_nonneg hSub (fun i hi _ => hw i (mem_filter.mp hi).1)).trans
          (hCount _ ⟨htop0,htop1⟩)
  have hX₀ := zero_lt_one.trans_le hX
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc
    _ ≤ ∑ _k ∈ range 501, 2 * C * K * X^(124/125 : ℝ) := by
      apply sum_le_sum
      intro k _
      have htop : 0 ≤ top k := le_min (by norm_num) (by positivity)
      have h₁ := capped_density_power_le hX hG₀ hY₁ hK htop hs₁ hc₁ hsc₁ hgap₁ hG hGY₁
      have h₂ := capped_density_power_le hX hG₀ hY₂ hK htop hs₂ hc₂ hsc₂ hgap₂ hG hGY₂
      calc
        _ ≤ G * ((C * density (top k)) * X^(1-2*top k+1/500)) :=
          mul_le_mul_of_nonneg_left (hTerm k) hG₀
        _ = (C * X^(1/500 : ℝ)) *
            (G * X^(1-2*top k) * Y₁^(min 1 (s₁*top k)) +
              G * X^(1-2*top k) * Y₂^(min 1 (s₂*top k))) := by
          rw [Real.rpow_add hX₀]
          dsimp only [density]
          ring
        _ ≤ (C * X^(1/500 : ℝ)) * (K * X^(99/100 : ℝ) + K * X^(99/100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
            (mul_nonneg hC (Real.rpow_nonneg hX₀.le _))
        _ = _ := by
          rw [show (124/125 : ℝ) = 1/500 + 99/100 by norm_num, Real.rpow_add hX₀]
          ring
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end PacketWideHighMoment

namespace PacketWideCanonicalHigh

open MeasureTheory
open scoped Interval

def blockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  ∑ z ∈ blockZerosOn χ p keep, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z

theorem continuous_block_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (z : ℂ) :
    Continuous (fun β : ℝ => transform a b β z) := by
  let f (β x : ℝ) := (taper a b x : ℂ) * phase β x *
    Complex.exp ((z-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hf : Continuous f.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((z-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), f β x) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(z-1) = Complex.exp ((z-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [f,density,hmax,hcp]
  ring

theorem continuous_blockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (ha : 1 ≤ p.1) (hab : p.1+1 ≤ p.2) (keep : ℕ → ℂ → Prop) :
    Continuous (blockTermOn χ p keep) := by
  have haR : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have habR : (p.1 : ℝ)+1 ≤ p.2 := by exact_mod_cast hab
  change Continuous (fun β => blockTermOn χ p keep β)
  unfold blockTermOn
  exact continuous_finsetSum _ (fun ρ _ => ((continuous_block_transform haR habR ρ).comp
    (by fun_prop : Continuous (fun β : ℝ => 2 * Real.pi * β))).const_mul _)

def radius (P n q : ℕ) : ℝ := (P : ℝ) / ((q : ℝ) * (n : ℝ))

def bandEnergy (f : ℝ → ℂ) (R : ℝ) : ℝ := ∫ β in (-R)..R, ‖f β‖^2

def blockProfile (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (r : ℕ)
    (ψ : DirichletCharacter ℂ r) : ℝ → ℂ :=
  if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    blockTermOn ψ p keep

def primitiveBlockBudget (n : ℕ) (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  ∑ r ∈ Icc 1 (cutoff n), ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive), bandEnergy (blockProfile p keep r ψ) (radius (cutoff n) n r)

private theorem transform_norm_le_ordinate {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) {β : ℝ}
    (hβ : |β| ≤ (P : ℝ) / ((χ.conductor : ℝ) * n))
    {z : ℂ} (hz : z ∈ blockZerosOn χ p (high n P)) (hγ : 0 < |z.im|) :
    ‖transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z‖ ≤
      20 * (n : ℝ)^z.re / |z.im| := by
  obtain ⟨ha,hab,hb,hpn⟩ := prefixBlocks_valid hp
  have hℓn : p.1 ≤ n := by omega
  have hℓn' : (p.1 : ℝ) ≤ n := by exact_mod_cast hℓn
  have hℓ : 0 < (p.1 : ℝ) := by exact_mod_cast ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have ha' : (p.1 : ℝ) + 1 ≤ p.2 := by exact_mod_cast hab
  have hb' : (p.2 : ℝ) + 1 ≤ 2 * p.1 := by exact_mod_cast hb
  have hmem := (mem_blockZerosOn χ p (high n P) z).mp hz
  have hhigh : shortHeight n P χ.conductor ≤ |z.im| := hmem.2.2.2
  have hre : 0 ≤ z.re := (by norm_num : (0 : ℝ) ≤ 1/2).trans hmem.1.le
  have hre' := blockZerosOn_re_le_one χ p (high n P) z hz
  have hβn : |β| * (n : ℝ) ≤ (P : ℝ) / (χ.conductor : ℝ) := by
    apply (le_div_iff₀ hr).mpr
    have hc := (le_div_iff₀ (mul_pos hr (zero_lt_one.trans_le hn'))).mp hβ
    nlinarith only [hc]
  have hβℓ : |β| * (p.1 : ℝ) ≤ (P : ℝ) / (χ.conductor : ℝ) :=
    (mul_le_mul_of_nonneg_left hℓn' (abs_nonneg β)).trans hβn
  have hbase : 1 ≤ (n : ℝ)^(1/100 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  have hangle : 4 * |2 * Real.pi * β| * (p.1 : ℝ) ≤ |z.im| := calc
    _ = (8 * Real.pi) * (|β| * (p.1 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      ring
    _ ≤ (8 * Real.pi) * ((P : ℝ) / (χ.conductor : ℝ)) :=
      mul_le_mul_of_nonneg_left hβℓ (by positivity)
    _ ≤ 32 * ((P : ℝ) / (χ.conductor : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
    _ ≤ shortHeight n P χ.conductor := by
      unfold shortHeight
      calc
        _ ≤ (n : ℝ)^(1/100 : ℝ) * (32 * ((P : ℝ) / (χ.conductor : ℝ))) :=
          le_mul_of_one_le_left (by positivity) hbase
        _ = _ := by ring
    _ ≤ _ := hhigh
  have hZ := (norm_window_modes hℓ le_rfl ha' hb' (2*Real.pi*β) z hre hre').2.2 hγ hangle
  calc
    _ ≤ 20 * (p.1 : ℝ)^z.re / |z.im| := hZ
    _ ≤ 20 * (n : ℝ)^z.re / |z.im| :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hℓ.le hℓn' hre) (by norm_num))
        (abs_nonneg _)

/- The harmonic ordinate count over one character's canonical high zeros. -/
def heightOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (n P : ℕ) : ℝ :=
  ∑ z ∈ blockZerosOn χ p (high n P),
    (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im|

/- The ordinate-weighted spectral moment over the same zeros. -/
def heightMoment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (n P : ℕ) : ℝ :=
  ∑ z ∈ blockZerosOn χ p (high n P),
    (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| * (n : ℝ)^(2*z.re-1)

theorem heightMoment_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (n P : ℕ) : 0 ≤ heightMoment χ p n P := by
  unfold heightMoment
  exact sum_nonneg fun z _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem heightMoment_le_global {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) :
    heightMoment χ p n P ≤ heightMoment χ (n,n) n P := by
  unfold heightMoment
  exact sum_le_sum_of_subset_of_nonneg (blockZerosOn_subset_global χ hn hp _)
    (fun z _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem block_high_norm_sq_le {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) (hP : 0 < P) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) {β : ℝ}
    (hβ : |β| ≤ (P : ℝ) / ((χ.conductor : ℝ) * n)) :
    ‖blockTermOn χ p (high n P) β‖^2 ≤
      (400 * (n : ℝ)) * heightOrder χ p n P * heightMoment χ p n P := by
  let S := blockZerosOn χ p (high n P)
  let order (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL χ) z
  let mode (z : ℂ) : ℂ := (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z
  let weight (z : ℂ) := order z / |z.im|
  let moment (z : ℂ) := weight z * (n : ℝ)^(2*z.re-1)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hheight : 0 < shortHeight n P χ.conductor := by unfold shortHeight; positivity
  have horder (z : ℂ) : 0 ≤ order z := Nat.cast_nonneg _
  have hw (z : ℂ) : 0 ≤ weight z := div_nonneg (horder z) (abs_nonneg _)
  have hm (z : ℂ) : 0 ≤ moment z :=
    mul_nonneg (hw z) (Real.rpow_nonneg hn'.le _)
  have hsingle (z : ℂ) (hz : z ∈ S) : ‖mode z‖^2 ≤ weight z * (400 * (n : ℝ) * moment z) := by
    have hγ := hheight.trans_le ((mem_blockZerosOn χ p (high n P) z).mp hz).2.2.2
    have hbound := transform_norm_le_ordinate χ hn hp hβ hz hγ
    have hpw : ((n : ℝ)^z.re)^2 = (n : ℝ) * (n : ℝ)^(2*z.re-1) := by
      rw [← Real.rpow_mul_natCast hn'.le]
      calc
        _ = (n : ℝ)^(1+(2*z.re-1)) := by congr 1; norm_num <;> ring
        _ = _ := by rw [Real.rpow_add hn', Real.rpow_one]
    change ‖(analyticOrderNatAt (regularizedL χ) z : ℂ) *
      transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z‖^2 ≤ _
    rw [norm_mul, Complex.norm_natCast]
    change (order z * ‖transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z‖)^2 ≤ _
    calc
      _ ≤ (order z * (20 * (n : ℝ)^z.re / |z.im|))^2 :=
        pow_le_pow_left₀ (mul_nonneg (horder z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hbound (horder z)) 2
      _ = _ := by
        simp only [moment, weight, mul_pow, div_pow, hpw]
        field_simp [hγ.ne'] <;> ring
  change ‖∑ z ∈ S, mode z‖^2 ≤ 400 * (n : ℝ) *
    (∑ z ∈ S, weight z) * (∑ z ∈ S, moment z)
  calc
    _ ≤ (∑ z ∈ S, ‖mode z‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ z ∈ S, weight z) * ∑ z ∈ S, 400 * (n : ℝ) * moment z :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun z _ => hw z) (fun z _ => by
        exact mul_nonneg (by positivity) (hm z)) hsingle
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem block_high_integral_le {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) (hP : 0 < P) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) :
    (∫ β in (-((P : ℝ) / ((χ.conductor : ℝ) * n)))..
          ((P : ℝ) / ((χ.conductor : ℝ) * n)),
        ‖blockTermOn χ p (high n P) β‖^2) ≤
      (800 * (P : ℝ) / (χ.conductor : ℝ)) * heightOrder χ p n P * heightMoment χ p n P := by
  let radius := (P : ℝ) / ((χ.conductor : ℝ) * n)
  let budget := 400 * (n : ℝ) * heightOrder χ p n P * heightMoment χ p n P
  have hr : 0 < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnonneg : 0 ≤ radius := by dsimp [radius]; positivity
  obtain ⟨ha, hab, _, _⟩ := prefixBlocks_valid hp
  have hc := continuous_blockTermOn χ p ha hab (high n P)
  change (∫ β in (-radius)..radius, ‖blockTermOn χ p (high n P) β‖^2) ≤ _
  calc
    _ ≤ ∫ _ in (-radius)..radius, budget := by
      apply intervalIntegral.integral_mono_on (neg_le_self hnonneg)
        ((hc.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      intro β hβ
      exact block_high_norm_sq_le χ hn hP hp (abs_le.mpr hβ)
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [budget, radius]
      field_simp [hr.ne', hn'.ne'] <;> ring


private def ordinateBin (t : ℝ) : Bool × ℕ := (decide (0 ≤ t), ⌊|t|⌋₊)

private def ordinateBinCenter (p : Bool × ℕ) : ℝ := if p.1 then (p.2 : ℝ) else -(p.2 : ℝ)

private theorem ordinateBin_geometry (t : ℝ) :
    ((ordinateBin t).2 : ℝ) ≤ |t| ∧ |t-ordinateBinCenter (ordinateBin t)| ≤ 1 := by
  have h := Nat.floor_le (abs_nonneg t)
  have h' := Nat.lt_floor_add_one |t|
  refine ⟨h,?_⟩
  by_cases ht : 0 ≤ t
  · simp only [abs_of_nonneg ht] at h h'
    simp [ordinateBinCenter, ordinateBin, ht, abs_of_nonneg ht, abs_le]
    constructor <;> linarith
  · have hn := le_of_not_ge ht
    simp only [abs_of_nonpos hn] at h h'
    simp [ordinateBinCenter, ordinateBin, ht, abs_of_nonpos hn, abs_le]
    constructor <;> linarith

private theorem ordinateBinCenter_abs (p : Bool × ℕ) :
    |ordinateBinCenter p| = (p.2 : ℝ) := by
  unfold ordinateBinCenter
  split <;> simp

/- Sum reciprocal absolute ordinates, with analytic orders, using signed unit-height bins. -/
theorem harmonic_ordinate_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (B : ℝ) (hB : 1 ≤ B) (Z : Finset ℂ),
      (∀ z ∈ Z, 1/2 ≤ z.re ∧ z.re ≤ 2 ∧ 1 ≤ |z.im| ∧ |z.im| ≤ B) →
      (∑ z ∈ Z, (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im|) ≤
        C * logHeight q B * (1 + Real.log B) := by
  obtain ⟨K,hK,hSlice⟩ := unconditional_right_slice_count
  refine ⟨2*K, by positivity, ?_⟩
  intro q _ χ B hB Z hGeom
  let M := ⌊B⌋₊
  let G := (univ : Finset Bool) ×ˢ (Icc 1 M)
  let j (z : ℂ) := ordinateBin z.im
  let order (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL χ) z
  have hM : 1 ≤ M := Nat.le_floor (by simpa using hB)
  have hMb : (M : ℝ) ≤ B := Nat.floor_le (zero_le_one.trans hB)
  have hMaps (z : ℂ) (hz : z ∈ Z) : j z ∈ G := by
    apply mem_product.mpr
    refine ⟨mem_univ _, mem_Icc.mpr ⟨Nat.le_floor ?_, Nat.floor_mono (hGeom z hz).2.2.2⟩⟩
    exact_mod_cast (hGeom z hz).2.2.1
  have hper (k : Bool × ℕ) (hk : k ∈ G) :
      (∑ z ∈ Z.filter (fun z => j z = k), order z / |z.im|) ≤
        K * logHeight q B * (k.2 : ℝ)⁻¹ := by
    let Y := Z.filter (fun z => j z = k)
    obtain ⟨hk1,hkM⟩ := mem_Icc.mp (mem_product.mp hk).2
    have hk0 : (0 : ℝ) < k.2 := by exact_mod_cast hk1
    have hCenter : |ordinateBinCenter k| ≤ |B| := by
      rw [ordinateBinCenter_abs, abs_of_nonneg (zero_le_one.trans hB)]
      exact (show (k.2 : ℝ) ≤ M by exact_mod_cast hkM).trans hMb
    have hcount := hSlice q χ (ordinateBinCenter k) Y (by
      intro z hz
      obtain ⟨hzZ, hkz⟩ := mem_filter.mp hz
      obtain ⟨hrl,hru,_,_⟩ := hGeom z hzZ
      exact ⟨hrl,hru,by simpa only [j, hkz] using (ordinateBin_geometry z.im).2⟩)
    have hCount : (∑ z ∈ Y, order z) ≤ K * logHeight q B :=
      hcount.trans (mul_le_mul_of_nonneg_left (logHeight_mono_abs q hCenter) hK.le)
    calc
      _ ≤ ∑ z ∈ Y, order z * (k.2 : ℝ)⁻¹ := by
        apply sum_le_sum
        intro z hz
        obtain ⟨_, hkz⟩ := mem_filter.mp hz
        have hγ : (k.2 : ℝ) ≤ |z.im| := by
          simpa only [← hkz] using (ordinateBin_geometry z.im).1
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hk0 hγ) (Nat.cast_nonneg _)
      _ = (∑ z ∈ Y, order z) * (k.2 : ℝ)⁻¹ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (by positivity)
  have h := sum_le_sum hper
  rw [sum_fiberwise_of_maps_to hMaps] at h
  have hharm : (harmonic M : ℝ) ≤ 1+Real.log B :=
    (harmonic_le_one_add_log M).trans (by
      have hmR : (0 : ℝ) < M := by exact_mod_cast hM
      exact add_le_add (le_refl (1 : ℝ)) (Real.log_le_log hmR hMb))
  calc
    _ ≤ ∑ k ∈ G, K * logHeight q B * (k.2 : ℝ)⁻¹ := h
    _ = 2*K*logHeight q B*(harmonic M : ℝ) := by
      simp only [G, sum_product, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hharm
      (mul_nonneg (by positivity) (zero_le_one.trans (logHeight_ge_one q B)))

/- A single canonical character high-ordinate count has a logarithmic square bound. -/
theorem canonical_heightOrder_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ n → q ≤ n → 1 ≤ shortHeight n P χ.conductor →
      ∀ p ∈ prefixBlocks (n-2), heightOrder χ p n P ≤ C * (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨A,hA,hBound⟩ := harmonic_ordinate_bound
  refine ⟨340*A, by positivity, ?_⟩
  intro n P q _ χ hn hqn hshort p hp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hnR
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hT : 1 ≤ heightCut (n : ℝ) := by linarith only [heightCut_ge hnR]
  have h := hBound q χ (heightCut (n : ℝ)) hT (blockZerosOn χ p (high n P)) (by
    intro z hz
    have hz' := blockZerosOn_subset_global χ hn hp (high n P) hz
    have hgeom := (mem_blockZerosOn χ (n,n) (high n P) z).mp hz'
    have hσ := blockZerosOn_re_le_one χ (n,n) (high n P) z hz'
    exact ⟨hgeom.1.le, by linarith, hshort.trans hgeom.2.2.2, hgeom.2.1⟩)
  have hL0 : 1 ≤ 1+Real.log (n : ℝ) := by linarith only [Real.log_nonneg hnR]
  have hL : logScale (n : ℝ) ≤ 2*(1+Real.log (n : ℝ)) := by
    rw [logScale, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
    linarith only [Real.log_nonneg hnR, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ⟨h1,h2⟩ := log_window_scale hnR le_rfl hqR
  have hlog : logHeight q (heightCut (n : ℝ)) ≤ 20*(1+Real.log (n : ℝ)) := by
    unfold logBudget at h1
    linarith only [hL, h1]
  have htlog : 1+Real.log (heightCut (n : ℝ)) ≤ 17*(1+Real.log (n : ℝ)) :=
    by linarith only [hL0, hL, h2]
  calc
    _ ≤ A * logHeight q (heightCut (n : ℝ)) * (1+Real.log (heightCut (n : ℝ))) := h
    _ ≤ (A * (20*(1+Real.log (n : ℝ)))) * (17*(1+Real.log (n : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hA.le) htlog
        (by linarith only [Real.log_nonneg hT]) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
/-- Sum the high-ordinate moment of the actual primitive canonical zero tags. -/
theorem global_highMoment_le :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      (∑ i ∈ highTags n, exactWeight (cutoff n) i * order i * (n : ℝ)^(2*i.2.re-1)) ≤
        K * (1+Real.log (n : ℝ))^15 * (n : ℝ)^(124/125 : ℝ) := by
  obtain ⟨C,hC,hCount⟩ := highBin_order_le
  let F : ℝ := (1+(Real.log 2)⁻¹)*(1+16*(Real.log 2)⁻¹)
  let K : ℝ := 1002*C*12
  have hF : 0 < F := by
    unfold F
    have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨F*K, mul_pos hF hK, ?_⟩
  intro n hn
  let P := cutoff n
  let L := 1+Real.log (n : ℝ)
  let weight (i : ZeroTag P) := exactWeight P i * order i * (n : ℝ)^(2*i.2.re-1)
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : 0 < L := by dsimp only [L]; linarith only [Real.log_nonneg hnR]
  obtain ⟨hP,hPn,_⟩ := canonical_cutoff_bounds hn1
  have hmaps (i : ZeroTag P) (hi : i ∈ highTags n) : index i ∈ dyadicBins n P :=
    highTag_index_mem hn1 hi
  have hPer (k : ℕ × ℕ) :
      (∑ i ∈ (highTags n).filter (fun i => index i = k), weight i) ≤
        K*L^13*(n : ℝ)^(124/125 : ℝ) := by
    let S := (highTags n).filter (fun i => index i = k)
    change (∑ i ∈ S, weight i) ≤ _
    by_cases hS : S.Nonempty
    · obtain ⟨hG,hY₁,hY₂,hGsmall,hGY₁,hGY₂⟩ := nonempty_box_density_bases hn1 k hS
      have hD (i : ZeroTag P) (hi : i ∈ S) : 0 ≤ 1-i.2.re ∧ 1-i.2.re ≤ 1/2 := by
        have hi' : i ∈ (highTags n).filter (fun i => index i = k) := hi
        obtain ⟨_,_,hre,hre',_,_,_⟩ := highTag_geometry hn1 (mem_filter.mp hi').1
        exact ⟨by linarith only [hre'], by linarith only [hre]⟩
      have hG' : binWeight P k ≤ 12 * (n : ℝ)^(-(1/100 : ℝ)) :=
        hGsmall.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hGY₂' : binWeight P k * binHeightCap k ≤ 12 * (n : ℝ)^(2/5 : ℝ) :=
        hGY₂.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hBound := PacketWideHighMoment.high_moment_le_of_mixed_count S
        (fun i => 1-i.2.re) order (X := (n : ℝ)) (G := binWeight P k)
        (Y₁ := binDensityBase P k) (Y₂ := binHeightCap k)
        (K := 12) (C := C*L^13)
        (s₁ := 12/5 + 1/1000) (a₁ := 4/5) (c₁ := 81/100)
        (s₂ := 3) (a₂ := 2/5) (c₂ := 41/100)
        hnR hG.le hY₁ hY₂ (by norm_num) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hG' hGY₁ hGY₂' hD (fun _ _ => Nat.cast_nonneg _)
        (fun b hb => hCount n hn k hS hb)
      calc
        _ ≤ ∑ i ∈ S, binWeight P k * (order i * (n : ℝ)^(1-2*(1-i.2.re))) := by
          apply sum_le_sum
          intro i hi
          have hi' : i ∈ (highTags n).filter (fun i => index i = k) := hi
          obtain ⟨hi₀,hik⟩ := mem_filter.mp hi'
          have hWeight := highTag_exactWeight_le hn1 hi₀
          rw [hik] at hWeight
          unfold weight
          rw [mul_assoc, show 1-2*(1-i.2.re) = 2*i.2.re-1 by ring]
          exact mul_le_mul_of_nonneg_right hWeight
            (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = binWeight P k * ∑ i ∈ S, order i * (n : ℝ)^(1-2*(1-i.2.re)) :=
          (Finset.mul_sum ..).symm
        _ ≤ _ := hBound.trans_eq (by dsimp only [K]; ring)
    · rw [show S = ∅ from Finset.not_nonempty_iff_eq_empty.mp hS, sum_empty]
      positivity
  change (∑ i ∈ highTags n, weight i) ≤ F*K*L^15*(n : ℝ)^(124/125 : ℝ)
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ dyadicBins n P, K*L^13*(n : ℝ)^(124/125 : ℝ) := sum_le_sum (fun k _ => hPer k)
    _ = ((dyadicBins n P).card : ℝ)*(K*L^13*(n : ℝ)^(124/125 : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (F*L^2)*(K*L^13*(n : ℝ)^(124/125 : ℝ)) :=
      mul_le_mul_of_nonneg_right (dyadicBins_card_le hn1 hP hPn) (by positivity)
    _ = _ := by ring

/- The exact primitive high-character block budget has a power saving. -/
theorem primitive_highBudget_le_power :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (high n (cutoff n)) ≤
        K*(1+Real.log (n : ℝ))^17*(n : ℝ)^(124/125 : ℝ) := by
  obtain ⟨A,hA,hOrder⟩ := canonical_heightOrder_le
  obtain ⟨C,hC,hMoment⟩ := global_highMoment_le
  refine ⟨800*A*C, by positivity, ?_⟩
  intro n hn p hp
  let P := cutoff n
  let L := 1+Real.log (n : ℝ)
  let F := globalSelection n (high n P)
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    (P : ℝ)/((r : ℝ)*|z.im|)*(analyticOrderNatAt (regularizedL χ) z : ℝ) *
      (n : ℝ)^(2*z.re-1)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hP,hPn,_⟩ := canonical_cutoff_bounds hn1
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hP
  have hL : 0 < L := by
    dsimp [L]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn1)]
  calc
    _ ≤ (800*A*L^2) * ∑ r ∈ Icc 1 P, fiberSum (fun _ χ => χ.IsPrimitive) r F w := by
      rw [primitiveBlockBudget, mul_sum]
      apply sum_le_sum
      intro r hr
      obtain ⟨hr1,hrP⟩ := mem_Icc.mp hr
      have hr0 : r ≠ 0 := Nat.ne_of_gt (show 0 < r from hr1)
      have hrR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr1)
      letI : NeZero r := ⟨hr0⟩
      rw [fiberSum, dite_eq_right hr0, mul_sum]
      apply sum_le_sum
      intro χ hχ
      have hCon := (DirichletCharacter.isPrimitive_def χ).mp (mem_filter.mp hχ).2
      have hShort : 1 ≤ shortHeight n P χ.conductor := by
        rw [hCon]
        exact shortHeight_ge_one hn1 hr1 hrP
      have hO := hOrder n P r χ hn (hrP.trans hPn) hShort p hp
      have hTop := heightMoment_le_global χ hn hp (P := P)
      have hI := block_high_integral_le χ hn hP hp (P := P)
      rw [hCon] at hI
      have hW : (∑ z ∈ F r χ, w r χ z) =
          ((P : ℝ)/r) * heightMoment χ (n,n) n P := by
        dsimp only [F]
        rw [globalSelection, dite_eq_right hr0, heightMoment, mul_sum]
        apply sum_congr rfl
        intro z _
        unfold w
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [blockProfile, dite_eq_right hr0, hW]
      unfold bandEnergy radius
      calc
        _ ≤ (800*(P : ℝ)/r) * heightOrder χ p n P * heightMoment χ p n P := hI
        _ ≤ (800*(P : ℝ)/r) * (A*L^2) * heightMoment χ (n,n) n P :=
          mul_le_mul (mul_le_mul_of_nonneg_left hO (by positivity)) hTop
            (heightMoment_nonneg χ p n P) (by positivity)
        _ = _ := by ring
    _ = (800*A*L^2) * ∑ i ∈ highTags n,
        exactWeight P i * order i * (n : ℝ)^(2*i.2.re-1) := by
      rw [← selected_sum_eq P F w]
      rfl
    _ ≤ (800*A*L^2) * (C*L^15*(n : ℝ)^(124/125 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hMoment n hn) (by positivity)
    _ = _ := by ring

theorem primitive_highBudget_eventually_le :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (high n (cutoff n)) ≤
        K * (n : ℝ)/(1+Real.log (n : ℝ))^7 := by
  obtain ⟨K,hK,hPower⟩ := primitive_highBudget_le_power
  refine ⟨K,hK,?_⟩
  have hLittle := (isLittleO_log_rpow_rpow_atTop (24 : ℝ)
    (show (0 : ℝ) < 1/125 by norm_num)).bound (show 0 < (2 : ℝ)⁻¹^24 by positivity)
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hT.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hT.eventually hLittle] with n hn hLog hLittle
  intro p hp
  let x : ℝ := n
  let L := 1+Real.log x
  have hx : 0 < x := by
    dsimp only [x]
    exact_mod_cast (show 0 < n by omega)
  have hL : 0 < L := by dsimp [L]; linarith only [hLog]
  have hs : Real.log x^24 ≤ (2 : ℝ)⁻¹^24*x^(1/125 : ℝ) := by
    change ‖(Real.log x)^(24 : ℝ)‖ ≤ (2 : ℝ)⁻¹^24*‖x^(1/125 : ℝ)‖ at hLittle
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hLog) 24),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hLittle
  have hSaving : L^24 ≤ x^(1/125 : ℝ) := calc
    _ ≤ (2 * Real.log x)^24 :=
      pow_le_pow_left₀ hL.le (by dsimp [L]; linarith only [hLog]) _
    _ ≤ (2 : ℝ)^24 * ((2 : ℝ)⁻¹^24*x^(1/125 : ℝ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  change _ ≤ K*x/L^7
  apply (le_div_iff₀ (pow_pos hL 7)).mpr
  calc
    _ ≤ (K*L^17*x^(124/125 : ℝ))*L^7 :=
      mul_le_mul_of_nonneg_right (hPower n hn p hp) (by positivity)
    _ = (K*x^(124/125 : ℝ))*L^24 := by rw [show 24 = 17+7 by decide, pow_add]; ring
    _ ≤ (K*x^(124/125 : ℝ))*x^(1/125 : ℝ) :=
      mul_le_mul_of_nonneg_left hSaving (by positivity)
    _ = K*x := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num [Real.rpow_one]

end PacketWideCanonicalHigh

/- The Plancherel and Gaussian block argument is inherited from the verified packet residual. -/

namespace PacketWideWindowPlancherel

open Complex MeasureTheory FourierTransform Set
open scoped SchwartzMap FourierTransform ContDiff ComplexInnerProductSpace

-- The ordinary Fourier integral and the L² transform agree by smooth testing.
-- This argument is adapted from ShortProgressionsMeanTheta.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a1e65c48/lean/Conjectures/Goldbach/ShortProgressionsMeanTheta.lean

private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h

end PacketWideWindowPlancherel

namespace PacketWideGaussianGram

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

-- The finite inverse-square row estimate and symmetric-kernel inequality
-- follow GoldbachZeroStrip in BinaryShiftExceptionUnion.

private theorem inverse_square_sum_le (J : Finset ℕ) :
    (∑ k ∈ J, (1 : ℝ) / (1 + (k : ℝ)^2)) ≤ 4 := by
  have htel (n : ℕ) :
      (∑ k ∈ range n, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2))) =
        1 - 1 / ((n : ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [sum_range_succ, h]
      push_cast
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      have he : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [he]
      field_simp
      ring
  let N := J.sup id + 1
  have hsubset : J ⊆ range N := by
    intro k hk
    have hle : k ≤ J.sup id := Finset.le_sup (f := id) hk
    exact mem_range.mpr (Nat.lt_succ_of_le hle)
  have hpos (k : ℕ) : (0 : ℝ) ≤ 1 / (((k : ℝ)+1)*((k : ℝ)+2)) := by positivity
  calc
    _ ≤ ∑ k ∈ J, 4 * ((1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2))) := by
      apply sum_le_sum
      intro k hk
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]
    _ = 4 * ∑ k ∈ J, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2)) := by rw [mul_sum]
    _ ≤ 4 * ∑ k ∈ range N, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hpos k)) (by norm_num)
    _ ≤ _ := by rw [htel]; nlinarith [show (0 : ℝ) ≤ 1 / ((N : ℝ)+1) by positivity]

/- A unit-window count controls the row sum of a quadratically decaying kernel. -/
theorem inverse_square_row_le {ι : Type*} (S : Finset ι) (height : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hunit : ∀ y : ℝ, ((S.filter (fun i => y ≤ height i ∧ height i ≤ y + 1)).card : ℝ) ≤ B)
    (a : ℝ) :
    (∑ j ∈ S, (1 : ℝ) / (1 + (height j - a)^2)) ≤ 8*B := by
  classical
  let bucket (j : ι) : ℕ := ⌊|height j - a|⌋₊
  let I := S.image bucket
  have hmaps : (S : Set ι).MapsTo bucket I := by
    intro j hj
    exact mem_image_of_mem _ hj
  have hbucket (j : ι) : (bucket j : ℝ) ≤ |height j - a| ∧
      |height j - a| < (bucket j : ℝ) + 1 :=
    ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hcard (k : ℕ) : ((S.filter (fun j => bucket j = k)).card : ℝ) ≤ 2*B := by
    let l := S.filter (fun j => a - k - 1 ≤ height j ∧ height j ≤ a - k - 1 + 1)
    let r := S.filter (fun j => a + k ≤ height j ∧ height j ≤ a + k + 1)
    have hsub : S.filter (fun j => bucket j = k) ⊆ l ∪ r := by
      intro j hj
      obtain ⟨hjs, he⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := hbucket j
      rw [he] at hlo hhi
      apply mem_union.mpr
      by_cases h : a ≤ height j
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
        exact Or.inr (mem_filter.mpr ⟨hjs, by constructor <;> linarith⟩)
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hlo hhi
        exact Or.inl (mem_filter.mpr ⟨hjs, by constructor <;> linarith⟩)
    have hl : (l.card : ℝ) ≤ B := hunit (a-k-1)
    have hr : (r.card : ℝ) ≤ B := hunit (a+k)
    have hsum : ((S.filter (fun j => bucket j = k)).card : ℝ) ≤ (l.card : ℝ) + r.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le l r)
    linarith
  calc
    _ = ∑ k ∈ I, ∑ j ∈ S.filter (fun j => bucket j = k),
        (1 : ℝ) / (1 + (height j - a)^2) := (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ I, (2*B) * ((1 : ℝ) / (1 + (k : ℝ)^2)) := by
      apply sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ _j ∈ S.filter (fun j => bucket j = k), (1 : ℝ) / (1 + (k : ℝ)^2) := by
          apply sum_le_sum
          intro j hj
          have he := (mem_filter.mp hj).2
          have hb := (hbucket j).1
          rw [he] at hb
          have hp : (k : ℝ) ^ 2 ≤ (height j - a)^2 := by
            simpa only [sq_abs] using (sq_le_sq' (by linarith [abs_nonneg (height j - a)] : -|height j - a| ≤ (k : ℝ)) hb)
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = ((S.filter (fun j => bucket j = k)).card : ℝ) *
            ((1 : ℝ) / (1 + (k : ℝ)^2)) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard k) (by positivity)
    _ = (2*B) * ∑ k ∈ I, (1 : ℝ) / (1+(k : ℝ)^2) := by rw [mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (inverse_square_sum_le I) (show 0 ≤ 2*B by positivity)
      nlinarith


private theorem kernel_amplitude_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) (k : ι → ι → ℝ)
    (hk : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ k i j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, k i j = k j i) :
    (∑ i ∈ S, ∑ j ∈ S, k i j * (a i * a j)) ≤
      ∑ i ∈ S, (∑ j ∈ S, k i j) * (a i)^2 := by
  have hswap : (∑ i ∈ S, ∑ j ∈ S, k i j * (a j)^2) =
      ∑ i ∈ S, ∑ j ∈ S, k i j * (a i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (k i j * (a i)^2 + k i j * (a j)^2) / 2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have h := mul_nonneg (hk i hi j hj) (sq_nonneg (a i - a j))
      linarith only [show 0 ≤ k i j * (a i)^2 + k i j * (a j)^2 -
        2 * (k i j * (a i * a j)) from by convert h using 1; ring]
    _ = _ := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [hswap]
      simp only [← sum_mul]
      ring


noncomputable def logMode (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((z - ((1/2:ℝ):ℂ)) * (y:ℂ))

noncomputable def logModeSum {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (y : ℝ) : ℂ :=
  ∑ j ∈ S, c j * logMode (z j) y

noncomputable def gaussianLogEnergy {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (y : ℝ) : ℝ :=
  Real.exp (-y^2) * ‖logModeSum S z c y‖^2

noncomputable def gaussianGramConstant : ℝ :=
  4 * ‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4)

theorem gaussianGramConstant_nonneg : 0 ≤ gaussianGramConstant := by
  unfold gaussianGramConstant
  positivity

private noncomputable def gaussianPair (w : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(y:ℂ)^2 + w*(y:ℂ))

private theorem integrable_gaussianPair (w : ℂ) : Integrable (gaussianPair w) := by
  change Integrable (fun y : ℝ => Complex.exp (-(y:ℂ)^2 + w*(y:ℂ)))
  simpa only [neg_one_mul, add_zero] using
    (integrable_cexp_quadratic' (b := (-1:ℂ)) (by norm_num) w 0)

private theorem integral_gaussianPair (w : ℂ) :
    (∫ y, gaussianPair w y) =
      ((Real.pi:ℝ):ℂ) ^ (1/2:ℂ) * Complex.exp (w^2/4) := by
  have h := integral_cexp_quadratic (b := (-1:ℂ)) (by norm_num) w 0
  simp only [gaussianPair, neg_one_mul, add_zero, neg_neg, div_one, zero_sub] at h ⊢
  convert h using 2 <;> ring

private theorem gaussianPair_norm_le (w : ℂ) (hw : |w.re| ≤ 1) :
    ‖∫ y, gaussianPair w y‖ ≤ gaussianGramConstant/(1+w.im^2) := by
  rw [integral_gaussianPair, norm_mul, Complex.norm_exp]
  have hnorm : (w^2 / 4).re = (w.re^2-w.im^2)/4 := by
    have he : w^2/(4:ℂ) = w^2/((4:ℝ):ℂ) := by norm_cast
    rw [he, Complex.div_ofReal_re, pow_two w, Complex.mul_re, ← pow_two, ← pow_two]
  have hre : w.re^2 ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hw
    simpa only [one_pow] using (sq_le_sq' hlo hhi)
  have hExp : Real.exp (-(w.im^2/4)) ≤ 4/(1+w.im^2) := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2
    have h := Real.add_one_le_exp (w.im^2/4)
    linarith only [h]
  rw [hnorm]
  calc
    _ ≤ ‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4-w.im^2/4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hre])) (norm_nonneg _)
    _ = (‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4)) *
          Real.exp (-(w.im^2/4)) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    _ ≤ (‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4)) * (4/(1+w.im^2)) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by unfold gaussianGramConstant; ring

private noncomputable def gaussianGramEntry {ι : Type*} (z c : ι → ℂ) (i j : ι) (y : ℝ) : ℂ :=
  conj (c i) * c j * gaussianPair (conj (z i)+z j-1) y

private theorem gaussianLogEnergy_expand {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (y : ℝ) :
    (gaussianLogEnergy S z c y:ℂ) = ∑ i ∈ S, ∑ j ∈ S, gaussianGramEntry z c i j y := by
  unfold gaussianLogEnergy
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    mul_comm (logModeSum S z c y) (conj (logModeSum S z c y))]
  unfold logModeSum
  rw [map_sum, sum_mul_sum]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [gaussianGramEntry, logMode, gaussianPair, map_mul, ← Complex.exp_conj, map_sub,
    Complex.conj_ofReal, Complex.ofReal_exp]
  calc
    _ = (conj (c i)*c j) *
        (Complex.exp (((-y^2:ℝ):ℂ)) *
          Complex.exp ((conj (z i)-((1/2:ℝ):ℂ))*(y:ℂ)) *
          Complex.exp ((z j-((1/2:ℝ):ℂ))*(y:ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      apply congrArg (fun t : ℂ => (conj (c i)*c j) * Complex.exp t)
      push_cast
      ring

private theorem gaussianGramEntry_integrable {ι : Type*} (z c : ι → ℂ) (i j : ι) :
    Integrable (gaussianGramEntry z c i j) :=
  (integrable_gaussianPair (conj (z i)+z j-1)).const_mul _

theorem gaussianLogEnergy_integrable {ι : Type*} (S : Finset ι) (z c : ι → ℂ) :
    Integrable (gaussianLogEnergy S z c) := by
  have hi : Integrable (fun y : ℝ => ∑ i ∈ S, ∑ j ∈ S, gaussianGramEntry z c i j y) :=
    integrable_finsetSum S fun i _ =>
      integrable_finsetSum S fun j _ => gaussianGramEntry_integrable z c i j
  have hC : Integrable (fun y : ℝ => (gaussianLogEnergy S z c y:ℂ)) := by
    simpa only [gaussianLogEnergy_expand] using hi
  exact hC.re

private theorem gaussianGramEntry_integral_norm_le {ι : Type*} (S : Finset ι)
    (z c : ι → ℂ) (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
    ‖∫ y, gaussianGramEntry z c i j y‖ ≤
      (gaussianGramConstant/(1+((z j).im-(z i).im)^2)) * (‖c i‖*‖c j‖) := by
  let w := conj (z i)+z j-1
  have hw : |w.re| ≤ 1 := by
    dsimp only [w]
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re]
    exact abs_le.mpr ⟨by linarith only [(hRe i hi).1,(hRe j hj).1],
      by linarith only [(hRe i hi).2,(hRe j hj).2]⟩
  have hwi : w.im = (z j).im-(z i).im := by
    change (conj (z i)+z j-1).im = _
    simp only [Complex.sub_im, Complex.add_im, Complex.conj_im, Complex.one_im]
    ring
  unfold gaussianGramEntry
  rw [MeasureTheory.integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left
    (by simpa only [hwi] using gaussianPair_norm_le w hw)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm ..)

theorem gaussian_log_mode_energy_le {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (hUnit : ∀ t : ℝ, ((S.filter (fun j => t ≤ (z j).im ∧ (z j).im ≤ t+1)).card:ℝ) ≤ B) :
    (∫ y, gaussianLogEnergy S z c y) ≤ (gaussianGramConstant*(8*B)) * ∑ j ∈ S, ‖c j‖^2 := by
  let k (i j : ι) := gaussianGramConstant/(1+((z j).im-(z i).im)^2)
  have hrow (i : ι) : (∑ j ∈ S, k i j) ≤ gaussianGramConstant*(8*B) := by
    calc
      _ = gaussianGramConstant * (∑ j ∈ S, 1/(1+((z j).im-(z i).im)^2)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        exact div_eq_mul_one_div _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_square_row_le S (fun j => (z j).im)
        hB hUnit (z i).im) gaussianGramConstant_nonneg
  have hpair :
      Complex.ofReal (∫ y, gaussianLogEnergy S z c y) =
        ∑ i ∈ S, ∑ j ∈ S, ∫ y, gaussianGramEntry z c i j y := by
    rw [← integral_complex_ofReal]
    simp_rw [gaussianLogEnergy_expand]
    rw [integral_finsetSum S (fun i _ =>
      integrable_finsetSum S (fun j _ => gaussianGramEntry_integrable z c i j))]
    exact sum_congr rfl fun i _ =>
      integral_finsetSum S (fun j _ => gaussianGramEntry_integrable z c i j)
  have hre : (∫ y, gaussianLogEnergy S z c y) =
      ∑ i ∈ S, ∑ j ∈ S, (∫ y, gaussianGramEntry z c i j y).re := by
    have he := congrArg Complex.re hpair
    simpa only [Complex.ofReal_re, Complex.re_sum] using he
  calc
    _ = _ := hre
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, k i j * (‖c i‖*‖c j‖) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact (Complex.re_le_norm _).trans (gaussianGramEntry_integral_norm_le S z c hRe i j hi hj)
    _ ≤ ∑ i ∈ S, (∑ j ∈ S, k i j) * ‖c i‖^2 :=
      kernel_amplitude_le S (fun i => ‖c i‖) k
        (fun i _ j _ => div_nonneg gaussianGramConstant_nonneg (by positivity))
        (fun i _ j _ => by dsimp only [k]; congr 2; ring)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
end PacketWideGaussianGram

namespace PacketWideGaussianGram

open Complex Finset MeasureTheory FourierTransform Set GoldbachTwistedMellin
open scoped BigOperators FourierTransform

noncomputable section

def taperedModeSum {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (a b t : ℝ) : ℂ :=
  ∑ j ∈ S, c j * transform a b (2 * Real.pi * t) (z j)

private def taperedSpatialSum {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    (a b x : ℝ) : ℂ :=
  (taper a b x : ℂ) * ∑ j ∈ S, c j * (x : ℂ) ^ (z j - 1)

private theorem taperedSpatialSum_continuousOn {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (taperedSpatialSum S z c a b) (Icc a (b+1)) := by
  unfold taperedSpatialSum
  apply ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousOn).mul
  refine continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ?_)
  intro x hx
  exact (differentiableAt_id.ofReal_cpow_const (z j - 1)
    (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt

private theorem taperedSpatialSum_eq_zero {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b x : ℝ} (hx : x ∉ Ioc a (b+1)) :
    taperedSpatialSum S z c a b x = 0 := by
  rcases le_or_gt x a with hl | hl
  · simp [taperedSpatialSum, taper_left hl]
  · have hr : b+1 ≤ x := le_of_not_ge fun h => hx ⟨hl,h⟩
    simp [taperedSpatialSum, taper_right hr]

private theorem taperedSpatialSum_fourier {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (t : ℝ) :
    taperedModeSum S z c a b t = 𝓕 (taperedSpatialSum S z c a b) (-t) := by
  let mode (j : ι) (x : ℝ) := (taper a b x : ℂ) * density (2*Real.pi*t) (z j) x
  have hInt (j : ι) : IntegrableOn (mode j) (Ioc a (b+1)) := by
    have hc : ContinuousOn (mode j) (Icc a (b+1)) := by
      apply ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousOn).mul
      intro x hx
      exact (continuousAt_density (2*Real.pi*t) (z j) (ha.trans_le hx.1)).continuousWithinAt
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ = ∑ j ∈ S, c j * ∫ x in Ioc a (b+1), mode j x := by
      simp only [taperedModeSum, transform_eq_taper_integral ha hab,
        intervalIntegral.integral_of_le (show a ≤ b+1 by linarith), mode]
    _ = ∫ x in Ioc a (b+1), ∑ j ∈ S, c j * mode j x := by
      rw [integral_finsetSum S (fun j _ => (hInt j).const_mul (c j))]
      simp only [integral_const_mul]
    _ = _ := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Ioc a (b+1)
      · rw [Set.indicator_of_mem hx, smul_eq_mul]
        have hPhase : -2 * Real.pi * x * -t = (2*Real.pi*t)*x := by ring
        simp only [mode, density, phase, taperedSpatialSum, hPhase]
        simp only [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      · rw [Set.indicator_of_notMem hx, taperedSpatialSum_eq_zero S z c hx, smul_zero]

private theorem taperedSpatialSum_integrable {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b : ℝ} (ha : 0 < a) :
    Integrable (taperedSpatialSum S z c a b) ∧
      MemLp (taperedSpatialSum S z c a b) 2 := by
  let F := taperedSpatialSum S z c a b
  have hCut : (Ioc a (b+1)).indicator F = F := by
    funext x
    by_cases hx : x ∈ Ioc a (b+1)
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      exact (taperedSpatialSum_eq_zero S z c hx).symm
  have hCutSq : (Ioc a (b+1)).indicator (fun x => ‖F x‖^2) = (fun x => ‖F x‖^2) := by
    funext x
    by_cases hx : x ∈ Ioc a (b+1)
    · exact Set.indicator_of_mem hx _
    · simp only [Set.indicator_of_notMem hx, F, taperedSpatialSum_eq_zero S z c hx, norm_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hF : Integrable F :=
    hCut ▸ (integrable_indicator_iff measurableSet_Ioc).2
      ((taperedSpatialSum_continuousOn S z c ha).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  exact ⟨hF, (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    (hCutSq ▸ (integrable_indicator_iff measurableSet_Ioc).2
      (((taperedSpatialSum_continuousOn S z c ha).norm.pow 2).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self))⟩

private theorem exp_half_mul_cpow (z : ℂ) (v : ℝ) :
    (Real.exp (v/2) : ℂ) * (Real.exp v : ℂ)^(z-1) = logMode z v := by
  have hv := Real.exp_pos v
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv.ne'), ← Complex.ofReal_log hv.le,
    Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add, logMode]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem logMode_add (z : ℂ) (u v : ℝ) :
    logMode z (u+v) = logMode z v * logMode z u := by
  simp only [logMode, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem logMode_norm_sq (z : ℂ) {X : ℝ} (hX : 0 < X) :
    ‖logMode z (Real.log X)‖^2 = X^(2*z.re-1) := by
  rw [logMode, Complex.norm_exp, pow_two, ← Real.exp_add, Real.rpow_def_of_pos hX]
  apply congrArg Real.exp
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private theorem taperedSpatialSum_log_energy {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {X a b : ℝ} (hX : 0 < X) (ha : X ≤ a) (hb : b+1 ≤ 2*X) :
    (∫ x, ‖taperedSpatialSum S z c a b x‖^2) ≤
      Real.exp 1 * ∫ u, gaussianLogEnergy S z (fun j => c j * logMode (z j) (Real.log X)) u := by
  let F := taperedSpatialSum S z c a b
  let H (v : ℝ) := Real.exp v * ‖F (Real.exp v)‖^2
  let d (j : ι) := c j * logMode (z j) (Real.log X)
  have hLog :
      (∫ x, ‖F x‖^2) = ∫ u, H (u+Real.log X) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0:ℝ))
      (fun x hx => by
        have hxa : x ≤ a := (le_of_not_gt hx).trans (hX.le.trans ha)
        simp [F, taperedSpatialSum, taper_left hxa])]
    rw [← integral_comp_exp]
    simp only [smul_eq_mul]
    exact (integral_add_right_eq_self H (Real.log X)).symm
  have hShape (u : ℝ) :
      H (u+Real.log X) =
        (taper a b (Real.exp (u+Real.log X)))^2 * ‖logModeSum S z d u‖^2 := by
    let v := u+Real.log X
    have hF : (Real.exp (v/2) : ℂ) * F (Real.exp v) =
        (taper a b (Real.exp v) : ℂ) * logModeSum S z d u := by
      unfold F taperedSpatialSum logModeSum
      rw [mul_left_comm (Real.exp (v/2) : ℂ), Finset.mul_sum]
      apply congrArg (fun w : ℂ => (taper a b (Real.exp v) : ℂ) * w)
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm _ (c j), exp_half_mul_cpow, show v = u+Real.log X by rfl, logMode_add]
      unfold d
      ring
    have he : (Real.exp (v/2))^2 = Real.exp v := by
      rw [pow_two, ← Real.exp_add]
      apply congrArg Real.exp
      ring
    have ht : 0 ≤ taper a b (Real.exp v) := le_max_left _ _
    have h := congrArg (fun w : ℂ => ‖w‖^2) hF
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg ht, mul_pow, he] at h
    exact h
  have hMajor (u : ℝ) : H (u+Real.log X) ≤ Real.exp 1 * gaussianLogEnergy S z d u := by
    rw [hShape, gaussianLogEnergy, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases le_or_gt (Real.exp (u+Real.log X)) a with hl | hl
    · rw [taper_left hl, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    rcases le_or_gt (b+1) (Real.exp (u+Real.log X)) with hr | hr
    · rw [taper_right hr, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    have hu₀ : 0 ≤ u := by
      have hh : Real.exp (Real.log X) ≤ Real.exp (u+Real.log X) := by
        rw [Real.exp_log hX]
        exact (ha.trans hl.le)
      linarith only [Real.exp_le_exp.mp hh]
    have hu₂ : u ≤ Real.log 2 := by
      have hh : Real.exp (u+Real.log X) ≤ Real.exp (Real.log 2+Real.log X) := by
        calc
          _ ≤ 2*X := hr.le.trans hb
          _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2), Real.exp_log hX]
      linarith only [Real.exp_le_exp.mp hh]
    have hLog₂ : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hu₁ := hu₂.trans hLog₂
    have hTaper₀ : 0 ≤ taper a b (Real.exp (u+Real.log X)) := le_max_left _ _
    have hTaper₁ : taper a b (Real.exp (u+Real.log X)) ≤ 1 :=
      max_le zero_le_one ((min_le_right ..).trans (min_le_left ..))
    have hTaperSq : (taper a b (Real.exp (u+Real.log X)))^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hTaper₀ hTaper₁ 2
    refine hTaperSq.trans ?_
    rw [← Real.exp_add]
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith only [show u^2 ≤ (1:ℝ) by
          simpa only [one_pow] using pow_le_pow_left₀ hu₀ hu₁ 2])
  rw [hLog, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun u => by dsimp [H]; positivity)
    ((gaussianLogEnergy_integrable S z d).const_mul _) (ae_of_all _ hMajor)

/- The exact sharp taper sum has controlled Fourier energy given a unit-height count. -/
theorem taperedModeSum_energy_le {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {X a b B : ℝ} (hX : 0 < X) (ha : X ≤ a) (hab : a+1 ≤ b) (hb : b+1 ≤ 2*X)
    (hB : 0 ≤ B) (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (hUnit : ∀ y : ℝ, ((S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1)).card : ℝ) ≤ B) :
    Integrable (fun t : ℝ => ‖taperedModeSum S z c a b t‖^2) ∧
      (∫ t : ℝ, ‖taperedModeSum S z c a b t‖^2) ≤
        (Real.exp 1 * gaussianGramConstant * (8*B)) *
          ∑ j ∈ S, ‖c j‖^2 * X^(2*(z j).re-1) := by
  let F := taperedSpatialSum S z c a b
  let d (j : ι) := c j * logMode (z j) (Real.log X)
  have ha₀ := hX.trans_le ha
  have hF := taperedSpatialSum_integrable S z c (b := b) ha₀
  have hPlancherel := PacketWideWindowPlancherel.box_plancherel hF.1 hF.2
  have hTrans (t : ℝ) : taperedModeSum S z c a b t = 𝓕 F (-t) :=
    taperedSpatialSum_fourier S z c ha₀ hab t
  refine ⟨?_, ?_⟩
  · simp_rw [hTrans]
    exact hPlancherel.1.comp_neg
  calc
    _ = ∫ t : ℝ, ‖𝓕 F (-t)‖^2 := by simp_rw [hTrans]
    _ = ∫ t : ℝ, ‖𝓕 F t‖^2 :=
      integral_neg_eq_self (fun t : ℝ => ‖𝓕 F t‖^2) (volume : Measure ℝ)
    _ = ∫ t : ℝ, ‖F t‖^2 := hPlancherel.2
    _ ≤ Real.exp 1 * ∫ u, gaussianLogEnergy S z d u :=
      taperedSpatialSum_log_energy S z c hX ha hb
    _ ≤ Real.exp 1 * ((gaussianGramConstant*(8*B)) * ∑ j ∈ S, ‖d j‖^2) :=
      mul_le_mul_of_nonneg_left (gaussian_log_mode_energy_le S z d hB hRe hUnit) (Real.exp_pos _).le
    _ = _ := by simp only [d, norm_mul, mul_pow, logMode_norm_sq _ hX, mul_assoc]

theorem taperedModeSum_band_energy_le {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {X a b B : ℝ} (hX : 0 < X) (ha : X ≤ a) (hab : a+1 ≤ b) (hb : b+1 ≤ 2*X)
    (hB : 0 ≤ B) (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (hUnit : ∀ y : ℝ, ((S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1)).card : ℝ) ≤ B)
    (U : Set ℝ) :
    (∫ t in U, ‖taperedModeSum S z c a b t‖^2) ≤
      (Real.exp 1 * gaussianGramConstant * (8*B)) *
        ∑ j ∈ S, ‖c j‖^2 * X^(2*(z j).re-1) := by
  have h := taperedModeSum_energy_le S z c hX ha hab hb hB hRe hUnit
  exact (setIntegral_le_integral h.1 (ae_of_all _ (fun _ => sq_nonneg _))).trans h.2

end
end PacketWideGaussianGram

namespace PacketWideCanonicalGram

open Complex Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin PacketWideCanonicalHigh
open scoped Classical Topology Interval BigOperators

private theorem prefix_mode_scale_le {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    {s : ℂ} (hs : (1/2:ℝ) ≤ s.re) :
    (p.1:ℝ)^(2*s.re-1) ≤ (n:ℝ)^(2*s.re-1) := by
  obtain ⟨_,h₁,_,h₂⟩ := prefixBlocks_valid hp
  have hpn : p.1 ≤ n := by omega
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpn) (by linarith only [hs])

private theorem logHeight_le_scale {r n : ℕ} [NeZero r] (hn : 2 ≤ n) (hr : r ≤ n)
    {t : ℝ} (ht : |t| ≤ heightCut (n : ℝ)+1) :
    logHeight r t ≤ 10*(1+Real.log (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hrR : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hP : (3 : ℝ) ≤ (2*(n : ℝ))^8 := calc
    _ ≤ (4 : ℝ)^8 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hnR]) 8
  have hLog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold heightCut at ht
  have hProd : 2 * (r : ℝ) * (2+|t|) ≤ (2*(n : ℝ))^10 := calc
    _ ≤ (2*(n : ℝ)) * (2 * (2*(n : ℝ))^8) := by
      apply mul_le_mul (by linarith only [hrR]) (by linarith only [ht, hP])
        (by positivity) (by positivity)
    _ = (2*(n : ℝ))^9 * 2 := by rw [pow_succ _ 8]; ring
    _ ≤ (2*(n : ℝ))^9 * (2*(n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnR]) (by positivity)
    _ = _ := (pow_succ _ 9).symm
  unfold logHeight
  calc
    _ ≤ Real.log ((2*(n : ℝ))^10) := Real.log_le_log (by positivity) hProd
    _ = 10*(Real.log 2 + Real.log (n : ℝ)) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) hn0.ne']
      norm_num
    _ ≤ _ := by linarith only [hLog₂]

/- The actual block transform has uniform energy on any subregion of the frequency line. -/
theorem blockTermOn_energy_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n r : ℕ) [NeZero r], 2 ≤ n → r ≤ n →
      ∀ (χ : DirichletCharacter ℂ r) (p : ℕ × ℕ), p ∈ prefixBlocks (n-2) →
      ∀ (keep : ℕ → ℂ → Prop) (U : Set ℝ),
        (∫ t in U, ‖blockTermOn χ p keep t‖^2) ≤
          C*(1+Real.log (n:ℝ))*PacketWideCanonicalFar.blockMoment n χ p keep := by
  obtain ⟨C, hC, hSlice⟩ := unconditional_right_slice_count
  let K := Real.exp 1 * PacketWideGaussianGram.gaussianGramConstant * (8*(10*C))
  have hGram : 0 < PacketWideGaussianGram.gaussianGramConstant := by
    unfold PacketWideGaussianGram.gaussianGramConstant
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hpow : ((Real.pi : ℝ) : ℂ) ^ (1/2:ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
    positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro n r _ hn hr χ p hp keep U
  let Z := blockZerosOn χ p keep
  let m (z : ℂ) := analyticOrderNatAt (regularizedL χ) z
  let S : Finset (Σ _ : ℂ, ℕ) := Z.sigma fun z => range (m z)
  let z (j : Σ _ : ℂ, ℕ) := j.1
  let B := 10*C*(1+Real.log (n : ℝ))
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlogn := Real.log_nonneg (by linarith only [hnR] : (1:ℝ) ≤ n)
  have hB : 0 ≤ B := by unfold B; positivity
  have hRe (j : Σ _ : ℂ, ℕ) (hj : j ∈ S) : 0 ≤ (z j).re ∧ (z j).re ≤ 1 := by
    have hZ : z j ∈ Z := (mem_sigma.mp hj).1
    have hlo := ((mem_blockZerosOn χ p keep (z j)).mp hZ).1
    exact ⟨by linarith only [hlo], blockZerosOn_re_le_one χ p keep (z j) hZ⟩
  have hheight (w : ℂ) (hw : w ∈ Z) : |w.im| ≤ heightCut (n : ℝ) := by
    have hglob := blockZerosOn_subset_global χ hn hp keep hw
    exact ((mem_blockZerosOn χ (n,n) keep w).mp hglob).2.1
  have hUnit (y : ℝ) :
      ((S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1)).card : ℝ) ≤ B := by
    let Z' := Z.filter (fun w => y ≤ w.im ∧ w.im ≤ y+1)
    have he : S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1) =
        Z'.sigma (fun w => range (m w)) := by
      ext j
      simp only [S, z, Z', mem_filter, mem_sigma]
      tauto
    rw [he, card_sigma]
    simp only [card_range, Nat.cast_sum]
    by_cases h : Z'.Nonempty
    · obtain ⟨w, hw⟩ := h
      obtain ⟨hwZ, hwlo, hwhi⟩ := mem_filter.mp hw
      obtain ⟨hylo, hyhi⟩ := abs_le.mp (hheight w hwZ)
      have hy : |y+1/2| ≤ heightCut (n : ℝ)+1 := abs_le.mpr
        ⟨by linarith only [hylo, hwhi], by linarith only [hyhi, hwlo]⟩
      have hgeom (v : ℂ) (hv : v ∈ Z') :
          1/2 ≤ v.re ∧ v.re ≤ 2 ∧ |v.im-(y+1/2)| ≤ 1 := by
        obtain ⟨hvZ, hvlo, hvhi⟩ := mem_filter.mp hv
        have hl := ((mem_blockZerosOn χ p keep v).mp hvZ).1
        have hh := blockZerosOn_re_le_one χ p keep v hvZ
        exact ⟨hl.le, by linarith only [hh],
          abs_le.mpr ⟨by linarith only [hvlo], by linarith only [hvhi]⟩⟩
      have hsum := hSlice r χ (y+1/2) Z' hgeom
      calc
        _ ≤ C*logHeight r (y+1/2) := hsum
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (logHeight_le_scale hn hr hy) hC.le
          unfold B
          convert hh using 1 <;> ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact hB
  obtain ⟨hp₀,hp₁,hp₂,_⟩ := prefixBlocks_valid hp
  have hp0R : (0:ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have hp1R : (p.1:ℝ)+1 ≤ (p.2:ℝ) := by exact_mod_cast hp₁
  have hp2R : (p.2:ℝ)+1 ≤ 2*(p.1:ℝ) := by exact_mod_cast hp₂
  have hwin (t : ℝ) : PacketWideGaussianGram.taperedModeSum S z (fun _ => 1) p.1 p.2 t =
      blockTermOn χ p keep t := by
    simp only [PacketWideGaussianGram.taperedModeSum, S, sum_sigma, z, one_mul, sum_const, card_range,
      nsmul_eq_mul, blockTermOn, m, Z]
  have hEn := PacketWideGaussianGram.taperedModeSum_band_energy_le S z (fun _ => 1)
    hp0R le_rfl hp1R hp2R hB hRe hUnit U
  simp_rw [hwin] at hEn
  have hsum :
      (∑ j ∈ S, ‖(1 : ℂ)‖^2 * (p.1:ℝ)^(2*(z j).re-1)) ≤ PacketWideCanonicalFar.blockMoment n χ p keep := by
    simp only [S, sum_sigma, z, norm_one, one_pow, one_mul, sum_const, card_range,
      nsmul_eq_mul, PacketWideCanonicalFar.blockMoment, m, Z]
    apply sum_le_sum
    intro v hv
    have hσ : (1/2:ℝ) ≤ v.re := ((mem_blockZerosOn χ p keep v).mp hv).1.le
    exact mul_le_mul_of_nonneg_left (prefix_mode_scale_le hn hp hσ) (by positivity)
  calc
    _ ≤ _ := hEn
    _ ≤ (Real.exp 1 * PacketWideGaussianGram.gaussianGramConstant * (8*B)) *
        PacketWideCanonicalFar.blockMoment n χ p keep :=
      mul_le_mul_of_nonneg_left hsum (by
        have := PacketWideGaussianGram.gaussianGramConstant_nonneg
        positivity)
    _ = _ := by unfold K B; ring

theorem primitiveBlockBudget_le_globalMoment :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (p : ℕ × ℕ), p ∈ prefixBlocks (n-2) → ∀ (keep : ℕ → ℂ → Prop),
        primitiveBlockBudget n p keep ≤
          C*(1+Real.log (n:ℝ))*PacketWideCanonicalFar.globalMoment n keep := by
  obtain ⟨C,hC,hE⟩ := blockTermOn_energy_le
  refine ⟨C,hC,?_⟩
  intro n hn p hp keep
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLog := Real.log_nonneg hn₁
  unfold primitiveBlockBudget PacketWideCanonicalFar.globalMoment
  simp only [mul_sum]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro χ _
  have hr0 : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hr).1
  letI : NeZero r := ⟨hr0⟩
  have hrN : r ≤ n := (mem_Icc.mp hr).2.trans ((canonical_cutoff_bounds (n := n) (by omega)).2.1)
  have hRad : 0 ≤ radius (cutoff n) n r := by unfold radius; positivity
  rw [blockProfile, dite_eq_right hr0, dite_eq_right hr0, bandEnergy,
    intervalIntegral.integral_of_le (neg_le_self hRad)]
  refine (hE n r hn hrN χ p hp keep (Set.Ioc _ _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (blockZerosOn_subset_global χ hn hp keep)
    (fun z _ _ => by positivity)

theorem primitive_farBlockBudget_eventually_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (PacketWideCanonicalFar.far n (cutoff n)) ≤ C*(n:ℝ)/(1+Real.log (n:ℝ))^7 := by
  obtain ⟨C,hC,hBlock⟩ := primitiveBlockBudget_le_globalMoment
  obtain ⟨D,hD,hGlobal⟩ := PacketWideCanonicalFar.global_farMoment_eventually_le
  refine ⟨C*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), hGlobal] with n hn hg p hp
  let scale := 1+Real.log (n:ℝ)
  have hScale : 0 < scale := by
    have h := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
    unfold scale
    positivity
  calc
    _ ≤ C*scale*PacketWideCanonicalFar.globalMoment n (PacketWideCanonicalFar.far n (cutoff n)) := hBlock n hn p hp _
    _ ≤ C*scale*(D*(n:ℝ)/scale^8) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by
      change C*scale*(D*(n:ℝ)/scale^8) = C*D*(n:ℝ)/scale^7
      rw [show 8 = 7+1 by decide, pow_add, pow_one]
      field_simp [hScale.ne'] <;> ring

end PacketWideCanonicalGram

end

end

section

open Filter Finset GoldbachTwistedMellin
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition (arcPart far high maskedEnergy)
open scoped Topology

namespace PacketCanonicalCharacterEnergy

theorem far_maskedEnergy_eventually_le
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      maskedEnergy n (Icc 1 (cutoff n)) (fun q a => arcPart n q a (far n (cutoff n))) ≤
        A * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨C, hC, hBlock⟩ := PacketWideCanonicalGram.primitive_farBlockBudget_eventually_le
  exact maskedEnergy_eventually_le_of_blockBudget
    (fun n => Icc 1 (cutoff n)) (fun _ => Subset.rfl)
    (fun n => far n (cutoff n)) hC hBlock A hA

theorem high_maskedEnergy_eventually_le
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      maskedEnergy n (Icc 1 (cutoff n)) (fun q a => arcPart n q a (high n (cutoff n))) ≤
        A * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨C, hC, hBlock⟩ := PacketWideCanonicalHigh.primitive_highBudget_eventually_le
  exact maskedEnergy_eventually_le_of_blockBudget
    (fun n => Icc 1 (cutoff n)) (fun _ => Subset.rfl)
    (fun n => high n (cutoff n)) hC.le hBlock A hA

end PacketCanonicalCharacterEnergy

end

end

open Finset MeasureTheory
open scoped Topology BigOperators Interval

theorem Conjectures.Cuts.Taskfeb5639a4748f27d35bcc832 : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x2 : ℝ))};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log (↑x8 : ℝ) else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log (↑x2 : ℝ);       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * ((↑x2 : ℝ) * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * (↑x2 : ℝ) ^ (2 : ℕ) → x15 < (↑x2 : ℝ) ^ (7 / 4 : ℝ) → (260 : ℕ) * x5 < (1000 : ℕ) * x11 → x15 < (↑x2 : ℝ) ^ (97 / 56 : ℝ) → (↑x2 : ℝ) ^ (1601 / 1000 : ℝ) ≤ x15 → x15 * ∫ (x21 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x22 : ℝ | x22 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x23 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x23 + (1 : ℕ)) * x22)) / (↑x5 : ℝ) ∧ x22 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x22 ∧ x9 x22 ≤ (2 : ℝ) * x15} \ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x22 : ℝ) => (1 : ℝ)) x21 ≤ (↑x2 : ℝ) / ((200000 : ℝ) * x10 ^ (2 : ℕ))) := by
  have hExponent : (8 / 5 : ℝ) + 1 / 1000 = 1601 / 1000 := by norm_num
  simpa only [hExponent] using PacketWideExteriorUpperBand (1 / 1000 : ℝ) (by norm_num)
    (PacketLargeOddResidual.wideResidual_of_corrections
      WideNearProvider.PacketLargeOddResidual.near_maskedEnergy_eventually_le
      WideSmallProvider.PacketSmallOddResidual.eventually_noSmallNearZeros
      PacketCanonicalCharacterEnergy.far_maskedEnergy_eventually_le
      PacketCanonicalCharacterEnergy.high_maskedEnergy_eventually_le)
