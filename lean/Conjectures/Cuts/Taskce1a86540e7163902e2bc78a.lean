import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Conjectures.Cuts.Taskc47543a5f4a9f338db5e8f4e

/-
The half-tail bound uses the verified Taskc47543a5f4a9f338db5e8f4e theorem,
which credits Li2O0577 for the weighted transfer argument.
https://github.com/Li2O0577/goldbach-proofs/blob/8285b92599f89df7c3cbc8aba5ec45b5e0f7f3ae/research/checkpoint/packet-deep-late-levels/ChildPreview.lean

The reciprocal totient and Lorentz integral bounds adapt PacketAllRationalModelMass.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/74f8197a4168725c5773510bc8b2d6107ea647fd/lean/Conjectures/Goldbach/PacketAllRationalModelMass.lean

The geometric-sum bound adapts DeepThreeQuartersExceptionalZeroCriterion.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/62fedcd3c73ee2eb5010759cc35f0137ae5be2db/lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean
-/

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

open Set Filter Real
open scoped Topology

def poleLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

def poleLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

noncomputable def poleCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/7:ℝ)⌋₊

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

theorem poleCutoff_le (n : ℕ) (hn : 1 ≤ n) : poleCutoff n ≤ n := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold poleCutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (show (2/7:ℝ) ≤ 1 by norm_num)).trans_eq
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

theorem pole_ownedArc_targets :
    ∀ᶠ n : ℕ in atTop, ∀ q a : ℕ, 0 < q → ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |t - (a:ℝ)/q| ≤ 1/2 ∧
      |cosinePacket (poleLength n) ((a:ℝ)/q) - cosinePacket (poleLength n) t| ≤ 1/10000 := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(3/14):ℝ) < 1/160000 := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/14)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (tendsto_order.1 ht).2 _ (by norm_num)
  filter_upwards [eventually_ge_atTop 4, hsmall] with n h4 hsm q a hq t ht
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hfloor : (poleCutoff n : ℝ) ≤ (n:ℝ)^(2/7:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn.le _)
  have hdist : |t-(a:ℝ)/q| ≤ (n:ℝ)^(-(5/7):ℝ) := by
    calc
      _ ≤ (poleCutoff n : ℝ) / ((q:ℝ)*(n:ℝ)) := ht
      _ ≤ (poleCutoff n : ℝ) / (n:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn (by
          simpa using mul_le_mul_of_nonneg_right hqr hn.le)
      _ ≤ (n:ℝ)^(2/7:ℝ)/(n:ℝ) := div_le_div_of_nonneg_right hfloor hn.le
      _ = _ := by rw [show (-(5/7):ℝ) = (2/7)-1 by norm_num, Real.rpow_sub hn, Real.rpow_one]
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
      (by norm_num : (-(5/7):ℝ) ≤ -(3/14)))).trans (hsm.le.trans (by norm_num))
  · have hd' := hdist
    rw [abs_sub_comm] at hd'
    calc
      _ ≤ 4 * Real.pi * (2:ℝ)^poleLength n * |(a:ℝ)/q-t| :=
        cosinePacket_sub_le _ _ _
      _ ≤ 16 * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(-(5/7):ℝ) := by
        gcongr
        nlinarith only [Real.pi_lt_four]
      _ = 16 * (n:ℝ)^(-(3/14):ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn, show (1/2:ℝ) + -(5/7) = -(3/14) by norm_num]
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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal

namespace PacketPrincipal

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

theorem poleEnergy_eventually
    (hhalf : ∀ M : ℕ, volume.real (prefixSuperlevel (cosinePacket M) ((M:ℝ)/2)) ≤
      2*(21/25:ℝ)^M) :
    ∃ N : ℕ, ∀ n ≥ N,
    (∫ t in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 (poleCutoff n),
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleMask n (poleCutoff n) ((poleLog n)^4) (poleLength n) q a).indicator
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
  filter_upwards [eventually_ge_atTop 1, hLbig, pole_ownedArc_targets, hrate] with n hn hL htargets hrate'
  let P := poleCutoff n
  let u := poleLog n
  let L := poleLength n
  let K := Nat.log 2 n+1
  have hlen0 : 0 < L := poleLength_pos n
  have hK : Nat.log 2 P < K := Nat.lt_succ_of_le (Nat.log_mono_right (poleCutoff_le n hn))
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

end PacketPrincipal

namespace PacketPrincipal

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

end PacketPrincipal


namespace PacketPrincipal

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

end PacketPrincipal

theorem Conjectures.Cuts.Taskce1a86540e7163902e2bc78a : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));     have x5 : ℕ := ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊;     have x6 : Set ℝ := {x6 : ℝ | (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range x4, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑x4 : ℝ)};     have x7 : ℕ := (Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ)) ^ (2 : ℕ);     have x8 : Set ℝ := {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x2 : ℝ))};     have x9 : (ℕ → ℂ) → ℝ → ℂ := fun (x9 : ℕ → ℂ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x2 + (1 : ℕ)), x9 x11 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I);     ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x11 ∈ Finset.Icc (1 : ℕ) x5, ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)) with x12.Coprime x11, ({x13 : ℝ | |x13 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑x5 : ℝ) / ((↑x11 : ℝ) * (↑x2 : ℝ))} ∩ (x6 \ x8)).indicator (fun (x13 : ℝ) => ‖(↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℂ) / (↑x11.totient : ℂ) * x9 (fun (x14 : ℕ) => (1 : ℂ)) (x13 - (↑x12 : ℝ) / (↑x11 : ℝ))‖ ^ (2 : ℕ)) x10 ≤ (↑x2 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x2 : ℝ)) ^ (2 : ℕ))) := by
  simpa only [PacketPrincipal.poleMajorArcParameter_eq, PacketPrincipal.poleCutoff,
    PacketPrincipal.poleLength, PacketPrincipal.poleMask, PacketPrincipal.poleOwnedArc,
    PacketPrincipal.polePacketBand, PacketPrincipal.poleMajorArcs, PacketPrincipal.canonical_poleFunction,
    PacketPrincipal.cosinePacket, PacketPrincipal.cosineWave, one_mul]
    using PacketPrincipal.poleEnergy_eventually PacketPrincipal.verifiedHalfTail
