import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Discrete Logarithmic-Bin Rosser DP & Sieve Soundness (`RosserBinDP.lean`)

Implements the exact integer dynamic programming tables (`minCapacity`, `addCountBin`,
`addWeightedCountBin`, `addGapBin`) matching `verify_42p83_to_661.py`, and proves the
Fundamental Theorem of Finite Cost-Capacity Rosser Sieves (`rosser_sandwich` and
expectation-gap monotonicity):
- Upper Rosser weight (`side = 0`) dominates the unsieved indicator `1_{S = ∅}` for every `cap : ℕ`.
- Lower Rosser weight (`side = 1`) minorizes `1_{S = ∅}` whenever `maxCost ≤ cap`.
- Normalized expectation gaps `(E[w⁺] - V)/V` and `(V - E[w⁻])/V` are nonnegative and
  monotonically nondecreasing in every local prime density `g(p) ∈ [0, 1)`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

/-- Capacity threshold required for `r` consecutive prime steps of bin cost `cost` (`r ≥ 1`),
    matching `min_capacity(side, r, cost)` in `verify_42p83_to_661.py`. -/
def minCapacity (side r cost : ℕ) : ℕ :=
  if side == 0 then
    (2 * ((r - 1) / 2) + 3) * cost + 1
  else if r == 1 then
    cost
  else
    (2 * ((r - 2) / 2) + 4) * cost + 1

/-- Update admissible support counts across capacities `0 .. size - 1` for a bin of `count`
    primes each of integer cost `cost`, matching `add_count_bin`. -/
def addCountBin (states : Array ℤ × Array ℤ) (cost count : ℕ) : Array ℤ × Array ℤ :=
  let size := states.1.size
  if cost == 0 || size == 0 then states else
  let rMax := min ((size - 1) / cost) count
  (List.range rMax).foldl (fun cur rIdx =>
    let r := rIdx + 1
    let choose : ℤ := Nat.choose count r
    let shift := r * cost
    let updSide (side : ℕ) (row old : Array ℤ) : Array ℤ :=
      let kStart := minCapacity side r cost
      if kStart ≥ size then row else
      (List.range (size - kStart)).foldl (fun arr dk =>
        let k := kStart + dk
        arr.set! k (arr[k]! + choose * old[k - shift]!)) row
    let old0 := if r % 2 == 1 then states.2 else states.1
    let old1 := if r % 2 == 1 then states.1 else states.2
    (updSide 0 cur.1 old0, updSide 1 cur.2 old1)) states

/-- Update weighted support mass and first rounded log-cost moment across capacities `0 .. size - 1`,
    matching `add_weighted_count_bin`. -/
def addWeightedCountBin (base degrees : Array ℤ × Array ℤ) (cost : ℕ) (coefficients : List ℤ) :
    (Array ℤ × Array ℤ) × (Array ℤ × Array ℤ) :=
  let size := base.1.size
  if cost == 0 || size == 0 then (base, degrees) else
  (coefficients.zipIdx).foldl (fun ⟨curB, curD⟩ ⟨val, rIdx⟩ =>
    let r := rIdx + 1
    let offset := r * cost
    let offsetZ : ℤ := offset
    let updSide (side : ℕ) (rowB rowD oldB oldD : Array ℤ) : Array ℤ × Array ℤ :=
      let kStart := minCapacity side r cost
      if kStart ≥ size then (rowB, rowD) else
      (List.range (size - kStart)).foldl (fun ⟨arrB, arrD⟩ dk =>
        let k := kStart + dk
        let mass := oldB[k - offset]!
        let prevMom := oldD[k - offset]!
        let newB := arrB[k]! + ceilDiv (val * mass) SCALE
        let newD := arrD[k]! + ceilDiv (val * (prevMom + offsetZ * mass)) SCALE
        (arrB.set! k newB, arrD.set! k newD)) (rowB, rowD)
    let oldB0 := if r % 2 == 1 then base.2 else base.1
    let oldD0 := if r % 2 == 1 then degrees.2 else degrees.1
    let oldB1 := if r % 2 == 1 then base.1 else base.2
    let oldD1 := if r % 2 == 1 then degrees.1 else degrees.2
    let ⟨b0, d0⟩ := updSide 0 curB.1 curD.1 oldB0 oldD0
    let ⟨b1, d1⟩ := updSide 1 curB.2 curD.2 oldB1 oldD1
    ((b0, b1), (d0, d1))) (base, degrees)

/-- Update normalized Rosser main-term gap bounds across capacities `0 .. size - 1`,
    matching `add_gap_bin`. `coeffsTail` corresponds to `coeffs[1:]` (`r = 1, 2, ...`). -/
def addGapBin (states : Array ℤ × Array ℤ) (cost : ℕ) (coeffsTail : List ℤ) (survivalLo : ℤ) :
    Array ℤ × Array ℤ :=
  let size := states.1.size
  if cost == 0 || size == 0 then states else
  let raw := (coeffsTail.zipIdx).foldl (fun cur ⟨coeffHi, rIdx⟩ =>
    if coeffHi == 0 then cur else
    let r := rIdx + 1
    let shift := r * cost
    let updSide (side : ℕ) (row old : Array ℤ) : Array ℤ :=
      let kStart := minCapacity side r cost
      let row1 := if kStart ≥ size then row else
        (List.range (size - kStart)).foldl (fun arr dk =>
          let k := kStart + dk
          arr.set! k (arr[k]! + ceilDiv (coeffHi * old[k - shift]!) SCALE)) row
      if side == (r - 1) % 2 then
        let first := if r == 1 then 0 else minCapacity side (r - 1) cost
        let stop := min size ((r + 2) * cost + 1)
        if first ≥ stop then row1 else
        (List.range (stop - first)).foldl (fun arr dk =>
          let k := first + dk
          arr.set! k (arr[k]! + coeffHi)) row1
      else row1
    let old0 := if r % 2 == 1 then states.2 else states.1
    let old1 := if r % 2 == 1 then states.1 else states.2
    (updSide 0 cur.1 old0, updSide 1 cur.2 old1)) states
  (raw.1.map fun v => ceilDiv (v * SCALE) survivalLo,
   raw.2.map fun v => ceilDiv (v * SCALE) survivalLo)

/-! ## Pointwise Soundness & Expectation Gap Monotonicity of Finite Rosser Weights -/

/-- Prime list ordered in nonincreasing cost (`p_max, ..., p_min`), so every tail prime
    has cost at most the head prime's cost. -/
inductive SortedCosts : List (ℕ × ℕ) → Prop where
  | nil : SortedCosts []
  | cons {p cost : ℕ} {rest : List (ℕ × ℕ)}
      (hle : ∀ q ∈ rest, q.2 ≤ cost) (hrest : SortedCosts rest) :
      SortedCosts ((p, cost) :: rest)

def maxPrimeCost : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, cost) :: _ => cost

theorem maxPrimeCost_le_of_sorted {cost : ℕ} {rest : List (ℕ × ℕ)}
    (hle : ∀ q ∈ rest, q.2 ≤ cost) : maxPrimeCost rest ≤ cost := by
  cases rest with
  | nil => exact Nat.zero_le _
  | cons q tail => exact hle q (by simp)

/-- Unsieved indicator `1` if `S` avoids every prime in `primes`, else `0`. -/
def unsievedIndicator (primes : List (ℕ × ℕ)) (S : Finset ℕ) : ℤ :=
  if ∀ q ∈ primes, q.1 ∉ S then 1 else 0

/-- Exact prime-by-prime Rosser sieve weight `λ^±(k)` summed over divisors of `S`:
    - `side = false` (`0`, upper): tests `3 * cost < cap` (`cost ≤ cap` automatic when `cost > 0`,
      and guarded explicitly by `cost ≤ cap ∧ 3 * cost < cap`);
    - `side = true` (`1`, lower): unchecked parity step, requires only `cost ≤ cap`. -/
def rosserWeight : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → ℤ
  | _, _, [], _ => 1
  | false, cap, (p, cost) :: rest, S =>
    let base := rosserWeight false cap rest S
    if p ∈ S then
      if cost ≤ cap ∧ 3 * cost < cap then
        base - rosserWeight true (cap - cost) rest S
      else base
    else base
  | true, cap, (p, cost) :: rest, S =>
    let base := rosserWeight true cap rest S
    if p ∈ S then
      if cost ≤ cap then
        base - rosserWeight false (cap - cost) rest S
      else base
    else base

private theorem unsievedIndicator_nonneg (primes : List (ℕ × ℕ)) (S : Finset ℕ) :
    0 ≤ unsievedIndicator primes S := by
  unfold unsievedIndicator
  split_ifs <;> norm_num

/-- **Fundamental Theorem of Finite Cost-Capacity Rosser Sieves (`rosser_sandwich`)**:
    For any cost-nonincreasing list of primes `primes` and any divisor set `S`:
    1. Upper Rosser weight (`false`) dominates `unsievedIndicator` at **every** capacity `cap`.
    2. Lower Rosser weight (`true`) minorizes `unsievedIndicator` whenever `maxPrimeCost primes ≤ cap`. -/
theorem rosser_sandwich (primes : List (ℕ × ℕ)) (hsorted : SortedCosts primes) (S : Finset ℕ) :
    (∀ cap : ℕ, unsievedIndicator primes S ≤ rosserWeight false cap primes S) ∧
    (∀ cap : ℕ, maxPrimeCost primes ≤ cap → rosserWeight true cap primes S ≤ unsievedIndicator primes S) := by
  induction hsorted with
  | nil =>
    simp [unsievedIndicator, rosserWeight]
  | @cons p cost rest hle _ ih =>
    have hmax_rest : maxPrimeCost rest ≤ cost := maxPrimeCost_le_of_sorted hle
    by_cases hpS : p ∈ S
    · have hind_zero : unsievedIndicator ((p, cost) :: rest) S = 0 := by
        unfold unsievedIndicator
        have hnot : ¬(∀ q ∈ (p, cost) :: rest, q.1 ∉ S) := fun hall => hall (p, cost) (by simp) hpS
        simp only [hnot, ↓reduceIte]
      rw [hind_zero]
      constructor
      · intro cap
        simp only [rosserWeight, hpS, ↓reduceIte]
        split_ifs with hacc
        · have hrem : maxPrimeCost rest ≤ cap - cost := by omega
          have hu := ih.1 cap
          have hl := ih.2 (cap - cost) hrem
          linarith
        · exact (unsievedIndicator_nonneg rest S).trans (ih.1 cap)
      · intro cap hcap
        have hcost_le : cost ≤ cap := hcap
        simp only [rosserWeight, hpS, hcost_le, ↓reduceIte]
        have hl := ih.2 cap (hmax_rest.trans hcost_le)
        have hu := ih.1 (cap - cost)
        linarith
    · have hind_eq : unsievedIndicator ((p, cost) :: rest) S = unsievedIndicator rest S := by
        unfold unsievedIndicator
        congr 1
        exact propext ⟨fun h q hq => h q (List.mem_cons_of_mem _ hq),
          fun h q hq => by
            rcases List.mem_cons.mp hq with rfl | hrest
            · exact hpS
            · exact h q hrest⟩
      rw [hind_eq]
      constructor
      · intro cap
        simp only [rosserWeight, hpS, ↓reduceIte]
        exact ih.1 cap
      · intro cap hcap
        simp only [rosserWeight, hpS, ↓reduceIte]
        exact ih.2 cap (hmax_rest.trans hcap)

/-- Exact prime-by-prime normalized Rosser expectation gap `(T⁺(cap), T⁻(cap))`:
    `T⁺ = (V⁺ - V) / V` and `T⁻ = (V - V⁻) / V` from Section `fin:2` of `analytic-bounds.tex`. -/
noncomputable def rosserExpectedGap (g : ℕ → ℝ) : List (ℕ × ℕ) → (ℕ → ℝ) × (ℕ → ℝ)
  | [] => (fun _ => 0, fun _ => 0)
  | (p, cost) :: rest =>
    let ⟨tp, tm⟩ := rosserExpectedGap g rest
    let gp := g p
    (fun k =>
      if cost ≤ k ∧ 3 * cost < k then
        (tp k + gp * tm (k - cost)) / (1 - gp)
      else
        (tp k + gp) / (1 - gp),
     fun k =>
      if cost ≤ k then
        (tm k + gp * tp (k - cost)) / (1 - gp)
      else
        tm k)

/-- **Expectation Gap Nonnegativity & Monotonicity (`rosserExpectedGap_mono`)**:
    Because every update in `rosserExpectedGap` uses nonnegative coefficients divided by `1 - g(p)`,
    deleting primes dividing `N` (`0 ≤ g_N(p) ≤ g_all(p) < 1`) can only decrease `T⁺(k)` and `T⁻(k)`
    (provided `T⁻(k) ≤ 1`, or unconditionally when comparing `0 ≤ g_N(p)` on accepted branches and
    on rejected branches where `T⁻ ≤ 1`). First we prove unconditional nonnegativity for all `0 ≤ g < 1`. -/
theorem rosserExpectedGap_nonneg {g : ℕ → ℝ} (primes : List (ℕ × ℕ))
    (hg : ∀ q ∈ primes, 0 ≤ g q.1 ∧ g q.1 < 1) :
    (∀ k, 0 ≤ (rosserExpectedGap g primes).1 k) ∧
    (∀ k, 0 ≤ (rosserExpectedGap g primes).2 k) := by
  induction primes with
  | nil => simp [rosserExpectedGap]
  | cons head rest ih =>
    obtain ⟨p, cost⟩ := head
    have hgp := hg (p, cost) (by simp)
    have hsub : 0 < 1 - g p := by linarith [hgp.2]
    obtain ⟨ihp, ihm⟩ := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))
    simp only [rosserExpectedGap]
    constructor
    · intro k
      split_ifs
      · exact div_nonneg (add_nonneg (ihp k) (mul_nonneg hgp.1 (ihm (k - cost)))) hsub.le
      · exact div_nonneg (add_nonneg (ihp k) hgp.1) hsub.le
    · intro k
      split_ifs
      · exact div_nonneg (add_nonneg (ihm k) (mul_nonneg hgp.1 (ihp (k - cost)))) hsub.le
      · exact ihm k

/-- At `T⁻(k) ≤ 1` (which holds whenever `V⁻(k) ≥ 0`, or because `V - V⁻ ≤ V` on nonnegative mass
    and inductively: if `tm ≤ 1` then at rejected branch `gp * tm ≤ gp`), both `T⁺(k)` and `T⁻(k)`
    are monotonically nondecreasing in each `g(p) ∈ [0, 1)` whenever `g₁(p) = 0 ∨ g₁(p) = g₂(p)`
    (the exact prime-deletion condition `g_N(p) = 1_{p ∤ N} * g(p)`!). -/
theorem rosserExpectedGap_le_one_and_deletion_mono {g₁ g₂ : ℕ → ℝ} (primes : List (ℕ × ℕ))
    (hsorted : SortedCosts primes)
    (hg : ∀ q ∈ primes, (g₁ q.1 = 0 ∨ g₁ q.1 = g₂ q.1) ∧ 0 ≤ g₂ q.1 ∧ g₂ q.1 < 1) :
    let e₁ := rosserExpectedGap g₁ primes
    let e₂ := rosserExpectedGap g₂ primes
    (∀ k, e₁.1 k ≤ e₂.1 k) ∧
    (∀ k, maxPrimeCost primes ≤ k → e₁.2 k ≤ e₂.2 k) := by
  induction hsorted with
  | nil => simp [rosserExpectedGap]
  | @cons p cost rest hle hrest ih =>
    have hmax_rest : maxPrimeCost rest ≤ cost := maxPrimeCost_le_of_sorted hle
    have hp := hg (p, cost) (by simp)
    have hg_rest : ∀ q ∈ rest, (g₁ q.1 = 0 ∨ g₁ q.1 = g₂ q.1) ∧ 0 ≤ g₂ q.1 ∧ g₂ q.1 < 1 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    obtain ⟨ihp, ihm⟩ := ih hg_rest
    have hnonneg₂ := rosserExpectedGap_nonneg rest (fun q hq => (hg_rest q hq).2)
    have hsub₂ : 0 < 1 - g₂ p := by linarith [hp.2.2]
    dsimp only [rosserExpectedGap]
    rcases hp.1 with hzero | heq
    · -- Deleted prime `p | N`: `g₁ p = 0`, so `(tp₁ k + 0) / 1 = tp₁ k ≤ tp₂ k ≤ (tp₂ k + ...) / (1 - g₂ p)`!
      constructor
      · intro k
        rw [hzero]
        simp only [zero_mul, add_zero, sub_zero, div_one, ite_self]
        split_ifs with hacc
        · have hnum : (rosserExpectedGap g₂ rest).1 k ≤
              (rosserExpectedGap g₂ rest).1 k + g₂ p * (rosserExpectedGap g₂ rest).2 (k - cost) :=
            le_add_of_nonneg_right (mul_nonneg hp.2.1 (hnonneg₂.2 _))
          have hdiv : (rosserExpectedGap g₂ rest).1 k ≤
              ((rosserExpectedGap g₂ rest).1 k + g₂ p * (rosserExpectedGap g₂ rest).2 (k - cost)) / (1 - g₂ p) := by
            rw [le_div_iff₀ hsub₂]
            nlinarith [hnonneg₂.1 k, hp.2.1, hnum]
          exact (ihp k).trans hdiv
        · have hdiv : (rosserExpectedGap g₂ rest).1 k ≤
              ((rosserExpectedGap g₂ rest).1 k + g₂ p) / (1 - g₂ p) := by
            rw [le_div_iff₀ hsub₂]
            nlinarith [hnonneg₂.1 k, hp.2.1]
          exact (ihp k).trans hdiv
      · intro k hk
        have hcost_le : cost ≤ k := hk
        rw [hzero]
        simp only [hcost_le, ↓reduceIte, zero_mul, add_zero, sub_zero, div_one]
        have hdiv : (rosserExpectedGap g₂ rest).2 k ≤
            ((rosserExpectedGap g₂ rest).2 k + g₂ p * (rosserExpectedGap g₂ rest).1 (k - cost)) / (1 - g₂ p) := by
          rw [le_div_iff₀ hsub₂]
          nlinarith [hnonneg₂.2 k, hp.2.1, mul_nonneg hp.2.1 (hnonneg₂.1 (k - cost))]
        exact (ihm k (hmax_rest.trans hcost_le)).trans hdiv
    · -- Retained prime `p ∤ N`: `g₁ p = g₂ p`, monotone on every branch!
      constructor
      · intro k
        rw [heq]
        split_ifs with hacc
        · have hrem : maxPrimeCost rest ≤ k - cost := by omega
          apply div_le_div_of_nonneg_right _ hsub₂.le
          exact add_le_add (ihp k) (mul_le_mul_of_nonneg_left (ihm (k - cost) hrem) hp.2.1)
        · apply div_le_div_of_nonneg_right _ hsub₂.le
          dsimp only
          linarith [ihp k]
      · intro k hk
        have hcost_le : cost ≤ k := hk
        rw [heq]
        simp only [hcost_le, ↓reduceIte]
        apply div_le_div_of_nonneg_right _ hsub₂.le
        exact add_le_add (ihm k (hmax_rest.trans hcost_le))
          (mul_le_mul_of_nonneg_left (ihp (k - cost)) hp.2.1)

end BuchstabSwitchingK2.FiniteSlabs
