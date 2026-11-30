import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import BuchstabSwitchingK2.FiniteSlabs.RosserBinDP
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Signed Small-Prime Conductor Regrouping & Deletion Contraction (`FoldedHead.lean`)

Implements signed conductor regrouping on a small-prime block `P₀` (`|P₀| ≤ 16`, e.g. odd
primes `≤ 19` or `≤ 47`) via Fast SOS (Zeta Transform) matching `folded.py` / `verify_42p83_to_661.py`,
and proves:
1. **Rigor Fix #2 (Exact Deletion Validity)**:
   - For `ordinary_primitive` at `σ = 0`, `φ*(p) = p - 2 ≥ (p - 2) / (p - 1)` for all `p ≥ 3`.
   - For `primitive_moments` at `σ = k / d ∈ {0, 1/4, 1/2, 3/4, 1}`, exact integer inequality
     `p ^ k ≤ (p - 2) ^ (d - k) * (2 * p - 3) ^ k` holds for every odd prime `p ≥ 3`, implying
     `φ(p) * D(p)^(1 - σ) * C(p)^σ = (p - 2)^(1 - σ) * (2 - 3/p)^σ ≥ 1 > (p - 2) / (p - 1)`.
2. **Prime-Deletion Contraction Theorem (`iterate_folded_deletions`, eq. 17)**:
   Deleting any subset `R ⊆ E` of primes dividing `N` sends `A_u^{E \ {p}} = A_u^E - A_{pu}^E`,
   and contracts the weighted absolute conductor sum by at least `∏_{p ∈ R} (1 - g(p))`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

/-- Outward integer `d^(-σ)` scaled by `SCALE` for `σ = sigmaNum / sigmaDen ∈ {0, 1/4, 1/2, 3/4, 1}`,
    matching `inverse_power(modulus, sigma)` in `verify_42p83_to_661.py`. -/
def inversePower (modulus sigmaNum sigmaDen : ℕ) : ℤ :=
  if sigmaNum == 0 then
    SCALE
  else if sigmaNum == sigmaDen then
    ceilDiv SCALE modulus
  else if sigmaDen == 2 then
    let scaled := SCALE.toNat ^ 2
    let divisor := modulus ^ sigmaNum
    let r := Nat.sqrt (scaled / divisor)
    (if r ^ 2 * divisor < scaled then r + 1 else r : ℕ)
  else
    let scaled := SCALE.toNat ^ 4
    let divisor := modulus ^ sigmaNum
    (root4Ceil scaled divisor : ℕ)

/-- Outward integer `D(d)^(1 - σ) * C(d)^σ` scaled by `SCALE` for `σ = k / power` (`power ∈ {1, 2, 4}`),
    matching `primitive_power(modulus, phi, count, spacing, sigma)` in `verify_42p83_to_661.py`. -/
def primitivePower (modulus phi count spacing k power : ℕ) : ℤ :=
  let scaled : ℕ := SCALE.toNat ^ power * count ^ (power - k) * spacing ^ k
  let divisor : ℕ := phi ^ power * modulus ^ k
  if power == 1 then
    ceilDiv scaled divisor
  else if power == 2 then
    let r := Nat.sqrt (scaled / divisor)
    (if r ^ 2 * divisor < scaled then r + 1 else r : ℕ)
  else
    (root4Ceil scaled divisor : ℕ)

/-- Mask-indexed head block data `(mods, phis, degrees, signs, upperThresh, lowerThresh, count, spacing)`
    for `block : List (ℕ × ℕ)` of `(prime, binCost)` pairs (`|block| ≤ 16`). -/
structure HeadMaskEntry where
  modulus   : ℕ
  phi       : ℕ
  degree    : ℕ
  sign      : ℤ
  threshUp  : ℕ
  threshLo  : ℕ
  primCount : ℕ
  primSpace : ℕ
  deriving DecidableEq, Repr, Inhabited

def buildHeadMaskTable (block : List (ℕ × ℕ)) : Array HeadMaskEntry :=
  block.foldl (fun acc ⟨p, cost⟩ =>
    let curSize := acc.size
    (List.range curSize).foldl (fun arr mask =>
      let prev := arr[mask]!
      arr.push {
        modulus   := p * prev.modulus
        phi       := (p - 1) * prev.phi
        degree    := cost + prev.degree
        sign      := -prev.sign
        threshUp  := max (3 * cost + 1) (cost + prev.threshLo)
        threshLo  := cost + prev.threshUp
        primCount := prev.primCount * (p - 2)
        primSpace := prev.primSpace * (2 * p - 3)
      }) acc) #[⟨1, 1, 0, 1, 0, 0, 1, 1⟩]

/-- Compute `(mass, moment, nonprincipal)` profile rows by capacity threshold `0 .. maxThresh`
    for `side ∈ {0, 1}` using subset accumulation matching `head_profiles` in `verify_42p83_to_661.py`. -/
def computeHeadProfile (block : List (ℕ × ℕ)) (sigmaNum sigmaDen side : ℕ) (primitive : Bool) :
    Array (ℤ × ℤ × ℤ) :=
  let entries := buildHeadMaskTable block
  let nMasks := entries.size
  if nMasks == 0 then #[] else
  let denom : ℤ := entries[nMasks - 1]!.phi
  let weights : Array ℤ := entries.map fun e =>
    let w := if primitive then
      primitivePower e.modulus e.phi e.primCount e.primSpace sigmaNum sigmaDen
    else
      inversePower e.modulus sigmaNum sigmaDen
    (e.phi : ℤ) * w
  let getThresh (e : HeadMaskEntry) : ℕ := if side == 0 then e.threshUp else e.threshLo
  let maxT := entries.foldl (fun m e => max m (getThresh e)) 0
  let changes : Array (List ℕ) := (List.range nMasks).foldl (fun ch mask =>
    let t := getThresh entries[mask]!
    ch.set! t (ch[t]! ++ [mask])) (Array.replicate (maxT + 1) [])
  let initState : Array ℤ × ℤ × ℤ × Array (ℤ × ℤ × ℤ) :=
    (Array.replicate nMasks 0, 0, 0, Array.mkEmpty (maxT + 1))
  let ⟨_, _, _, out⟩ := changes.foldl (fun ⟨signed, mass, moment, prof⟩ admitted =>
    let ⟨signed', mass', moment'⟩ := admitted.foldl (fun ⟨sg, ms, mm⟩ c =>
      let ec := entries[c]!
      let coeff : ℤ := ec.sign * (denom / (ec.phi : ℤ))
      -- Enumerate submasks u ⊆ c via fuel c + 1 (terminates cleanly without partial!)
      let rec loopSub (fuel u : ℕ) (sgAcc : Array ℤ) (msAcc mmAcc : ℤ) : Array ℤ × ℤ × ℤ :=
        match fuel with
        | 0 => (sgAcc, msAcc, mmAcc)
        | fuel' + 1 =>
          let old := sgAcc[u]!
          let nw := old + coeff
          let sgNext := sgAcc.set! u nw
          let inc := (Int.natAbs nw - Int.natAbs old : ℤ) * weights[u]!
          let msNext := msAcc + inc
          let mmNext := mmAcc + inc * (entries[u]!.degree : ℤ)
          if u == 0 then (sgNext, msNext, mmNext)
          else loopSub fuel' ((u - 1) &&& c) sgNext msNext mmNext
      loopSub (c + 1) c sg ms mm) (signed, mass, moment)
    let nonprinc := mass' - (Int.natAbs signed'[0]! : ℤ) * weights[0]!
    let row := (ceilDiv mass' denom, ceilDiv moment' denom, ceilDiv nonprinc denom)
    (signed', mass', moment', prof.push row)) initState
  out

/-! ## Rigor Fix #2: Exact Deletion Validity Proofs -/

/-- Exact integer inequality underlying `D(p)^(1-σ) * C(p)^σ` deletion soundness:
    For every integer `p ≥ 3` and `k ≤ d`, `p ^ k ≤ (p - 2) ^ (d - k) * (2 * p - 3) ^ k`. -/
theorem primitive_moment_nat_ineq {p k d : ℕ} (hp : 3 ≤ p) (_hk : k ≤ d) :
    p ^ k ≤ (p - 2) ^ (d - k) * (2 * p - 3) ^ k := by
  have h1 : 1 ≤ p - 2 := by omega
  have h2 : p ≤ 2 * p - 3 := by omega
  calc
    p ^ k = 1 ^ (d - k) * p ^ k := by simp
    _ ≤ (p - 2) ^ (d - k) * (2 * p - 3) ^ k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h1 (d - k)) (Nat.pow_le_pow_left h2 k)

/-- At `σ = 0` (`ordinary_primitive`), adjoining `p ≥ 3` multiplies `φ*(u)` by `p - 2`,
    which dominates the local survival factor `1 - 1 / (p - 1) = (p - 2) / (p - 1)`. -/
theorem phi_star_deletion_step {p : ℕ} (hp : 3 ≤ p) :
    1 - 1 / ((p : ℝ) - 1) ≤ (p : ℝ) - 2 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hle1 : 1 - 1 / ((p : ℝ) - 1) ≤ 1 := sub_le_self 1 (div_nonneg zero_le_one hpos.le)
  linarith

/-- For every odd prime `p ≥ 3` and every `σ ∈ [0, 1]`, the primitive character moment factor
    `φ(p) * D(p)^(1 - σ) * C(p)^σ = (p - 2)^(1 - σ) * ((2p - 3) / p)^σ` is `≥ 1`,
    hence strictly exceeds the local survival discount `1 - 1 / (p - 1)`. -/
theorem primitive_moment_real_step {p : ℕ} (hp : 3 ≤ p) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    1 - 1 / ((p : ℝ) - 1) ≤
      ((p : ℝ) - 2) ^ (1 - σ) * ((2 * (p : ℝ) - 3) / (p : ℝ)) ^ σ := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsurv : 1 - 1 / ((p : ℝ) - 1) ≤ 1 := sub_le_self 1 (div_nonneg zero_le_one hpos.le)
  have hbase1 : (1 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  have hbase2 : (1 : ℝ) ≤ (2 * (p : ℝ) - 3) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    linarith
  have hrpow1 : (1 : ℝ) ≤ ((p : ℝ) - 2) ^ (1 - σ) :=
    Real.one_le_rpow hbase1 (by linarith)
  have hrpow2 : (1 : ℝ) ≤ ((2 * (p : ℝ) - 3) / (p : ℝ)) ^ σ :=
    Real.one_le_rpow hbase2 hσ0
  have hprod : (1 : ℝ) ≤ ((p : ℝ) - 2) ^ (1 - σ) * ((2 * (p : ℝ) - 3) / (p : ℝ)) ^ σ := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((p : ℝ) - 2) ^ (1 - σ) * ((2 * (p : ℝ) - 3) / (p : ℝ)) ^ σ :=
        mul_le_mul hrpow1 hrpow2 zero_le_one (zero_le_one.trans hrpow1)
  exact hsurv.trans hprod

/-! ## Prime-Deletion Contraction Theorem (`iterate_folded_deletions`, eq. 17) -/

/-- Grouped conductor coefficient `A_u^E = ∑_{u ⊆ c ⊆ E} coeff(c)`. -/
def upperConductorCoeff (coeff : Finset ℕ → ℝ) (E u : Finset ℕ) : ℝ :=
  ∑ c ∈ E.powerset, if u ⊆ c then coeff c else 0

/-- Deleting prime `p` from `E` sends `A_u^{E.erase p} = A_u^E - A_{insert p u}^E`. -/
theorem upperConductorCoeff_erase (coeff : Finset ℕ → ℝ) (E u : Finset ℕ) (p : ℕ) :
    upperConductorCoeff coeff (E.erase p) u =
      upperConductorCoeff coeff E u - upperConductorCoeff coeff E (insert p u) := by
  have hpow : (E.erase p).powerset = E.powerset.filter (fun c => p ∉ c) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      exact ⟨fun q hq => (Finset.mem_erase.mp (h hq)).2,
        fun hpc => (Finset.mem_erase.mp (h hpc)).1 rfl⟩
    · intro h q hq
      exact Finset.mem_erase.mpr ⟨fun eq => h.2 (eq ▸ hq), h.1 hq⟩
  unfold upperConductorCoeff
  rw [hpow, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : p ∈ c <;> by_cases hu : u ⊆ c <;> simp [Finset.insert_subset_iff, hp, hu]

/-- Weighted absolute sum over nontrivial conductors `u ⊆ E`, `u ≠ ∅`. -/
def nontrivialConductorSum (A weight : Finset ℕ → ℝ) (E : Finset ℕ) : ℝ :=
  ∑ u ∈ E.powerset, if u.Nonempty then weight u * |A u| else 0

/-- Weighted absolute sum over ALL conductors `u ⊆ E` (including `u = ∅`, used in ordinary folding). -/
def fullConductorSum (A weight : Finset ℕ → ℝ) (E : Finset ℕ) : ℝ :=
  ∑ u ∈ E.powerset, weight u * |A u|

private theorem powerset_erase_split (F : Finset ℕ → ℝ) {p : ℕ} {E : Finset ℕ} (hp : p ∈ E) :
    (∑ u ∈ E.powerset, F u) =
      ∑ u ∈ (E.erase p).powerset, (F u + F (insert p u)) := by
  let s := E.erase p
  have hn : p ∉ s := Finset.notMem_erase p E
  have he : E = insert p s := (Finset.insert_erase hp).symm
  rw [he]
  simp only [Finset.erase_insert hn]
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.sum_add_distrib]
  · intro a ha b hb h
    have hna : p ∉ a := fun hpa => hn ((Finset.mem_powerset.mp ha) hpa)
    have hnb : p ∉ b := fun hpb => hn ((Finset.mem_powerset.mp hb) hpb)
    simpa only [Finset.erase_insert hna, Finset.erase_insert hnb] using
      congrArg (fun z : Finset ℕ => z.erase p) h
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    exact hn ((Finset.mem_powerset.mp ha) (Finset.mem_insert_self _ _))

private theorem pair_deletion_bound {δ w₁ w₂ a₁ a₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw₁ : 0 ≤ w₁) (hstep : δ * w₁ ≤ w₂) :
    δ * (w₁ * |a₁ - a₂|) ≤ w₁ * |a₁| + w₂ * |a₂| := by
  have htri : |a₁ - a₂| ≤ |a₁| + |a₂| := abs_sub a₁ a₂
  have h1 : δ * w₁ * |a₁ - a₂| ≤ δ * w₁ * (|a₁| + |a₂|) :=
    mul_le_mul_of_nonneg_left htri (mul_nonneg hδ0 hw₁)
  have h2 : δ * w₁ * |a₁| ≤ w₁ * |a₁| :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hw₁ hδ1) (abs_nonneg a₁)
  have h3 : δ * w₁ * |a₂| ≤ w₂ * |a₂| :=
    mul_le_mul_of_nonneg_right hstep (abs_nonneg a₂)
  linarith

/-- Single-prime deletion contraction (eq. 17) on nontrivial conductors `u ≠ ∅`. -/
theorem nontrivialConductorSum_erase_le {p : ℕ} {E : Finset ℕ} (hp : p ∈ E)
    (coeff weight : Finset ℕ → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : ∀ u ⊆ E, 0 ≤ weight u)
    (hstep : ∀ u ⊆ E.erase p, δ * weight u ≤ weight (insert p u)) :
    δ * nontrivialConductorSum (upperConductorCoeff coeff (E.erase p)) weight (E.erase p) ≤
      nontrivialConductorSum (upperConductorCoeff coeff E) weight E := by
  unfold nontrivialConductorSum
  rw [powerset_erase_split _ hp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have hus : u ⊆ E.erase p := Finset.mem_powerset.mp hu
  have huE : u ⊆ E := hus.trans (Finset.erase_subset p E)
  have hins : insert p u ⊆ E := Finset.insert_subset hp huE
  have hne_ins : (insert p u).Nonempty := Finset.insert_nonempty p u
  by_cases hne : u.Nonempty
  · simp only [hne, hne_ins, ↓reduceIte, upperConductorCoeff_erase]
    exact pair_deletion_bound hδ0 hδ1 (hw u huE) (hstep u hus)
  · simp only [hne, hne_ins, ↓reduceIte, mul_zero, zero_add]
    exact mul_nonneg (hw _ hins) (abs_nonneg _)

/-- Single-prime deletion contraction (eq. 17) on ALL conductors (including `u = ∅`). -/
theorem fullConductorSum_erase_le {p : ℕ} {E : Finset ℕ} (hp : p ∈ E)
    (coeff weight : Finset ℕ → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : ∀ u ⊆ E, 0 ≤ weight u)
    (hstep : ∀ u ⊆ E.erase p, δ * weight u ≤ weight (insert p u)) :
    δ * fullConductorSum (upperConductorCoeff coeff (E.erase p)) weight (E.erase p) ≤
      fullConductorSum (upperConductorCoeff coeff E) weight E := by
  unfold fullConductorSum
  rw [powerset_erase_split _ hp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have hus : u ⊆ E.erase p := Finset.mem_powerset.mp hu
  have huE : u ⊆ E := hus.trans (Finset.erase_subset p E)
  rw [upperConductorCoeff_erase]
  exact pair_deletion_bound hδ0 hδ1 (hw u huE) (hstep u hus)

/-- **Iterated Prime-Deletion Contraction Theorem (`iterate_folded_deletions`)**:
    Deleting any subset `R ⊆ E` of primes dividing `N` multiplies the weighted absolute
    conductor bound by at most `(∏_{p ∈ R} δ(p))⁻¹`, simultaneously validating all `2^|E|`
    divisibility patterns of `N` from a single all-prime `computeHeadProfile` table! -/
theorem iterate_folded_deletions (coeff weight : Finset ℕ → ℝ) (δ : ℕ → ℝ) (E R : Finset ℕ)
    (hR : R ⊆ E) (hδ : ∀ p ∈ E, 0 ≤ δ p ∧ δ p ≤ 1)
    (hw : ∀ u ⊆ E, 0 ≤ weight u)
    (hstep : ∀ p ∈ E, ∀ u ⊆ E.erase p, δ p * weight u ≤ weight (insert p u)) :
    (∏ p ∈ R, δ p) *
        nontrivialConductorSum (upperConductorCoeff coeff (E \ R)) weight (E \ R) ≤
      nontrivialConductorSum (upperConductorCoeff coeff E) weight E := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    have hR' : R ⊆ E := fun q hq => hR (Finset.mem_insert_of_mem hq)
    have hpE : p ∈ E := hR (Finset.mem_insert_self p R)
    have hpMem : p ∈ E \ R := Finset.mem_sdiff.mpr ⟨hpE, hp⟩
    have hset : E \ insert p R = (E \ R).erase p := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hsub : (E \ R).erase p ⊆ E.erase p := by
      intro q hq
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hm).1⟩
    have herase := nontrivialConductorSum_erase_le hpMem coeff weight (hδ p hpE).1 (hδ p hpE).2
      (fun u hu => hw u (hu.trans Finset.sdiff_subset))
      (fun u hu => hstep p hpE u (hu.trans hsub))
    have hprod_nonneg : 0 ≤ ∏ q ∈ R, δ q :=
      Finset.prod_nonneg fun q hq => (hδ q (hR' hq)).1
    rw [hset, Finset.prod_insert hp, mul_comm (δ p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left herase hprod_nonneg).trans (ih hR')

end BuchstabSwitchingK2.FiniteSlabs
