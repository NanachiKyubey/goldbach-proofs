import Goldbach.SieveRange4Defs

/-!
# The double sieve: exceptional exponent `2/15` (below `1/7`)

Shared definitions and interface statements for the 2/15 double-sieve proof.

Target: `Goldbach.goldbach_exceptional_double_sieve`, of type `ds_target`:
for every `θ > 2/15`, `#sumFailures X ≤ C·X^θ` (uses GRH for Dirichlet L-functions).

The method. A minorant `W⁻ ≤ Λ + R` with a nonnegative overshoot `R` on products of five primes, paid
for by a majorant `W⁺ ≥ Λ`:

* `W⁻ = dsW τm false` on `(X/4, X/2]`, `W⁺ = dsW τp true` on `(X/2, X]`: marked rough weights with
  roughness `x^{2/15}`, cells `⌊300 log p / log n⌋`, marks of at most three primes, exact eligibility
  `d^30 ≤ n^17` (level `17/30 = (1 + 2/15)/2`), numerators over `10^4` from a table `τ`.
* `R = dsR τm`: on a squarefree product of five primes `≥ x^{2/15}` it is `log x` times
  `max(dsPoly τm, 0)/10^4` at the cells **relative to `X`**, plus `dsRMax` per prime in a thin band
  below a cell boundary, times a trapezoid in `n` (ramps of length `X/1024`). It is a fixed-box
  weight; its continuous profile is `dsRho`.
* Targets are restricted to `(X, X + X/4]`, so that `n - j ∈ (X/2, X)` for `j ∈ (X/4, X/2]`.
* The tables are data: every statement here is for arbitrary tables, and `dsCertificate τm τp c`
  collects the finite certificates (two sign certificates, two mean certificates, the overshoot mass
  and the positive net `c`). No table is stored in this file.

What is reused: all stage 1–4 definitions (`srI`, `srPhi`, `sr2Z`, `sr2Layer`, `sr3Sort`, `sr3Sym`,
`srUpper`, `srRow`, `srWitness`, …) and the prime-side parameter record `SRParams`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

/-! ## Grid constants and tables -/

/-- Cells per unit exponent. -/
def dsH : ℕ := 300
/-- Lowest cell: `dsL0 / dsH = 2/15`. -/
def dsL0 : ℕ := 40
/-- Level: `dsU / dsH = 17/30 = (1 + 2/15)/2`. -/
def dsU : ℕ := 170
/-- Common denominator of the tables. -/
def dsQ : ℕ := 10000
/-- Bound for the absolute value of a table numerator (`|α| ≤ 4`). -/
def dsTabBound : ℕ := 40000

/-- A table: the numerator over `dsQ` attached to a sorted eligible cell list. -/
abbrev DSTable := List ℕ → ℤ

/-- Index set of a table: one to three cells, all `≥ 40`, with sum `≤ 169`
(the boxes that meet `{Σ u < 17/30}`). -/
def dsEligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 3) && b.all (dsL0 ≤ ·) && b.sum < dsU

/-- Numerator of a cell list (sorted first); `0` off the index set. -/
def dsNum (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := sr3Sort cells
  if dsEligible b then τ b else 0

/-- The value of the mark `S` (a sublist of labels) inside the label list `v` (cell, multiplicity).
With `B_S` the cell sum of `S`, `j = |S|`, `s` the weighted cell sum and `n_f` the number of prime
factors of `v`, `300·Σ_S u ∈ [max(B_S, 300-s+B_S-(n_f-j)), min(B_S+j, 300-s+B_S)]`.
Sure: upper end `≤ 170`. Absent: lower end `≥ 170`. Straddle: the worst sign for the polarity
(`max a 0` for the minorant, `min a 0` for the majorant). -/
def dsMarkValue (τ : DSTable) (plus : Bool) (v S : List (ℕ × ℕ)) : ℤ :=
  let s : ℤ := ((v.map fun e => e.1 * e.2).sum : ℕ)
  let nf : ℤ := ((v.map Prod.snd).sum : ℕ)
  let bs : ℤ := ((S.map Prod.fst).sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (dsH - s + bs)
  let lo := max bs (dsH - s + bs - (nf - j))
  let a := dsNum τ (S.map Prod.fst)
  if hi ≤ dsU then a else if (dsU : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

/-- `dsQ +` the sum of the mark values over all sublists of label positions. -/
def dsPoly (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  dsQ + (v.sublists.map (dsMarkValue τ plus v)).sum

/-- Label lists of composite rough integers without deduction: one entry per distinct prime
(cell, multiplicity); at most seven prime factors; a repeated prime has `2(b+1) > 170`. -/
def dsValid (v : List (ℕ × ℕ)) : Prop :=
  (v.map Prod.fst).Pairwise (· ≤ ·) ∧ 2 ≤ v.length ∧ (v.map Prod.snd).sum ≤ 7 ∧
  (∀ e ∈ v, dsL0 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → dsU < 2 * (e.1 + 1))) ∧
  (v.map fun e => e.1 * e.2).sum < dsH ∧
  dsH < (v.map fun e => e.1 * e.2).sum + (v.map Prod.snd).sum

/-- Squarefree products of exactly five primes: the only lists on which the minorant may overshoot. -/
def dsFive (v : List (ℕ × ℕ)) : Prop := v.length = 5 ∧ ∀ e ∈ v, e.2 = 1

def dsTableOK (τ : DSTable) : Prop := ∀ b : List ℕ, |τ b| ≤ dsTabBound

/-- Sign certificate of the majorant: nonnegative on every composite label list. -/
def dsSignPlus (τ : DSTable) : Prop := ∀ v : List (ℕ × ℕ), dsValid v → 0 ≤ dsPoly τ true v

/-- Sign certificate of the minorant: nonpositive on every composite label list that is not a
squarefree product of five primes. -/
def dsSignMinus (τ : DSTable) : Prop :=
  ∀ v : List (ℕ × ℕ), dsValid v → ¬ dsFive v → dsPoly τ false v ≤ 0

/-- Overshoot numerator of five cells (sorted first): `max(dsPoly, 0)` on lists of the shape of a
five-prime cell list, `0` otherwise. -/
def dsRNum (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if b.length = 5 ∧ b.sum < dsH ∧ dsH < b.sum + 5 then
    max (dsPoly τ false (b.map fun c => (c, 1))) 0 else 0

/-- Sorted `k`-tuples with entries `≥ lo` and `smin ≤ sum ≤ smax`. -/
def dsBoxesBetween : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, smin, _ => if smin = 0 then [([] : List ℕ)] else []
  | k+1, lo, smin, smax =>
    (List.range' lo (smax/(k+1) + 1 - lo)).flatMap fun b =>
      (dsBoxesBetween k b (smin - b) (smax - b)).map (b :: ·)

/-- The mark boxes: sorted cell tuples of length one to three with sum `≤ 169`. -/
def dsMarkBoxes : List (List ℕ) := [1,2,3].flatMap fun k => dsBoxesBetween k dsL0 0 (dsU - 1)

/-- The five-prime cell lists: sorted, entries `≥ 40`, sum in `[296, 299]`. -/
def dsFiveBoxes : List (List ℕ) := dsBoxesBetween 5 dsL0 (dsH - 4) (dsH - 1)

/-- Product of the factorials of the multiplicities of the cells. -/
def dsSym (b : List ℕ) : ℕ := (b.dedup.map fun v => (b.count v).factorial).prod

noncomputable section

/-! ## Parameters -/

def dsTheta : ℝ := 2 / 15
def dsLevel : ℝ := 17 / 30

structure DSParams where
  a : ℝ
  gap : dsTheta < a
  a_le_third : a ≤ 1 / 3

/-- Larger roughness cutoff for the proved stage-2 prefix and rectangle interfaces
(same stopping scale as the physical parameters), as in stages 3 and 4. -/
def DSParams.layoutProxy (p : DSParams) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - dsTheta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - dsTheta) (1 / 15 : ℝ)]

/-- Prime-side parameters: `ν = 1/30`, `r = min(a - 2/15, 1/15)/4`, `λ = r/10`, `ε = λ/100`,
low-arc threshold `x^{1/60}`. Both branches use them. -/
def DSParams.primeSide (p : DSParams) : SRParams := p.layoutProxy.primeSide

/-! ## The two marked rough weights -/

abbrev DSWeight := ℕ → ℕ → ℝ

/-- Cell of the prime `q` relative to `n`. -/
def dsCell (n q : ℕ) : ℕ := ⌊300 * Real.log q / Real.log n⌋₊

def dsLo (plus : Bool) (X : ℕ) : ℕ := if plus then X / 2 else X / 4
def dsHi (plus : Bool) (X : ℕ) : ℕ := if plus then X else X / 2
/-- Support: `(X/4, X/2]` for the minorant, `(X/2, X]` for the majorant. -/
def dsIv (plus : Bool) (X : ℕ) : Finset ℕ := Ioc (dsLo plus X) (dsHi plus X)

/-- Root bands of both supports: a prime with a power `q^j`, `2 ≤ j ≤ 7`, in `(X/4, X]`. -/
def dsRoot (X q : ℕ) : Prop := ∃ j ∈ Icc 2 7, q ^ j ∈ Ioc (X / 4) X

/-- Coefficient of a rough divisor, before multiplying by `log x`. A squarefree divisor counts iff
`d^30 ≤ n^17` (exact eligibility; `dsNum` vanishes on four or more primes). The deductions for
root-band primes and detectable squares have the sign of the polarity. -/
def dsCoeff (τ : DSTable) (plus : Bool) (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X dsTheta) then 0
  else if d = 1 then 1
  else (if Squarefree d ∧ d ^ 30 ≤ n ^ 17 then
          (dsNum τ (d.primeFactorsList.map (dsCell n)) : ℝ) / 10000 else 0) +
       (if plus then 1 else -1) *
        ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
         (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (dsCell n d.sqrt + 1) ≤ 170 then 1024 else 0))

def dsW (τ : DSTable) (plus : Bool) (X n : ℕ) : ℝ :=
  if n ∈ dsIv plus X then Real.log (x X) * srPhi (sr2Z X dsTheta) n *
    ∑ d ∈ n.divisors, dsCoeff τ plus X n d else 0

def dsWC (W : DSWeight) (X n : ℕ) : ℂ := W X n
def dsWhat (W : DSWeight) (X : ℕ) : ℝ → ℂ := expSum (dsWC W X) (Y X)
def dsMassIv (W : DSWeight) (X lo hi : ℕ) : ℝ := ∑ n ∈ Ioc lo hi, W X n

/-! ## The overshoot weight `R`, its profile and its centred sums -/

/-- Cell of a real `t` relative to `X`. -/
def dsCellX (X : ℕ) (t : ℝ) : ℕ := ⌊300 * Real.log t / Real.log (x X)⌋₊

/-- Thin band below the next cell boundary: `x^{(c+1)/300}/4 ≤ t` (and `t < x^{(c+1)/300}` always).
For `n ∈ (X/4, X/2]` a prime of `n` outside the thin bands has the same cell relative to `n` and
to `X`. -/
def dsThin (X : ℕ) (t : ℝ) : Prop := x X ^ (((dsCellX X t : ℝ) + 1) / 300) ≤ 4 * t

/-- Charge per prime in a thin band; it exceeds every overshoot value when `dsTableOK`. -/
def dsRMax : ℝ := 128

/-- Value of the overshoot on five (real) factors. -/
def dsPsi (τ : DSTable) (X : ℕ) (ts : List ℝ) : ℝ :=
  (dsRNum τ (ts.map (dsCellX X)) : ℝ) / 10000 +
    dsRMax * ((ts.countP fun t => decide (dsThin X t) : ℕ) : ℝ)

/-- Trapezoid: `1` on `[x/4, x/2]`, linear ramps of length `x/1024`, `0` outside. -/
def dsRw (X : ℕ) (n : ℝ) : ℝ :=
  max 0 (min 1 (min ((n - (x X / 4 - x X / 1024)) / (x X / 1024))
    ((x X / 2 + x X / 1024 - n) / (x X / 1024))))

/-- Sum of `dsPsi` over the ordered factorizations of `n` into five primes `≥ x^{2/15}`. -/
def dsOrd (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          sr2Z X dsTheta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        dsPsi τ X [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0

/-- The overshoot weight `R'`. On a squarefree product of five primes `≥ x^{2/15}` it equals
`log x · dsRw · dsPsi` of its prime factors. -/
def dsR (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 120 * dsRw X n * dsOrd τ X n

/-- Continuous analogue of the counting function of `dsOrd`: prime measures replaced by
`dt / log t` on `[x^{2/15}, x]`. -/
def dsCont (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X dsTheta : ℝ)..x X, ∫ t₂ in (sr2Z X dsTheta : ℝ)..x X,
    ∫ t₃ in (sr2Z X dsTheta : ℝ)..x X, ∫ t₄ in (sr2Z X dsTheta : ℝ)..x X,
      ∫ t₅ in (sr2Z X dsTheta : ℝ)..x X,
        if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
          dsPsi τ X [t₁, t₂, t₃, t₄, t₅] /
            (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

/-- Profile of `R'`: the continuous mass of `(n-1, n]`, with the same normalization and trapezoid. -/
def dsRho (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 120 * dsRw X n * (dsCont τ X n - dsCont τ X ((n : ℝ) - 1))

/-- `R'` centred by its model `dsRho · (truncated Ramanujan model)`, the same cutoff `srR₀` as the
prime side. -/
def dsfR (τ : DSTable) (X : ℕ) (p₀ : SRParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then ((dsR τ X n - dsRho τ X n * modelR (srR₀ X p₀) n : ℝ) : ℂ) else 0

def dsFR (τ : DSTable) (X : ℕ) (p₀ : SRParams) : ℝ → ℂ := expSum (dsfR τ X p₀) (Y X)

/-- `R'` centred for the step `d`: profile times the density of the integers prime to `d`. -/
def dsStepR (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ :=
  expSum (fun n => ((dsR τ X n : ℝ) : ℂ) - ((dsRho τ X n : ℝ) : ℂ) * unitDensity d n) (Y X) α

/-! ## Targets and the generic whole-factor shell -/

/-- Exceptions in the lower quarter `(X, X + X/4]`. -/
def dsTargetSet (X : ℕ) : Finset ℕ := (sumFailures X).filter fun n => X < n ∧ n ≤ X + X / 4

def dsTargets (X : ℕ) (p : DSParams) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ p.a⌉₊

/-- Usable frequencies of a whole factor `F`: upper spectrum where `|F|` exceeds twice the
envelope `x^e · x/B`. For `F = srF₀` and `e = srEps` this is `srUsable`. -/
def dsUsable (F : ℝ → ℂ) (X : ℕ) (p₀ : SRParams) (e : ℝ) (A : Finset ℕ) : Finset ℕ :=
  (srUpper X A (srBmin X p₀)).filter fun k => 2 * (x X ^ e * (x X / B_k X k)) < ‖F (α_k X k)‖

def dsGood (F : ℝ → ℂ) (X : ℕ) (p₀ : SRParams) (e : ℝ) (A : Finset ℕ) (b : ℕ × ℕ) : Finset ℕ :=
  (dsUsable F X p₀ e A).filter fun k => srHeight X p₀ A b.2 ≤ srRow X A b k

def dsMixed (F : ℝ → ℂ) (W : DSWeight) (X k : ℕ) : ℝ :=
  ‖F (α_k X k)‖ * ‖dsWhat W X (α_k X k)‖

/-- A whole factor: a centred sequence transform for each `X` and parameter record. -/
abbrev DSWhole := ℕ → DSParams → ℝ → ℂ
/-- Its step-centred transforms, for each `X` and step `d`. -/
abbrev DSStep := ℕ → ℕ → ℝ → ℂ

def dsPrimeWhole : DSWhole := fun X p => srF₀ X p.primeSide
def dsPrimeStep : DSStep := fun X d => stepError X d
def dsRWhole (τ : DSTable) : DSWhole := fun X p => dsFR τ X p.primeSide
def dsRStep (τ : DSTable) : DSStep := fun X d => dsStepR τ X d

/-- Global square norm. -/
def dsWholeNorm (F : DSWhole) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : DSParams, sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X p) ≤ C * x X * L X ^ 2

/-- Power saving for the square mass on the low arcs of the spectrum. -/
def dsWholeLow (F : DSWhole) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (F X p) ≤
      x X ^ (1 - (1 / 200 : ℝ))

/-- One envelope for every step on the upper arcs. -/
def dsWholeEnv (F : DSWhole) (St : DSStep) (e : DSParams → ℝ) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
    ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖F X p (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ e p * (x X / B_k X k)

/-- Step-window mass: the restricted variance in its consequence form. The term `x^{-1/8}`
carries the roughness remainder `X H^2 / z_R` (`z_R = x^{2/15}`); it is absent for the primes. -/
def dsWholeWindow (St : DSStep) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ X d : ℕ, 3 ≤ X → 1 ≤ d → d ≤ X →
    ∀ (w : ℝ) (G : Finset ℕ) (Z : ℝ → ℂ), 0 ≤ w → w ≤ 1 / 2 → G ⊆ grid (P X) →
    (∀ k ∈ G, ‖Z (α_k X k)‖ ≤ 2 * ‖St X d (α_k X k)‖) →
    gridMean (P X) (srWitness X G d w) Z ≤
      C * x X * L X ^ K * (max w ((d : ℝ) / x X) + x X ^ (-(1 / 8 : ℝ)))

/-! ## R · Rough counts with seven layers (`1/8 < 2/15 < 1/7`) -/

/-- Buchstab's function on `[1, 8]` as a sum of seven layers. -/
def dsOmega (u : ℝ) : ℝ := ∑ j ∈ Icc 1 7, sr2Layer j u
def dsF (s : ℝ) : ℝ := dsOmega (s / dsTheta) / dsTheta

def ds_delay : Prop :=
  ContinuousOn dsOmega (Set.Icc 1 8) ∧
  (∀ u ∈ Set.Icc (1 : ℝ) 2, dsOmega u = 1/u) ∧
  (∀ u ∈ Set.Icc (2 : ℝ) 8, u * dsOmega u = 1 + ∫ v in (1 : ℝ)..(u-1), dsOmega v) ∧
  ∀ u ∈ Set.Ioo (2 : ℝ) 8, HasDerivAt (fun v => v * dsOmega v) (dsOmega (u-1)) u

def ds_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → dsTheta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 7,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X dsTheta y b c j / ((c-b)*y) -
        sr2Layer j (s/dsTheta) / dsTheta| ≤ C / L X

def ds_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → dsTheta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X dsTheta y b c / ((c-b)*y) - dsF s| ≤ C / L X

/-! ## C · Limits of the means and their integer certificates -/

def dsIntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/300..((b:ℝ)+1)/300, dsIntBox g bs (s-u) / u

/-- Leaf of the limit: exact eligibility `Σ u ≤ 17/30` is `s = 1 - Σ u ≥ 13/30`. -/
def dsClip (s : ℝ) : ℝ := if 13 / 30 ≤ s then dsF s else 0

def dsBoxCoeff (τ : DSTable) (b : List ℕ) : ℝ := (dsNum τ b : ℝ) / (10000 * (sr3Sym b : ℝ))

/-- Linear part of the limiting mean. -/
def dsLin (τ : DSTable) : ℝ := (dsMarkBoxes.map fun b => dsBoxCoeff τ b * dsIntBox dsClip b 1).sum

/-- Limiting mean of `dsW τ plus` in units of the prime mass (both polarities). -/
def dsLimit (τ : DSTable) : ℝ := dsF 1 + dsLin τ

/-- Density mesh `19200 = 64 · 300`, `2560 = 19200 · 2/15`; scale `10^12`. -/
def dsGridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 2560 5120, f i = 10^12) ∧
  ∀ i ∈ Icc 5121 19200, let j := i-2560
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

/-- Boxes with the midpoint rule on the whole cube: `Σ(b+1) ≤ 170`, and triples with `Σ b = 168`. -/
def dsCubeBox (b : List ℕ) : Bool :=
  b.sum + b.length ≤ dsU || (b.length == 3 && b.sum == dsU - 2)

/-- Boxes cut by `Σ u = 17/30`: low corners (`Σ b = 169`) and high corners (triples, `Σ b = 168`). -/
def dsSimplexBox (b : List ℕ) : Bool := dsU < b.sum + b.length

def dsMidTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℤ :=
  let i := (600 - 2*b.sum - b.length)*32
  let den := 10000*i*sr3Sym b*(b.map fun v => 2*v+1).prod
  (dsNum τ b * (2:ℤ)^b.length * 19200 * (f i : ℤ)) / (den : ℤ)

def dsErrorTerm (τ : DSTable) (b : List ℕ) : ℕ :=
  let den := 10000 * sr3Sym b * b.prod
  (10^8 * b.length * (dsNum τ b).natAbs + den - 1) / den

/-- `⌊10^12 ×` a lower bound for `dsBoxCoeff τ b · (±1) · (corner-simplex integral)⌋`, sign `+` for
`Σ b = 169`. On the simplex the density lies within `2/10^5 + 18/600 = 3002/10^5` of its grid
value at the mesh node `ic`, and the cell product lies between `∏ b` and `∏ b·(1+1/(k m))^k`
(low corner), between `∏(b+1)·m/(m+1)` and `∏(b+1)` (high corner), `m = min b`. -/
def dsSimplexTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℤ :=
  let k := b.length
  let m := b.foldr min 300
  let low := b.sum = 169
  let ic := if low then (600 - 2*b.sum - 1)*32 else (600 - 2*b.sum - 5)*32
  let c : ℤ := if low then dsNum τ b else -dsNum τ b
  let base : ℤ := 19200 * (f ic : ℤ)
  let dev : ℤ := 30020000000 * (ic : ℤ)
  let pb := b.prod
  let pb1 := (b.map (· + 1)).prod
  let (nf, pn, pd) : ℤ × ℕ × ℕ :=
    if 0 ≤ c then
      (base - dev, if low then pb * (k*m+1)^k else pb1, if low then (k*m)^k else 1)
    else
      (base + dev, if low then pb else pb1 * m, if low then 1 else m + 1)
  (c * nf * (pd : ℤ)) / ((10000 * sr3Sym b * k.factorial * ic * pn : ℕ) : ℤ)

/-- Midpoint remainder constant `1300 / (24 · 300^2)` and grid error `2 / 10^5`. -/
def dsBoxRemainder : ℝ := 1300 / (24 * 300^2)
def dsGridErr : ℝ := 2 / 10^5

/-- Integer lower bound for `dsLin τ` from a density grid `f`. -/
def dsMeanLB (τ : DSTable) (f : ℕ → ℕ) : ℝ :=
  ((((dsMarkBoxes.filter dsCubeBox).map (dsMidTerm τ f)).sum : ℤ) : ℝ) / 10^12 -
    (dsBoxRemainder + dsGridErr) *
      ((((dsMarkBoxes.filter dsCubeBox).map (dsErrorTerm τ)).sum : ℕ) : ℝ) / 10^8 +
    ((((dsMarkBoxes.filter dsSimplexBox).map (dsSimplexTerm τ f)).sum : ℤ) : ℝ) / 10^12

/-- Grid error of the integer density array, including the node `s = 1`. -/
def ds_grid_error : Prop :=
  ds_delay → ∀ f : ℕ → ℕ, dsGridOK f → ∀ i : ℕ, i ∈ Icc 2560 19200 →
    |dsF ((i:ℝ)/19200) - 19200 * (f i : ℝ) / (10^12 * (i:ℝ))| ≤ dsGridErr

/-- The certified lower bound of the linear part, for every table. An upper bound for a table is
this statement for the negated table. -/
def ds_mean_lower : Prop :=
  ds_delay → ∀ (τ : DSTable) (f : ℕ → ℕ), dsTableOK τ → dsGridOK f → dsMeanLB τ f ≤ dsLin τ

def dsNeg (τ : DSTable) : DSTable := fun b => -τ b

/-- Irwin–Hall density of five uniform variables at an integer. -/
def dsIH5 (σ : ℕ) : ℝ :=
  if σ = 1 ∨ σ = 4 then 1 / 24 else if σ = 2 ∨ σ = 3 then 11 / 24 else 0

/-- Certified upper bound for the limiting density of the overshoot: on a five-prime cell list `b`
the density of integers is at most `300 · IH5(300 - Σ b) / (D(b) ∏ b)`. -/
def dsRMass (τ : DSTable) : ℝ :=
  (dsFiveBoxes.map fun b => (dsRNum τ b : ℝ) / 10000 *
    (300 * dsIH5 (300 - b.sum)) / ((dsSym b : ℝ) * (b.prod : ℝ))).sum

/-- Certified net main term of the double sieve: lower bound of the mean of the minorant minus
(upper bound of the mean of the majorant) × (ramp factor) × (overshoot mass). -/
def dsNet (τm τp : DSTable) (f : ℕ → ℕ) : ℝ :=
  ((f 19200 : ℝ) / 10^12 - dsGridErr + dsMeanLB τm f) -
    ((f 19200 : ℝ) / 10^12 + dsGridErr - dsMeanLB (dsNeg τp) f) * (129 / 128) * dsRMass τm

/-- All finite certificates of a pair of tables with net main term at least `c`. -/
def dsCertificate (τm τp : DSTable) (c : ℝ) : Prop :=
  dsTableOK τm ∧ dsTableOK τp ∧ dsSignMinus τm ∧ dsSignPlus τp ∧
    ∃ f : ℕ → ℕ, dsGridOK f ∧ c ≤ dsNet τm τp f

/-! ## M · The physical weights: signs, classes, means -/

/-- Minorant: `log x` on primes, at most `R'` on every other integer. -/
def dsSignsMinus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv false X → dsW τ false X n = 0) ∧ |dsW τ false X n| ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv false X → n.Prime → dsW τ false X n = Real.log (x X)) ∧
    (¬ n.Prime → dsW τ false X n ≤ dsR τ X n) ∧
    (dsW τ false X n ≠ 0 → srPhi (sr2Z X dsTheta) n = 1)

/-- Majorant: `log x ≥ Λ` on primes of `(X/2, X]`, nonnegative everywhere. -/
def dsSignsPlus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv true X → dsW τ true X n = 0) ∧ 0 ≤ dsW τ true X n ∧
    dsW τ true X n ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv true X → n.Prime → dsW τ true X n = Real.log (x X)) ∧
    (dsW τ true X n ≠ 0 → srPhi (sr2Z X dsTheta) n = 1)

def ds_signs_minus : Prop := ∀ τ : DSTable, dsTableOK τ → dsSignMinus τ → dsSignsMinus τ
def ds_signs_plus : Prop := ∀ τ : DSTable, dsTableOK τ → dsSignPlus τ → dsSignsPlus τ

/-- Size and support of `R'`. -/
def ds_R_basic : Prop :=
  ∀ τ : DSTable, dsTableOK τ → sr2Eventually fun X => ∀ n : ℕ,
    0 ≤ dsR τ X n ∧ dsR τ X n ≤ 1000 * Real.log (x X) ∧ (dsR τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)

/-- Class distribution on every subinterval of the support, moduli up to `srR₀`. -/
def ds_classes : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (p : DSParams),
    sr2Eventually fun X => ∀ d b lo hi : ℕ, 1 ≤ d → d ≤ srR₀ X p.primeSide →
      dsLo plus X ≤ lo → lo ≤ hi → hi ≤ dsHi plus X →
      ‖classSum (dsWC (dsW τ plus) X) lo hi d b -
          (dsMassIv (dsW τ plus) X lo hi : ℂ) * dens d b‖ ≤
        x X ^ (1 - dsTheta/2 + srEps p.primeSide)

def dsPrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X dsTheta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ dsCell X q = b),
      dsPrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

/-- Prime sums over cells converge to box integrals; the fixed-ratio bands at the cell boundaries
have vanishing reciprocal mass. The leaves of the mark boxes lie in `[2/5, 1]`. -/
def ds_prime_harmonic : Prop :=
  (∀ b ∈ dsMarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (2/5) 1) →
    Tendsto (fun X : ℕ => dsPrimeBox X g b [] 1) atTop (𝓝 (dsIntBox g b 1))) ∧
  ∀ u ∈ Set.Icc dsTheta dsLevel, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

/-- Mean of either weight on every fixed subinterval of its support. -/
def ds_marked_mean : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (β γ : ℝ),
    (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ β → β < γ → γ ≤ (if plus then (1 : ℝ) else 1 / 2) →
    Tendsto (fun X : ℕ =>
      dsMassIv (dsW τ plus) X ⌊β * x X⌋₊ ⌊γ * x X⌋₊ / ((γ - β) * x X)) atTop (𝓝 (dsLimit τ))

/-! ## E · Prefix identity, Type I part and rectangles of either weight -/

def dsSmall (X : ℕ) (p : DSParams) (e : ℕ) : ℝ :=
  if sr2Smooth X dsTheta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def dsStop (X : ℕ) (p : DSParams) (s : ℕ) : Prop :=
  sr2Smooth X dsTheta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def dsRects (plus : Bool) (X : ℕ) (p : DSParams) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, dsStop X p s ∧ v*s ∈ dsIv plus X

abbrev DSType := ℕ → DSParams → ℝ → ℂ
abbrev DSRectangle := ℕ → DSParams → (ℕ × ℕ) → ℝ → ℂ

def dsTypeICoeff (τ : DSTable) (plus : Bool) (X : ℕ) (p : DSParams) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, dsCoeff τ plus X (k*u) d * dsSmall X p (k/d)
def dsTypeI (τ : DSTable) (plus : Bool) : DSType := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (dsLo plus X / k) (dsHi plus X / k),
    (dsTypeICoeff τ plus X p k u : ℂ) * e ((k:ℝ)*u*α)
def dsRect (τ : DSTable) (plus : Bool) : DSRectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if dsStop X p s ∧ v*s ∈ dsIv plus X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      dsCoeff τ plus X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def ds_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : DSParams), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X dsTheta) n = (∑ e ∈ n.divisors, dsSmall X p e) +
      ∑ s ∈ n.divisors.filter (dsStop X p), srMu s * srPhi (srLeast X s) (n/s)

def dsRectSizes (plus : Bool) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X =>
    (dsRects plus X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ dsRects plus X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (dsTheta + srR p.primeSide)
def ds_rect_sizes : Prop := ∀ plus : Bool, dsRectSizes plus

/-- Interval structure of the Type I coefficient (one more endpoint per mark: the eligibility cut). -/
def ds_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (p : DSParams),
    sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (dsLo plus X / k) (dsHi plus X / k)
    (∀ u ∈ U, dsTypeICoeff τ plus X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (dsLevel + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, dsTypeICoeff τ plus X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def dsDecomp (plus : Bool) (W : DSWeight) (T : DSType) (R : DSRectangle) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X p α + ∑ b ∈ dsRects plus X p, R X p b α
def ds_decomposition : Prop :=
  ∀ (τ : DSTable) (plus : Bool), dsDecomp plus (dsW τ plus) (dsTypeI τ plus) (dsRect τ plus)

def dsModes (plus : Bool) (R : DSRectangle) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ b ∈ dsRects plus X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def ds_rect_modes : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ plus : Bool, dsModes plus (dsRect τ plus)

def ds_typeI_level : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (p : DSParams),
    sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖dsTypeI τ plus X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (dsLevel + srR p.primeSide) + x X / B_k X k)

def dsTypeMass (T : DSType) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (dsTheta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def ds_typeI_mass : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ plus : Bool, dsTypeMass (dsTypeI τ plus)

/-! ## T, B, V · GRH inputs for the overshoot weight -/

/-- T. Prime sums twisted by `n^{-iτ}`, uniformly in the twist (`τ = 0` is
`vonMangoldt_character_bound`). Needs a truncated Perron formula for `-L'/L(s + iτ, χ)` and a
contour shift to `Re s = 1/4` (zeros and the pole at `1 - iτ` only). -/
def ds_twisted_prefix : Prop :=
  DirichletLZerosOnLine → ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (τ u : ℝ), 2 ≤ u →
    ‖(∑ n ∈ Icc 1 ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) *
          (n : ℂ) ^ (-(τ * Complex.I))) -
        (if χ = 1 then (u : ℂ) ^ (1 - τ * Complex.I) / (1 - τ * Complex.I) else 0)‖ ≤
      K * Real.sqrt u * Real.log (2 * q * u * (|τ| + 2)) ^ 2

/-- Ordered five-fold product of primes in real intervals `(lo i, hi i]`, twisted by a character. -/
def dsBoxCount {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 5 → ℝ) (n : ℕ) : ℂ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          (∀ i : Fin 5, lo i < (![(p₁ : ℝ), p₂, p₃, p₄, p₅] i) ∧
            (![(p₁ : ℝ), p₂, p₃, p₄, p₅] i) ≤ hi i) then χ (n : ZMod q) else 0

/-- Its continuous counting function. -/
def dsBoxCont (lo hi : Fin 5 → ℝ) (y : ℝ) : ℝ :=
  ∫ t₁ in (lo 0)..(hi 0), ∫ t₂ in (lo 1)..(hi 1), ∫ t₃ in (lo 2)..(hi 2),
    ∫ t₄ in (lo 3)..(hi 3), ∫ t₅ in (lo 4)..(hi 4),
      if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
        1 / (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

/-- B. Window variance of a prime box, for every character of every modulus `d ≤ X`: the
principal character keeps the remainder `X h^2 / z`. Uniform in the box. -/
def ds_box_window : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X dsTheta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0))

/-- V. Restricted step variance of `R'` (the analogue of `ps_step_window`). -/
def ds_step_window : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ τ : DSTable, dsTableOK τ →
    ∀ X d length : ℕ, 3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X))
        (fun α => dsStepR τ X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))

/-! ## A · The overshoot weight as a whole factor; its profile -/

/-- The profile is nonnegative, bounded, of bounded variation, supported like `R'`. -/
def ds_rho_regular : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, dsTableOK τ → sr2Eventually fun X =>
    (∀ n : ℕ, 0 ≤ dsRho τ X n ∧ dsRho τ X n ≤ C ∧ (dsRho τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |dsRho τ X (n + 1) - dsRho τ X n|) ≤ C

/-- Total mass of the profile: at most `(129/128)·dsRMass` in units of `x/4`. -/
def ds_rho_mass : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
    (∑ n ∈ Icc 1 (Y X), dsRho τ X n) ≤ (129 / 128 * dsRMass τ + η) * (x X / 4)

def ds_R_norm : Prop := ∀ τ : DSTable, dsTableOK τ → dsWholeNorm (dsRWhole τ)
def ds_R_low : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → dsWholeLow (dsRWhole τ)
def ds_R_envelope : Prop :=
  ∀ τ : DSTable, dsTableOK τ →
    dsWholeEnv (dsRWhole τ) (dsRStep τ) (fun p => 2 * srEps p.primeSide)
def ds_R_window : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → dsWholeWindow (dsRStep τ)

/-- The prime side as a whole factor (stage 1 inputs in the generic form). -/
def ds_prime_whole : Prop :=
  DirichletLZerosOnLine →
    dsWholeNorm dsPrimeWhole ∧ dsWholeLow dsPrimeWhole ∧
    dsWholeEnv dsPrimeWhole dsPrimeStep (fun p => srEps p.primeSide) ∧
    dsWholeWindow dsPrimeStep

/-! ## G · Pointwise comparison, joint model gap, two-branch test -/

/-- At an exception in the lower quarter: `(W⁻ * Λ)(n) - (R' * W⁺)(n) ≤ C √x L^3`. -/
def ds_pointwise : Prop :=
  ∀ τm τp : DSTable, dsSignsMinus τm → dsSignsPlus τp → ds_R_basic →
    dsTableOK τm → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (addCount (dsWC (dsW τm false) X) vM (Y X) n).re -
        (addCount (fun j => ((dsR τm X j : ℝ) : ℂ)) (dsWC (dsW τp true) X) (Y X) n).re ≤
        C * Real.sqrt (x X) * L X ^ 3

/-- Model coefficient of the minorant (as stages 3 and 4). -/
def ds_model_minus : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → dsSignsMinus τ →
    ∀ p : DSParams, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
      let R := srR₀ X p.primeSide
      |(addCount (dsWC (dsW τ false) X) (model R) (Y X) n).re -
          dsMassIv (dsW τ false) X (X / 4) (X / 2) * singularTrunc R n| ≤
        x X ^ (1 - dsTheta/2 + srNu p.primeSide + 2*srEps p.primeSide)

/-- Model coefficient of the overshoot against the majorant: singular series times the profile
convolution, by the class distribution of `W⁺` and partial summation against the profile. -/
def ds_model_plus : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, dsTableOK τm → dsTableOK τp → dsSignsPlus τp →
    ∀ p : DSParams, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      let R := srR₀ X p.primeSide
      |(addCount (fun j => ((dsRho τm X j * modelR R j : ℝ) : ℂ))
            (dsWC (dsW τp true) X) (Y X) n).re -
          singularTrunc R n * ∑ j ∈ Icc 1 (Y X), dsRho τm X j * dsW τp true X (n - j)| ≤
        x X ^ (1 - dsTheta/2 + srNu p.primeSide + 3*srEps p.primeSide)

/-- Profile convolution: at most (mean of the majorant) × (mass of the profile). -/
def ds_profile_convolution : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, dsTableOK τm → dsTableOK τp → dsSignsPlus τp →
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (∑ j ∈ Icc 1 (Y X), dsRho τm X j * dsW τp true X (n - j)) ≤
        dsLimit τp * (∑ j ∈ Icc 1 (Y X), dsRho τm X j) + η * x X

/-- The joint gap: `(W⁻ * f₀)(n) - ((R' - g_R) * W⁺)(n) ≤ -c x` at every exception. -/
def dsGap (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DSParams, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    (addCount (dsWC (dsW τm false) X) (srf₀ X p.primeSide) (Y X) n).re -
      (addCount (dsfR τm X p.primeSide) (dsWC (dsW τp true) X) (Y X) n).re ≤ -(c * x X)

/-- From a certificate with net `c` the gap holds with `c/16` (units: the net is in units of
`x/4`; a factor `1/4` is left as margin). -/
def ds_gap : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → dsCertificate τm τp c → dsGap τm τp (c / 16)

/-- Two-branch test: one of the two mixed integrals carries the gap. -/
def dsTest (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ,
    dsTargets X p A → c * x X * m A ≤
      srAvg X (grid (P X)) (fun k => dsMixed (dsPrimeWhole X p) (dsW τm false) X k *
        ‖gridFourier (Aℤ A) (P X) k‖) +
      srAvg X (grid (P X)) (fun k => dsMixed (dsRWhole τm X p) (dsW τp true) X k *
        ‖gridFourier (Aℤ A) (P X) k‖)
def ds_mixed_test : Prop := ∀ (τm τp : DSTable) (c : ℝ), dsGap τm τp c → dsTest τm τp c

/-! ## F · The generic closing for one whole factor and one decomposed weight -/

def dsNorm (W : DSWeight) : Prop :=
  ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (dsWhat W X) ≤ C * x X * L X ^ 2
def ds_weight_norm : Prop :=
  ∀ τ : DSTable, (dsSignsMinus τ → dsNorm (dsW τ false)) ∧ (dsSignsPlus τ → dsNorm (dsW τ true))

/-- A branch is dead: its mixed integral against the spectrum of any target set is below `c x m`.
Mass on the usable set, bad rows, a good rectangle, fine triples, a common step and the
step-window bound, for an arbitrary whole factor and an arbitrary decomposed weight. -/
def dsBranchDead (F : DSWhole) (W : DSWeight) (c : ℝ) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
    srAvg X (grid (P X)) (fun k => dsMixed (F X p) W X k * ‖gridFourier (Aℤ A) (P X) k‖) <
      c * x X * m A

def ds_branch : Prop :=
  ∀ (F : DSWhole) (St : DSStep) (e : DSParams → ℝ) (plus : Bool) (W : DSWeight) (T : DSType)
    (R : DSRectangle) (c : ℝ), 0 < c →
    (∀ p : DSParams, srEps p.primeSide ≤ e p ∧ e p ≤ 2 * srEps p.primeSide) →
    dsWholeNorm F → dsWholeLow F → dsWholeEnv F St e → dsWholeWindow St →
    dsRectSizes plus → dsNorm W → dsDecomp plus W T R → dsModes plus R → dsTypeMass T →
    dsBranchDead F W c

/-- No target set of size `⌈x^a⌉` in the lower quarter. -/
def ds_no_subset : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → dsTest τm τp c →
    dsBranchDead dsPrimeWhole (dsW τm false) (c / 2) →
    dsBranchDead (dsRWhole τm) (dsW τp true) (c / 2) →
    DirichletLZerosOnLine → ∀ p : DSParams, sr2Eventually fun X =>
      ∀ A : Finset ℕ, ¬ dsTargets X p A

/-- Four lower quarters cover `[X, 2X]`. -/
def ds_cover : Prop :=
  ∀ (a : ℝ) (X₁ : ℕ), 0 ≤ a → (∀ X : ℕ, X₁ ≤ X → (dsTargetSet X).card < ⌈x X ^ a⌉₊) →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ a

/-- Type reserved for `Goldbach.goldbach_exceptional_double_sieve`. -/
def ds_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, dsTheta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-- The analytic theorem: any certified pair of tables gives the target. -/
def ds_target_of_certificate : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → dsCertificate τm τp c → ds_target

end

/-! ## Sanity checks -/

example : dsTheta = (dsL0 : ℝ) / dsH := by norm_num [dsTheta, dsL0, dsH]
example : dsLevel = (1 + dsTheta) / 2 := by norm_num [dsLevel, dsTheta]
example : dsLevel = (dsU : ℝ) / dsH := by norm_num [dsLevel, dsU, dsH]
example : (1 : ℝ) / 8 < dsTheta ∧ dsTheta < 1 / 7 := by norm_num [dsTheta]
/-- Exact eligibility `d^300 ≤ n^170` is `d^30 ≤ n^17`; `d^30 = n^17` is impossible for
squarefree `d > 1`, `d ∣ n` (`17 ∤ 30`). -/
example : Nat.gcd 300 170 = 10 ∧ 300 / 10 = 30 ∧ 170 / 10 = 17 ∧ ¬ (17 ∣ 30) := by decide
/-- Seven rough primes fit below `x` and eight do not; four rough primes have cell sum `≥ 160`. -/
example : 7 * dsL0 < dsH ∧ dsH < 8 * dsL0 ∧ 4 * dsL0 ≤ dsU - 1 := by decide
/-- A repeated prime without square deduction has cell `≥ 85`. -/
example : ∀ b : ℕ, b < 85 → 2 * (b + 1) ≤ dsU := by decide
example : dsEligible [40] = true ∧ dsEligible [169] = true ∧ dsEligible [170] = false := by decide
example : dsEligible [40, 40, 89] = true ∧ dsEligible [40, 40, 90] = false := by decide
example : dsEligible [40, 40, 40, 40] = false ∧ dsEligible [39, 50] = false := by decide
example : dsCubeBox [40, 129] = false ∧ dsSimplexBox [40, 129] = true ∧
    dsCubeBox [40, 128] = true ∧ dsSimplexBox [40, 128] = false := by decide
example : dsCubeBox [40, 40, 88] = true ∧ dsSimplexBox [40, 40, 88] = true ∧
    dsCubeBox [40, 40, 89] = false ∧ dsSimplexBox [40, 40, 89] = true := by decide
/-- Density mesh: `19200 = 64·300`, `2560 = 19200·2/15`, midpoint node of a box
`i = 32(600 - 2Σb - k)`; the amplification `(N - m₀)/m₀ = 13/2`. -/
example : 64 * 300 = 19200 ∧ 15 * 2560 = 2 * 19200 ∧ 2 * (19200 - 2560) = 13 * 2560 := by decide
example : (600 - 2*169 - 1) * 32 = 8352 ∧ (600 - 2*168 - 5) * 32 = 8288 ∧ 2560 ≤ 8288 := by
  decide
/-- The simplex deviation `2/10^5 + 18/600 = 3002/10^5` in the units of `dsSimplexTerm`. -/
example : (2 : ℚ) / 10^5 + 18 / 600 = 30020000000 / 10^12 := by norm_num
/-- Deductions dominate: at most `7 + 21 + 35 = 63` marks of size `≤ 4`. -/
example : 1 + 63 * 4 < 1024 ∧ 1 + 63 * 4 + 14 * 1024 ≤ 16000 := by decide
/-- Mark boxes: 130 singles, 2070 pairs, 4014 triples. -/
example : (dsBoxesBetween 1 dsL0 0 (dsU - 1)).length = 130 := by decide +kernel
example : (dsBoxesBetween 2 40 0 169).length = 2070 := by decide +kernel
/-- A toy table: `-1` on every single. Semiprime `(40, 259)`: `10000 - 10000 = 0`; the cell `259`
is not eligible, and the pair is absent. -/
example : dsPoly (fun b => if b.length = 1 then -10000 else 0) false [(40, 1), (259, 1)] = 0 := by
  decide +kernel
example : dsRNum (fun _ => 0) [60, 59, 60, 59, 60] = 10000 := by decide +kernel
example : dsRNum (fun _ => 0) [60, 60, 60, 60, 60] = 0 := by decide +kernel
example : dsSym [40, 40, 41, 41, 41] = 12 := by decide +kernel
example : dsIH5 1 + dsIH5 2 + dsIH5 3 + dsIH5 4 = 1 := by norm_num [dsIH5]

end Goldbach

/-!
## Dependency map (arrows: inputs → consumers).

* R: `ds_delay`, `ds_rough_layers → ds_rough_count` (copies of the stage-3/4 rough modules with
  eight in place of seven).
* C: `ds_delay → ds_grid_error`; `ds_delay`, `ds_grid_error → ds_mean_lower` (stage-4 midpoint
  and corner-simplex rules for an arbitrary table).
* Data (no incoming edges): tables `τm`, `τp`; `dsTableOK`, `dsSignMinus τm`, `dsSignPlus τp`, a
  grid `f` with `dsGridOK f`, and the integer sums of `dsMeanLB τm f`, `dsMeanLB (dsNeg τp) f`,
  `dsRMass τm`; together `dsCertificate τm τp (1/50)`.
* M: sign certificates → `ds_signs_minus`, `ds_signs_plus`, `ds_R_basic`; prime character prefixes
  → `ds_classes`; `ds_rough_count`, `ds_delay`, `ds_prime_harmonic → ds_marked_mean`.
* E: `ds_prefix_identity → ds_decomposition`; `ds_typeI_coeff → ds_typeI_level → ds_typeI_mass`;
  `ds_rect_sizes`; `ds_rect_modes`.
* T → B → V: `ds_twisted_prefix → ds_box_window → ds_step_window`.
* A: `ds_rho_regular`, `ds_rho_mass` (calculus); `ds_R_norm`; `ds_step_window → ds_R_window →
  ds_R_low`; `ds_rho_regular → ds_R_envelope`; `ds_prime_whole` (stage 1).
* G: signs → `ds_pointwise`; `ds_classes → ds_model_minus`, `ds_model_plus`; `ds_marked_mean`,
  `ds_rho_regular → ds_profile_convolution`; these, `ds_rho_mass`, `ds_mean_lower`,
  `ds_grid_error` and the certificate → `ds_gap → ds_mixed_test`.
* F: `ds_weight_norm`; `ds_branch` (generic); `ds_no_subset`; `ds_cover`;
  everything → `ds_target_of_certificate`; with the data module → `ds_target`.
-/
