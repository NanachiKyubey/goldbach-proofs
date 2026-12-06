import Goldbach.DoubleSieveDefs
import Goldbach.EnergyKDefs

/-!
# Double sieve 4: exceptional exponent `83/641` (below `7/54`)

Shared definitions and interface statements for the 83/641 double-sieve proof.

Target: `Goldbach.goldbach_exceptional_double_sieve4`, of type `ds4_target`:
for every `θ > 83/641`, `#sumFailures X ≤ C·X^θ` (uses GRH for Dirichlet L-functions).

Changes against `DoubleSieveDefs` (exponent `2/15`):
* grid `H = 641`, lowest cell `83`, level `U = 362` (`362/641 = (1 + 83/641)/2`), eligibility `d^641 ≤ n^362`;
* marks of one to **four** primes; tables over `10^8` with `|τ| ≤ 5`;
* the overshoot `R = R₂ + R₅` lives on squarefree products of **two and five** primes `≥ x^{83/641}`; thin
  charge `256` per prime;
* the overshoot mass is bounded with the symmetric chord bound (Lemma R5), not by the cell maximum;
* the limits of the means are certified by a second-order rule exact in the factors `1/u` (Lemma M1) with cut
  boxes subdivided `4^k` (Lemma M2), on a density mesh `82048 = 128·641`.
Every statement is for arbitrary tables; no table is stored here. Reused unchanged from `DoubleSieveDefs`:
`DSTable`, `dsBoxesBetween`, `dsSym`, `dsIH5`, `dsIv`, `dsLo`, `dsHi`, `dsRoot`, `DSWeight`, `dsWC`, `dsWhat`,
`dsMassIv`, `dsRw`, `dsTargetSet`, `dsUsable`, `dsGood`, `dsMixed`, `DSStep`, `dsPrimeStep`, `dsWholeWindow`,
`dsOmega`, `ds_delay`, `dsNeg`, `dsNorm`, `ds_twisted_prefix`, `dsBoxCount`, `dsBoxCont`, `ds_cover`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

/-! ## Grid constants and tables -/

/-- Cells per unit exponent. -/
def ds4H : ℕ := 641
/-- Lowest cell: `ds4L0 / ds4H = 83/641`. -/
def ds4L0 : ℕ := 83
/-- Level: `ds4U / ds4H = 362/641 = (1 + 83/641)/2`. -/
def ds4U : ℕ := 362
/-- Common denominator of the tables. -/
def ds4Q : ℕ := 100000000
/-- Bound for the absolute value of a table numerator (`|α| ≤ 5`). -/
def ds4TabBound : ℕ := 500000000

/-- Index set of a table: one to four cells, all `≥ 83`, with sum `≤ 361`. -/
def ds4Eligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 4) && b.all (ds4L0 ≤ ·) && b.sum < ds4U

/-- Numerator of a cell list (sorted first); `0` off the index set. -/
def ds4Num (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if ds4Eligible b then τ b else 0

/-- The value of the mark `S` inside the label list `v` (cell, multiplicity), as `dsMarkValue` with
`641`/`362`: `641·Σ_S u ∈ [max(B_S, 641-s+B_S-(n_f-j)), min(B_S+j, 641-s+B_S)]`. -/
def ds4MarkValue (τ : DSTable) (plus : Bool) (v S : List (ℕ × ℕ)) : ℤ :=
  let s : ℤ := ((v.map fun e => e.1 * e.2).sum : ℕ)
  let nf : ℤ := ((v.map Prod.snd).sum : ℕ)
  let bs : ℤ := ((S.map Prod.fst).sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (ds4H - s + bs)
  let lo := max bs (ds4H - s + bs - (nf - j))
  let a := ds4Num τ (S.map Prod.fst)
  if hi ≤ ds4U then a else if (ds4U : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

/-- `ds4Q +` the sum of the mark values over all sublists of label positions. -/
def ds4Poly (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  ds4Q + (v.sublists.map (ds4MarkValue τ plus v)).sum

/-- Label lists of composite rough integers without deduction (at most seven prime factors; a repeated
prime has `2(b+1) > 362`). -/
def ds4Valid (v : List (ℕ × ℕ)) : Prop :=
  (v.map Prod.fst).Pairwise (· ≤ ·) ∧ 2 ≤ v.length ∧ (v.map Prod.snd).sum ≤ 7 ∧
  (∀ e ∈ v, ds4L0 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → ds4U < 2 * (e.1 + 1))) ∧
  (v.map fun e => e.1 * e.2).sum < ds4H ∧
  ds4H < (v.map fun e => e.1 * e.2).sum + (v.map Prod.snd).sum

/-- Squarefree products of exactly two or five primes: the lists on which the minorant may overshoot. -/
def ds4Over (v : List (ℕ × ℕ)) : Prop := (v.length = 2 ∨ v.length = 5) ∧ ∀ e ∈ v, e.2 = 1

def ds4TableOK (τ : DSTable) : Prop := ∀ b : List ℕ, |τ b| ≤ ds4TabBound

/-- Sign certificate of the majorant: nonnegative on every composite label list. -/
def ds4SignPlus (τ : DSTable) : Prop := ∀ v : List (ℕ × ℕ), ds4Valid v → 0 ≤ ds4Poly τ true v

/-- Sign certificate of the minorant: nonpositive off the squarefree two- and five-prime lists. -/
def ds4SignMinus (τ : DSTable) : Prop :=
  ∀ v : List (ℕ × ℕ), ds4Valid v → ¬ ds4Over v → ds4Poly τ false v ≤ 0

/-- Overshoot numerator of `k` cells (sorted first): `max(ds4Poly, 0)` on lists of the shape of a
squarefree `k`-prime cell list, `0` otherwise. Used for `k = 2` and `k = 5`. -/
def ds4RNum (τ : DSTable) (k : ℕ) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if b.length = k ∧ b.sum < ds4H ∧ ds4H < b.sum + k then
    max (ds4Poly τ false (b.map fun c => (c, 1))) 0 else 0

/-- The mark boxes: sorted cell tuples of length one to four with sum `≤ 361`. -/
def ds4MarkBoxes : List (List ℕ) := [1, 2, 3, 4].flatMap fun k => dsBoxesBetween k ds4L0 0 (ds4U - 1)

/-- The overshoot cell lists with `k` cells: sorted, entries `≥ 83`, sum in `[642 - k, 640]`. -/
def ds4OverBoxes (k : ℕ) : List (List ℕ) := dsBoxesBetween k ds4L0 (ds4H + 1 - k) (ds4H - 1)

/-- Elementary symmetric polynomial `e_j` of a list. -/
def ds4Esym : List ℕ → ℕ → ℕ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: l, j + 1 => ds4Esym l (j + 1) + a * ds4Esym l j

/-- Irwin–Hall density of `k` uniform variables at an integer (`k = 2` and `k = 5` are used). -/
noncomputable def ds4IH (k σ : ℕ) : ℝ := if k = 2 then (if σ = 1 then 1 else 0) else dsIH5 σ

/-- Symmetric chord bound (Lemma R5) for the slice mean of `∏ (b_i + s_i)⁻¹` on `Σ s = σ`,
`σ = 641 - Σ b`: `(e_k(b+1) - (σ/k) e_{k-1}(b+1) + (σ/k) e_{k-2}(b+1)) / (∏ b · ∏ (b+1))`. -/
noncomputable def ds4ASym (k : ℕ) (b : List ℕ) : ℝ :=
  let c := b.map (· + 1)
  let σ : ℝ := ((ds4H - b.sum : ℕ) : ℝ)
  ((ds4Esym c k : ℝ) - σ / k * ds4Esym c (k - 1) + σ / k * ds4Esym c (k - 2)) /
    ((b.prod : ℝ) * (c.prod : ℝ))

/-- Certified upper bound for the limiting density of the overshoot on `k`-prime lists:
`Σ_b r(b) · 641 · IH_k(σ) · A_sym(b) / D(b)`. -/
noncomputable def ds4RMassK (τ : DSTable) (k : ℕ) : ℝ :=
  ((ds4OverBoxes k).map fun b => (ds4RNum τ k b : ℝ) / ds4Q *
    (ds4H * ds4IH k (ds4H - b.sum)) * ds4ASym k b / (dsSym b : ℝ)).sum

/-- Total overshoot mass (two- and five-prime lists). -/
noncomputable def ds4RMass (τ : DSTable) : ℝ := ds4RMassK τ 2 + ds4RMassK τ 5

noncomputable section

/-! ## Parameters -/

def ds4Theta : ℝ := 83 / 641
def ds4Level : ℝ := 362 / 641

structure DS4Params where
  a : ℝ
  gap : ds4Theta < a
  a_le_third : a ≤ 1 / 3

/-- As `DSParams.layoutProxy`, with `83/641`. -/
def DS4Params.layoutProxy (p : DS4Params) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - ds4Theta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - ds4Theta) (1 / 15 : ℝ)]

/-- Prime-side parameters: `ν = 1/30`, `r = min(a - 83/641, 1/15)/4`, `λ = r/10`, `ε = λ/100`. -/
def DS4Params.primeSide (p : DS4Params) : SRParams := p.layoutProxy.primeSide

/-! ## The two marked rough weights -/

/-- Cell of the prime `q` relative to `n`. -/
def ds4Cell (n q : ℕ) : ℕ := ⌊641 * Real.log q / Real.log n⌋₊

/-- Coefficient of a rough divisor, before multiplying by `log x`: a squarefree divisor counts iff
`d^641 ≤ n^362` (`ds4Num` vanishes on five or more primes); deductions `1024` with the polarity's sign. -/
def ds4Coeff (τ : DSTable) (plus : Bool) (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X ds4Theta) then 0
  else if d = 1 then 1
  else (if Squarefree d ∧ d ^ 641 ≤ n ^ 362 then
          (ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ) / 100000000 else 0) +
       (if plus then 1 else -1) *
        ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
         (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362 then 1024 else 0))

def ds4W (τ : DSTable) (plus : Bool) (X n : ℕ) : ℝ :=
  if n ∈ dsIv plus X then Real.log (x X) * srPhi (sr2Z X ds4Theta) n *
    ∑ d ∈ n.divisors, ds4Coeff τ plus X n d else 0

/-! ## The overshoot weight `R = R₂ + R₅`, its profile and its centred sums -/

/-- Cell of a real `t` relative to `X`. -/
def ds4CellX (X : ℕ) (t : ℝ) : ℕ := ⌊641 * Real.log t / Real.log (x X)⌋₊

/-- Thin band below the next cell boundary: `x^{(c+1)/641}/4 ≤ t`. -/
def ds4Thin (X : ℕ) (t : ℝ) : Prop := x X ^ (((ds4CellX X t : ℝ) + 1) / 641) ≤ 4 * t

/-- Charge per prime in a thin band: `256 ≥ 1 + 31·5` exceeds every bracket when `ds4TableOK`. -/
def ds4RMax : ℝ := 256

/-- Value of the overshoot on `k` real factors (`k = 2, 5`). -/
def ds4Psi (τ : DSTable) (X k : ℕ) (ts : List ℝ) : ℝ :=
  (ds4RNum τ k (ts.map (ds4CellX X)) : ℝ) / 100000000 +
    ds4RMax * ((ts.countP fun t => decide (ds4Thin X t) : ℕ) : ℝ)

/-- Sum of `ds4Psi` over the ordered factorizations of `n` into two primes `≥ x^{83/641}`. -/
def ds4Ord2 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ sr2Z X ds4Theta ≤ min p₁ p₂ then ds4Psi τ X 2 [(p₁ : ℝ), (p₂ : ℝ)] else 0

/-- Sum of `ds4Psi` over the ordered factorizations of `n` into five primes `≥ x^{83/641}`. -/
def ds4Ord5 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          sr2Z X ds4Theta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        ds4Psi τ X 5 [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0

/-- The two parts of the overshoot weight (same trapezoid `dsRw`, ramps `X/1024`). -/
def ds4R2 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 2 * dsRw X n * ds4Ord2 τ X n
def ds4R5 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 120 * dsRw X n * ds4Ord5 τ X n
/-- The overshoot weight `R`. -/
def ds4R (τ : DSTable) (X n : ℕ) : ℝ := ds4R2 τ X n + ds4R5 τ X n

/-- Continuous counting functions: prime measures replaced by `dt / log t` on `[x^{83/641}, x]`. -/
def ds4Cont2 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds4Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds4Theta : ℝ)..x X,
    if t₁ * t₂ ≤ y then ds4Psi τ X 2 [t₁, t₂] / (Real.log t₁ * Real.log t₂) else 0

def ds4Cont5 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds4Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds4Theta : ℝ)..x X,
    ∫ t₃ in (sr2Z X ds4Theta : ℝ)..x X, ∫ t₄ in (sr2Z X ds4Theta : ℝ)..x X,
      ∫ t₅ in (sr2Z X ds4Theta : ℝ)..x X,
        if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
          ds4Psi τ X 5 [t₁, t₂, t₃, t₄, t₅] /
            (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

/-- Profiles of the two parts and of `R`. -/
def ds4Rho2 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 2 * dsRw X n * (ds4Cont2 τ X n - ds4Cont2 τ X ((n : ℝ) - 1))
def ds4Rho5 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 120 * dsRw X n * (ds4Cont5 τ X n - ds4Cont5 τ X ((n : ℝ) - 1))
def ds4Rho (τ : DSTable) (X n : ℕ) : ℝ := ds4Rho2 τ X n + ds4Rho5 τ X n

/-- `R` centred by its model `ds4Rho · (truncated Ramanujan model)` (cutoff `srR₀`). -/
def ds4fR (τ : DSTable) (X : ℕ) (p₀ : SRParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then ((ds4R τ X n - ds4Rho τ X n * modelR (srR₀ X p₀) n : ℝ) : ℂ) else 0

def ds4FR (τ : DSTable) (X : ℕ) (p₀ : SRParams) : ℝ → ℂ := expSum (ds4fR τ X p₀) (Y X)

/-- A part `(R_k, ρ_k)` centred for the step `d` (`k = 2, 5`), and the whole `R`. -/
def ds4StepRk (R ρ : DSTable → ℕ → ℕ → ℝ) (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ :=
  expSum (fun n => ((R τ X n : ℝ) : ℂ) - ((ρ τ X n : ℝ) : ℂ) * unitDensity d n) (Y X) α
def ds4StepR (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ := ds4StepRk ds4R ds4Rho τ X d α

/-! ## Targets and the generic whole-factor shell (`DS4Params` in place of `DSParams`) -/

def ds4Targets (X : ℕ) (p : DS4Params) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ p.a⌉₊

abbrev DS4Whole := ℕ → DS4Params → ℝ → ℂ

def ds4PrimeWhole : DS4Whole := fun X p => srF₀ X p.primeSide
def ds4RWhole (τ : DSTable) : DS4Whole := fun X p => ds4FR τ X p.primeSide
def ds4RStep (τ : DSTable) : DSStep := fun X d => ds4StepR τ X d

def ds4WholeNorm (F : DS4Whole) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : DS4Params, sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X p) ≤ C * x X * L X ^ 2

def ds4WholeLow (F : DS4Whole) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds4Targets X p A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (F X p) ≤
      x X ^ (1 - (1 / 200 : ℝ))

def ds4WholeEnv (F : DS4Whole) (St : DSStep) (e : DS4Params → ℝ) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
    ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖F X p (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ e p * (x X / B_k X k)

/-! ## R · Rough counts with seven layers (`1/8 < 83/641 < 1/7`) -/

def ds4F (s : ℝ) : ℝ := dsOmega (s / ds4Theta) / ds4Theta

def ds4_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds4Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 7,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X ds4Theta y b c j / ((c-b)*y) -
        sr2Layer j (s/ds4Theta) / ds4Theta| ≤ C / L X

def ds4_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds4Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X ds4Theta y b c / ((c-b)*y) - ds4F s| ≤ C / L X

/-! ## C · Limits of the means and their certified bounds (second-order rule) -/

def ds4IntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/641..((b:ℝ)+1)/641, ds4IntBox g bs (s-u) / u

/-- Leaf of the limit: exact eligibility `Σ u ≤ 362/641` is `s = 1 - Σ u ≥ 279/641`. -/
def ds4Clip (s : ℝ) : ℝ := if 279 / 641 ≤ s then ds4F s else 0

def ds4BoxCoeff (τ : DSTable) (b : List ℕ) : ℝ := (ds4Num τ b : ℝ) / (100000000 * (dsSym b : ℝ))

/-- Linear part of the limiting mean, and the limiting mean in units of the prime mass. -/
def ds4Lin (τ : DSTable) : ℝ := (ds4MarkBoxes.map fun b => ds4BoxCoeff τ b * ds4IntBox ds4Clip b 1).sum
def ds4Limit (τ : DSTable) : ℝ := ds4F 1 + ds4Lin τ

/-- Density mesh `82048 = 128·641`, `10624 = 82048·83/641`; scale `10^24`. -/
def ds4GridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 10624 21248, f i = 10^24) ∧
  ∀ i ∈ Icc 21249 82048, let j := i - 10624
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

/-- Grid value of the density `ds4F` at the node `i/82048`. -/
def ds4Gv (f : ℕ → ℕ) (i : ℕ) : ℚ := (82048 * f i : ℚ) / (10^24 * i)

/-- Grid error, and sup bounds of `|f|`, `|f'|`, `|f''|` on `[278/641, 1]` (M3). -/
def ds4GridErr : ℚ := 1 / 10^6
def ds4SupF : ℚ := 8
def ds4SupF1 : ℚ := 20
def ds4SupF2 : ℚ := 150

/-- `log(1 + 1/m) = 2 artanh y`, `y = 1/(2m+1)`: lower and upper bounds; bound for `(m+1/2)·log(1+1/m) - 1`. -/
def ds4LogLo (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3
def ds4LogHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / (5 * (1 - y ^ 2))
def ds4XHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); y ^ 2 / 3 + y ^ 4 / (5 * (1 - y ^ 2))

/-- Mesh node of the centre of the box with cells `ms` of width `1/S` (`S = 641` or `2564`). -/
def ds4Node (S : ℕ) (ms : List ℕ) : ℕ := (2 * S - 2 * ms.sum - ms.length) * (82048 / (2 * S))

/-- Lemma M1 (uncut box `∏ [m_i/S, (m_i+1)/S]` inside `Σ u ≤ 362/641`): lower and upper bounds of
`∫ ds4F(1 - Σu) ∏ du_i/u_i`. -/
def ds4Uncut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds4Node S ms
  let fv := ds4Gv f i
  let fp := |ds4Gv f (i - 10624) - fv| * 82048 / i + 2 * ds4GridErr * 82048 / i
  let plo := (ms.map ds4LogLo).prod
  let phi := (ms.map ds4LogHi).prod
  let sx := phi * (ms.map fun m => ds4XHi m / (S * ds4LogHi m)).sum
  let rem := ds4SupF2 * k / (24 * S ^ 2 * (ms.prod : ℚ))
  ((fv - ds4GridErr) * plo - fp * sx - rem, (fv + ds4GridErr) * phi + fp * sx + rem)

/-- Volume and first moment `∫ Σ v` of `{v ∈ [0,1]^k : Σ v ≤ m}`. -/
def ds4VolC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i * ((m - i : ℕ) : ℚ) ^ k / k.factorial else 0).sum
def ds4MomC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i / (k - 1).factorial *
    (((m - i : ℕ) : ℚ) ^ (k + 1) / (k + 1) + i * ((m - i : ℕ) : ℚ) ^ k / k) else 0).sum

/-- Lemma M2 (sub-box of width `1/S` cut by `Σ u = 362/641` through its vertices, clipped part
`Σ v ≤ m` in unit coordinates): first-order Taylor at the centre, exact moments, Hessian remainder. -/
def ds4Cut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) (m : ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds4Node S ms
  let fv := ds4Gv f i
  let fps := (ds4Gv f (i - 10624) - fv) * 82048 / i
  let efp := 2 * ds4GridErr * 82048 / i
  let V := ds4VolC k m
  let vol := V / (S : ℚ) ^ k
  let mom := (ds4MomC k m / k - V / 2) / (S : ℚ) ^ (k + 1)
  let P := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).prod
  let sc := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).sum
  let main := fv * P * vol - P * mom * (k * fps + fv * sc)
  let err := ds4GridErr * |P * vol - P * mom * sc| + efp * k * P * |mom|
  let pmax := (ms.map fun a => (S : ℚ) / a).prod
  let sa := (ms.map fun a => (S : ℚ) / a).sum
  let sa2 := (ms.map fun a => ((S : ℚ) / a) ^ 2).sum
  let rem := pmax / (8 * (S : ℚ) ^ 2) * vol *
    (k ^ 2 * ds4SupF2 + 2 * k * ds4SupF1 * sa + ds4SupF * (sa ^ 2 + sa2))
  (main - err - rem, main + err + rem)

/-- The `4^k` offset vectors of a subdivided box. -/
def ds4Offsets : ℕ → List (List ℕ)
  | 0 => [([] : List ℕ)]
  | k + 1 => (List.range 4).flatMap fun j => (ds4Offsets k).map (j :: ·)

/-- One sub-box of a cut box: empty, uncut (M1 at scale `2564`) or cut (M2). -/
def ds4Sub (f : ℕ → ℕ) (b js : List ℕ) : ℚ × ℚ :=
  let ms := List.zipWith (fun c j => 4 * c + j) b js
  let m := 4 * ds4U - ms.sum
  if m = 0 then (0, 0) else if b.length ≤ m then ds4Uncut f 2564 ms else ds4Cut f 2564 ms m

/-- Bounds of `ds4IntBox ds4Clip b 1`: M1 for uncut boxes, the `4^k` sub-boxes for cut ones. -/
def ds4BoxBounds (f : ℕ → ℕ) (b : List ℕ) : ℚ × ℚ :=
  if b.sum + b.length ≤ ds4U then ds4Uncut f 641 b
  else ((ds4Offsets b.length).map (ds4Sub f b)).foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0)

def ds4BoxTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℚ :=
  let c : ℚ := (ds4Num τ b : ℚ) / (100000000 * dsSym b)
  if 0 ≤ c then c * (ds4BoxBounds f b).1 else c * (ds4BoxBounds f b).2

/-- Certified lower bound for `ds4Lin τ`; an upper bound is this for the negated table. -/
def ds4MeanLB (τ : DSTable) (f : ℕ → ℕ) : ℝ := (((ds4MarkBoxes.map (ds4BoxTerm τ f)).sum : ℚ) : ℝ)

def ds4_grid_error : Prop :=
  ds_delay → ∀ f : ℕ → ℕ, ds4GridOK f → ∀ i : ℕ, i ∈ Icc 10624 82048 →
    |ds4F ((i : ℝ) / 82048) - (ds4Gv f i : ℝ)| ≤ (ds4GridErr : ℝ)

def ds4_mean_lower : Prop :=
  ds_delay → ∀ (τ : DSTable) (f : ℕ → ℕ), ds4TableOK τ → ds4GridOK f → ds4MeanLB τ f ≤ ds4Lin τ

/-- Certified net main term: lower bound of the minorant's mean minus (upper bound of the majorant's
mean) × (ramp factor) × (overshoot mass on two- and five-prime lists). -/
def ds4Net (τm τp : DSTable) (f : ℕ → ℕ) : ℝ :=
  (((ds4Gv f 82048 - ds4GridErr : ℚ) : ℝ) + ds4MeanLB τm f) -
    (((ds4Gv f 82048 + ds4GridErr : ℚ) : ℝ) - ds4MeanLB (dsNeg τp) f) * (257 / 256) * ds4RMass τm

/-- All finite certificates of a pair of tables with net main term at least `c`. -/
def ds4Certificate (τm τp : DSTable) (c : ℝ) : Prop :=
  ds4TableOK τm ∧ ds4TableOK τp ∧ ds4SignMinus τm ∧ ds4SignPlus τp ∧
    ∃ f : ℕ → ℕ, ds4GridOK f ∧ c ≤ ds4Net τm τp f

/-! ## M · The physical weights: signs, classes, means -/

/-- Minorant: `log x` on primes, at most `R` on every other integer. -/
def ds4SignsMinus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv false X → ds4W τ false X n = 0) ∧ |ds4W τ false X n| ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv false X → n.Prime → ds4W τ false X n = Real.log (x X)) ∧
    (¬ n.Prime → ds4W τ false X n ≤ ds4R τ X n) ∧
    (ds4W τ false X n ≠ 0 → srPhi (sr2Z X ds4Theta) n = 1)

/-- Majorant: `log x ≥ Λ` on primes of `(X/2, X]`, nonnegative everywhere. -/
def ds4SignsPlus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv true X → ds4W τ true X n = 0) ∧ 0 ≤ ds4W τ true X n ∧
    ds4W τ true X n ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv true X → n.Prime → ds4W τ true X n = Real.log (x X)) ∧
    (ds4W τ true X n ≠ 0 → srPhi (sr2Z X ds4Theta) n = 1)

def ds4_signs_minus : Prop := ∀ τ : DSTable, ds4TableOK τ → ds4SignMinus τ → ds4SignsMinus τ
def ds4_signs_plus : Prop := ∀ τ : DSTable, ds4TableOK τ → ds4SignPlus τ → ds4SignsPlus τ

/-- Size and support of `R` (both parts). -/
def ds4_R_basic : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → sr2Eventually fun X => ∀ n : ℕ,
    0 ≤ ds4R2 τ X n ∧ 0 ≤ ds4R5 τ X n ∧ ds4R τ X n ≤ 2000 * Real.log (x X) ∧
    (ds4R τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)

/-- Class distribution on every subinterval of the support, moduli up to `srR₀`. -/
def ds4_classes : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (p : DS4Params),
    sr2Eventually fun X => ∀ d b lo hi : ℕ, 1 ≤ d → d ≤ srR₀ X p.primeSide →
      dsLo plus X ≤ lo → lo ≤ hi → hi ≤ dsHi plus X →
      ‖classSum (dsWC (ds4W τ plus) X) lo hi d b -
          (dsMassIv (ds4W τ plus) X lo hi : ℂ) * dens d b‖ ≤
        x X ^ (1 - ds4Theta/2 + srEps p.primeSide)

def ds4PrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X ds4Theta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ ds4Cell X q = b),
      ds4PrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

/-- Prime sums over cells converge to box integrals; fixed-ratio bands have vanishing reciprocal
mass. The leaves of the mark boxes lie in `[2/5, 1]`. -/
def ds4_prime_harmonic : Prop :=
  (∀ b ∈ ds4MarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (2/5) 1) →
    Tendsto (fun X : ℕ => ds4PrimeBox X g b [] 1) atTop (𝓝 (ds4IntBox g b 1))) ∧
  ∀ u ∈ Set.Icc ds4Theta ds4Level, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

/-- Mean of either weight on every fixed subinterval of its support. -/
def ds4_marked_mean : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (β γ : ℝ),
    (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ β → β < γ → γ ≤ (if plus then (1 : ℝ) else 1 / 2) →
    Tendsto (fun X : ℕ =>
      dsMassIv (ds4W τ plus) X ⌊β * x X⌋₊ ⌊γ * x X⌋₊ / ((γ - β) * x X)) atTop (𝓝 (ds4Limit τ))

/-! ## E · Prefix identity, Type I part and rectangles of either weight -/

def ds4Small (X : ℕ) (p : DS4Params) (e : ℕ) : ℝ :=
  if sr2Smooth X ds4Theta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def ds4Stop (X : ℕ) (p : DS4Params) (s : ℕ) : Prop :=
  sr2Smooth X ds4Theta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def ds4Rects (plus : Bool) (X : ℕ) (p : DS4Params) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, ds4Stop X p s ∧ v*s ∈ dsIv plus X

abbrev DS4Type := ℕ → DS4Params → ℝ → ℂ
abbrev DS4Rectangle := ℕ → DS4Params → (ℕ × ℕ) → ℝ → ℂ

def ds4TypeICoeff (τ : DSTable) (plus : Bool) (X : ℕ) (p : DS4Params) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, ds4Coeff τ plus X (k*u) d * ds4Small X p (k/d)
def ds4TypeI (τ : DSTable) (plus : Bool) : DS4Type := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (dsLo plus X / k) (dsHi plus X / k),
    (ds4TypeICoeff τ plus X p k u : ℂ) * e ((k:ℝ)*u*α)
def ds4Rect (τ : DSTable) (plus : Bool) : DS4Rectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if ds4Stop X p s ∧ v*s ∈ dsIv plus X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      ds4Coeff τ plus X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def ds4_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : DS4Params), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X ds4Theta) n = (∑ e ∈ n.divisors, ds4Small X p e) +
      ∑ s ∈ n.divisors.filter (ds4Stop X p), srMu s * srPhi (srLeast X s) (n/s)

def ds4RectSizes (plus : Bool) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X =>
    (ds4Rects plus X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ ds4Rects plus X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (ds4Theta + srR p.primeSide)
def ds4_rect_sizes : Prop := ∀ plus : Bool, ds4RectSizes plus

/-- Interval structure of the Type I coefficient (one more endpoint per mark: the eligibility cut). -/
def ds4_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (p : DS4Params),
    sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (dsLo plus X / k) (dsHi plus X / k)
    (∀ u ∈ U, ds4TypeICoeff τ plus X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (ds4Level + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, ds4TypeICoeff τ plus X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def ds4Decomp (plus : Bool) (W : DSWeight) (T : DS4Type) (R : DS4Rectangle) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X p α + ∑ b ∈ ds4Rects plus X p, R X p b α
def ds4_decomposition : Prop :=
  ∀ (τ : DSTable) (plus : Bool), ds4Decomp plus (ds4W τ plus) (ds4TypeI τ plus) (ds4Rect τ plus)

def ds4Modes (plus : Bool) (R : DS4Rectangle) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ b ∈ ds4Rects plus X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def ds4_rect_modes : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ plus : Bool, ds4Modes plus (ds4Rect τ plus)

def ds4_typeI_level : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (p : DS4Params),
    sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖ds4TypeI τ plus X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (ds4Level + srR p.primeSide) + x X / B_k X k)

def ds4TypeMass (T : DS4Type) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (ds4Theta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def ds4_typeI_mass : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ plus : Bool, ds4TypeMass (ds4TypeI τ plus)

/-! ## T, B, V · GRH inputs for the overshoot weight (`ds_twisted_prefix` is reused unchanged) -/

/-- Ordered two-fold product of primes in real intervals `(lo i, hi i]`, twisted by a character. -/
def ds4BoxCount2 {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 2 → ℝ) (n : ℕ) : ℂ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ (∀ i : Fin 2, lo i < (![(p₁ : ℝ), p₂] i) ∧ (![(p₁ : ℝ), p₂] i) ≤ hi i) then
      χ (n : ZMod q) else 0

/-- Its continuous counting function. -/
def ds4BoxCont2 (lo hi : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  ∫ t₁ in (lo 0)..(hi 0), ∫ t₂ in (lo 1)..(hi 1),
    if t₁ * t₂ ≤ y then 1 / (Real.log t₁ * Real.log t₂) else 0

/-- B (two primes). Window variance of a two-fold prime box, every character of every modulus
`d ≤ X`, with the repaired hypothesis `χ = 1 → 2 ≤ lo i` of `ds_box_window_fixed`. -/
def ds4_box_window2 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds4Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), ds4BoxCount2 χ lo hi n) -
        (if χ = 1 then ((ds4BoxCont2 lo hi (s + h) - ds4BoxCont2 lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0))

/-- B (five primes). `ds_box_window_fixed` with the roughness `x^{83/641}`. -/
def ds4_box_window5 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds4Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0))

/-- V. Restricted step variance of a part `(R, ρ)` of the overshoot weight. -/
def ds4StepWindow (R ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ τ : DSTable, ds4TableOK τ →
    ∀ X d length : ℕ, 3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X))
        (fun α => ds4StepRk R ρ τ X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ))

def ds4_step_window2 : Prop := ds4StepWindow ds4R2 ds4Rho2
def ds4_step_window5 : Prop := ds4StepWindow ds4R5 ds4Rho5
/-- V for the whole `R` (from the two parts by Minkowski). -/
def ds4_step_window : Prop := ds4StepWindow ds4R ds4Rho

/-! ## A · The overshoot weight as a whole factor; its profile -/

/-- A profile is nonnegative, bounded, of bounded variation, supported like `R`. -/
def ds4RhoRegular (ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds4TableOK τ → sr2Eventually fun X =>
    (∀ n : ℕ, 0 ≤ ρ τ X n ∧ ρ τ X n ≤ C ∧ (ρ τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |ρ τ X (n + 1) - ρ τ X n|) ≤ C

def ds4_rho_regular2 : Prop := ds4RhoRegular ds4Rho2
def ds4_rho_regular5 : Prop := ds4RhoRegular ds4Rho5
def ds4_rho_regular : Prop := ds4RhoRegular ds4Rho

/-- Mass of the profile of each part: at most `(257/256)·ds4RMassK τ k` in units of `x/4`
(symmetric chord bound, Lemma R5). -/
def ds4RhoMass (ρ : DSTable → ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
    (∑ n ∈ Icc 1 (Y X), ρ τ X n) ≤ (257 / 256 * ds4RMassK τ k + η) * (x X / 4)

def ds4_rho_mass2 : Prop := ds4RhoMass ds4Rho2 2
def ds4_rho_mass5 : Prop := ds4RhoMass ds4Rho5 5

def ds4_R_norm : Prop := ∀ τ : DSTable, ds4TableOK τ → ds4WholeNorm (ds4RWhole τ)
def ds4_R_low : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ds4WholeLow (ds4RWhole τ)
def ds4_R_envelope : Prop :=
  ∀ τ : DSTable, ds4TableOK τ →
    ds4WholeEnv (ds4RWhole τ) (ds4RStep τ) (fun p => 2 * srEps p.primeSide)
def ds4_R_window : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → dsWholeWindow (ds4RStep τ)

/-- The prime side as a whole factor (stage 1 inputs in the generic form). -/
def ds4_prime_whole : Prop :=
  DirichletLZerosOnLine →
    ds4WholeNorm ds4PrimeWhole ∧ ds4WholeLow ds4PrimeWhole ∧
    ds4WholeEnv ds4PrimeWhole dsPrimeStep (fun p => srEps p.primeSide) ∧
    dsWholeWindow dsPrimeStep

/-! ## G · Pointwise comparison, joint model gap, two-branch test -/

/-- At an exception in the lower quarter: `(W⁻ * Λ)(n) - (R * W⁺)(n) ≤ C √x L^3`. -/
def ds4_pointwise : Prop :=
  ∀ τm τp : DSTable, ds4SignsMinus τm → ds4SignsPlus τp → ds4_R_basic →
    ds4TableOK τm → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (addCount (dsWC (ds4W τm false) X) vM (Y X) n).re -
        (addCount (fun j => ((ds4R τm X j : ℝ) : ℂ)) (dsWC (ds4W τp true) X) (Y X) n).re ≤
        C * Real.sqrt (x X) * L X ^ 3

/-- Model coefficient of the minorant. -/
def ds4_model_minus : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ds4SignsMinus τ →
    ∀ p : DS4Params, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
      let R := srR₀ X p.primeSide
      |(addCount (dsWC (ds4W τ false) X) (model R) (Y X) n).re -
          dsMassIv (ds4W τ false) X (X / 4) (X / 2) * singularTrunc R n| ≤
        x X ^ (1 - ds4Theta/2 + srNu p.primeSide + 2*srEps p.primeSide)

/-- Model coefficient of the overshoot against the majorant. -/
def ds4_model_plus : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds4TableOK τm → ds4TableOK τp → ds4SignsPlus τp →
    ∀ p : DS4Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      let R := srR₀ X p.primeSide
      |(addCount (fun j => ((ds4Rho τm X j * modelR R j : ℝ) : ℂ))
            (dsWC (ds4W τp true) X) (Y X) n).re -
          singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j)| ≤
        x X ^ (1 - ds4Theta/2 + srNu p.primeSide + 3*srEps p.primeSide)

/-- Profile convolution: at most (mean of the majorant) × (mass of the profile). -/
def ds4_profile_convolution : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds4TableOK τm → ds4TableOK τp → ds4SignsPlus τp →
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j)) ≤
        ds4Limit τp * (∑ j ∈ Icc 1 (Y X), ds4Rho τm X j) + η * x X

/-- The joint gap: `(W⁻ * f₀)(n) - ((R - g_R) * W⁺)(n) ≤ -c x` at every exception. -/
def ds4Gap (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    (addCount (dsWC (ds4W τm false) X) (srf₀ X p.primeSide) (Y X) n).re -
      (addCount (ds4fR τm X p.primeSide) (dsWC (ds4W τp true) X) (Y X) n).re ≤ -(c * x X)

/-- From a certificate with net `c` the gap holds with `c/16`. -/
def ds4_gap : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds4Certificate τm τp c → ds4Gap τm τp (c / 16)

/-- Two-branch test: one of the two mixed integrals carries the gap. -/
def ds4Test (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ,
    ds4Targets X p A → c * x X * m A ≤
      srAvg X (grid (P X)) (fun k => dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k *
        ‖gridFourier (Aℤ A) (P X) k‖) +
      srAvg X (grid (P X)) (fun k => dsMixed (ds4RWhole τm X p) (ds4W τp true) X k *
        ‖gridFourier (Aℤ A) (P X) k‖)
def ds4_mixed_test : Prop := ∀ (τm τp : DSTable) (c : ℝ), ds4Gap τm τp c → ds4Test τm τp c

/-! ## F · The generic closing for one whole factor and one decomposed weight -/

def ds4_weight_norm : Prop :=
  ∀ τ : DSTable, (ds4SignsMinus τ → dsNorm (ds4W τ false)) ∧ (ds4SignsPlus τ → dsNorm (ds4W τ true))

/-- A branch is dead: its mixed integral against the spectrum of any target set is below `c x m`. -/
def ds4BranchDead (F : DS4Whole) (W : DSWeight) (c : ℝ) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds4Targets X p A →
    srAvg X (grid (P X)) (fun k => dsMixed (F X p) W X k * ‖gridFourier (Aℤ A) (P X) k‖) <
      c * x X * m A

def ds4_branch : Prop :=
  ∀ (F : DS4Whole) (St : DSStep) (e : DS4Params → ℝ) (plus : Bool) (W : DSWeight) (T : DS4Type)
    (R : DS4Rectangle) (c : ℝ), 0 < c →
    (∀ p : DS4Params, srEps p.primeSide ≤ e p ∧ e p ≤ 2 * srEps p.primeSide) →
    ds4WholeNorm F → ds4WholeLow F → ds4WholeEnv F St e → dsWholeWindow St →
    ds4RectSizes plus → dsNorm W → ds4Decomp plus W T R → ds4Modes plus R → ds4TypeMass T →
    ds4BranchDead F W c

/-- No target set of size `⌈x^a⌉` in the lower quarter. -/
def ds4_no_subset : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds4Test τm τp c →
    ds4BranchDead ds4PrimeWhole (ds4W τm false) (c / 2) →
    ds4BranchDead (ds4RWhole τm) (ds4W τp true) (c / 2) →
    DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X =>
      ∀ A : Finset ℕ, ¬ ds4Targets X p A

/-- Type reserved for `Goldbach.goldbach_exceptional_double_sieve4` (`ds_cover` is reused). -/
def ds4_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, ds4Theta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-- The analytic theorem: any certified pair of tables gives the target. -/
def ds4_target_of_certificate : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds4Certificate τm τp c → ds4_target

/-- Type reserved for `Goldbach.goldbach_energy_eighty_three_641sts` (energy corollary). -/
def ds4_energy_target : Prop :=
  DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(ds4Theta + ε))

end

/-! ## Sanity checks -/

example : ds4Theta = (ds4L0 : ℝ) / ds4H := by norm_num [ds4Theta, ds4L0, ds4H]
example : ds4Level = (1 + ds4Theta) / 2 := by norm_num [ds4Level, ds4Theta]
example : ds4Level = (ds4U : ℝ) / ds4H := by norm_num [ds4Level, ds4U, ds4H]
example : (1 : ℝ) / 8 < ds4Theta ∧ ds4Theta < 1 / 7 ∧ ds4Theta < 2 / 15 := by norm_num [ds4Theta]
/-- Equality in the eligibility test is impossible for a squarefree `d > 1` because
`362 ∤ 641`. -/
example : Nat.gcd 641 362 = 1 ∧ 641 / 1 = 641 ∧ 362 / 1 = 362 ∧ ¬ (362 ∣ 641) := by decide
/-- Seven rough primes fit below `x` and eight do not; four rough primes have cell sum `≥ 332`. -/
example : 7 * ds4L0 < ds4H ∧ ds4H < 8 * ds4L0 ∧ 4 * ds4L0 ≤ ds4U - 1 := by decide
/-- A repeated prime without square deduction has cell `≥ 181`. -/
example : ∀ b : ℕ, b < 181 → 2 * (b + 1) ≤ ds4U := by
  unfold ds4U
  omega
example : ds4Eligible [83] = true ∧ ds4Eligible [361] = true ∧ ds4Eligible [362] = false := by decide
example : ds4Eligible [83, 83, 83, 112] = true ∧ ds4Eligible [83, 83, 83, 113] = false := by decide
example : ds4Eligible [83, 83, 83, 83, 83] = false ∧ ds4Eligible [82, 89] = false := by decide
/-- Thin charge, deductions and the size of `R` (`|τ| ≤ 5`, at most `31`, `127` sublists). -/
example : 1 + 31 * 5 < 256 ∧ 1 + 127 * 5 < 1024 ∧ 1 + 127 * 5 + 14 * 1024 ≤ 16000 := by decide
example : (156 + 5 * 256) + (16 + 2 * 256) ≤ 2000 := by decide
/-- Mesh `82048 = 128·641`, `t·N = 10624`; centre nodes of uncut boxes (`2Σb + k ≤ 724 - k`) and of
sub-boxes (`Σ m ≤ 1447`) lie at or above `35680`, so `i - 10624 ≥ 25056` is in the recurrence range. -/
example : 128 * 641 = 82048 ∧ 641 * 10624 = 83 * 82048 ∧ 82048 / (2 * 641) = 64 ∧
    82048 / (2 * 2564) = 16 := by decide
example : (1282 - 724 + 1) * 64 = 35776 ∧ (5128 - 2 * 1447 - 4) * 16 = 35680 ∧ 21249 ≤ 35680 - 10624 := by
  decide
/-- Residual range `s ≥ 278/641 = 279/641 - 1/641` of the Taylor bounds; `278/641 > 3·83/641`. -/
example : (278 : ℚ) / 641 = 279 / 641 - 1 / 641 ∧ (3 : ℚ) * 83 / 641 < 278 / 641 := by norm_num
/-- Mark boxes: 279 singles, 9702 pairs. -/
example : (dsBoxesBetween 1 ds4L0 0 (ds4U - 1)).length = 279 := by decide +kernel
example : (dsBoxesBetween 2 83 0 361).length = 9702 := by decide +kernel
example : (ds4Offsets 3).length = 64 ∧ (ds4Offsets 4).length = 256 := by decide +kernel
example : ds4VolC 2 1 = 1 / 2 ∧ ds4MomC 2 1 = 1 / 3 ∧ ds4VolC 3 1 = 1 / 6 ∧ ds4VolC 3 2 = 5 / 6 ∧
    ds4MomC 3 1 = 1 / 8 ∧ ds4VolC 4 2 = 1 / 2 := by decide +kernel
example : ds4Esym [2, 3, 4] 0 = 1 ∧ ds4Esym [2, 3, 4] 2 = 26 ∧ ds4Esym [2, 3, 4] 3 = 24 := by decide
/-- A toy table: `-1` on every single. Semiprime `(83, 557)`: `10^8 - 10^8 = 0`. -/
example : ds4Poly (fun b => if b.length = 1 then -100000000 else 0) false [(83, 1), (557, 1)] = 0 := by
  decide +kernel
example : ds4RNum (fun _ => 0) 5 [128, 128, 128, 128, 128] = 100000000 ∧
    ds4RNum (fun _ => 0) 2 [557, 83] = 100000000 ∧ ds4RNum (fun _ => 0) 5 [129, 128, 128, 128, 128] = 0 := by
  decide +kernel

end Goldbach

/-!
## Dependency map (arrows: inputs → consumers).

* R2: `ds_delay` (reused), `ds4_rough_layers → ds4_rough_count` (wrappers of the generic
  `DoubleSieveRough.layer_uniform8`, `roughCount_eq_layers8`).
* C2: `ds_delay → ds4_grid_error`; `ds_delay`, `ds4_grid_error → ds4_mean_lower` (Lemmas M1, M2, M3).
* Data: tables `τm`, `τp`; `ds4TableOK`, `ds4SignMinus τm`, `ds4SignPlus τp`, a grid with `ds4GridOK`,
  the rationals `ds4MeanLB τm f`, `ds4MeanLB (dsNeg τp) f`, `ds4RMass τm`; together `ds4Certificate`.
* M2: sign certificates → `ds4_signs_minus`, `ds4_signs_plus`, `ds4_R_basic`; `ds4_classes`;
  `ds4_rough_count`, `ds_delay`, `ds4_prime_harmonic → ds4_marked_mean`.
* E2: `ds4_prefix_identity → ds4_decomposition`; `ds4_typeI_coeff → ds4_typeI_level → ds4_typeI_mass`;
  `ds4_rect_sizes`; `ds4_rect_modes`.
* T (reused) → B2: `ds_twisted_prefix → ds4_box_window2`, `ds4_box_window5` → V2:
  `ds4_step_window2`, `ds4_step_window5` → `ds4_step_window` (Minkowski).
* A2: `ds4_rho_regular2/5 → ds4_rho_regular`; `ds4_rho_mass2/5` (Lemma R5); `ds4_R_norm`;
  `ds4_step_window → ds4_R_window → ds4_R_low`; `ds4_rho_regular → ds4_R_envelope`; `ds4_prime_whole`.
* G2: signs → `ds4_pointwise`; `ds4_classes → ds4_model_minus`, `ds4_model_plus`;
  `ds4_marked_mean`, `ds4_rho_regular → ds4_profile_convolution`; with `ds4_rho_mass2/5`,
  `ds4_mean_lower`, `ds4_grid_error` and the certificate → `ds4_gap → ds4_mixed_test`.
* F2: `ds4_weight_norm`; `ds4_branch`; `ds4_no_subset`; `ds_cover` (reused);
  everything → `ds4_target_of_certificate`; with the data → `ds4_target`; energy → `ds4_energy_target`.
-/
