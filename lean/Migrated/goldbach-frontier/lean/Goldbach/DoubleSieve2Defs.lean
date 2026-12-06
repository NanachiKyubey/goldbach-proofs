import Goldbach.DoubleSieveDefs
import Goldbach.EnergyKDefs

/-!
# Double sieve 2: exceptional exponent `11/84` (below `2/15`)

Shared definitions and interface statements for the 11/84 double-sieve proof.

Target: `Goldbach.goldbach_exceptional_double_sieve2`, of type `ds2_target`:
for every `θ > 11/84`, `#sumFailures X ≤ C·X^θ` (uses GRH for Dirichlet L-functions).

Changes against `DoubleSieveDefs` (exponent `2/15`):
* grid `H = 336`, lowest cell `44`, level `U = 190` (`95/168 = (1 + 11/84)/2`), eligibility `d^168 ≤ n^95`;
* marks of one to **four** primes; tables over `10^8` with `|τ| ≤ 5`;
* the overshoot `R = R₂ + R₅` lives on squarefree products of **two and five** primes `≥ x^{11/84}`; thin
  charge `256` per prime;
* the overshoot mass is bounded with the symmetric chord bound (Lemma R5), not by the cell maximum;
* the limits of the means are certified by a second-order rule exact in the factors `1/u` (Lemma M1) with cut
  boxes subdivided `4^k` (Lemma M2), on a density mesh `43008 = 128·336`.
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
def ds2H : ℕ := 336
/-- Lowest cell: `ds2L0 / ds2H = 11/84`. -/
def ds2L0 : ℕ := 44
/-- Level: `ds2U / ds2H = 95/168 = (1 + 11/84)/2`. -/
def ds2U : ℕ := 190
/-- Common denominator of the tables. -/
def ds2Q : ℕ := 100000000
/-- Bound for the absolute value of a table numerator (`|α| ≤ 5`). -/
def ds2TabBound : ℕ := 500000000

/-- Index set of a table: one to four cells, all `≥ 44`, with sum `≤ 189`. -/
def ds2Eligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 4) && b.all (ds2L0 ≤ ·) && b.sum < ds2U

/-- Numerator of a cell list (sorted first); `0` off the index set. -/
def ds2Num (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if ds2Eligible b then τ b else 0

/-- The value of the mark `S` inside the label list `v` (cell, multiplicity), as `dsMarkValue` with
`336`/`190`: `336·Σ_S u ∈ [max(B_S, 336-s+B_S-(n_f-j)), min(B_S+j, 336-s+B_S)]`. -/
def ds2MarkValue (τ : DSTable) (plus : Bool) (v S : List (ℕ × ℕ)) : ℤ :=
  let s : ℤ := ((v.map fun e => e.1 * e.2).sum : ℕ)
  let nf : ℤ := ((v.map Prod.snd).sum : ℕ)
  let bs : ℤ := ((S.map Prod.fst).sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (ds2H - s + bs)
  let lo := max bs (ds2H - s + bs - (nf - j))
  let a := ds2Num τ (S.map Prod.fst)
  if hi ≤ ds2U then a else if (ds2U : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

/-- `ds2Q +` the sum of the mark values over all sublists of label positions. -/
def ds2Poly (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  ds2Q + (v.sublists.map (ds2MarkValue τ plus v)).sum

/-- Label lists of composite rough integers without deduction (at most seven prime factors; a repeated
prime has `2(b+1) > 190`). -/
def ds2Valid (v : List (ℕ × ℕ)) : Prop :=
  (v.map Prod.fst).Pairwise (· ≤ ·) ∧ 2 ≤ v.length ∧ (v.map Prod.snd).sum ≤ 7 ∧
  (∀ e ∈ v, ds2L0 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → ds2U < 2 * (e.1 + 1))) ∧
  (v.map fun e => e.1 * e.2).sum < ds2H ∧
  ds2H < (v.map fun e => e.1 * e.2).sum + (v.map Prod.snd).sum

/-- Squarefree products of exactly two or five primes: the lists on which the minorant may overshoot. -/
def ds2Over (v : List (ℕ × ℕ)) : Prop := (v.length = 2 ∨ v.length = 5) ∧ ∀ e ∈ v, e.2 = 1

def ds2TableOK (τ : DSTable) : Prop := ∀ b : List ℕ, |τ b| ≤ ds2TabBound

/-- Sign certificate of the majorant: nonnegative on every composite label list. -/
def ds2SignPlus (τ : DSTable) : Prop := ∀ v : List (ℕ × ℕ), ds2Valid v → 0 ≤ ds2Poly τ true v

/-- Sign certificate of the minorant: nonpositive off the squarefree two- and five-prime lists. -/
def ds2SignMinus (τ : DSTable) : Prop :=
  ∀ v : List (ℕ × ℕ), ds2Valid v → ¬ ds2Over v → ds2Poly τ false v ≤ 0

/-- Overshoot numerator of `k` cells (sorted first): `max(ds2Poly, 0)` on lists of the shape of a
squarefree `k`-prime cell list, `0` otherwise. Used for `k = 2` and `k = 5`. -/
def ds2RNum (τ : DSTable) (k : ℕ) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if b.length = k ∧ b.sum < ds2H ∧ ds2H < b.sum + k then
    max (ds2Poly τ false (b.map fun c => (c, 1))) 0 else 0

/-- The mark boxes: sorted cell tuples of length one to four with sum `≤ 189`. -/
def ds2MarkBoxes : List (List ℕ) := [1, 2, 3, 4].flatMap fun k => dsBoxesBetween k ds2L0 0 (ds2U - 1)

/-- The overshoot cell lists with `k` cells: sorted, entries `≥ 44`, sum in `[337 - k, 335]`. -/
def ds2OverBoxes (k : ℕ) : List (List ℕ) := dsBoxesBetween k ds2L0 (ds2H + 1 - k) (ds2H - 1)

/-- Elementary symmetric polynomial `e_j` of a list. -/
def ds2Esym : List ℕ → ℕ → ℕ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: l, j + 1 => ds2Esym l (j + 1) + a * ds2Esym l j

/-- Irwin–Hall density of `k` uniform variables at an integer (`k = 2` and `k = 5` are used). -/
noncomputable def ds2IH (k σ : ℕ) : ℝ := if k = 2 then (if σ = 1 then 1 else 0) else dsIH5 σ

/-- Symmetric chord bound (Lemma R5) for the slice mean of `∏ (b_i + s_i)⁻¹` on `Σ s = σ`,
`σ = 336 - Σ b`: `(e_k(b+1) - (σ/k) e_{k-1}(b+1) + (σ/k) e_{k-2}(b+1)) / (∏ b · ∏ (b+1))`. -/
noncomputable def ds2ASym (k : ℕ) (b : List ℕ) : ℝ :=
  let c := b.map (· + 1)
  let σ : ℝ := ((ds2H - b.sum : ℕ) : ℝ)
  ((ds2Esym c k : ℝ) - σ / k * ds2Esym c (k - 1) + σ / k * ds2Esym c (k - 2)) /
    ((b.prod : ℝ) * (c.prod : ℝ))

/-- Certified upper bound for the limiting density of the overshoot on `k`-prime lists:
`Σ_b r(b) · 336 · IH_k(σ) · A_sym(b) / D(b)`. -/
noncomputable def ds2RMassK (τ : DSTable) (k : ℕ) : ℝ :=
  ((ds2OverBoxes k).map fun b => (ds2RNum τ k b : ℝ) / ds2Q *
    (ds2H * ds2IH k (ds2H - b.sum)) * ds2ASym k b / (dsSym b : ℝ)).sum

/-- Total overshoot mass (two- and five-prime lists). -/
noncomputable def ds2RMass (τ : DSTable) : ℝ := ds2RMassK τ 2 + ds2RMassK τ 5

noncomputable section

/-! ## Parameters -/

def ds2Theta : ℝ := 11 / 84
def ds2Level : ℝ := 95 / 168

structure DS2Params where
  a : ℝ
  gap : ds2Theta < a
  a_le_third : a ≤ 1 / 3

/-- As `DSParams.layoutProxy`, with `11/84`. -/
def DS2Params.layoutProxy (p : DS2Params) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - ds2Theta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - ds2Theta) (1 / 15 : ℝ)]

/-- Prime-side parameters: `ν = 1/30`, `r = min(a - 11/84, 1/15)/4`, `λ = r/10`, `ε = λ/100`. -/
def DS2Params.primeSide (p : DS2Params) : SRParams := p.layoutProxy.primeSide

/-! ## The two marked rough weights -/

/-- Cell of the prime `q` relative to `n`. -/
def ds2Cell (n q : ℕ) : ℕ := ⌊336 * Real.log q / Real.log n⌋₊

/-- Coefficient of a rough divisor, before multiplying by `log x`: a squarefree divisor counts iff
`d^168 ≤ n^95` (`ds2Num` vanishes on five or more primes); deductions `1024` with the polarity's sign. -/
def ds2Coeff (τ : DSTable) (plus : Bool) (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X ds2Theta) then 0
  else if d = 1 then 1
  else (if Squarefree d ∧ d ^ 168 ≤ n ^ 95 then
          (ds2Num τ (d.primeFactorsList.map (ds2Cell n)) : ℝ) / 100000000 else 0) +
       (if plus then 1 else -1) *
        ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
         (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds2Cell n d.sqrt + 1) ≤ 190 then 1024 else 0))

def ds2W (τ : DSTable) (plus : Bool) (X n : ℕ) : ℝ :=
  if n ∈ dsIv plus X then Real.log (x X) * srPhi (sr2Z X ds2Theta) n *
    ∑ d ∈ n.divisors, ds2Coeff τ plus X n d else 0

/-! ## The overshoot weight `R = R₂ + R₅`, its profile and its centred sums -/

/-- Cell of a real `t` relative to `X`. -/
def ds2CellX (X : ℕ) (t : ℝ) : ℕ := ⌊336 * Real.log t / Real.log (x X)⌋₊

/-- Thin band below the next cell boundary: `x^{(c+1)/336}/4 ≤ t`. -/
def ds2Thin (X : ℕ) (t : ℝ) : Prop := x X ^ (((ds2CellX X t : ℝ) + 1) / 336) ≤ 4 * t

/-- Charge per prime in a thin band: `256 ≥ 1 + 31·5` exceeds every bracket when `ds2TableOK`. -/
def ds2RMax : ℝ := 256

/-- Value of the overshoot on `k` real factors (`k = 2, 5`). -/
def ds2Psi (τ : DSTable) (X k : ℕ) (ts : List ℝ) : ℝ :=
  (ds2RNum τ k (ts.map (ds2CellX X)) : ℝ) / 100000000 +
    ds2RMax * ((ts.countP fun t => decide (ds2Thin X t) : ℕ) : ℝ)

/-- Sum of `ds2Psi` over the ordered factorizations of `n` into two primes `≥ x^{11/84}`. -/
def ds2Ord2 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ sr2Z X ds2Theta ≤ min p₁ p₂ then ds2Psi τ X 2 [(p₁ : ℝ), (p₂ : ℝ)] else 0

/-- Sum of `ds2Psi` over the ordered factorizations of `n` into five primes `≥ x^{11/84}`. -/
def ds2Ord5 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          sr2Z X ds2Theta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        ds2Psi τ X 5 [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0

/-- The two parts of the overshoot weight (same trapezoid `dsRw`, ramps `X/1024`). -/
def ds2R2 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 2 * dsRw X n * ds2Ord2 τ X n
def ds2R5 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 120 * dsRw X n * ds2Ord5 τ X n
/-- The overshoot weight `R`. -/
def ds2R (τ : DSTable) (X n : ℕ) : ℝ := ds2R2 τ X n + ds2R5 τ X n

/-- Continuous counting functions: prime measures replaced by `dt / log t` on `[x^{11/84}, x]`. -/
def ds2Cont2 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds2Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds2Theta : ℝ)..x X,
    if t₁ * t₂ ≤ y then ds2Psi τ X 2 [t₁, t₂] / (Real.log t₁ * Real.log t₂) else 0

def ds2Cont5 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds2Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds2Theta : ℝ)..x X,
    ∫ t₃ in (sr2Z X ds2Theta : ℝ)..x X, ∫ t₄ in (sr2Z X ds2Theta : ℝ)..x X,
      ∫ t₅ in (sr2Z X ds2Theta : ℝ)..x X,
        if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
          ds2Psi τ X 5 [t₁, t₂, t₃, t₄, t₅] /
            (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

/-- Profiles of the two parts and of `R`. -/
def ds2Rho2 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 2 * dsRw X n * (ds2Cont2 τ X n - ds2Cont2 τ X ((n : ℝ) - 1))
def ds2Rho5 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 120 * dsRw X n * (ds2Cont5 τ X n - ds2Cont5 τ X ((n : ℝ) - 1))
def ds2Rho (τ : DSTable) (X n : ℕ) : ℝ := ds2Rho2 τ X n + ds2Rho5 τ X n

/-- `R` centred by its model `ds2Rho · (truncated Ramanujan model)` (cutoff `srR₀`). -/
def ds2fR (τ : DSTable) (X : ℕ) (p₀ : SRParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then ((ds2R τ X n - ds2Rho τ X n * modelR (srR₀ X p₀) n : ℝ) : ℂ) else 0

def ds2FR (τ : DSTable) (X : ℕ) (p₀ : SRParams) : ℝ → ℂ := expSum (ds2fR τ X p₀) (Y X)

/-- A part `(R_k, ρ_k)` centred for the step `d` (`k = 2, 5`), and the whole `R`. -/
def ds2StepRk (R ρ : DSTable → ℕ → ℕ → ℝ) (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ :=
  expSum (fun n => ((R τ X n : ℝ) : ℂ) - ((ρ τ X n : ℝ) : ℂ) * unitDensity d n) (Y X) α
def ds2StepR (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ := ds2StepRk ds2R ds2Rho τ X d α

/-! ## Targets and the generic whole-factor shell (`DS2Params` in place of `DSParams`) -/

def ds2Targets (X : ℕ) (p : DS2Params) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ p.a⌉₊

abbrev DS2Whole := ℕ → DS2Params → ℝ → ℂ

def ds2PrimeWhole : DS2Whole := fun X p => srF₀ X p.primeSide
def ds2RWhole (τ : DSTable) : DS2Whole := fun X p => ds2FR τ X p.primeSide
def ds2RStep (τ : DSTable) : DSStep := fun X d => ds2StepR τ X d

def ds2WholeNorm (F : DS2Whole) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : DS2Params, sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X p) ≤ C * x X * L X ^ 2

def ds2WholeLow (F : DS2Whole) : Prop :=
  ∀ p : DS2Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds2Targets X p A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (F X p) ≤
      x X ^ (1 - (1 / 200 : ℝ))

def ds2WholeEnv (F : DS2Whole) (St : DSStep) (e : DS2Params → ℝ) : Prop :=
  ∀ p : DS2Params, sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
    ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖F X p (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ e p * (x X / B_k X k)

/-! ## R · Rough counts with seven layers (`1/8 < 11/84 < 1/7`) -/

def ds2F (s : ℝ) : ℝ := dsOmega (s / ds2Theta) / ds2Theta

def ds2_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds2Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 7,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X ds2Theta y b c j / ((c-b)*y) -
        sr2Layer j (s/ds2Theta) / ds2Theta| ≤ C / L X

def ds2_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds2Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X ds2Theta y b c / ((c-b)*y) - ds2F s| ≤ C / L X

/-! ## C · Limits of the means and their certified bounds (second-order rule) -/

def ds2IntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/336..((b:ℝ)+1)/336, ds2IntBox g bs (s-u) / u

/-- Leaf of the limit: exact eligibility `Σ u ≤ 95/168` is `s = 1 - Σ u ≥ 73/168`. -/
def ds2Clip (s : ℝ) : ℝ := if 73 / 168 ≤ s then ds2F s else 0

def ds2BoxCoeff (τ : DSTable) (b : List ℕ) : ℝ := (ds2Num τ b : ℝ) / (100000000 * (dsSym b : ℝ))

/-- Linear part of the limiting mean, and the limiting mean in units of the prime mass. -/
def ds2Lin (τ : DSTable) : ℝ := (ds2MarkBoxes.map fun b => ds2BoxCoeff τ b * ds2IntBox ds2Clip b 1).sum
def ds2Limit (τ : DSTable) : ℝ := ds2F 1 + ds2Lin τ

/-- Density mesh `43008 = 128·336`, `5632 = 43008·11/84`; scale `10^24`. -/
def ds2GridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 5632 11264, f i = 10^24) ∧
  ∀ i ∈ Icc 11265 43008, let j := i - 5632
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

/-- Grid value of the density `ds2F` at the node `i/43008`. -/
def ds2Gv (f : ℕ → ℕ) (i : ℕ) : ℚ := (43008 * f i : ℚ) / (10^24 * i)

/-- Grid error, and sup bounds of `|f|`, `|f'|`, `|f''|` on `[145/336, 1]` (M3). -/
def ds2GridErr : ℚ := 1 / 10^6
def ds2SupF : ℚ := 8
def ds2SupF1 : ℚ := 20
def ds2SupF2 : ℚ := 150

/-- `log(1 + 1/m) = 2 artanh y`, `y = 1/(2m+1)`: lower and upper bounds; bound for `(m+1/2)·log(1+1/m) - 1`. -/
def ds2LogLo (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3
def ds2LogHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / (5 * (1 - y ^ 2))
def ds2XHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); y ^ 2 / 3 + y ^ 4 / (5 * (1 - y ^ 2))

/-- Mesh node of the centre of the box with cells `ms` of width `1/S` (`S = 336` or `1344`). -/
def ds2Node (S : ℕ) (ms : List ℕ) : ℕ := (2 * S - 2 * ms.sum - ms.length) * (43008 / (2 * S))

/-- Lemma M1 (uncut box `∏ [m_i/S, (m_i+1)/S]` inside `Σ u ≤ 95/168`): lower and upper bounds of
`∫ ds2F(1 - Σu) ∏ du_i/u_i`. -/
def ds2Uncut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds2Node S ms
  let fv := ds2Gv f i
  let fp := |ds2Gv f (i - 5632) - fv| * 43008 / i + 2 * ds2GridErr * 43008 / i
  let plo := (ms.map ds2LogLo).prod
  let phi := (ms.map ds2LogHi).prod
  let sx := phi * (ms.map fun m => ds2XHi m / (S * ds2LogHi m)).sum
  let rem := ds2SupF2 * k / (24 * S ^ 2 * (ms.prod : ℚ))
  ((fv - ds2GridErr) * plo - fp * sx - rem, (fv + ds2GridErr) * phi + fp * sx + rem)

/-- Volume and first moment `∫ Σ v` of `{v ∈ [0,1]^k : Σ v ≤ m}`. -/
def ds2VolC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i * ((m - i : ℕ) : ℚ) ^ k / k.factorial else 0).sum
def ds2MomC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i / (k - 1).factorial *
    (((m - i : ℕ) : ℚ) ^ (k + 1) / (k + 1) + i * ((m - i : ℕ) : ℚ) ^ k / k) else 0).sum

/-- Lemma M2 (sub-box of width `1/S` cut by `Σ u = 95/168` through its vertices, clipped part
`Σ v ≤ m` in unit coordinates): first-order Taylor at the centre, exact moments, Hessian remainder. -/
def ds2Cut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) (m : ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds2Node S ms
  let fv := ds2Gv f i
  let fps := (ds2Gv f (i - 5632) - fv) * 43008 / i
  let efp := 2 * ds2GridErr * 43008 / i
  let V := ds2VolC k m
  let vol := V / (S : ℚ) ^ k
  let mom := (ds2MomC k m / k - V / 2) / (S : ℚ) ^ (k + 1)
  let P := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).prod
  let sc := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).sum
  let main := fv * P * vol - P * mom * (k * fps + fv * sc)
  let err := ds2GridErr * |P * vol - P * mom * sc| + efp * k * P * |mom|
  let pmax := (ms.map fun a => (S : ℚ) / a).prod
  let sa := (ms.map fun a => (S : ℚ) / a).sum
  let sa2 := (ms.map fun a => ((S : ℚ) / a) ^ 2).sum
  let rem := pmax / (8 * (S : ℚ) ^ 2) * vol *
    (k ^ 2 * ds2SupF2 + 2 * k * ds2SupF1 * sa + ds2SupF * (sa ^ 2 + sa2))
  (main - err - rem, main + err + rem)

/-- The `4^k` offset vectors of a subdivided box. -/
def ds2Offsets : ℕ → List (List ℕ)
  | 0 => [([] : List ℕ)]
  | k + 1 => (List.range 4).flatMap fun j => (ds2Offsets k).map (j :: ·)

/-- One sub-box of a cut box: empty, uncut (M1 at scale `1344`) or cut (M2). -/
def ds2Sub (f : ℕ → ℕ) (b js : List ℕ) : ℚ × ℚ :=
  let ms := List.zipWith (fun c j => 4 * c + j) b js
  let m := 4 * ds2U - ms.sum
  if m = 0 then (0, 0) else if b.length ≤ m then ds2Uncut f 1344 ms else ds2Cut f 1344 ms m

/-- Bounds of `ds2IntBox ds2Clip b 1`: M1 for uncut boxes, the `4^k` sub-boxes for cut ones. -/
def ds2BoxBounds (f : ℕ → ℕ) (b : List ℕ) : ℚ × ℚ :=
  if b.sum + b.length ≤ ds2U then ds2Uncut f 336 b
  else ((ds2Offsets b.length).map (ds2Sub f b)).foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0)

def ds2BoxTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℚ :=
  let c : ℚ := (ds2Num τ b : ℚ) / (100000000 * dsSym b)
  if 0 ≤ c then c * (ds2BoxBounds f b).1 else c * (ds2BoxBounds f b).2

/-- Certified lower bound for `ds2Lin τ`; an upper bound is this for the negated table. -/
def ds2MeanLB (τ : DSTable) (f : ℕ → ℕ) : ℝ := (((ds2MarkBoxes.map (ds2BoxTerm τ f)).sum : ℚ) : ℝ)

def ds2_grid_error : Prop :=
  ds_delay → ∀ f : ℕ → ℕ, ds2GridOK f → ∀ i : ℕ, i ∈ Icc 5632 43008 →
    |ds2F ((i : ℝ) / 43008) - (ds2Gv f i : ℝ)| ≤ (ds2GridErr : ℝ)

def ds2_mean_lower : Prop :=
  ds_delay → ∀ (τ : DSTable) (f : ℕ → ℕ), ds2TableOK τ → ds2GridOK f → ds2MeanLB τ f ≤ ds2Lin τ

/-- Certified net main term: lower bound of the minorant's mean minus (upper bound of the majorant's
mean) × (ramp factor) × (overshoot mass on two- and five-prime lists). -/
def ds2Net (τm τp : DSTable) (f : ℕ → ℕ) : ℝ :=
  (((ds2Gv f 43008 - ds2GridErr : ℚ) : ℝ) + ds2MeanLB τm f) -
    (((ds2Gv f 43008 + ds2GridErr : ℚ) : ℝ) - ds2MeanLB (dsNeg τp) f) * (129 / 128) * ds2RMass τm

/-- All finite certificates of a pair of tables with net main term at least `c`. -/
def ds2Certificate (τm τp : DSTable) (c : ℝ) : Prop :=
  ds2TableOK τm ∧ ds2TableOK τp ∧ ds2SignMinus τm ∧ ds2SignPlus τp ∧
    ∃ f : ℕ → ℕ, ds2GridOK f ∧ c ≤ ds2Net τm τp f

/-! ## M · The physical weights: signs, classes, means -/

/-- Minorant: `log x` on primes, at most `R` on every other integer. -/
def ds2SignsMinus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv false X → ds2W τ false X n = 0) ∧ |ds2W τ false X n| ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv false X → n.Prime → ds2W τ false X n = Real.log (x X)) ∧
    (¬ n.Prime → ds2W τ false X n ≤ ds2R τ X n) ∧
    (ds2W τ false X n ≠ 0 → srPhi (sr2Z X ds2Theta) n = 1)

/-- Majorant: `log x ≥ Λ` on primes of `(X/2, X]`, nonnegative everywhere. -/
def ds2SignsPlus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv true X → ds2W τ true X n = 0) ∧ 0 ≤ ds2W τ true X n ∧
    ds2W τ true X n ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv true X → n.Prime → ds2W τ true X n = Real.log (x X)) ∧
    (ds2W τ true X n ≠ 0 → srPhi (sr2Z X ds2Theta) n = 1)

def ds2_signs_minus : Prop := ∀ τ : DSTable, ds2TableOK τ → ds2SignMinus τ → ds2SignsMinus τ
def ds2_signs_plus : Prop := ∀ τ : DSTable, ds2TableOK τ → ds2SignPlus τ → ds2SignsPlus τ

/-- Size and support of `R` (both parts). -/
def ds2_R_basic : Prop :=
  ∀ τ : DSTable, ds2TableOK τ → sr2Eventually fun X => ∀ n : ℕ,
    0 ≤ ds2R2 τ X n ∧ 0 ≤ ds2R5 τ X n ∧ ds2R τ X n ≤ 2000 * Real.log (x X) ∧
    (ds2R τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)

/-- Class distribution on every subinterval of the support, moduli up to `srR₀`. -/
def ds2_classes : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds2TableOK τ → ∀ (plus : Bool) (p : DS2Params),
    sr2Eventually fun X => ∀ d b lo hi : ℕ, 1 ≤ d → d ≤ srR₀ X p.primeSide →
      dsLo plus X ≤ lo → lo ≤ hi → hi ≤ dsHi plus X →
      ‖classSum (dsWC (ds2W τ plus) X) lo hi d b -
          (dsMassIv (ds2W τ plus) X lo hi : ℂ) * dens d b‖ ≤
        x X ^ (1 - ds2Theta/2 + srEps p.primeSide)

def ds2PrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X ds2Theta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ ds2Cell X q = b),
      ds2PrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

/-- Prime sums over cells converge to box integrals; fixed-ratio bands have vanishing reciprocal
mass. The leaves of the mark boxes lie in `[2/5, 1]`. -/
def ds2_prime_harmonic : Prop :=
  (∀ b ∈ ds2MarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (2/5) 1) →
    Tendsto (fun X : ℕ => ds2PrimeBox X g b [] 1) atTop (𝓝 (ds2IntBox g b 1))) ∧
  ∀ u ∈ Set.Icc ds2Theta ds2Level, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

/-- Mean of either weight on every fixed subinterval of its support. -/
def ds2_marked_mean : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds2TableOK τ → ∀ (plus : Bool) (β γ : ℝ),
    (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ β → β < γ → γ ≤ (if plus then (1 : ℝ) else 1 / 2) →
    Tendsto (fun X : ℕ =>
      dsMassIv (ds2W τ plus) X ⌊β * x X⌋₊ ⌊γ * x X⌋₊ / ((γ - β) * x X)) atTop (𝓝 (ds2Limit τ))

/-! ## E · Prefix identity, Type I part and rectangles of either weight -/

def ds2Small (X : ℕ) (p : DS2Params) (e : ℕ) : ℝ :=
  if sr2Smooth X ds2Theta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def ds2Stop (X : ℕ) (p : DS2Params) (s : ℕ) : Prop :=
  sr2Smooth X ds2Theta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def ds2Rects (plus : Bool) (X : ℕ) (p : DS2Params) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, ds2Stop X p s ∧ v*s ∈ dsIv plus X

abbrev DS2Type := ℕ → DS2Params → ℝ → ℂ
abbrev DS2Rectangle := ℕ → DS2Params → (ℕ × ℕ) → ℝ → ℂ

def ds2TypeICoeff (τ : DSTable) (plus : Bool) (X : ℕ) (p : DS2Params) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, ds2Coeff τ plus X (k*u) d * ds2Small X p (k/d)
def ds2TypeI (τ : DSTable) (plus : Bool) : DS2Type := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (dsLo plus X / k) (dsHi plus X / k),
    (ds2TypeICoeff τ plus X p k u : ℂ) * e ((k:ℝ)*u*α)
def ds2Rect (τ : DSTable) (plus : Bool) : DS2Rectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if ds2Stop X p s ∧ v*s ∈ dsIv plus X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      ds2Coeff τ plus X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def ds2_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : DS2Params), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X ds2Theta) n = (∑ e ∈ n.divisors, ds2Small X p e) +
      ∑ s ∈ n.divisors.filter (ds2Stop X p), srMu s * srPhi (srLeast X s) (n/s)

def ds2RectSizes (plus : Bool) : Prop :=
  ∀ p : DS2Params, sr2Eventually fun X =>
    (ds2Rects plus X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ ds2Rects plus X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (ds2Theta + srR p.primeSide)
def ds2_rect_sizes : Prop := ∀ plus : Bool, ds2RectSizes plus

/-- Interval structure of the Type I coefficient (one more endpoint per mark: the eligibility cut). -/
def ds2_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds2TableOK τ → ∀ (plus : Bool) (p : DS2Params),
    sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (dsLo plus X / k) (dsHi plus X / k)
    (∀ u ∈ U, ds2TypeICoeff τ plus X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (ds2Level + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, ds2TypeICoeff τ plus X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def ds2Decomp (plus : Bool) (W : DSWeight) (T : DS2Type) (R : DS2Rectangle) : Prop :=
  ∀ p : DS2Params, sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X p α + ∑ b ∈ ds2Rects plus X p, R X p b α
def ds2_decomposition : Prop :=
  ∀ (τ : DSTable) (plus : Bool), ds2Decomp plus (ds2W τ plus) (ds2TypeI τ plus) (ds2Rect τ plus)

def ds2Modes (plus : Bool) (R : DS2Rectangle) : Prop :=
  ∀ p : DS2Params, sr2Eventually fun X => ∀ b ∈ ds2Rects plus X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def ds2_rect_modes : Prop :=
  ∀ τ : DSTable, ds2TableOK τ → ∀ plus : Bool, ds2Modes plus (ds2Rect τ plus)

def ds2_typeI_level : Prop :=
  ∀ τ : DSTable, ds2TableOK τ → ∀ (plus : Bool) (p : DS2Params),
    sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖ds2TypeI τ plus X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (ds2Level + srR p.primeSide) + x X / B_k X k)

def ds2TypeMass (T : DS2Type) : Prop :=
  ∀ p : DS2Params, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (ds2Theta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def ds2_typeI_mass : Prop :=
  ∀ τ : DSTable, ds2TableOK τ → ∀ plus : Bool, ds2TypeMass (ds2TypeI τ plus)

/-! ## T, B, V · GRH inputs for the overshoot weight (`ds_twisted_prefix` is reused unchanged) -/

/-- Ordered two-fold product of primes in real intervals `(lo i, hi i]`, twisted by a character. -/
def ds2BoxCount2 {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 2 → ℝ) (n : ℕ) : ℂ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ (∀ i : Fin 2, lo i < (![(p₁ : ℝ), p₂] i) ∧ (![(p₁ : ℝ), p₂] i) ≤ hi i) then
      χ (n : ZMod q) else 0

/-- Its continuous counting function. -/
def ds2BoxCont2 (lo hi : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  ∫ t₁ in (lo 0)..(hi 0), ∫ t₂ in (lo 1)..(hi 1),
    if t₁ * t₂ ≤ y then 1 / (Real.log t₁ * Real.log t₂) else 0

/-- B (two primes). Window variance of a two-fold prime box, every character of every modulus
`d ≤ X`, with the repaired hypothesis `χ = 1 → 2 ≤ lo i` of `ds_box_window_fixed`. -/
def ds2_box_window2 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds2Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), ds2BoxCount2 χ lo hi n) -
        (if χ = 1 then ((ds2BoxCont2 lo hi (s + h) - ds2BoxCont2 lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds2Theta : ℝ) else 0))

/-- B (five primes). `ds_box_window_fixed` with the roughness `x^{11/84}`. -/
def ds2_box_window5 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds2Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds2Theta : ℝ) else 0))

/-- V. Restricted step variance of a part `(R, ρ)` of the overshoot weight. -/
def ds2StepWindow (R ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ τ : DSTable, ds2TableOK τ →
    ∀ X d length : ℕ, 3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X))
        (fun α => ds2StepRk R ρ τ X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (sr2Z X ds2Theta : ℝ))

def ds2_step_window2 : Prop := ds2StepWindow ds2R2 ds2Rho2
def ds2_step_window5 : Prop := ds2StepWindow ds2R5 ds2Rho5
/-- V for the whole `R` (from the two parts by Minkowski). -/
def ds2_step_window : Prop := ds2StepWindow ds2R ds2Rho

/-! ## A · The overshoot weight as a whole factor; its profile -/

/-- A profile is nonnegative, bounded, of bounded variation, supported like `R`. -/
def ds2RhoRegular (ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds2TableOK τ → sr2Eventually fun X =>
    (∀ n : ℕ, 0 ≤ ρ τ X n ∧ ρ τ X n ≤ C ∧ (ρ τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |ρ τ X (n + 1) - ρ τ X n|) ≤ C

def ds2_rho_regular2 : Prop := ds2RhoRegular ds2Rho2
def ds2_rho_regular5 : Prop := ds2RhoRegular ds2Rho5
def ds2_rho_regular : Prop := ds2RhoRegular ds2Rho

/-- Mass of the profile of each part: at most `(129/128)·ds2RMassK τ k` in units of `x/4`
(symmetric chord bound, Lemma R5). -/
def ds2RhoMass (ρ : DSTable → ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ τ : DSTable, ds2TableOK τ → ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
    (∑ n ∈ Icc 1 (Y X), ρ τ X n) ≤ (129 / 128 * ds2RMassK τ k + η) * (x X / 4)

def ds2_rho_mass2 : Prop := ds2RhoMass ds2Rho2 2
def ds2_rho_mass5 : Prop := ds2RhoMass ds2Rho5 5

def ds2_R_norm : Prop := ∀ τ : DSTable, ds2TableOK τ → ds2WholeNorm (ds2RWhole τ)
def ds2_R_low : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds2TableOK τ → ds2WholeLow (ds2RWhole τ)
def ds2_R_envelope : Prop :=
  ∀ τ : DSTable, ds2TableOK τ →
    ds2WholeEnv (ds2RWhole τ) (ds2RStep τ) (fun p => 2 * srEps p.primeSide)
def ds2_R_window : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds2TableOK τ → dsWholeWindow (ds2RStep τ)

/-- The prime side as a whole factor (stage 1 inputs in the generic form). -/
def ds2_prime_whole : Prop :=
  DirichletLZerosOnLine →
    ds2WholeNorm ds2PrimeWhole ∧ ds2WholeLow ds2PrimeWhole ∧
    ds2WholeEnv ds2PrimeWhole dsPrimeStep (fun p => srEps p.primeSide) ∧
    dsWholeWindow dsPrimeStep

/-! ## G · Pointwise comparison, joint model gap, two-branch test -/

/-- At an exception in the lower quarter: `(W⁻ * Λ)(n) - (R * W⁺)(n) ≤ C √x L^3`. -/
def ds2_pointwise : Prop :=
  ∀ τm τp : DSTable, ds2SignsMinus τm → ds2SignsPlus τp → ds2_R_basic →
    ds2TableOK τm → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (addCount (dsWC (ds2W τm false) X) vM (Y X) n).re -
        (addCount (fun j => ((ds2R τm X j : ℝ) : ℂ)) (dsWC (ds2W τp true) X) (Y X) n).re ≤
        C * Real.sqrt (x X) * L X ^ 3

/-- Model coefficient of the minorant. -/
def ds2_model_minus : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds2TableOK τ → ds2SignsMinus τ →
    ∀ p : DS2Params, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
      let R := srR₀ X p.primeSide
      |(addCount (dsWC (ds2W τ false) X) (model R) (Y X) n).re -
          dsMassIv (ds2W τ false) X (X / 4) (X / 2) * singularTrunc R n| ≤
        x X ^ (1 - ds2Theta/2 + srNu p.primeSide + 2*srEps p.primeSide)

/-- Model coefficient of the overshoot against the majorant. -/
def ds2_model_plus : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds2TableOK τm → ds2TableOK τp → ds2SignsPlus τp →
    ∀ p : DS2Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      let R := srR₀ X p.primeSide
      |(addCount (fun j => ((ds2Rho τm X j * modelR R j : ℝ) : ℂ))
            (dsWC (ds2W τp true) X) (Y X) n).re -
          singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j)| ≤
        x X ^ (1 - ds2Theta/2 + srNu p.primeSide + 3*srEps p.primeSide)

/-- Profile convolution: at most (mean of the majorant) × (mass of the profile). -/
def ds2_profile_convolution : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds2TableOK τm → ds2TableOK τp → ds2SignsPlus τp →
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j)) ≤
        ds2Limit τp * (∑ j ∈ Icc 1 (Y X), ds2Rho τm X j) + η * x X

/-- The joint gap: `(W⁻ * f₀)(n) - ((R - g_R) * W⁺)(n) ≤ -c x` at every exception. -/
def ds2Gap (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS2Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    (addCount (dsWC (ds2W τm false) X) (srf₀ X p.primeSide) (Y X) n).re -
      (addCount (ds2fR τm X p.primeSide) (dsWC (ds2W τp true) X) (Y X) n).re ≤ -(c * x X)

/-- From a certificate with net `c` the gap holds with `c/16`. -/
def ds2_gap : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds2Certificate τm τp c → ds2Gap τm τp (c / 16)

/-- Two-branch test: one of the two mixed integrals carries the gap. -/
def ds2Test (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS2Params, sr2Eventually fun X => ∀ A : Finset ℕ,
    ds2Targets X p A → c * x X * m A ≤
      srAvg X (grid (P X)) (fun k => dsMixed (ds2PrimeWhole X p) (ds2W τm false) X k *
        ‖gridFourier (Aℤ A) (P X) k‖) +
      srAvg X (grid (P X)) (fun k => dsMixed (ds2RWhole τm X p) (ds2W τp true) X k *
        ‖gridFourier (Aℤ A) (P X) k‖)
def ds2_mixed_test : Prop := ∀ (τm τp : DSTable) (c : ℝ), ds2Gap τm τp c → ds2Test τm τp c

/-! ## F · The generic closing for one whole factor and one decomposed weight -/

def ds2_weight_norm : Prop :=
  ∀ τ : DSTable, (ds2SignsMinus τ → dsNorm (ds2W τ false)) ∧ (ds2SignsPlus τ → dsNorm (ds2W τ true))

/-- A branch is dead: its mixed integral against the spectrum of any target set is below `c x m`. -/
def ds2BranchDead (F : DS2Whole) (W : DSWeight) (c : ℝ) : Prop :=
  ∀ p : DS2Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds2Targets X p A →
    srAvg X (grid (P X)) (fun k => dsMixed (F X p) W X k * ‖gridFourier (Aℤ A) (P X) k‖) <
      c * x X * m A

def ds2_branch : Prop :=
  ∀ (F : DS2Whole) (St : DSStep) (e : DS2Params → ℝ) (plus : Bool) (W : DSWeight) (T : DS2Type)
    (R : DS2Rectangle) (c : ℝ), 0 < c →
    (∀ p : DS2Params, srEps p.primeSide ≤ e p ∧ e p ≤ 2 * srEps p.primeSide) →
    ds2WholeNorm F → ds2WholeLow F → ds2WholeEnv F St e → dsWholeWindow St →
    ds2RectSizes plus → dsNorm W → ds2Decomp plus W T R → ds2Modes plus R → ds2TypeMass T →
    ds2BranchDead F W c

/-- No target set of size `⌈x^a⌉` in the lower quarter. -/
def ds2_no_subset : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds2Test τm τp c →
    ds2BranchDead ds2PrimeWhole (ds2W τm false) (c / 2) →
    ds2BranchDead (ds2RWhole τm) (ds2W τp true) (c / 2) →
    DirichletLZerosOnLine → ∀ p : DS2Params, sr2Eventually fun X =>
      ∀ A : Finset ℕ, ¬ ds2Targets X p A

/-- Type reserved for `Goldbach.goldbach_exceptional_double_sieve2` (`ds_cover` is reused). -/
def ds2_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, ds2Theta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-- The analytic theorem: any certified pair of tables gives the target. -/
def ds2_target_of_certificate : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds2Certificate τm τp c → ds2_target

/-- Type reserved for `Goldbach.goldbach_energy_eleven_84ths` (energy corollary). -/
def ds2_energy_target : Prop :=
  DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(ds2Theta + ε))

end

/-! ## Sanity checks -/

example : ds2Theta = (ds2L0 : ℝ) / ds2H := by norm_num [ds2Theta, ds2L0, ds2H]
example : ds2Level = (1 + ds2Theta) / 2 := by norm_num [ds2Level, ds2Theta]
example : ds2Level = (ds2U : ℝ) / ds2H := by norm_num [ds2Level, ds2U, ds2H]
example : (1 : ℝ) / 8 < ds2Theta ∧ ds2Theta < 1 / 7 ∧ ds2Theta < 2 / 15 := by norm_num [ds2Theta]
/-- Exact eligibility `d^336 ≤ n^190` is `d^168 ≤ n^95`; equality is impossible for squarefree
`d > 1`, `d ∣ n` with at most seven prime factors (`95 ∤ 168`). -/
example : Nat.gcd 336 190 = 2 ∧ 336 / 2 = 168 ∧ 190 / 2 = 95 ∧ ¬ (95 ∣ 168) := by decide
/-- Seven rough primes fit below `x` and eight do not; four rough primes have cell sum `≥ 176`. -/
example : 7 * ds2L0 < ds2H ∧ ds2H < 8 * ds2L0 ∧ 4 * ds2L0 ≤ ds2U - 1 := by decide
/-- A repeated prime without square deduction has cell `≥ 95`. -/
example : ∀ b : ℕ, b < 95 → 2 * (b + 1) ≤ ds2U := by decide
example : ds2Eligible [44] = true ∧ ds2Eligible [189] = true ∧ ds2Eligible [190] = false := by decide
example : ds2Eligible [44, 44, 44, 57] = true ∧ ds2Eligible [44, 44, 44, 58] = false := by decide
example : ds2Eligible [44, 44, 44, 44, 44] = false ∧ ds2Eligible [43, 50] = false := by decide
/-- Thin charge, deductions and the size of `R` (`|τ| ≤ 5`, at most `31`, `127` sublists). -/
example : 1 + 31 * 5 < 256 ∧ 1 + 127 * 5 < 1024 ∧ 1 + 127 * 5 + 14 * 1024 ≤ 16000 := by decide
example : (156 + 5 * 256) + (16 + 2 * 256) ≤ 2000 := by decide
/-- Mesh `43008 = 128·336`, `t·N = 5632`; centre nodes of uncut boxes (`2Σb + k ≤ 380 - k`) and of
sub-boxes (`Σ m ≤ 759`) lie at or above `18656`, so `i - 5632 ≥ 13024` is in the recurrence range. -/
example : 128 * 336 = 43008 ∧ 84 * 5632 = 11 * 43008 ∧ 43008 / (2 * 336) = 64 ∧
    43008 / (2 * 1344) = 16 := by decide
example : (672 - 380 + 1) * 64 = 18752 ∧ (2688 - 2 * 759 - 4) * 16 = 18656 ∧ 11265 ≤ 18656 - 5632 := by
  decide
/-- Residual range `s ≥ 145/336 = 73/168 - 1/336` of the Taylor bounds; `145/336 > 3·11/84`. -/
example : (145 : ℚ) / 336 = 73 / 168 - 1 / 336 ∧ (3 : ℚ) * 11 / 84 < 145 / 336 := by norm_num
/-- Mark boxes: 146 singles, 2652 pairs. -/
example : (dsBoxesBetween 1 ds2L0 0 (ds2U - 1)).length = 146 := by decide +kernel
example : (dsBoxesBetween 2 44 0 189).length = 2652 := by decide +kernel
example : (ds2Offsets 3).length = 64 ∧ (ds2Offsets 4).length = 256 := by decide +kernel
example : ds2VolC 2 1 = 1 / 2 ∧ ds2MomC 2 1 = 1 / 3 ∧ ds2VolC 3 1 = 1 / 6 ∧ ds2VolC 3 2 = 5 / 6 ∧
    ds2MomC 3 1 = 1 / 8 ∧ ds2VolC 4 2 = 1 / 2 := by decide +kernel
example : ds2Esym [2, 3, 4] 0 = 1 ∧ ds2Esym [2, 3, 4] 2 = 26 ∧ ds2Esym [2, 3, 4] 3 = 24 := by decide
/-- A toy table: `-1` on every single. Semiprime `(44, 291)`: `10^8 - 10^8 = 0`. -/
example : ds2Poly (fun b => if b.length = 1 then -100000000 else 0) false [(44, 1), (291, 1)] = 0 := by
  decide +kernel
example : ds2RNum (fun _ => 0) 5 [67, 67, 67, 67, 67] = 100000000 ∧
    ds2RNum (fun _ => 0) 2 [235, 100] = 100000000 ∧ ds2RNum (fun _ => 0) 5 [68, 67, 67, 67, 67] = 0 := by
  decide +kernel

end Goldbach

/-!
## Dependency map (arrows: inputs → consumers).

* R2: `ds_delay` (reused), `ds2_rough_layers → ds2_rough_count` (wrappers of the generic
  `DoubleSieveRough.layer_uniform8`, `roughCount_eq_layers8`).
* C2: `ds_delay → ds2_grid_error`; `ds_delay`, `ds2_grid_error → ds2_mean_lower` (Lemmas M1, M2, M3).
* Data: tables `τm`, `τp`; `ds2TableOK`, `ds2SignMinus τm`, `ds2SignPlus τp`, a grid with `ds2GridOK`,
  the rationals `ds2MeanLB τm f`, `ds2MeanLB (dsNeg τp) f`, `ds2RMass τm`; together `ds2Certificate`.
* M2: sign certificates → `ds2_signs_minus`, `ds2_signs_plus`, `ds2_R_basic`; `ds2_classes`;
  `ds2_rough_count`, `ds_delay`, `ds2_prime_harmonic → ds2_marked_mean`.
* E2: `ds2_prefix_identity → ds2_decomposition`; `ds2_typeI_coeff → ds2_typeI_level → ds2_typeI_mass`;
  `ds2_rect_sizes`; `ds2_rect_modes`.
* T (reused) → B2: `ds_twisted_prefix → ds2_box_window2`, `ds2_box_window5` → V2:
  `ds2_step_window2`, `ds2_step_window5` → `ds2_step_window` (Minkowski).
* A2: `ds2_rho_regular2/5 → ds2_rho_regular`; `ds2_rho_mass2/5` (Lemma R5); `ds2_R_norm`;
  `ds2_step_window → ds2_R_window → ds2_R_low`; `ds2_rho_regular → ds2_R_envelope`; `ds2_prime_whole`.
* G2: signs → `ds2_pointwise`; `ds2_classes → ds2_model_minus`, `ds2_model_plus`;
  `ds2_marked_mean`, `ds2_rho_regular → ds2_profile_convolution`; with `ds2_rho_mass2/5`,
  `ds2_mean_lower`, `ds2_grid_error` and the certificate → `ds2_gap → ds2_mixed_test`.
* F2: `ds2_weight_norm`; `ds2_branch`; `ds2_no_subset`; `ds_cover` (reused);
  everything → `ds2_target_of_certificate`; with the data → `ds2_target`; energy → `ds2_energy_target`.
-/
