import Goldbach.ExceptionalAuxArith
import Goldbach.HeathBrown
import Goldbach.PeriodClosing
import GRHCompact.Statements

/-!
# Interfaces for the finite-grid power saving

Each `ps_` declaration is an interface proposition for one proof module.
The fixed specialization of every parameter
dependent on the exponents uses `fixedExponents`. Passing the optional last
argument selects the exponents of Appendix A. Thresholds may depend on these
exponents and precede all choices of targets, rectangles and grid points.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

def c₀ : ℝ := 1 / 100
def rangeGap (c : ℝ) : ℝ := 1 / 4 - 3 * c / 2
def progressionGap (c : ℝ) : ℝ := 1 / 8 - 5 * c / 4

/-- The hypotheses on the two free exponents in Appendix A. -/
structure PSExponents where
  c : ℝ
  s : ℝ
  c_pos : 0 < c
  c_lt : c < 1 / 6
  s_pos : 0 < s
  margin : 20 * s ≤ rangeGap c

def fixedExponents : PSExponents where
  c := c₀
  s := 1 / 100
  c_pos := by norm_num [c₀]
  c_lt := by norm_num [c₀]
  s_pos := by norm_num
  margin := by norm_num [c₀, rangeGap]

def c (p : PSExponents := fixedExponents) : ℝ := p.c
def s (p : PSExponents := fixedExponents) : ℝ := p.s
def a (p : PSExponents := fixedExponents) : ℝ := 1 / 2 - c p
def ξ (p : PSExponents := fixedExponents) : ℝ := s p / 10000
def u (p : PSExponents := fixedExponents) : ℝ := a p - 2 * p.s
def r (p : PSExponents := fixedExponents) : ℝ := u p / 2
def b (p : PSExponents := fixedExponents) : ℝ := 1 / 4 + p.c / 2 + 3 * p.s
def w (p : PSExponents := fixedExponents) : ℝ := (1 + a p) / 2
def δ (p : PSExponents := fixedExponents) : ℝ := p.c / 2 + p.s
def dStar (p : PSExponents := fixedExponents) : ℝ := w p - p.s

def x (X : ℕ) : ℝ := X
def Y (X : ℕ) : ℕ := 2 * X
def L (X : ℕ) : ℝ := 1 + Real.log (2 * x X)
def m (A : Finset ℕ) : ℝ := A.card
def P (X : ℕ) : ℕ := 16 * X ^ 2 + 1
def D (X : ℕ) : ℤ := Y X
def Q₀ (X : ℕ) : ℕ := ⌊x X ^ (1 / 3 : ℝ)⌋₊
abbrev P₀ := Q₀
def Q (X : ℕ) : ℕ := ⌊Real.sqrt (x X)⌋₊
def B₀ (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ (a p - p.s)
def η (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ (-ξ p)
def H₀ (X : ℕ) (p : PSExponents := fixedExponents) : ℕ := ⌈4 * x X / B₀ X p⌉₊
def V (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ dStar p

def weightBound (R : ℕ) : ℝ := 3 * (1 + Real.log R) ^ 2
def weightTotal (R : ℕ) : ℝ := ∑ t ∈ Icc 1 R, |modelWeight R t|
def W (X : ℕ) : ℝ := weightBound (Q₀ X)
def W₁ (X : ℕ) : ℝ := weightTotal (Q₀ X)
def kdiv (p : PSExponents := fixedExponents) : ℕ := ⌈28 / ξ p⌉₊
def kHB : ℕ := 4
def z (X : ℕ) : ℕ := ⌊(2 * x X) ^ (1 / 4 : ℝ)⌋₊
def U_N (N : ℕ) : ℕ := 2 * N + 1
def J_N (N : ℕ) : Finset ℕ := Ico N (2 * N)
def Bcoef (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ ξ p
def modeWeight (N h : ℕ) : ℝ := 2 / (1 + (min h (U_N N - h) : ℝ))
def Dv (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ ξ p
def v (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ (-20 * ξ p)
def Λ (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := 2 * Dv X p / v X p
def ω (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := v X p / (4 * Dv X p)
def detectorLength (fraction : ℝ) : ℕ := ⌈8 / fraction⌉₊
def detectorWidth (length : ℕ) : ℝ := 1 / (8 * (length : ℝ))
def K (X : ℕ) (p : PSExponents := fixedExponents) : ℕ := detectorLength (ω X p)
def Δ (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := detectorWidth (K X p)
def J (X N : ℕ) (p : PSExponents := fixedExponents) : ℕ := ⌊Δ X p * N / Λ X p⌋₊
def fineWidth (X N : ℕ) (p : PSExponents := fixedExponents) : ℝ := Λ X p / (N : ℝ)

def Targets (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Prop :=
  A ⊆ sumFailures X ∧ A.card = ⌈x X ^ a p⌉₊

/-- Map the targets to signed integers. `Finset.card_map` preserves the cardinality. -/
def Aℤ (A : Finset ℕ) : Finset ℤ := A.map ⟨Int.ofNat, Int.ofNat_injective⟩

def grid (modulus : ℕ) : Finset ℕ := range modulus
def gridPoint (modulus k : ℕ) : ℝ := (k : ℝ) / modulus
def α_k (X k : ℕ) : ℝ := gridPoint (P X) k
def torusDist (t : ℝ) : ℝ := |t - (round t : ℤ)|

def gridAverage {𝕜 : Type*} [Field 𝕜] (modulus : ℕ) (f : ℕ → 𝕜) : 𝕜 :=
  (∑ k ∈ grid modulus, f k) / (modulus : 𝕜)

/-- The denominator is the size of the ambient grid, also for a restricted set `E`. -/
def gridMean (modulus : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) : ℝ :=
  (∑ k ∈ E, ‖Z (gridPoint modulus k)‖ ^ 2) / (modulus : ℝ)

def gridNorm (modulus : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) : ℝ :=
  Real.sqrt (gridMean modulus E Z)

def g (X : ℕ) : ℕ → ℂ := model (Q₀ X)
def f (X n : ℕ) : ℂ := vM n - g X n
def S (X : ℕ) : ℝ → ℂ := expSum vM (Y X)
def Sg (X : ℕ) : ℝ → ℂ := expSum (g X) (Y X)
def F (X : ℕ) : ℝ → ℂ := expSum (f X) (Y X)

structure ArcData where
  q : ℕ
  num : ℕ
  β : ℝ
  shift : ℤ

def Arc (order : ℕ) (α : ℝ) (d : ArcData) : Prop :=
  1 ≤ d.q ∧ d.q ≤ order ∧ d.num.Coprime d.q ∧
    |d.β| ≤ 1 / (((order : ℝ) + 1) * d.q) ∧ α = (d.num : ℝ) / d.q + d.β + d.shift

/-- The certificate `(chosenArc X k).property hX` gives the same arc in every module. -/
def chosenArc (X k : ℕ) : {d : ArcData // 3 ≤ X → Arc (Q X) (α_k X k) d} :=
  Classical.choice <| by
    by_cases hX : 3 ≤ X
    · have hQ : 0 < Q X := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr
        (show 1 ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)))
      obtain ⟨q, n, β, i, hq, hqQ, hn, hβ, hα⟩ := Exc.exists_approx (α_k X k) hQ
      exact ⟨⟨⟨q, n, β, i⟩, fun _ => ⟨hq, hqQ, hn, hβ, hα⟩⟩⟩
    · exact ⟨⟨⟨1, 0, 0, 0⟩, fun h => (hX h).elim⟩⟩

def B (X : ℕ) (d : ArcData) : ℝ := (d.q : ℝ) * (1 + x X * |d.β|)
def B_k (X k : ℕ) : ℝ := B X (chosenArc X k).val

def Spec (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (grid (P X)).filter fun k => η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖

def ℋ (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (Spec X A p).filter fun k => B₀ X p ≤ B_k X k

def classSum (seq : ℕ → ℂ) (lo hi t res : ℕ) : ℂ :=
  ∑ n ∈ (Ioc lo hi).filter (fun n => n ≡ res [MOD t]), seq n

def dens (t res : ℕ) : ℂ := if res.Coprime t then 1 / (t.totient : ℂ) else 0

def intervalGeom (lo : ℤ) (length : ℕ) (y : ℝ) : ℂ :=
  ∑ n ∈ Ico lo (lo + (length : ℤ)), e ((n : ℝ) * y)

def geomMajorant (length : ℕ) (y : ℝ) : ℝ :=
  if torusDist y = 0 then length else min (length : ℝ) (1 / (2 * torusDist y))

/-! ## Heath–Brown boxes and bilinear pieces (§3) -/

/-- Number of dyadic lower endpoints in `[1, hi]`. -/
def dyadicLevels (hi : ℕ) : ℕ := if hi = 0 then 0 else Nat.log 2 hi + 1

/-- Level `i` represents the term with `j = i+1` in Heath–Brown's order-four identity.
The first `j` slots are the Möbius tuple and the last `j` slots the smooth tuple. -/
structure Box (X : ℕ) where
  level : Fin kHB
  exponent : Fin ((level.val + 1) + (level.val + 1)) → Fin (dyadicLevels (Y X))
  deriving Fintype

abbrev Box.j {X : ℕ} (box : Box X) : ℕ := box.level.val + 1
def Box.D {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) : ℕ := 2 ^ (box.exponent i).val
def Box.U {X : ℕ} (box : Box X) : ℕ := ∏ i, box.D i
def boxes (X : ℕ) : Finset (Box X) := univ.filter fun box => box.U ≤ Y X

/-- `heathBrownFactorizations` imposes the product and the Möbius cutoff.
The filter places each coordinate in its own half-open dyadic interval. -/
def Box.tuples {X : ℕ} (box : Box X) (n : ℕ) :
    Finset ((Fin box.j → ℕ) × (Fin box.j → ℕ)) :=
  (heathBrownFactorizations (z X) box.j n).filter fun t =>
    ∀ i, Fin.append t.1 t.2 i ∈ J_N (box.D i)

def Box.weight {X : ℕ} (box : Box X) (t : (Fin box.j → ℕ) × (Fin box.j → ℕ)) : ℝ :=
  (∏ i, (ArithmeticFunction.moebius (t.1 i) : ℝ)) * Real.log (t.2 0)

/-- Sum up to the product cutoff `Y X` and include the signed binomial once per box. -/
def Box.val {X : ℕ} (box : Box X) (α : ℝ) : ℂ :=
  (-1 : ℂ) ^ box.level.val * (kHB.choose box.j : ℂ) *
    ∑ n ∈ Icc 1 (Y X), ((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) * e ((n : ℝ) * α)

structure Piece where
  M : ℕ
  N : ℕ
  a : ℕ → ℕ → ℂ
  b : ℕ → ℕ → ℂ

/-- All cutoff modes of a rectangle have the same lengths and the same weighted row. -/
def Piece.val (T : Piece) (α : ℝ) : ℂ :=
  ∑ h ∈ range (U_N T.N), (modeWeight T.N h : ℂ) * bilinSum (T.a h) (T.b h) T.M T.N α

def Admissible (X : ℕ) (A : Finset ℕ) (T : Piece) (p : PSExponents := fixedExponents) : Prop :=
  2 ≤ T.M ∧ 1 ≤ T.N ∧ T.M * T.N ≤ Y X ∧
    x X ^ r p ≤ (T.N : ℝ) ∧ (T.N : ℝ) ≤ m A * x X ^ (-p.s) ∧
    (∀ h i : ℕ, ‖T.a h i‖ ≤ Bcoef X p ∧ ‖T.b h i‖ ≤ Bcoef X p) ∧
    (∑ h ∈ range (U_N T.N), modeWeight T.N h) ≤ Bcoef X p

def residual (X : ℕ) {l : ℕ} (T : Fin l → Piece) (α : ℝ) : ℂ :=
  F X α - ∑ i, (T i).val α

def pieceRow (X : ℕ) (A : Finset ℕ) (T : Piece) (k : ℕ) : ℝ :=
  weightedRow (Aℤ A) T.M T.N (α_k X k)

def W_T (X : ℕ) (A : Finset ℕ) (T : Piece) (p : PSExponents := fixedExponents) : ℝ :=
  v X p * (T.N : ℝ) * (m A) ^ 2

def 𝒢_T (X : ℕ) (A : Finset ℕ) (T : Piece) (E : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ℕ :=
  E.filter fun k => W_T X A T p ≤ pieceRow X A T k

/-! ## Witnesses and the signed periods (§6) -/

def witnessCount (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) : ℕ :=
  (Θ.filter fun k => torusDist ((h : ℝ) * gridPoint modulus k) ≤ width).card

def commonTriples (X : ℕ) (A : Finset ℕ) (N : ℕ) (Θ : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ((ℤ × ℤ) × ℕ) :=
  (tripleSet (Aℤ A) N).filter fun t =>
    ω X p * Θ.card ≤ (witnessCount (P X) Θ (tripleQuot t) (fineWidth X N p) : ℝ)

def commonQuotients (X : ℕ) (A : Finset ℕ) (N : ℕ) (Θ : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ℤ :=
  (commonTriples X A N Θ p).image tripleQuot

def periodSet (modulus X : ℕ) (Θ : Finset ℕ) (fraction : ℝ) : Finset ℤ :=
  (Icc (-(X : ℤ)) X).filter fun h =>
    fraction * Θ.card ≤ (witnessCount modulus Θ h (detectorWidth (detectorLength fraction)) : ℝ)

def goodCountLower (X : ℕ) (p : PSExponents := fixedExponents) : ℝ :=
  (P X : ℝ) * x X ^ (-1 / 2 - 3 * ξ p) / 16

/-! ## Module 1 · elementary estimates -/

/-- Module 1, §1 `ps_log_budget`. Absorb a fixed logarithmic power and constant. -/
def ps_log_budget : Prop :=
  ∀ (C h : ℝ) (n : ℕ), 0 < h →
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → |C| * L X ^ n ≤ x X ^ h

/-- Module 1, §1 `ps_divisor_budget`. Bound divisors and ordered factorizations up to length eight. -/
def ps_divisor_budget : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X →
      (n.divisors.card : ℝ) ≤ Dv X p ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ((orderedFactorizations j n).card : ℝ) ≤ x X ^ (ξ p / 2)

/-- Module 1, §2 `ps_interval_geom`. Bound an interval sum by length and reciprocal distance. -/
def ps_interval_geom : Prop :=
  ∀ (lo : ℤ) (length : ℕ) (y : ℝ), ‖intervalGeom lo length y‖ ≤ (length : ℝ) ∧
    (0 < torusDist y → ‖intervalGeom lo length y‖ ≤ 1 / (2 * torusDist y))

/-! ## Module 2 · the signed coefficient gap -/

/-- Module 2, §1 `ps_model_weights`. Pointwise and total variation bounds at every cutoff. -/
def ps_model_weights : Prop :=
  ∀ R : ℕ, 1 ≤ R →
    (∀ d : ℕ, |modelWeight R d| ≤ weightBound R) ∧ weightTotal R ≤ (R : ℝ) * weightBound R

/-- Module 2, §1 `ps_prime_class`. Uniform GRH interval estimate in each residue class. -/
def ps_prime_class : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X t res lo hi : ℕ,
    3 ≤ X → 1 ≤ t → t ≤ X → lo ≤ hi → hi ≤ Y X →
    ‖classSum vM lo hi t res - ((hi - lo : ℕ) : ℂ) * dens t res‖ ≤
      C * Real.sqrt (x X) * L X ^ 2

/-- Module 2, §1 `ps_model_class`. The model has the same class density, with weight-total error. -/
def ps_model_class : Prop :=
  ∀ R t res lo hi : ℕ, 1 ≤ t → t ≤ R → lo ≤ hi →
    ‖classSum (model R) lo hi t res - ((hi - lo : ℕ) : ℂ) * dens t res‖ ≤ weightTotal R

/-- Module 2, §1 `ps_mixed_coefficient`. Uniform bound for the mixed additive coefficient. -/
def ps_mixed_coefficient : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ Y X →
    ‖addCount (f X) (g X) (Y X) n‖ ≤ W₁ X * (C * Real.sqrt (x X) * L X ^ 2 + W₁ X)

/-- Module 2, §1 `ps_signed_gap`. Every exceptional coefficient of the centered square is negative. -/
def ps_signed_gap : Prop :=
  DirichletLZerosOnLine → ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ n ∈ sumFailures X, (addCount (f X) (f X) (Y X) n).re ≤ -x X / 2

/-! ## Module 3 · the spectrum and its shell -/

/-- Module 3, §2 `ps_arc_bounds`. Pointwise estimates for every eligible lifted rational arc. -/
def ps_arc_bounds : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d →
      1 ≤ B X d ∧ B X d ≤ 2 * Real.sqrt (x X) ∧
      ‖F X α‖ ≤ x X ^ ξ p * Real.sqrt (x X * B X d) ∧
      ‖F X α‖ ≤ x X ^ (3 / 4 + ξ p) ∧
      ‖Sg X α‖ ≤ x X ^ ξ p * max (Real.sqrt (x X)) (x X / B X d)

/-- Module 3, §2 `ps_grid_norm`. Unconditional full-grid mean square of the centered sum. -/
def ps_grid_norm : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    gridMean (P X) (grid (P X)) (F X) ≤ x X ^ (1 + ξ p / 2)

/-- Module 3, §2 `ps_shell_mass`. Spectrum size, retained mass, and uniform model bound on the shell. -/
def ps_shell_mass : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets X A p →
      ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) ∧
      x X / 4 ≤ gridMean (P X) (ℋ X A p) (F X) ∧
      ∀ k ∈ ℋ X A p, ‖Sg X (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

/-! ## Module 4 · Heath–Brown decomposition and Type I estimates -/

/-- Module 4, §3 `ps_hb_boxes`. Exact signed box decomposition and its dyadic count. -/
def ps_hb_boxes : Prop :=
  ∀ X : ℕ, 3 ≤ X →
    (∀ α : ℝ, S X α = ∑ box ∈ boxes X, box.val α) ∧
    (boxes X).card ≤ 4 * (1 + Nat.log 2 (Y X)) ^ 8

/-- Module 4, §3 `ps_second_arc`. Reapproximate each shell arc with a controlled denominator. -/
def ps_second_arc : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → B₀ X p ≤ B X d →
      ∃ d' : ArcData, Arc (H₀ X p) α d' ∧
        3 * B₀ X p / 4 ≤ (d'.q : ℝ) ∧ (d'.q : ℝ) ≤ 5 * x X / B₀ X p ∧
        |d'.β| ≤ 1 / (d'.q : ℝ) ^ 2

/-- Module 4, §3 `ps_multiplier_blocks`. Bound the sum of capped geometric majorants over multiples. -/
def ps_multiplier_blocks : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (t length count num : ℕ) (i : ℤ) (γ : ℝ),
    2 ≤ t → 1 ≤ length → num.Coprime t → |γ| ≤ 1 / (t : ℝ) ^ 2 →
    let α := (num : ℝ) / t + i + γ
    (∑ k ∈ Icc 1 count, geomMajorant length ((k : ℝ) * α)) ≤
      C * ((t : ℝ) * (1 + Real.log t) + (count : ℝ) * (1 + Real.log t) +
        (count : ℝ) * length / t)

/-- Module 4, §3 `ps_box_discard`. Bound short-product and long-smooth-side boxes on the shell. -/
def ps_box_discard : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (box : Box X) (k : ℕ), box.U ≤ Y X → k < P X → B₀ X p ≤ B_k X k →
      ((box.U : ℝ) ≤ x X ^ u p ∨
        ∃ i : Fin (box.j + box.j), box.j ≤ i.val ∧ x X ^ b p ≤ (box.D i : ℝ)) →
      ‖box.val (α_k X k)‖ ≤ V X p

/-! ## Module 5 · product cutoff, rectangles, and the shell residual -/

/-- Module 5, §3 `ps_group_lengths`. Split the factors into two nonempty groups of suitable lengths. -/
def ps_group_lengths : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (l : ℕ) (length : Fin l → ℕ), 1 ≤ l → l ≤ 8 →
      (∀ i, 1 ≤ length i ∧ (length i : ℝ) ≤ x X ^ b p) →
      x X ^ u p < ∏ i, (length i : ℝ) →
      ∃ I : Finset (Fin l), I.Nonempty ∧ Iᶜ.Nonempty ∧
        x X ^ r p ≤ (∏ i ∈ I, (length i : ℝ)) ∧
        (∏ i ∈ I, (length i : ℝ)) ≤ x X ^ u p ∧ 2 ≤ ∏ i ∈ Iᶜ, length i

/-- Module 5, §3 `ps_cutoff_modes`. Expand the product cutoff exactly and bound the mode weights. -/
def ps_cutoff_modes : Prop :=
  ∀ bound N : ℕ, 1 ≤ N → ∃ coeff : ℕ → ℕ → ℂ,
    (∀ m' h : ℕ, 1 ≤ m' → h < U_N N → ‖coeff m' h‖ ≤ modeWeight N h) ∧
    (∀ m' n : ℕ, 1 ≤ m' → n ∈ J_N N →
      (if m' * n ≤ bound then (1 : ℂ) else 0) =
        ∑ h ∈ range (U_N N), coeff m' h * e ((h : ℝ) * n / U_N N)) ∧
    (∑ h ∈ range (U_N N), modeWeight N h) ≤ 6 * (1 + Real.log (U_N N))

/-- Module 5, §3 `ps_box_rectangles`. Exact decomposition of one retained box into at most 64 pieces. -/
def ps_box_rectangles : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (box : Box X), Targets X A p →
      x X ^ u p < (box.U : ℝ) → box.U ≤ Y X → (∀ i, (box.D i : ℝ) ≤ x X ^ b p) →
      ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
        (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, box.val α = ∑ i, (T i).val α

/-- Module 5, §3 `ps_box_package`. One family of admissible pieces with a small shell residual. -/
def ps_box_package : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets X A p →
      ∃ (l : ℕ) (T : Fin l → Piece), (l : ℝ) ≤ x X ^ ξ p ∧
        (∀ i, Admissible X A (T i) p) ∧
        gridNorm (P X) (ℋ X A p) (residual X T) ≤ Real.sqrt (x X) / 16

/-! ## Module 6 · weighted rows and common quotients -/

/-- Module 6, §5 `ps_piece_bad_mass`. Bound a whole piece's mean square on rows below threshold. -/
def ps_piece_bad_mass : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (E : Finset ℕ), Targets X A p →
      Admissible X A T p → E ⊆ Spec X A p →
      (∀ k ∈ E, pieceRow X A T k ≤ W_T X A T p) →
      gridMean (P X) E T.val ≤ 8 * x X ^ (1 + 8 * ξ p) * v X p

/-- Module 6, §5 `ps_good_piece`. Extract one piece with many good points in any massive subshell. -/
def ps_good_piece : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A E : Finset ℕ), Targets X A p → E ⊆ ℋ X A p → x X / 8 ≤ gridMean (P X) E (F X) →
      ∃ T : Piece, Admissible X A T p ∧ goodCountLower X p ≤ ((𝒢_T X A T E p).card : ℝ)

/-- Module 6, §5 `ps_fine_rows`. Triple count, normalized diagonal and tail, and fine-triple lower bound. -/
def ps_fine_rows : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (k : ℕ), Targets X A p → Admissible X A T p →
      W_T X A T p ≤ pieceRow X A T k →
      let total : ℝ := (tripleSet (Aℤ A) T.N).card
      let fine : ℝ := (fineTriples (Aℤ A) T.N (α_k X k) (fineWidth X T.N p)).card
      total ≤ Dv X p * (m A) ^ 2 ∧
        v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) ∧
        v X p * (m A) ^ 2 / 2 ≤ fine

/-- Module 6, §6 `ps_common_quotients`. Count triples with common witnesses and locate their quotients. -/
def ps_common_quotients : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets X A p → Admissible X A T p →
      Θ.Nonempty → Θ ⊆ grid (P X) → (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      v X p * (m A) ^ 2 / 4 ≤ ((commonTriples X A T.N Θ p).card : ℝ) ∧
      ∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ)

/-! ## Module 7 · progression closing and fixed-exponent assembly -/

/-- Module 7, §6 `ps_pi_grid`. Exact-grid upper bound for signed periods at an arbitrary witness fraction. -/
def ps_pi_grid : Prop :=
  ∀ (modulus X : ℕ) (Θ : Finset ℕ) (fraction : ℝ), 0 < fraction → fraction ≤ 1 →
    Θ ⊆ grid modulus → Θ.Nonempty → 2 * detectorLength fraction * X < modulus →
    ((periodSet modulus X Θ fraction).card : ℝ) ≤
      (detectorLength fraction : ℝ) ^ 3 * modulus / Θ.card

/-- Module 7, §6 `ps_multiples`. Lower bound for the multiple count and divisor control of collisions. -/
def ps_multiples : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets X A p → Admissible X A T p →
      Θ ⊆ grid (P X) →
      (∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ)) →
      (T.N : ℝ) * x X ^ (-42 * ξ p) / 1056 ≤ (J X T.N p : ℝ) ∧
      ((commonQuotients X A T.N Θ p).card : ℝ) * J X T.N p ≤
        Dv X p * (periodSet (P X) X Θ (ω X p)).card

/-- Module 7, §6 `ps_progression_fiber`. Bound the triple fiber over each nonzero signed quotient. -/
def ps_progression_fiber : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (N : ℕ) (h : ℤ), A ⊆ sumFailures X → 1 ≤ N → h ≠ 0 →
      (((tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)).card : ℝ) ≤
        m A * x X ^ ξ p * Real.sqrt N

/-- Module 7, §6 `ps_progression_close`. Quantitative closing estimate from many good grid points. -/
def ps_progression_close : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets X A p → Admissible X A T p →
      Θ ⊆ grid (P X) → goodCountLower X p ≤ (Θ.card : ℝ) →
      (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      m A * Real.sqrt T.N ≤ (4224 * 16 * 33 ^ 3 : ℝ) * x X ^ (1 / 2 + 130 * ξ p)

/-- Module 7, §7 `ps_no_subset`. The progression exponent margin excludes a target-sized subset. -/
def ps_no_subset : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, p.c + 130 * ξ p < r p / 2 →
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, ¬ Targets X A p

/-- Module 7, §7 `goldbach_power_saving`. The fixed power saving on every dyadic interval. -/
def ps_target : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c₀)

/-! ## Module 8 · Appendix A, exponent ranges -/

def Saving (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c)

def progressionSlack (c : ℝ) : ℝ := min (rangeGap c) (progressionGap c) / 20
def rankSlack (c : ℝ) : ℝ := rangeGap c / 20
def unitDensity (d n : ℕ) : ℂ := if n.Coprime d then (d : ℂ) / d.totient else 0
def stepError (X d : ℕ) (α : ℝ) : ℂ := S X α - expSum (unitDensity d) (Y X) α
def negativeBlock (length : ℕ) (y : ℝ) : ℂ := ∑ j ∈ range length, e (-(j : ℝ) * y)
def rankWindowLength (X d : ℕ) (t : ℝ) : ℕ := max 1 ⌊1 / (8 * max t ((d : ℝ) / x X))⌋₊

def highShell (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (ℋ X A p).filter fun k => 2 * V X p ≤ ‖F X (α_k X k)‖

/-- Module 8, Appendix A `ps_progression_range`. Module 7's progression closing for every c in (0, 1/10). -/
def ps_progression_range : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 10 → DirichletLZerosOnLine → Saving c

/-- Module 8, Appendix A `ps_step_window`. Grid mean square of the centered sum times a negative step window. -/
def ps_step_window : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X d length : ℕ,
    3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X)) (fun α => stepError X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * length * L X ^ 4

/-- Module 8, Appendix A `ps_unit_on_shell`. Bound the unit-density exponential sum at every shell frequency. -/
def ps_unit_on_shell : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k d : ℕ, k < P X → B₀ X p ≤ B_k X k → 1 ≤ d → d ≤ X →
      ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + 2 * ξ p)

/-- Module 8, Appendix A `ps_high_shell`. Retain mass where all centered step sums have large modulus. -/
def ps_high_shell : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets X A p →
      x X / 8 ≤ gridMean (P X) (highShell X A p) (F X) ∧
      ∀ k ∈ highShell X A p, ∀ d : ℕ, 1 ≤ d → d ≤ X → V X p ≤ ‖stepError X d (α_k X k)‖

/-- Module 8, Appendix A `ps_rank_occupancy`. Count high-shell witnesses for each step and width. -/
def ps_rank_occupancy : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ C : ℝ, 0 < C ∧
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ (A : Finset ℕ) (d : ℕ) (t : ℝ),
      Targets X A p → 1 ≤ d → d ≤ X → 0 ≤ t → t ≤ 1 / 2 →
      (witnessCount (P X) (highShell X A p) (d : ℤ) t : ℝ) ≤
        C * (P X : ℝ) * x X * L X ^ 4 * max t ((d : ℝ) / x X) / V X p ^ 2

/-- Module 8, Appendix A `ps_rank_range`. The rank-one closing for every c in (0, 1/6). -/
def ps_rank_range : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 6 → DirichletLZerosOnLine → Saving c

end
end Goldbach

/-!
## Dependency map

1. The elementary module proves `ps_log_budget`, `ps_divisor_budget` and `ps_interval_geom`.
   The divisor and interval estimates use HeathBrown and PointSieve, respectively.
2. In the gap module, `ps_model_weights`, `ps_prime_class` and `ps_model_class` give
   `ps_mixed_coefficient` and then `ps_signed_gap`, using 1 and the existing GRH
   character estimate and model lower bound.
3. The shell estimates `ps_arc_bounds` and `ps_grid_norm` use 1, the weight bound of 2, and the
   existing major-arc and Fourier inputs. Together with `ps_signed_gap` they give `ps_shell_mass`.
4. Type I proves `ps_hb_boxes`, `ps_second_arc`, `ps_multiplier_blocks` and `ps_box_discard`.
   HeathBrown gives the first. The discard uses the middle two and 1.
5. In the box module, `ps_group_lengths` and `ps_cutoff_modes` with 1 give `ps_box_rectangles`.
   It combines with `ps_hb_boxes`, `ps_box_discard` and `ps_shell_mass` in `ps_box_package`.
6. For the rows, WeightedRow WR4 gives `ps_piece_bad_mass`. Together with `ps_box_package`
   and `ps_arc_bounds` it gives `ps_good_piece`. WR5–6 and `ps_divisor_budget` give
   `ps_fine_rows`, which supplies `ps_common_quotients`.
7. For progression closing, `ps_pi_grid`, `ps_multiples`, `ps_progression_fiber` and
   `ps_common_quotients` give `ps_progression_close`. The fiber uses Main8 and
   `ps_log_budget`. Assembly applies `ps_good_piece` to the mass in `ps_shell_mass`,
   applies `ps_progression_close` to its good set, then uses `ps_no_subset` at
   `fixedExponents` and rounds the cardinality to obtain `ps_target`.
8. In Appendix A, `ps_no_subset` gives `ps_progression_range`. The rank-one route uses
   `ps_second_arc` for `ps_unit_on_shell`, `ps_shell_mass` and `ps_unit_on_shell` for
   `ps_high_shell`, and MovingWindow for `ps_step_window`. These last shell and window
   estimates give `ps_rank_occupancy`. It combines with `ps_good_piece` and
   `ps_common_quotients` on the high shell to give `ps_rank_range`.

Module 7 can also discharge the quantitative closing with `Goldbach.period_closing`.
Use the table's grid, N, J, K, integer support D = 2X, width Λ/N, fine count
g₀ = v m²/2 and fiber bound μ₀ = m x^ξ √N. Use Dv/4 as the abstract divisor bound.
J ≤ N ≤ X, hence |v'| ≤ J D ≤ 2X². Applying `ps_divisor_budget` at X² with
margin s/4 gives x^(ξ/2) ≤ Dv/4 eventually. Positivity gives the theorem's hDv.
The rounding gives
K J Λ/N ≤ 1/8, so 2 K J D < P, and K ≥ 32 Dv/v gives 10 #triples ≤ g₀ K.
Using J ≥ N x^(-42ξ)/1056 gives precisely the coefficient 4224 before the grid
count contributes 16·33³.
-/
