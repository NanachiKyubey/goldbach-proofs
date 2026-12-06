import Goldbach.DoubleSieveDefs
import Goldbach.DoubleSieveBoxChain
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Double sieve 5 interfaces

The DS5 target is the exceptional-set exponent `29/225` under Dirichlet GRH.
This file fixes the semantic certificate, physical weights, row interfaces,
and analytic contracts for the DS5/DS6 framework.
-/

namespace Goldbach.DS5Plan

open Finset MeasureTheory
open scoped Classical

noncomputable section

def theta : ℝ := 29 / 225
def gamma : ℝ := 65537 / 65536

def target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

structure Params where
  a : ℝ
  gap : theta < a
  a_lt : a < 1 / 6
  r : ℝ
  r_pos : 0 < r
  r_le : r ≤ 1 / 60
  stop_slack : 4 * r ≤ a - theta

def Params.primeSide (p : Params) : SRParams where
  t := 4 / 15
  a := 4 / 15 + 4 * p.r
  quarter_lt := by norm_num
  t_lt_a := by linarith [p.r_pos]
  a_le_third := by linarith [p.r_le]

def Targets (X : ℕ) (p : Params) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ p.a⌉₊

inductive Key
  | I : List ℕ → Key
  | D : ℕ → Key
  | B : ℕ → ℕ → Key
  | J : ℕ → ℕ → ℕ → Key
  deriving DecidableEq

structure Table where
  constant : ℤ
  coeff : Key → ℤ

abbrev TypeSum := ℕ → Params → ℝ → ℂ
abbrev RectSum := ℕ → Params → (ℕ × ℕ) → ℝ → ℂ
abbrev Boxes := ℕ → Params → Finset (ℕ × ℕ)

/-- The row inputs hold at the record selected using the Type I₂ saving. -/
def Thin (T : TypeSum) (p : Params) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
    ∀ A : Finset ℕ, Targets X p A →
      gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
        C * x X ^ (1 - δ)

def Decomp (W : DSWeight) (T E : TypeSum) (R : RectSum) (bs : Boxes) (p : Params) : Prop :=
  sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X p α + (∑ b ∈ bs X p, R X p b α) + E X p α

def BoxDim (bs : Boxes) (p : Params) : Prop :=
  sr2Eventually fun X =>
    (bs X p).card ≤ dyadicLevels (Y X) ^ 2 ∧
    ∀ b ∈ bs X p, 2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1 * b.2 ≤ Y X ∧
      x X ^ p.r / 2 < (b.2 : ℝ) ∧
      (b.2 : ℝ) ≤ x X ^ (p.a - srLambda p.primeSide) / 4

def Modes (R : RectSum) (bs : Boxes) (p : Params) : Prop :=
  sr2Eventually fun X => ∀ b ∈ bs X p,
    let E := x X ^ srEps p.primeSide
    ∃ (N : ℕ) (c : Fin N → ℂ) (T : Fin N → Piece),
      (∀ α : ℝ, R X p b α = ∑ j, c j * (T j).val α) ∧
      (∀ j, (T j).M = b.1 ∧ (T j).N = b.2 ∧
        ∀ u v : ℕ, ‖(T j).a u v‖ ≤ E ∧ ‖(T j).b u v‖ ≤ E) ∧
      (∑ j, ‖c j‖) ≤ E ∧ ∑ j ∈ range (U_N b.2), modeWeight b.2 j ≤ E

abbrev Whole := TypeSum

def Mixed (F : Whole) (W : DSWeight) (X : ℕ) (p : Params) (A : Finset ℕ) : ℝ :=
  srAvg X (grid (P X)) fun k =>
    dsMixed (F X p) W X k * ‖gridFourier (Aℤ A) (P X) k‖

structure WholeOK (F : Whole) (St : DSStep) : Prop where
  norm : ∃ C : ℝ, 0 < C ∧ ∀ p : Params, sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X p) ≤ C * x X * L X ^ 2
  low : ∀ p : Params, sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
      (F X p) ≤ x X ^ (1 - (1 / 200 : ℝ))
  envelope : ∃ f : Params → ℝ, ∀ p : Params,
    srEps p.primeSide ≤ f p ∧ f p ≤ 2 * srEps p.primeSide ∧
    sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
      ∀ d : ℕ, 1 ≤ d → d ≤ X →
        ‖F X p (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ f p * (x X / B_k X k)
  window : dsWholeWindow St

def branch : Prop :=
  ∀ (F : Whole) (St : DSStep) (W : DSWeight) (T E : TypeSum) (R : RectSum) (bs : Boxes)
    (c : ℝ), 0 < c → WholeOK F St → dsNorm W →
    ∀ p : Params, Decomp W T E R bs p → Thin T p → Thin E p → BoxDim bs p → Modes R bs p →
      sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p A →
        Mixed F W X p A < c * x X * m A

def center (R ρ : DSWeight) (X : ℕ) (p : Params) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then
    ((R X n - ρ X n * modelR (srR₀ X p.primeSide) n : ℝ) : ℂ) else 0

def whole (R ρ : DSWeight) : Whole := fun X p => expSum (center R ρ X p) (Y X)

def step (R ρ : DSWeight) : DSStep := fun X d =>
  expSum (fun n => dsWC R X n - dsWC ρ X n * unitDensity d n) (Y X)

def PointwiseInputs (M Wp Qp R₁ R₂ : DSWeight) (X : ℕ) : Prop :=
  (∀ j, M X j ≠ 0 → j ∈ dsIv false X) ∧
  (∀ j, 0 ≤ R₁ X j ∧ 0 ≤ R₂ X j ∧ R₁ X j ≤ Qp X j) ∧
  (∀ j, j ∈ dsIv false X → ¬ Nat.Prime j → M X j ≤ R₁ X j) ∧
  (∀ j, Nat.Prime j → 0 ≤ Wp X j) ∧
  (∀ j, ¬ Nat.Prime j → -(Wp X j) ≤ R₂ X j) ∧
  (∀ j k, j ∈ dsIv false X → j + k ∈ dsTargetSet X →
    Nat.Prime k → Wp X k = Real.log (x X))

def physicalComparison : Prop :=
  ∀ M Wp Qp R₁ R₂ : DSWeight,
    sr2Eventually (PointwiseInputs M Wp Qp R₁ R₂) →
    (∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ j ≤ Y X, |M X j| ≤ C * L X) →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (addCount (dsWC M X) vM (Y X) n -
       addCount (dsWC R₁ X) (dsWC Wp X) (Y X) n -
       addCount (dsWC Qp X) (dsWC R₂ X) (Y X) n).re ≤ C * Real.sqrt (x X) * L X ^ 3

def centeredGap (M Wp Qp R₁ R₂ ρ₁ ρ₂ : DSWeight) (c : ℝ) : Prop :=
  ∀ p : Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    (addCount (dsWC M X) (srf₀ X p.primeSide) (Y X) n -
     addCount (center R₁ ρ₁ X p) (dsWC Wp X) (Y X) n -
     addCount (dsWC Qp X) (center R₂ ρ₂ X p) (Y X) n).re ≤ -(c * x X)

def mixedTest : Prop :=
  ∀ (M Wp Qp R₁ R₂ ρ₁ ρ₂ : DSWeight) (c : ℝ), centeredGap M Wp Qp R₁ R₂ ρ₁ ρ₂ c →
    ∀ p : Params, sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p A →
      c * x X * m A ≤ Mixed (fun X p => srF₀ X p.primeSide) M X p A +
        Mixed (whole R₁ ρ₁) Wp X p A + Mixed (whole R₂ ρ₂) Qp X p A

structure TwoSmoothBox where
  short : ℝ
  left : ℝ
  right : ℝ
  nCut : Set ℝ
  vCut : Set ℝ
  wCut : Set ℝ
  productCut : Set ℝ
  leftLog : Bool
  rightLog : Bool
  c : ℕ → ℂ

def smooth (withLog : Bool) (u : ℝ) : ℂ := if withLog then Real.log u else 1

def dyad (X : ℕ) (D : ℝ) : Finset ℕ :=
  (Icc 1 (Y X)).filter fun j => D ≤ (j : ℝ) ∧ (j : ℝ) < 2 * D

def boxSumWith (X : ℕ) (b : TwoSmoothBox) (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) : ℂ :=
  ∑ n ∈ dyad X b.short, ∑ v ∈ dyad X b.left, ∑ w ∈ dyad X b.right,
    if (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
      ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ mask n v w then
      b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((n * v * w : ℕ) * α)
    else 0

def boxSum (X : ℕ) (b : TwoSmoothBox) (α : ℝ) : ℂ := boxSumWith X b (fun _ _ _ => True) α

def FixedBox (X : ℕ) (b : TwoSmoothBox) (K : ℝ) : Prop :=
  1 ≤ b.short ∧ 1 ≤ b.left ∧ 1 ≤ b.right ∧
  x X / K ≤ b.short * b.left * b.right ∧ b.short * b.left * b.right ≤ K * x X ∧
  (∃ l h : ℝ, b.nCut = Set.Ioc l h) ∧ (∃ l h : ℝ, b.vCut = Set.Ioc l h) ∧
  (∃ l h : ℝ, b.wCut = Set.Ioc l h) ∧
  (∃ l h : ℝ, x X / 8 ≤ l ∧ h ≤ 2 * x X ∧ b.productCut = Set.Ioc l h)

def mellin (u : ℝ) (t : ℝ) : ℂ := e (t * Real.log u / (2 * Real.pi))

def HasMaskedTwists (family : ℕ → Set TwoSmoothBox) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X (b : TwoSmoothBox),
    3 ≤ X → b ∈ family X →
    (∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ C * x X ^ ε) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (d v : ℕ) (l h t : ℝ),
      q ≤ Q X → χ ≠ 1 → 1 ≤ d → 1 ≤ v → v ≤ Y X → |t| ≤ x X ^ (4 : ℕ) →
      ‖∑ n ∈ (dyad X b.short).filter (fun n =>
          d ∣ n ∧ (n / d).Coprime v ∧ l < (n : ℝ) ∧ (n : ℝ) ≤ h),
          b.c n * χ ((n / d : ℕ) : ZMod q) * mellin ((n : ℝ) / b.short) t‖ ≤
        C * Real.sqrt (b.short / d) * x X ^ ε)

def primeResidualTwists : Prop :=
  DirichletLZerosOnLine → ∀ (K : ℝ) (family : ℕ → Set TwoSmoothBox), 0 < K →
    (∀ X (b : TwoSmoothBox), 3 ≤ X → b ∈ family X → 1 ≤ b.short ∧
      ∃ (d : ℕ) (l h : ℝ) (c : ℂ), 1 ≤ d ∧ ‖c‖ ≤ K * L X ∧
        ∀ n : ℕ, b.c n = if d ∣ n ∧ Nat.Prime (n / d) ∧
          l < (n / d : ℕ) ∧ ((n / d : ℕ) : ℝ) ≤ h then c else 0) →
    HasMaskedTwists family

/-- The circle spectrum for the supplied assignment of one arc to each point. -/
def spectrum (X : ℕ) (A : Finset ℕ) (level R : ℝ) (arc : ℝ → ArcData) : Set ℝ :=
  {α ∈ Set.Ico (0 : ℝ) 1 | level * srEta X * m A ≤ ‖srAhat A α‖ ∧ R ≤ B X (arc α)}

/-- The grid spectrum uses the height of the existing chosen arc at each grid point. -/
def assignedGridSpectrum (X : ℕ) (A : Finset ℕ) (level R : ℝ) : Finset ℕ :=
  (grid (P X)).filter fun k =>
    level * srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖ ∧ R ≤ B_k X k

def ArcWide (X : ℕ) (α : ℝ) (d : ArcData) : Prop :=
  1 ≤ d.q ∧ d.q ≤ Q X ∧ d.num < d.q ∧ d.num.Coprime d.q ∧
    |d.β| ≤ 2 / ((d.q : ℝ) * Real.sqrt (x X)) ∧
    α = (d.num : ℝ) / d.q + d.β + d.shift

def typeI2Circle : Prop :=
  DirichletLZerosOnLine → ∀ (a σ ρ level K : ℝ) (family : ℕ → Set TwoSmoothBox),
    0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 0 < level → 1 ≤ K →
    HasMaskedTwists family →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox) (arc : ℝ → ArcData),
        A ⊆ Icc X (Y X) → x X ^ a ≤ m A →
        b ∈ family X → FixedBox X b K → b.short ≤ x X ^ (1 / 8 + a / 4 - σ) →
        (∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) →
        MeasurableSet (spectrum X A level (x X ^ ρ) arc) →
        (∫ α in spectrum X A level (x X ^ ρ) arc, ‖boxSum X b α‖ ^ 2) ≤ C * x X ^ (1 - δ)

def typeI2Grid : Prop :=
  DirichletLZerosOnLine → ∀ (a σ ρ K : ℝ) (family : ℕ → Set TwoSmoothBox),
    0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 1 ≤ K →
    HasMaskedTwists family →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox),
        A ⊆ Icc X (Y X) → x X ^ a ≤ m A →
        b ∈ family X → FixedBox X b K → b.short ≤ x X ^ (1 / 8 + a / 4 - σ) →
        gridMean (P X) (srUpper X A (x X ^ ρ)) (boxSum X b) ≤ C * x X ^ (1 - δ)

def invResidue {q : ℕ} (n : ℕ) : ZMod q := (n : ZMod q)⁻¹

def shortDenominators (q : ℕ) (F : ℝ) : Finset ℕ :=
  (Icc ⌈F⌉₊ ⌊8 * F⌋₊).filter fun n => n.Coprime q

def shortNumerators (K : ℕ) : Finset ℤ := Icc (-(K : ℤ)) (K : ℤ)

def shortFractionSum {q : ℕ} [NeZero q] (F : ℝ) (K : ℕ) (c : ℕ → ℤ → ℂ)
    (v : ZMod q) : ℂ :=
  ∑ n ∈ shortDenominators q F, ∑ j ∈ shortNumerators K,
    c n j * ZMod.stdAddChar (v * (j : ZMod q) * invResidue n)

/-- K3H (1) before restricting the numerator sum to the units. -/
def shortFourthMoment : Prop :=
  ∀ ε K₀ : ℝ, 0 < ε → 1 ≤ K₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (N q : ℕ) [NeZero q] (F : ℝ) (K : ℕ) (c : ℕ → ℤ → ℂ) (U : ℝ),
      2 ≤ N → 2 ≤ q → (q : ℝ) ≤ x N ^ K₀ → 1 / 2 ≤ F → F ≤ x N ^ K₀ →
      1 ≤ K → (K : ℝ) ≤ x N ^ K₀ → 0 ≤ U →
      (∀ n k, ‖c n k‖ ≤ U) →
      (∑ v : ZMod q, ‖shortFractionSum F K c v‖ ^ 4) ≤
        C * q * F ^ 4 * (1 + 2 * K / F) ^ 5 * (1 + F ^ 4 / q) * U ^ 4 * x N ^ ε

def completeBilinear : Prop :=
  ∀ (q : ℕ) [NeZero q] (c j k : ZMod q), IsUnit c →
    (∑ a : ZMod q, ∑ b : ZMod q, ZMod.stdAddChar (c * a * b + j * a + k * b)) =
      (q : ℂ) * ZMod.stdAddChar (-j * k * c⁻¹)

def ft2 (W : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ u, ∫ v, W u v * e (-(s * u + t * v))

def poissonBilinear : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ZMod q) (A B : ℝ) (W : ℝ → ℝ → ℂ),
    IsUnit c → 0 < A → 0 < B →
    ContDiff ℝ ⊤ (fun uv : ℝ × ℝ => W uv.1 uv.2) →
    HasCompactSupport (fun uv : ℝ × ℝ => W uv.1 uv.2) →
    (∑' jk : ℤ × ℤ, W ((jk.1 : ℝ) / A) ((jk.2 : ℝ) / B) *
        ZMod.stdAddChar (c * (jk.1 : ZMod q) * (jk.2 : ZMod q))) =
      ((A * B / q : ℝ) : ℂ) * ∑' jk : ℤ × ℤ,
        ft2 W ((jk.1 : ℝ) * A / q) ((jk.2 : ℝ) * B / q) *
          ZMod.stdAddChar (-(jk.1 : ZMod q) * (jk.2 : ZMod q) * c⁻¹)

def localFourier : Prop :=
  ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ) (μ : Measure ℝ) (g : ℝ → ℂ) (V₀ Δ : ℝ),
      3 ≤ X → Integrable g μ → μ (Set.Icc (x X / 16) (4 * x X))ᶜ = 0 →
      (∫ y, ‖g y‖ ∂μ) ≤ x X ^ A → x X ^ (-A) ≤ V₀ →
      0 < Δ → Δ ≤ 1 →
      (∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) → ‖∫ y, g y * mellin (y / x X) t ∂μ‖ ≤ V₀) →
      (∫ β in Set.Icc (-Δ) Δ, ‖∫ y, g y * e (β * y) ∂μ‖ ^ 2) ≤
        C * V₀ ^ 2 * x X ^ ε * Δ

def smoothTwist : Prop :=
  DirichletLZerosOnLine → ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (X q v d : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (useLog : Bool) (D l h t : ℝ),
      3 ≤ X → (q : ℝ) ≤ x X ^ B → 1 ≤ v → (v : ℝ) ≤ x X ^ B →
      1 ≤ d → (d : ℝ) ≤ x X ^ B → 1 / 2 ≤ D → D ≤ l → l ≤ h → h ≤ 2 * D →
      h ≤ x X ^ B → |t| ≤ x X ^ B →
      ‖(∑ n ∈ (Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v),
          smooth useLog ((d : ℝ) * n) * χ (n : ZMod q) * mellin ((n : ℝ) / D) t) -
        (if χ = 1 then
          (((Nat.totient (q.lcm v) : ℝ) / q.lcm v : ℝ) : ℂ) *
            (∫ u in l..h, smooth useLog ((d : ℝ) * u) * mellin (u / D) t)
         else 0)‖ ≤ C * Real.sqrt D * x X ^ ε

def lFunctionSubpower : Prop :=
  DirichletLZerosOnLine → ∀ κ ε : ℝ, 0 < κ → κ ≤ 1 / 4 → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      1 / 2 + κ ≤ z.re → z.re ≤ 2 → (χ ≠ 1 ∨ 1 / 10 ≤ ‖z - 1‖) →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((q : ℝ) * (|z.im| + 2)) ^ ε

def prefixProduct : Prop :=
  ∀ (z u v : ℕ) (F G : ℕ → ℝ),
    srPhi z u = F u + G u → srPhi z v = F v + G v →
    srPhi z u * srPhi z v = F u * F v + G u * srPhi z v + F u * G v

def separation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (lo hi r q : ℕ → ℕ), 3 ≤ X →
    (∀ k ≤ Y X, lo k ≤ Y X ∧ hi k ≤ Y X ∧ q k ≤ Y X + 1) →
    (∀ s ≤ Y X, r s ≤ Y X + 1) →
    ∃ (N : ℕ) (c : Fin N → ℂ) (a b : Fin N → ℕ → ℂ),
      (∑ i, ‖c i‖) ≤ C * L X ^ 2 ∧
      (∀ i n, ‖a i n‖ ≤ 1 ∧ ‖b i n‖ ≤ 1) ∧
      (∀ s k : ℕ, s ≤ Y X → k ≤ Y X →
        (if lo k < s ∧ s ≤ hi k ∧ r s ≤ q k then (1 : ℂ) else 0) =
          ∑ i, c i * a i k * b i s)

def wallCount : Prop :=
  ∀ γ ξ K : ℝ, 0 < γ → γ < 1 → 0 < ξ → 1 ≤ K →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      (((Icc 1 (Y X)).filter fun n : ℕ => ∃ d ∈ n.divisors,
          x X / 16 ≤ (d : ℝ) ^ (1 / γ) ∧ (d : ℝ) ^ (1 / γ) ≤ 4 * x X ∧
          |(n : ℝ) - (d : ℝ) ^ (1 / γ)| ≤ K * x X ^ (1 - ξ)).card : ℝ) ≤
        C * (x X ^ (1 - ξ) + x X ^ γ)

def squareful (X : ℕ) (t : ℝ) (n : ℕ) : Prop :=
  ∃ q ∈ n.primeFactors, x X ^ t ≤ (q : ℝ) ∧ q ^ 2 ∣ n

def squarefulDeletion : Prop :=
  ∀ (W : DSWeight) (t ε K : ℝ), 0 < t → t < 1 / 2 → 0 < ε → 0 < K →
    (∀ X n, 3 ≤ X → n ∈ Icc 1 (Y X) → |W X n| ≤ K * x X ^ (ε / 2)) →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      gridMean (P X) (grid (P X))
        (dsWhat (fun Z n => if squareful Z t n then W Z n else 0) X) ≤ C * x X ^ (1 - t + ε)

def classEstimate (W : DSWeight) (t : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ (p : Params) (ε : ℝ), 0 < ε → sr2Eventually fun X =>
    ∀ d b lo hi : ℕ, 1 ≤ d → d ≤ srR₀ X p.primeSide → lo ≤ hi → hi ≤ Y X →
      ‖classSum (dsWC W X) lo hi d b - (dsMassIv W X lo hi : ℂ) * dens d b‖ ≤
        x X ^ (1 - t / 2 + ε)

def SubintervalMean (W : DSWeight) (I : ℕ → Finset ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → sr2Eventually fun X => ∀ lo hi : ℕ, lo ≤ hi → hi ≤ Y X →
    |dsMassIv W X lo hi - d * (((Ioc lo hi ∩ I X).card : ℝ))| ≤ ε * x X

def UniformProfile (ρ : DSWeight) (ramp : DSWeight) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
    ∀ n ∈ Icc 1 (Y X), |ρ X n - d * ramp X n| ≤ ε

def cancellation : Prop :=
  ∀ r u p s pHi sLo S U ℓ₁ ℓ₂ ℓQ : ℝ,
    0 ≤ r → r ≤ u → u ≤ U → 0 ≤ p → p ≤ pHi → 0 ≤ sLo → sLo ≤ s → s ≤ S →
    S < 1 → 0 ≤ ℓ₁ → 0 ≤ ℓ₂ → 0 ≤ ℓQ →
    (r + ℓ₁) * (1 + p - s) + (u + ℓQ) * (s + ℓ₂) ≤
      r * (1 + pHi - S) + U * S +
        ((1 + pHi - sLo) * ℓ₁ + U * ℓ₂ + (S + ℓ₂) * ℓQ)

def deltaQ (X q : ℕ) : ℝ := 2 / ((q : ℝ) * Real.sqrt (x X))

def maskedBox (X : ℕ) (b : TwoSmoothBox) (d v : ℕ × ℕ × ℕ) : ℝ → ℂ :=
  boxSumWith X b fun n u w => d.1 ∣ n ∧ d.2.1 ∣ u ∧ d.2.2 ∣ w ∧
    (n / d.1).Coprime v.1 ∧ (u / d.2.1).Coprime v.2.1 ∧ (w / d.2.2).Coprime v.2.2

def project {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  f a - (∑ k : (ZMod q)ˣ, f k) / (Nat.totient q : ℂ)

def chart {q : ℕ} [NeZero q] (T : ℝ → ℂ) (β : ℝ) (a : (ZMod q)ˣ) : ℂ :=
  T (((a : ZMod q).val : ℝ) / q + β)

def smoothError (X : ℕ) (D : ℝ) (cut : Set ℝ) (useLog : Bool) (d v : ℕ)
    (f : ℝ → ℂ) : ℂ :=
  (∑ n ∈ dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
      smooth useLog n * f n else 0) -
  (((Nat.totient v : ℝ) / ((v : ℝ) * d) : ℝ) : ℂ) *
    (∫ u in (Set.Ico D (min (2 * D) (x (Y X))) ∩ cut), smooth useLog u * f u)

def principalError (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ) (β : ℝ) : ℂ :=
  let h := q / q.gcd (d.1 * d.2.1 * d.2.2)
  (((srMu h / Nat.totient h : ℝ) : ℂ)) *
    ∑ n ∈ dyad X b.short,
      if (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1) then
        b.c n * smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1) (fun u =>
          smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2) (fun v =>
            if (n : ℝ) * u * v ∈ b.productCut then e (β * n * u * v) else 0))
      else 0

def principalEstimates : Prop :=
  DirichletLZerosOnLine → ∀ (K ε : ℝ) (family : ℕ → Set TwoSmoothBox),
    1 ≤ K → 0 < ε → HasMaskedTwists family → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d : ℕ × ℕ × ℕ),
        b ∈ family X → FixedBox X b K → q ≤ Q X →
        (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
        (d.1 : ℝ) ≤ 2 * b.short → (d.2.1 : ℝ) ≤ 2 * b.left → (d.2.2 : ℝ) ≤ 2 * b.right →
        let D := d.1 * d.2.1 * d.2.2
        let h := q / q.gcd D
        let T := maskedBox X b d (q / d.1, q / d.2.1, q / d.2.2)
        ((q : ℝ) * (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ‖principalError X q b d β‖ ^ 2) ≤
            C * q * deltaQ X q * (x X / D) * (b.short / d.1) /
              (Nat.totient h : ℝ) ^ 2 * x X ^ ε) ∧
        (∀ β : ℝ, |β| ≤ deltaQ X q →
          ‖(∑ a : (ZMod q)ˣ, chart T β a) / (Nat.totient q : ℂ) - principalError X q b d β‖ ≤
            C * x X ^ (1 + ε) / ((q : ℝ) * (1 + x X * |β|)))

def projectedL2 : Prop :=
  DirichletLZerosOnLine → ∀ (K ε : ℝ) (family : ℕ → Set TwoSmoothBox),
    1 ≤ K → 0 < ε → HasMaskedTwists family → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d v : ℕ × ℕ × ℕ),
        b ∈ family X → FixedBox X b K → q ≤ Q X →
        (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
        (v.1 ∣ q ∧ v.2.1 ∣ q ∧ v.2.2 ∣ q) →
        (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ∑ a : (ZMod q)ˣ, ‖project (chart (maskedBox X b d v) β) a‖ ^ 2) ≤
            C * q * (x X / (d.1 * d.2.1 * d.2.2 : ℕ)) * deltaQ X q * x X ^ ε

def smoothChart {q : ℕ} [NeZero q] (X : ℕ) (b : TwoSmoothBox)
    (d₀ d₁ d₂ t₁ t₂ : ℕ) (W : ℕ → ℝ → ℝ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  let A := b.left / (d₁ * t₁ : ℕ)
  let B := b.right / (d₂ * t₂ : ℕ)
  ∑ n ∈ (dyad X b.short).filter (fun n => d₀ ∣ n ∧ (n / d₀).Coprime (q / d₀)),
    ∑ u ∈ Icc 1 ⌊3 * A⌋₊, ∑ v ∈ Icc 1 ⌊3 * B⌋₊,
      b.c n * W n ((u : ℝ) / A) ((v : ℝ) / B) *
        ZMod.stdAddChar ((a : ZMod q) * ((n * d₁ * d₂ * t₁ * t₂ * u * v : ℕ) : ZMod q))

def topFourth : Prop :=
  ∀ (r K ε : ℝ) (family : ℕ → Set TwoSmoothBox) (Derv : ℕ → ℝ),
    0 < r → r < 1 / 400 → 1 ≤ K → 0 < ε → HasMaskedTwists family →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero q]
        (W : ℕ → ℝ → ℝ → ℂ),
        b ∈ family X → FixedBox X b K → x X ^ (1 / 2 - r) < (q : ℝ) → q ≤ Q X →
        d₀ ∣ q → d₁ ∣ q → d₂ ∣ q → t₁ ∣ q / d₁ → t₂ ∣ q / d₂ →
        (d₀ * d₁ * d₂ * t₁ * t₂ : ℝ) < x X ^ r →
        b.left ≤ x X ^ (1 / 2 - 5 * r) → b.right ≤ x X ^ (1 / 2 - 5 * r) →
        x X ^ (20 * r) ≤ min b.left b.right →
        (∀ n, ContDiff ℝ ⊤ (fun uv : ℝ × ℝ => W n uv.1 uv.2)) →
        (∀ n (u v : ℝ), (u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3) → W n u v = 0) →
        (∀ n j (uv : ℝ × ℝ), ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => W n z.1 z.2) uv‖ ≤
          Derv j * x X ^ (11 * r * j) * L X ^ 2) →
        (∑ a : (ZMod q)ˣ, ‖project (smoothChart X b d₀ d₁ d₂ t₁ t₂ W) a‖ ^ 4) ≤
          C * q * x X ^ (2 + 180 * r + ε) * (1 + b.short ^ 4 / Real.sqrt (x X))

def gridTransfer : Prop := typeI2Circle → typeI2Grid

def spectrumMeasure : Prop :=
  ∀ X (A : Finset ℕ) (level : ℝ), 3 ≤ X → A.Nonempty → 0 < level →
    (volume {α ∈ Set.Ico (0 : ℝ) 1 | level * srEta X * m A ≤ ‖srAhat A α‖}).toReal ≤
      1 / ((level * srEta X) ^ 2 * m A)

structure Layout where
  H : ℕ
  L₀ : ℕ
  primeStep : ℕ
  groupStep : ℕ
  oldStep : ℕ
  pairStep : ℕ

def leftLayout : Layout := ⟨225, 29, 2, 3, 2, 1⟩
def rightLayout : Layout := ⟨156, 20, 2, 3, 2, 1⟩
/-- Exclusive upper cell for the old Type I test on the two frozen layouts. -/
def Layout.U (g : Layout) : ℕ := (g.H + g.L₀ + 1) / 2

def Layout.cutoff (g : Layout) : ℝ := (g.L₀ : ℝ) / g.H
def Layout.admit (g : Layout) (b : ℕ) : Prop := g.L₀ ≤ b ∧ 8 * (b + 1) < g.H + 2 * g.L₀
def Layout.floor (g : Layout) (y : ℝ) : ℕ := ⌊g.H * y⌋₊
def Layout.primeBucket (g : Layout) (b : ℕ) : ℕ := (b - g.L₀) / g.primeStep
def Layout.groupBucket (g : Layout) (b : ℕ) : ℕ := (b - g.H / 4) / g.groupStep

def properGroups {k : ℕ} : Finset (Finset (Fin k)) :=
  univ.powerset.filter fun s => s.Nonempty ∧ s ≠ univ

def groupFloor {k : ℕ} (g : Layout) (y : Fin k → ℝ) (s : Finset (Fin k)) : ℕ :=
  g.floor (∑ i ∈ s, y i)

/-- The old Type I admission test uses the actual subset floor before bucketing.
The D sum includes unit groups. The J sum takes both orientations and divides by two. -/
def score {k : ℕ} (g : Layout) (τ : Table) (y : Fin k → ℝ) : ℝ :=
  let b := fun i => g.floor (y i)
  let f := groupFloor g y
  let groups : Finset (Finset (Fin k)) := properGroups
  let marked := (univ : Finset (Fin k)).filter fun i => g.admit (b i)
  let old : ℤ := ∑ s ∈ groups,
    if 2 * f s < g.H + g.L₀ then
      let d := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
      τ.coeff (.I ((s.toList.map fun i => g.L₀ + (b i - g.L₀) / d * d).insertionSort (· ≤ ·)))
    else 0
  let direct : ℤ := ∑ i ∈ marked, (2 : ℤ) ^ (k - 1) * τ.coeff (.D (b i))
  let bands : ℤ := ∑ i ∈ marked, ∑ s ∈ groups,
    if i ∉ s ∧ g.H / 4 ≤ f s ∧ f s < g.H / 2 then
      τ.coeff (.B (g.primeBucket (b i)) (g.groupBucket (f s))) else 0
  let joint : ℤ := ∑ i ∈ marked, ∑ s ∈ groups,
    let z := (univ : Finset (Fin k)) \ (insert i s)
    let u := g.groupBucket (f s)
    let v := g.groupBucket (f z)
    if i ∉ s ∧ z.Nonempty ∧ g.H / 4 ≤ min (f s) (f z) ∧ max (f s) (f z) < 3 * g.H / 5 then
      τ.coeff (.J (g.primeBucket (b i)) (min u v) (max u v)) else 0
  (((τ.constant + old + direct + bands : ℤ) : ℝ) + (joint : ℝ) / 2) / 10 ^ 8

def openType {k : ℕ} (g : Layout) (y : Fin k → ℝ) : Prop :=
  (∑ i, y i) = 1 ∧ (∀ i, g.cutoff ≤ y i) ∧
  ∀ s ∈ properGroups, (groupFloor g y s : ℝ) ≠ g.H * (∑ i ∈ s, y i)

def closeSlice {k : ℕ} (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.lastCases (1 - ∑ i, y i) y

def compositeIntegral (g : Layout) (f : (k : ℕ) → (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 6, (1 / ((k + 1).factorial : ℝ)) *
    (∫ y : Fin k → ℝ in {y | ∀ i, g.cutoff ≤ closeSlice y i},
      f k (closeSlice y) / ∏ i, closeSlice y i)

def tableMean (g : Layout) (τ : Table) : ℝ :=
  (τ.constant : ℝ) / 10 ^ 8 + compositeIntegral g (fun _ y => score g τ y)

def halo (g : Layout) (cover : Bool) : ℝ :=
  (10 ^ 5 : ℝ) * (∑ k ∈ Icc (2 : ℕ) 8,
    (2 : ℝ) ^ k * (g.H + 1) * (if cover then 512 else 16 * k) * (9 : ℝ) ^ k) / 10 ^ 36

def TableOK (τ : Table) : Prop := |τ.constant| ≤ 8 * 10 ^ 8 ∧ ∀ b, |τ.coeff b| ≤ 8 * 10 ^ 8

structure Certificate (M Wp Qp : Table) (c : ℝ) : Prop where
  layout : TableOK M ∧ TableOK Wp ∧ TableOK Qp ∧ M.constant = 10 ^ 8 ∧ Wp.constant = 10 ^ 8 ∧
    0 ≤ Qp.constant
  signs : ∀ (k : ℕ) (y : Fin k → ℝ), 2 ≤ k → k ≤ 7 → openType leftLayout y →
    0 ≤ score leftLayout Qp y ∧ score leftLayout M y ≤ score leftLayout Qp y
  bounds : ∃ pHi sLo S U D : ℝ,
    compositeIntegral rightLayout (fun _ y => max 0 (score rightLayout Wp y)) ≤ pHi ∧
    0 ≤ sLo ∧ sLo ≤ compositeIntegral rightLayout (fun _ y => max 0 (-(score rightLayout Wp y))) ∧
    compositeIntegral rightLayout (fun _ y => max 0 (-(score rightLayout Wp y))) ≤ S ∧ S < 1 ∧
    tableMean leftLayout Qp ≤ U ∧ 0 ≤ U ∧ U < 3 ∧
    1 < gamma * (1 + pHi - S) ∧ gamma * (1 + pHi - sLo) < 3 ∧
    compositeIntegral leftLayout (fun _ y =>
      max (-(score leftLayout M y)) ((gamma * (1 + pHi - S) - 1) * score leftLayout M y)) ≤ D ∧
    gamma * ((1 + pHi - sLo) * halo leftLayout false + U * halo rightLayout false +
      (S + halo rightLayout false) * halo leftLayout true) ≤ 1 / 10 ^ 11 ∧
    c ≤ 1 - D - gamma * S * U - 1 / 10 ^ 11

def certificateJoin : Prop := ∀ (M Wp Qp : Table) (c : ℝ),
  0 < c → Certificate M Wp Qp c → target

def epsShoulder (X : ℕ) : ℝ := x X / 524288

def leftExtended (X : ℕ) : Finset ℕ := (Icc 1 (Y X)).filter fun n : ℕ =>
  (n : ℝ) ∈ Set.Ioc (x X / 4 - epsShoulder X) (x X / 2 + epsShoulder X)

/-- The signed partner's support also gives the plateau of the right ramp. -/
def rightExtended (X : ℕ) : Finset ℕ := (Icc 1 (Y X)).filter fun n : ℕ =>
  (n : ℝ) ∈ Set.Ioc (x X / 2 - epsShoulder X) (x X + epsShoulder X)

def ramp (lo hi width u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - lo + width) / width) ((hi + width - u) / width)))

def rampLeft : DSWeight := fun X n => ramp (x X / 4) (x X / 2) (epsShoulder X) n
/-- The right compensation has one further shoulder on each side of the partner. -/
def rampRight : DSWeight := fun X n =>
  ramp (x X / 2 - epsShoulder X) (x X + epsShoulder X) (epsShoulder X) n

def supportedScore (g : Layout) (τ : Table) (X n : ℕ) : ℝ :=
  if 1 < n ∧ Squarefree n ∧ srPhi (sr2Z (Y X) g.cutoff) n = 1 then
    Real.log (x X) * score g τ (fun i : Fin n.primeFactorsList.length =>
      Real.log (n.primeFactorsList.get i) / Real.log n)
  else 0

def weight (g : Layout) (τ : Table) (I : ℕ → Finset ℕ) : DSWeight :=
  fun X n => if n ∈ I X then supportedScore g τ X n else 0

def properCover : DSWeight := fun X n =>
  if n ∈ leftExtended X ∧ 1 < n ∧ Squarefree n ∧ srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1 then
    10 ^ 5 * Real.log (x X) * ((n.divisors.filter fun d : ℕ => 1 < d ∧ d < n ∧ d ^ 2 ≤ n ∧
      ∃ b ∈ Icc 0 leftLayout.H,
        |Real.log d / Real.log n - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36).card : ℝ)
  else 0

def augmented (Qp : Table) : DSWeight :=
  fun X n => weight leftLayout Qp leftExtended X n + properCover X n

def Admissible (W : DSWeight) (p : Params) : Prop := dsNorm W ∧
  ∃ (T E : TypeSum) (R : RectSum) (bs : Boxes),
    Decomp W T E R bs p ∧ Thin T p ∧ Thin E p ∧ BoxDim bs p ∧ Modes R bs p

/-- The prefix exponent can be chosen after the box estimate, with one record
shared by the three branches at the prescribed target exponent. -/
def admissibleWeights : Prop :=
  DirichletLZerosOnLine → ∀ M Wp Qp : Table, TableOK M → TableOK Wp → TableOK Qp →
    ∀ a : ℝ, theta < a → a < 1 / 6 → ∃ p : Params, p.a = a ∧
      Admissible (weight leftLayout M (dsIv false)) p ∧
      Admissible (weight rightLayout Wp rightExtended) p ∧ Admissible (augmented Qp) p

def primeBoxWindow : Prop :=
  DirichletLZerosOnLine → ∀ t : ℝ, 1 / 8 < t → t < 1 / 7 →
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
      (χ : DirichletCharacter ℂ d) (l : List (ℝ × ℝ)),
      3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X → 2 ≤ l.length → l.length ≤ 7 →
      (∀ ab ∈ l, max 2 (x X ^ t) ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 2 * ab.1) →
      (∑ u ∈ Icc (X / 8) (3 * X),
        ‖(DSBox.atom χ l (u + h) - DSBox.atom χ l u) -
          (if χ = 1 then ((DSBox.cont l (u + h) - DSBox.cont l u : ℝ) : ℂ) else 0)‖ ^ 2) ≤
        C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (x X ^ t) else 0))

def tableMeans : Prop :=
  DirichletLZerosOnLine → ∀ M Wp Qp : Table, TableOK M → TableOK Wp → TableOK Qp →
    SubintervalMean (weight leftLayout M (dsIv false)) (dsIv false) (tableMean leftLayout M) ∧
    SubintervalMean (weight rightLayout Wp rightExtended) rightExtended (tableMean rightLayout Wp) ∧
    SubintervalMean (augmented Qp) leftExtended
      (tableMean leftLayout Qp +
        compositeIntegral leftLayout (fun _ y => 10 ^ 5 *
          (((properGroups.filter fun s =>
            (∑ i ∈ s, y i) ≤ 1 / 2 ∧ ∃ b ∈ Icc 0 leftLayout.H,
              |(∑ i ∈ s, y i) - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36).card : ℝ))))

def allClasses : Prop :=
  ∀ M Wp Qp : Table, TableOK M → TableOK Wp → TableOK Qp →
    classEstimate (weight leftLayout M (dsIv false)) leftLayout.cutoff ∧
    classEstimate (weight rightLayout Wp rightExtended) rightLayout.cutoff ∧
    classEstimate (augmented Qp) leftLayout.cutoff

def ProfileRegular (ρ : DSWeight) : Prop :=
  ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
    (∀ n ∈ Icc 1 (Y X), 0 ≤ ρ X n ∧ ρ X n ≤ C) ∧
    (∑ n ∈ Icc 1 (Y X), |ρ X (n+1) - ρ X n|) ≤ C

def ProfileBounds (M Wp : Table) (ρ₁ ρ₂ : DSWeight) : Prop :=
  let r := compositeIntegral leftLayout (fun _ y => max 0 (score leftLayout M y))
  let s := compositeIntegral rightLayout (fun _ y => max 0 (-(score rightLayout Wp y)))
  ∃ d₁ d₂ : ℝ, 0 ≤ d₁ ∧ d₁ ≤ r + halo leftLayout false ∧
    0 ≤ d₂ ∧ d₂ ≤ s + halo rightLayout false ∧
    UniformProfile ρ₁ rampLeft d₁ ∧ UniformProfile ρ₂ rampRight d₂ ∧
    ProfileRegular ρ₁ ∧ ProfileRegular ρ₂

def profilesAndWholeFactors : Prop :=
  DirichletLZerosOnLine → ∀ (M Wp Qp : Table) (c : ℝ), Certificate M Wp Qp c →
    ∃ R₁ R₂ ρ₁ ρ₂ : DSWeight,
      sr2Eventually (PointwiseInputs (weight leftLayout M (dsIv false))
        (weight rightLayout Wp rightExtended) (augmented Qp) R₁ R₂) ∧
      ProfileBounds M Wp ρ₁ ρ₂ ∧
      WholeOK (whole R₁ ρ₁) (step R₁ ρ₁) ∧ WholeOK (whole R₂ ρ₂) (step R₂ ρ₂)

def primeWhole : Prop :=
  DirichletLZerosOnLine → WholeOK (fun X p => srF₀ X p.primeSide) dsPrimeStep

def modelGapOfCertificate : Prop :=
  DirichletLZerosOnLine → ∀ (M Wp Qp : Table) (c : ℝ), 0 < c → Certificate M Wp Qp c →
    ∃ R₁ R₂ ρ₁ ρ₂ : DSWeight,
      WholeOK (whole R₁ ρ₁) (step R₁ ρ₁) ∧ WholeOK (whole R₂ ρ₂) (step R₂ ρ₂) ∧
      centeredGap (weight leftLayout M (dsIv false)) (weight rightLayout Wp rightExtended)
        (augmented Qp) R₁ R₂ ρ₁ ρ₂ (c / 16)

end
end Goldbach.DS5Plan
