import Goldbach.Linnik5Defs

/-!
# Two primes and four powers of two under Dirichlet GRH alone

Frozen statements for the removal of `JTPairBound` from `Goldbach.linnik_four_powers`.
Interface statements and certified constants for the K = 4 proof under GRH.

The K = 4 and K = 5 objects are reused verbatim: the cutoff `ell`, the circle, `F`, `f`, `g`,
`mass`, `Coeff`, `poly`, `wiener`, `side`, the constants `rate`, `saving`, the singular series,
`sigma`, `C₂`, `scale`, `mangoldtCount`, `primeCount`, `PairBound` and the Selberg sieve objects.

What is new:

* the exponent sum is split by the parity of the exponent, `u = G_even / ℓ`, `v = G_odd / ℓ`;
* the two primes carry the weight `wt κ` on residues mod 3, `κ = ± 1/5` chosen by `N mod 3`;
* the signed count is a combination of parity-pattern counts (`designK4`, its mirror for
  `N ≡ 1 mod 3`), with symbol `symbol D (u, v)` and majorant
  `majorant = A (|u|² + |v|²) + 2 B Re (u v̄)`, `A = 389/2500`, `B = 5703/40000`;
* the region is a polytope `region2 F c` in `ℂ × ℂ` given by a list `F` of half-spaces, each with
  a Collatz–Wielandt certificate `CWCert` for the alternating doubling transfer operator;
* the model cutoff is `x^(4999/10000)` (`Q₂`) and the pair bound is the class-restricted Selberg
  bound `PairBound3 8`; the proved `sigma < 1952/1000` and `0.6601 < C₂` are enough for the margin.

The only hypothesis of the final target `lk4_target` is `DirichletLZerosOnLine`.
No table lives here: the facet list `F` is quantified in every statement and supplied by the data
modules through `lk4_certificate`.
-/
namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

open Linnik Linnik5

namespace Linnik4

/-! ### Exponent parity and the two components -/

/-- Even exponents `ν ∈ [1, l]`. -/
def evens (l : ℕ) : Finset ℕ := (Icc 1 l).filter (fun ν => Even ν)
/-- Odd exponents `ν ∈ [1, l]`. -/
def odds (l : ℕ) : Finset ℕ := (Icc 1 l).filter (fun ν => Odd ν)
def Ge (l : ℕ) (α : ℝ) : ℂ := ∑ ν ∈ evens l, e ((2 : ℝ)^ν * α)
def Go (l : ℕ) (α : ℝ) : ℂ := ∑ ν ∈ odds l, e ((2 : ℝ)^ν * α)
/-- `(u, v) = (G_even / ℓ, G_odd / ℓ)`; `u + v = zMean`. -/
def uv (l : ℕ) (α : ℝ) : ℂ × ℂ := (Ge l α / (l : ℂ), Go l α / (l : ℂ))

/-! ### Monomials, designs, symbol and majorant -/

/-- The monomial `u^a v^b ū^c v̄^d`: `a` even and `b` odd exponents subtracted from `N`,
`c` even and `d` odd exponents added to `N`. -/
structure Mono where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Mono.deg (m : Mono) : ℕ := m.a + m.b + m.c + m.d
/-- Exchange of the roles of even and odd exponents. -/
def Mono.swap (m : Mono) : Mono := ⟨m.b, m.a, m.d, m.c⟩
def Mono.eval (m : Mono) (p : ℂ × ℂ) : ℂ :=
  p.1^m.a * p.2^m.b * (starRingEnd ℂ p.1)^m.c * (starRingEnd ℂ p.2)^m.d

/-- A signed design: monomials with real coefficients. -/
abbrev Design := List (Mono × ℝ)

def symbol (D : Design) (p : ℂ × ℂ) : ℂ := (D.map fun mc => (mc.2 : ℂ) * mc.1.eval p).sum
def mirror (D : Design) : Design := D.map fun mc => (mc.1.swap, mc.2)

/-- The fixed trigonometric design `design2`. The five positive terms are
`w_j C(4,j) u^j v^(4-j)` with `0 ≤ w_j ≤ 1`; the ten subtracted terms have degree 2 or 3. -/
def designK4 : Design :=
  [(⟨0, 4, 0, 0⟩, 1), (⟨1, 3, 0, 0⟩, 529031/250000), (⟨2, 2, 0, 0⟩, 219937/50000),
   (⟨3, 1, 0, 0⟩, 191671/50000), (⟨4, 0, 0, 0⟩, 140199/200000),
   (⟨3, 0, 0, 0⟩, -(152351/1000000)), (⟨2, 1, 0, 0⟩, -(41547/100000)),
   (⟨1, 2, 0, 0⟩, -(5529/12500)), (⟨0, 3, 0, 0⟩, -(144383/1000000)),
   (⟨2, 0, 0, 0⟩, -(27197/1000000)), (⟨1, 1, 0, 0⟩, -(30407/1000000)),
   (⟨0, 2, 0, 0⟩, -(6171/1000000)), (⟨1, 0, 1, 0⟩, -(1571/500000)),
   (⟨1, 0, 0, 1⟩, -(5017/1000000)), (⟨0, 1, 0, 1⟩, -(103/50000))]

def majA : ℝ := 389 / 2500
def majB : ℝ := 5703 / 40000
/-- `P(u, v) = A (|u|² + |v|²) + 2 B Re (u v̄)`. -/
def majorant (p : ℂ × ℂ) : ℝ :=
  majA * (‖p.1‖^2 + ‖p.2‖^2) + 2 * majB * (p.1 * starRingEnd ℂ p.2).re
/-- The certified inequality is `|ψ| ≤ (1 - slack4) P`. -/
def slack4 : ℝ := 1 / 100000
/-- Dilation between the certified region `region2 F 1` and the pricing region. -/
def dil : ℝ := 1 / 10000

/-! ### The polytope region and its transfer certificates -/

/-- The half-space `a₁ Re u + a₂ Im u + a₃ Re v + a₄ Im v ≤ b`. -/
structure HalfSpace where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  b : ℝ

def HalfSpace.eval (h : HalfSpace) (p : ℂ × ℂ) : ℝ :=
  h.a1 * p.1.re + h.a2 * p.1.im + h.a3 * p.2.re + h.a4 * p.2.im
/-- Image under the exchange `u ↔ v`. -/
def HalfSpace.swap (h : HalfSpace) : HalfSpace := ⟨h.a3, h.a4, h.a1, h.a2, h.b⟩

/-- `{p : ∀ h ∈ F, h.eval p ≤ c · h.b}`; `c = 1` is the certified region, `c = 1 + dil` the
pricing region. -/
def region2 (F : List HalfSpace) (c : ℝ) : Set (ℂ × ℂ) := {p | ∀ h ∈ F, h.eval p ≤ c * h.b}

/-- `exp (a cos 2πx + b sin 2πx)`, the tilt `exp (w · v(x))`. -/
def tilt (a b x : ℝ) : ℝ :=
  Real.exp (a * Real.cos (2 * Real.pi * x) + b * Real.sin (2 * Real.pi * x))
/-- The tilted doubling transfer operator `(L_w f)(y) = ½ Σ_{2x = y} exp (w · v(x)) f(x)`. -/
def transfer (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (tilt a b (y / 2) * f (y / 2) + tilt a b (y / 2 + 1 / 2) * f (y / 2 + 1 / 2)) / 2

/-- Collatz–Wielandt certificate of a half-space: positive continuous 1-periodic `f₁, f₂` with
`L_{τ₁} f₂ ≤ μ₁ f₁`, `L_{τ₂} f₁ ≤ μ₂ f₂` (`τ₁ = (a₁, a₂)` acts on even exponents, `τ₂ = (a₃, a₄)`
on odd ones) and `½ log (μ₁ μ₂) + rate · log 2 ≤ b`. -/
def CWCert (h : HalfSpace) : Prop :=
  ∃ (f₁ f₂ : ℝ → ℝ) (μ₁ μ₂ : ℝ), Continuous f₁ ∧ Continuous f₂ ∧
    Function.Periodic f₁ 1 ∧ Function.Periodic f₂ 1 ∧ (∀ x, 0 < f₁ x) ∧ (∀ x, 0 < f₂ x) ∧
    0 < μ₁ ∧ 0 < μ₂ ∧ (∀ y, transfer h.a1 h.a2 f₂ y ≤ μ₁ * f₁ y) ∧
    (∀ y, transfer h.a3 h.a4 f₁ y ≤ μ₂ * f₂ y) ∧
    Real.log (μ₁ * μ₂) / 2 + rate * Real.log 2 ≤ h.b

/-! ### Blocks, product bad sets and bad sets on the circle -/

/-- A block of `n` consecutive exponents at phase `y`; its `k`-th element has parity `k + par`
(the block starts at an exponent of the parity of `par`). First component: even exponents. -/
def block2 (par n : ℕ) (y : ℝ) : ℂ × ℂ :=
  (∑ k ∈ (range n).filter (fun k => Even (k + par)), e ((2 : ℝ)^k * y),
   ∑ k ∈ (range n).filter (fun k => Odd (k + par)), e ((2 : ℝ)^k * y))
/-- Mean of a low block (starting at exponent 1) and a high block of parity `par`. -/
def blocks2 (i j par : ℕ) (y : ℝ × ℝ) : ℂ × ℂ :=
  (((block2 1 i y.1).1 + (block2 par j y.2).1) / ((i + j : ℕ) : ℂ),
   ((block2 1 i y.1).2 + (block2 par j y.2).2) / ((i + j : ℕ) : ℂ))
def productBad2 (R : Set (ℂ × ℂ)) (i j par : ℕ) : Set (ℝ × ℝ) := {y | blocks2 i j par y ∉ R}
/-- `{α ∈ [0,1) : (u, v)(α + θ) ∉ region2 F c}`. -/
def bad2 (F : List HalfSpace) (c : ℝ) (N : ℕ) (θ : ℝ) : Set ℝ :=
  {α ∈ circle | uv (ell N) (α + θ) ∉ region2 F c}

/-- Row majorants for a family of sets, exactly the shape proved in `lk_row_majorant`. -/
def RowMajorant (V : ℕ → Set ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Z : ℕ, side X Z →
    let l := ell (Y X)
    ∃ ρ : Coeff, (∀ α, (poly ρ α).im = 0) ∧ (∀ α, 0 ≤ (poly ρ α).re) ∧
      (∀ α ∈ V X, 1 ≤ (poly ρ α).re) ∧ supported ρ (4*2^l) ∧
      (Z : ℝ)*(ρ 0).re ≤ C*l*(Z : ℝ)^(-(3*rate-1)) ∧
      wiener ρ / Z ≤ C*l*(Z : ℝ)^(-(3*rate-1)/2)

/-! ### Weighted sequences and the model with cutoff `x^(4999/10000)` -/

def beta4 : ℝ := 4999 / 10000
def Q₂ (X : ℕ) : ℕ := ⌊x X ^ beta4⌋₊
def g₂ (X : ℕ) : ℕ → ℂ := model (Q₂ X)
def f₂ (X n : ℕ) : ℂ := vM n - g₂ X n
/-- The weight on residues mod 3: `1 + κ` on `1`, `1 - κ` on `2`, `0` on multiples of 3. -/
def wt (κ : ℝ) (n : ℕ) : ℝ := if n % 3 = 1 then 1 + κ else if n % 3 = 2 then 1 - κ else 0
def vMW (κ : ℝ) (n : ℕ) : ℂ := (wt κ n : ℂ) * vM n
def gW (κ : ℝ) (X n : ℕ) : ℂ := (wt κ n : ℂ) * g₂ X n
def fW (κ : ℝ) (X n : ℕ) : ℂ := (wt κ n : ℂ) * f₂ X n
def FW (κ : ℝ) (X : ℕ) : ℝ → ℂ := expSum (fW κ X) (Y X)

def kap : ℝ := 1 / 5
/-- `κ = +1/5` for `N ≡ 2`, `-1/5` for `N ≡ 0, 1 (mod 3)`. -/
def kapOf (N : ℕ) : ℝ := if N % 3 = 2 then kap else -kap
/-- The mirror design for `N ≡ 1 (mod 3)`. -/
def designOf (N : ℕ) : Design := if N % 3 = 1 then mirror designK4 else designK4

/-! ### Parity-pattern counts -/

/-- `Σ_i 2^(t i)` for exponents taken in a finite set. -/
def powS {k : ℕ} {s : Finset ℕ} (t : Fin k → s) : ℕ := ∑ i, 2 ^ ((t i : ℕ))
/-- Sum of `v` over the targets `N - (a even and b odd powers) + (c even and d odd powers)`.
For `0 < ell N` the subtracted powers are below `N`, so natural subtraction is exact. -/
def patCount (N : ℕ) (m : Mono) (v : ℕ → ℝ) : ℝ :=
  ∑ pe : Fin m.a → evens (ell N), ∑ po : Fin m.b → odds (ell N),
    ∑ qe : Fin m.c → evens (ell N), ∑ qo : Fin m.d → odds (ell N),
      v (N + powS qe + powS qo - (powS pe + powS po))
/-- `Σ_m c_m ℓ^(4 - deg m) patCount m`; its symbol is `ℓ⁴ · symbol D (u, v)`. -/
def signedPat (D : Design) (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  (D.map fun mc => mc.2 * (ell N : ℝ)^(4 - mc.1.deg) * patCount N mc.1 v).sum
/-- Real part of the additive convolution with both summands in `[1, N]`. -/
def pat (v w : ℕ → ℂ) (N n : ℕ) : ℝ := (addCount v w N n).re
/-- The weighted signed count of the theorem. -/
def TW (N : ℕ) : ℝ := signedPat (designOf N) N (pat (vMW (kapOf N)) (vMW (kapOf N)) N)

def centeredIntegral4 (κ : ℝ) (D : Design) (X : ℕ) : ℂ :=
  ∫ α, FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ)*α) ∂haar

/-! ### Class-restricted pair bound -/

/-- Smaller primes `p ≡ r (mod 3)` of pairs `p, p + h` with `p + h ≤ N`. -/
def jtPairs3 (N h r : ℕ) : ℕ :=
  ((Icc 1 N).filter fun p => p % 3 = r ∧ p.Prime ∧ (p+h).Prime ∧ p+h ≤ N).card
/-- `∏_{p ∣ h, p > 3} (p-1)/(p-2) = shiftFactor (3h) / 2`: the class share of the shift factor. -/
def shiftFactor3 (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (3 < ·), ((p : ℝ)-1)/((p : ℝ)-2)

/-! ### Pair energies and the parity-split order sums -/

def sameEnergy (κ : ℝ) (X : ℕ) : ℝ :=
  ∫ α, ‖FW κ X α‖^2 * (‖(uv (ell (Y X)) α).1‖^2 + ‖(uv (ell (Y X)) α).2‖^2) ∂haar
def mixEnergy (κ : ℝ) (X : ℕ) : ℝ :=
  ∫ α, ‖FW κ X α‖^2 *
    (2 * ((uv (ell (Y X)) α).1 * starRingEnd ℂ (uv (ell (Y X)) α).2).re) ∂haar
/-- `σ_odd = Σ_{(d,6)=1, ord d odd} h(d) / (2 ord d)`: the order mass of the mixed-parity shifts. -/
def sigmaOdd : ℝ :=
  ∑' d : ℕ, if eligible d ∧ ¬ 3 ∣ d ∧ Odd (ord d) then hWeight d / (2 * (ord d : ℝ)) else 0
/-- Price of `|u|² + |v|²`: diagonal plus same-parity shifts (`σ_even = σ - σ_odd`). -/
def sameConstant (κ : ℝ) : ℝ :=
  (1 + κ^2) * ((1 - beta4) * Real.log 2 + (selbergCs - 1) * 2 * C₂ * (sigma - sigmaOdd))
/-- Price of `2 Re (u v̄)`: mixed-parity shifts. -/
def mixConstant (κ : ℝ) : ℝ := (1 - κ^2) * ((selbergCs - 1) * 2 * C₂ * sigmaOdd)
def pairCost4 : ℝ := majA * sameConstant kap + majB * mixConstant kap

/-! ### Weighted singular series and the main-term certificate -/

/-- Local factor at 3 of the weighted singular series: `Σ_{x, n-x units} W(x) W(n-x)`. -/
def lam3 (κ : ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 0 then 2 * (1 - κ^2) else if n % 3 = 1 then (1 - κ)^2 else (1 + κ)^2
def localMass3 (n : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d => ¬ 3 ∣ d), hWeight d
/-- `2 C₂ · seriesW κ n` is the weighted singular series at the target `n`. -/
def seriesW (κ : ℝ) (n : ℕ) : ℝ := lam3 κ n * localMass3 n
def signedMean4 (κ : ℝ) (D : Design) (N : ℕ) : ℝ :=
  (D.map fun mc => mc.2 * patCount N mc.1 (seriesW κ) / (ell N : ℝ)^mc.1.deg).sum

/-- Class index of the arithmetic certificate: `0` for `N ≡ 0`, `2` for `N ≡ 1, 2 (mod 3)`. -/
def cls (N : ℕ) : ℕ := if N % 3 = 0 then 0 else 2
/-- Exact joint minimum mod 15015 plus the 594 minima for `d ≤ 2001`, rounded down to `10⁻¹²`. -/
def certMain (t : ℕ) : ℝ :=
  if t = 0 then 241300793487 / 250000000000 else 121262154483 / 125000000000
/-- `Σ_sub c_m λ_m 2^(-deg m)`: the price of one unit of omitted order mass. -/
def tailCoef (t : ℕ) : ℝ := if t = 0 then 2671851 / 12500000 else 693987 / 3125000
/-- Retained order mass `Σ_{d ∈ 𝒟} K̄(ord d) h(d) / ord d`, rounded down to `10⁻¹²`. -/
def retained4 : ℝ := 964728963181 / 500000000000
def mainFloor4 (t : ℕ) : ℝ := certMain t - tailCoef t * (sigma - retained4)
def margin4 (t : ℕ) : ℝ := 2 * C₂ * mainFloor4 t - pairCost4

end Linnik4

open Linnik4

/-- The class-restricted pair bound in the shape of `PairBound`: for `r ∈ {1, 2}` with
`r + h ≢ 0 (mod 3)`, the constant `C` is measured against the class share `shiftFactor3 h`. -/
def PairBound3 (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h r : ℕ, 0 < h → h < N → Even h →
    (r = 1 ∨ r = 2) → (r + h) % 3 ≠ 0 →
    (jtPairs3 N h r : ℝ) ≤ (C + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * shiftFactor3 h

/-! 4C, 4M · the certificate package (data modules) -/

/-- Every half-space of `F` has a transfer certificate. -/
def lk4_cw (F : List HalfSpace) : Prop := ∀ h ∈ F, CWCert h
/-- The majorant inequality on the whole pricing region, interior included. -/
def lk4_majorant (F : List HalfSpace) : Prop :=
  ∀ p ∈ region2 F (1 + dil), ‖symbol designK4 p‖ ≤ (1 - slack4) * majorant p
/-- The certified region: positive offsets, closed under `u ↔ v`, certified facets, majorant. -/
def lk4_certificate : Prop :=
  ∃ F : List HalfSpace, (∀ h ∈ F, 0 < h.b) ∧ (∀ h ∈ F, h.swap ∈ F) ∧ lk4_cw F ∧ lk4_majorant F

/-! 4R · deviation of one or two alternating blocks from the transfer certificates -/

def lk4_block_deviation (F : List HalfSpace) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i j par : ℕ, 0 < i+j →
    haar₂.real (productBad2 (region2 F 1) i j par) ≤ C * (2 : ℝ)^(-rate*(i+j : ℕ))
def lk4_bad_measure (F : List HalfSpace) : Prop :=
  ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    haar.real (bad2 F 1 (Y X) θ) ≤ x X ^ (-rate+ε)

/-! 4W · window majorants for the pricing bad set and its translates -/

def lk4_row_majorant (F : List HalfSpace) : Prop :=
  ∀ θ : ℝ, RowMajorant (fun X => bad2 F (1 + dil) (Y X) θ)

/-! 4D · the GRH mass estimate for an arbitrary family of small sets with row majorants -/

def lk4_mass_gen : Prop :=
  ∀ V : ℕ → Set ℝ, (∀ X, MeasurableSet (V X) ∧ V X ⊆ circle) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (V X) ≤ x X ^ (-rate+ε)) →
    RowMajorant V → DirichletLZerosOnLine →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, mass (V X) (F X) ≤ C*x X ^ (1-saving)

/-! 4X · change of the model cutoff and the weighted mass outside the region -/

/-- The two models differ by at most `x^(2/3+ε)` in the supremum norm. -/
def lk4_model_gap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ α : ℝ,
    ‖expSum (g₂ X) (Y X) α - expSum (g X) (Y X) α‖ ≤ x X ^ (2/3+ε)
def lk4_outside_mass (F : List HalfSpace) : Prop :=
  DirichletLZerosOnLine → ∀ κ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    mass (bad2 F (1 + dil) (Y X) 0) (FW κ X) ≤ ε * x X

/-! 4S · the Selberg sieve in a residue class mod 3 -/

def lk4_pair_bound3 : Prop := DirichletLZerosOnLine → PairBound3 selbergC₁

/-! 4P · weighted pair energies split by the parity of the two exponents -/

def lk4_pair_energy : Prop :=
  DirichletLZerosOnLine → PairBound3 selbergC₁ → ∀ κ : ℝ, κ^2 ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, sameEnergy κ X ≤ (sameConstant κ+ε)*Y X ∧
      mixEnergy κ X ≤ (mixConstant κ+ε)*Y X

/-- The odd-order mass from `d = 1, 7, 23, 31, 47, 127` (orders `1, 3, 11, 5, 23, 7`). -/
def lk4_sigma_odd : Prop := 27/50 ≤ sigmaOdd

/-! 4T · signed weighted singular series for the three classes of `N mod 3` -/

def lk4_signed_series : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    mainFloor4 (cls N)-ε ≤ signedMean4 (kapOf N) (designOf N) N

/-! 4H · signed expansion, model and mixed terms, centered cost, margin and the targets -/

def lk4_expansion : Prop :=
  ∀ (X : ℕ) (κ : ℝ) (D : Design), 0 < ell (Y X) → (∀ mc ∈ D, mc.1.deg ≤ 4) →
    let N := Y X
    signedPat D N (pat (vMW κ) (vMW κ) N) = signedPat D N (pat (gW κ X) (gW κ X) N) +
      2*signedPat D N (pat (fW κ X) (gW κ X) N) +
      (ell N : ℝ)^4*(centeredIntegral4 κ D X).re
def lk4_model_main : Prop :=
  ∀ (κ : ℝ) (D : Design), (∀ mc ∈ D, mc.1.deg ≤ 4) → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signedPat D N (pat (gW κ X) (gW κ X) N) - scale N * (2*C₂*signedMean4 κ D N)| ≤ ε*scale N
def lk4_mixed : Prop :=
  DirichletLZerosOnLine → ∀ (κ : ℝ) (D : Design), (∀ mc ∈ D, mc.1.deg ≤ 4) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signedPat D N (pat (fW κ X) (gW κ X) N)| ≤ ε*scale N
def lk4_centered_cost : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |(centeredIntegral4 (kapOf N) (designOf N) X).re| ≤
      majA * sameEnergy (kapOf N) X + majB * mixEnergy (kapOf N) X + ε*N
/-- The positive part of the design is dominated by the full four-power count. -/
def lk4_count_le : Prop :=
  ∀ N : ℕ, 0 < ell N → TW N ≤ (36/25) * mangoldtCount N 4
def lk4_margin : Prop := 1/100 < margin4 0 ∧ 1/100 < margin4 2
/-- Eventual coefficient of the weighted signed count, and the explicit bound `N ℓ⁴ / 200` for
the ordered count of prime pairs weighted by `log p log q` (`primeCount N 4` of K = 4): the
second part of `lk_quantitative` without `JTPairBound`. -/
def lk4_quantitative : Prop :=
  DirichletLZerosOnLine →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (margin4 (cls N)-ε)*scale N ≤ TW N) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (5/1000 : ℝ)*scale N ≤ primeCount N 4
/-- Statement reserved for the future theorem `Goldbach.linnik_four_powers_grh`. -/
def lk4_target : Prop :=
  DirichletLZerosOnLine → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
      p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ = N

/-! ## Sanity checks -/

/-- The new target is the old one without `JTPairBound`. -/
example : lk4_target → lk_target := fun h H _ => h H

/-- The explicit part of the new quantitative statement is the explicit part of the old one. -/
example (h : lk4_quantitative) (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (5/1000)*scale N ≤ primeCount N 4 := (h H).2

/-- The two components add up to the K = 4 mean. -/
example (l : ℕ) (α : ℝ) : (uv l α).1 + (uv l α).2 = zMean l α := by
  unfold uv zMean G Ge Go evens odds
  rw [← add_div]
  congr 1
  have h := Finset.sum_filter_add_sum_filter_not (Icc 1 l) (fun ν => Even ν)
    (fun ν => e ((2 : ℝ)^ν * α))
  simp only [Nat.not_even_iff_odd] at h
  exact h

/-- The empty monomial counts the single target `N`. -/
example (N : ℕ) (v : ℕ → ℝ) : patCount N ⟨0, 0, 0, 0⟩ v = v N := by
  simp [patCount, powS]

/-- Mirroring twice gives the design back; the mirror keeps the coefficients. -/
example : mirror (mirror designK4) = designK4 := by
  simp [mirror, designK4, Mono.swap]

/-- The symbol has no constant or linear part, and the majorant is the stated form. -/
example : symbol designK4 (0, 0) = 0 := by
  simp [symbol, designK4, Mono.eval]

example : majorant (1, 1) = 2 * majA + 2 * majB := by
  simp [majorant]; ring

/-- The majorant is positive definite: `A > B > 0`. -/
example : 0 < majB ∧ majB < majA := by
  constructor <;> norm_num [majA, majB]

/-- The class weights: `λ₃` is the sum of `W(x) W(n - x)` over the admissible classes. -/
example (κ : ℝ) : lam3 κ 0 = wt κ 1 * wt κ 2 + wt κ 2 * wt κ 1 ∧ lam3 κ 1 = wt κ 2 * wt κ 2 ∧
    lam3 κ 2 = wt κ 1 * wt κ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lam3, wt] <;> ring

/-- The frozen margin, as pure arithmetic: with `6601/10000 < C₂` and `log 2 < 694/1000`
(`lk_twin`), `sigma < 1952/1000` (`lk_order_sum`) and `27/50 ≤ sigmaOdd` both class margins exceed
`1/100` (the exact values at these bounds are `0.014025…` and `0.020238…`). -/
example (c s o lg : ℝ) (hc : 6601/10000 < c) (hs : s < 1952/1000) (ho : 27/50 ≤ o)
    (hl : lg < 694/1000) (t : ℕ) :
    1/100 < 2 * c * (certMain t - tailCoef t * (s - retained4)) -
      (majA * ((1 + kap^2) * ((1 - beta4) * lg + (4 - 1) * 2 * c * (s - o))) +
        majB * ((1 - kap^2) * ((4 - 1) * 2 * c * o))) := by
  have key : ∀ (cm tc : ℝ), 241300793487/250000000000 ≤ cm → 0 ≤ tc → tc ≤ 693987/3125000 →
      1/100 < 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) := by
    intro cm tc hcm htc0 htc
    -- the bracket multiplying `2c` is decreasing in `s`, increasing in `o` and positive
    set B : ℝ := cm - tc * (s - 964728963181/500000000000) - 3 * (389/2500) * (1 + (1/5 : ℝ)^2) * s +
      3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * o with hB
    have hB₁ : (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) < B := by
      rw [hB]
      nlinarith only [hs, ho, hcm, htc0, htc, mul_nonneg htc0 (sub_nonneg.mpr hs.le),
        mul_nonneg (sub_nonneg.mpr htc)
          (show (0 : ℝ) ≤ 1952/1000 - 964728963181/500000000000 by norm_num)]
    have hB₀ : (5/100 : ℝ) < (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) := by norm_num
    have hBpos : (5/100 : ℝ) < B := hB₀.trans hB₁
    have hprod : (6601/10000 : ℝ) * B < c * B :=
      mul_lt_mul_of_pos_right hc (by linarith)
    have hexp : 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) =
        2 * (c * B) - 389/2500 * (1 + (1/5 : ℝ)^2) * (1 - 4999/10000) * lg := by
      rw [hB]; ring
    rw [hexp]
    nlinarith only [hprod, hB₁, hl]
  unfold certMain tailCoef retained4 majA majB kap beta4
  split_ifs with h0
  · exact key _ _ le_rfl (by norm_num) (by norm_num)
  · exact key _ _ (by norm_num) (by norm_num) le_rfl

/-!
## Modules, allowed hypotheses and dependency order (acyclic)

Each module proves its `lk4_*` statements as theorems `lk4_*_of`, taking the listed statements
as explicit arguments, or discharging a K = 4 / K = 5 statement from its proved theorem by
importing the proved file. No module may assume `JTPairBound` or `PairBound selbergC₁`.

* 4C `Linnik4CW*` (data): `lk4_cw facets` for the concrete list of the data file.
* 4M `Linnik4Majorant*` (data): `lk4_majorant facets`; with 4C and the two closure facts this
  gives `lk4_certificate`.
* 4R `Linnik4Region`: from `lk4_cw F` and positive offsets, `lk4_block_deviation F`; with
  `lk_cutoff`, `lk4_bad_measure F`.
* 4W `Linnik4Windows`: from `lk4_block_deviation F`, positive offsets and `lk_cutoff`,
  `lk4_row_majorant F` (port of module C; `LinnikWindowsAuxFejer` and `…AuxCyclic` are reused).
* 4D `Linnik4Mass`: `lk4_mass_gen` (module D with the set `bad (Y X)` and its majorant replaced
  by the abstract family; every lemma of D that does not mention `shell` is imported).
* 4X `Linnik4Model`: `lk4_model_gap`; from `lk4_mass_gen`, `lk4_bad_measure F`,
  `lk4_row_majorant F`, `lk4_model_gap`: `lk4_outside_mass F`.
* 4S `Linnik4Selberg`: `lk4_pair_bound3` from `lk5_selberg_weights`, `lk5_mass_lower`,
  `lk5_mass_split` (all three applied to the shift `3h`), `lk_twin`, `lk_arithmetic`.
* 4P `Linnik4Pairs`: `lk4_pair_energy` from `lk_cutoff`, `lk_twin`, `lk_order_sum`,
  `lk_arithmetic`; `lk4_sigma_odd` from `lk_order_sum` (six terms).
* 4T `Linnik4Series` (data and mathematics): `lk4_signed_series` from `lk_cutoff`,
  `lk_arithmetic`, `lk_order_sum`.
* 4H `Linnik4Assembly`: `lk4_expansion`, `lk4_model_main`, `lk4_mixed`, `lk4_count_le`,
  `lk4_margin` (from `lk_twin`, `lk_order_sum`, `lk4_sigma_odd`), `lk4_centered_cost` (from
  `lk4_majorant F`, closure under `swap` and `lk4_outside_mass F` for one list `F`, that is from
  `lk4_certificate` and the regional modules), then `lk4_quantitative` and
  `lk4_target` from everything above and the proved `lk_prime_powers`.

    4C, 4M, 4D, 4S, 4T, 4P (leaves)   4R ← 4C   4W ← 4R   4X ← 4D, 4R, 4W   4H ← all

The future theorems `linnik_four_powers_grh_weighted` and `linnik_four_powers_grh` have types
`lk4_quantitative` and `lk4_target`.
-/
end
end Goldbach
