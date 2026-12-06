import Goldbach.GeneralDefs
import Goldbach.Fourier

/-!
# Four powers of two under Dirichlet GRH

Statements for eight independent proof files. Real phases are reduced modulo one by
periodicity. All circle integrals use Lebesgue measure on [0,1), of total mass one.
Analytic statements use natural X and Y X = 2*X. Thus F, f, g and the cube-root
cutoff Q₀ are exactly the project's. The final statements quantify over the integer N.
-/
namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace Linnik

def ell (N : ℕ) : ℕ := ⌊Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2⌋₊
def γ₀ : ℝ := 131 / 200
def lam : ℝ := 82 / 125
def rate : ℝ := 67 / 200
def linear : ℝ := 3362 / 15625
def bias : ℝ := 1 / 250
def height : ℝ := linear - bias
def slack : ℝ := 1 / 100000
def shortMax : ℝ := 333 / 1000
def shortMin : ℝ := shortMax / 2
def typeI : ℝ := 33253 / 100000
def loss : ℝ := slack / 10000
def saving : ℝ := 1 / 400000

def circle : Set ℝ := Set.Ico 0 1
def haar : Measure ℝ := volume.restrict circle
def haar₂ : Measure (ℝ × ℝ) := haar.prod haar

def powSum {j l : ℕ} (t : Fin j → Fin l) : ℕ := ∑ i, 2 ^ ((t i).val + 1)
/-- Ordered exponents with repetition. For pair weights below, a target of zero
has empty support. Thus natural subtraction also handles a sum exceeding N. -/
def tuples (N j : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ t : Fin j → Fin (ell N), v (N - powSum t)
def mangoldtCount (N j : ℕ) : ℝ := tuples N j goldbachR
def primeWeight (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 (n - 1)).filter (fun p => p.Prime ∧ (n-p).Prime),
    Real.log p * Real.log (n-p : ℕ)
def primeCount (N j : ℕ) : ℝ := tuples N j primeWeight
def signed (l : ℕ) (v : ℕ → ℝ) : ℝ :=
  v 4 - linear * l * v 3 - bias * (l : ℝ)^2 * v 2
def scale (N : ℕ) : ℝ := N * (ell N : ℝ)^4
def G (l : ℕ) (α : ℝ) : ℂ := ∑ ν ∈ Icc 1 l, e ((2 : ℝ)^ν * α)
def zMean (l : ℕ) (α : ℝ) : ℂ := G l α / (l : ℂ)
def quad (z : ℂ) : ℂ := z^2 - (linear : ℂ)*z - (bias : ℂ)

/-- Real projection and the quadratic form of the symmetric matrix in (3). -/
def projection (w z : ℂ) : ℝ := w.re*z.re + w.im*z.im
def moment (w z : ℂ) : ℝ :=
  ((1+z.re)*w.re^2 + 2*z.im*w.re*w.im + (1-z.re)*w.im^2)/2
def region (γ : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ ∀ w : ℂ, ‖w‖ = 1 → projection w z ^ 2 ≤ γ^2 * moment w z}
def entropy (γ : ℝ) : ℝ :=
  ((1+γ)*Real.log (1+γ) + (1-γ)*Real.log (1-γ))/2
def bad (N : ℕ) : Set ℝ := {α ∈ circle | zMean (ell N) α ∉ region lam}

def block (m : ℕ) (y : ℝ) : ℂ := ∑ k ∈ range m, e ((2 : ℝ)^k * y)
def blocks (i j : ℕ) (y : ℝ × ℝ) : ℂ := (block i y.1 + block j y.2) / ((i+j : ℕ) : ℂ)
def productBad (i j : ℕ) (γ : ℝ) : Set (ℝ × ℝ) := {y | blocks i j y ∉ region γ}

/-- Both coordinates are present even for one interval. A zero length gives K₁ = 1. -/
def psi (i j : ℕ) (y : ℝ × ℝ) : ℝ :=
  (Real.pi^2 / 4)^2 * ∫ t, (if (y.1-t.1, y.2-t.2) ∈ productBad i j γ₀ then 1 else 0) *
    fejerKernel (2^i) t.1 * fejerKernel (2^j) t.2 ∂haar₂
def psiCoeff (i j : ℕ) (k l : ℤ) : ℂ :=
  ∫ y, (psi i j y : ℂ) * e (-(k : ℝ)*y.1 - (l : ℝ)*y.2) ∂haar₂
def band (m : ℕ) : Finset ℤ := Ioo (-((2 : ℤ)^m)) ((2 : ℤ)^m)

/-- The window starts at position s+1, 0 ≤ s < l. Its low interval begins at 1,
and its high interval at s+1. The low interval is empty without wraparound. -/
def highLen (l m s : ℕ) : ℕ := min m (l-s)
def lowLen (l m s : ℕ) : ℕ := m - highLen l m s
def liftPoint (s : ℕ) (α : ℝ) : ℝ × ℝ := (2*α, (2 : ℝ)^(s+1)*α)
def window (l m s : ℕ) (α : ℝ) : ℝ := psi (lowLen l m s) (highLen l m s) (liftPoint s α)
def blockLength (Z : ℕ) : ℕ := Nat.log 2 (Z^3)
def omegaRow (l Z : ℕ) (α : ℝ) : ℝ := ∑ s ∈ range l, window l (blockLength Z) s α
abbrev Coeff := ℤ →₀ ℂ
def poly (ρ : Coeff) (α : ℝ) : ℂ := ∑ k ∈ ρ.support, ρ k * e ((k : ℝ) * α)
def wiener (ρ : Coeff) : ℝ := ∑ k ∈ ρ.support, ‖ρ k‖
def supported (ρ : Coeff) (D : ℕ) : Prop := ∀ k ∈ ρ.support, k.natAbs ≤ D
def side (X Z : ℕ) : Prop :=
  x X ^ shortMin ≤ (Z : ℝ) ∧ (Z : ℝ) ≤ 256 * x X ^ shortMax
def Bmin (X : ℕ) : ℝ := x X ^ (rate-slack)
def level (X : ℕ) : ℝ := x X ^ ((1+rate)/2-slack)
def theta (X : ℕ) : ℝ := x X ^ (-slack)
/-- Union of all eligible first arcs. The other part has a small first arc at each point. -/
def shell (X : ℕ) : Set ℝ :=
  {α ∈ bad (Y X) | 2 * level X ≤ ‖F X α‖ ∧
    ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}
def mass (E : Set ℝ) (v : ℝ → ℂ) : ℝ := ∫ α in E, ‖v α‖^2 ∂haar
def rectangle (X : ℕ) (T : Piece) : Prop :=
  2 ≤ T.M ∧ 1 ≤ T.N ∧ T.M*T.N ≤ Y X ∧ side X T.N ∧
  (∀ h i, ‖T.a h i‖ ≤ x X ^ loss ∧ ‖T.b h i‖ ≤ x X ^ loss) ∧
  (∑ h ∈ range (U_N T.N), modeWeight T.N h) ≤ x X ^ loss
def rowKernel (M Z : ℕ) (α γ : ℝ) : ℝ :=
  ∑ n ∈ Ico Z (2*Z), ∑ n' ∈ Ico Z (2*Z), fejerKernel (2*M) (n*α-n'*γ)
def row (M Z : ℕ) (ρ : Coeff) (α : ℝ) : ℝ :=
  ∫ γ, rowKernel M Z α γ * (poly ρ γ).re ∂haar

def C₁ : ℝ := 67814 / 10000
def Cs : ℝ := C₁ / 2
def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1
def C₂ : ℝ := ∏' p : ℕ, twinFactor p
def shiftFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
/-- Ordered positive difference: p₂ is the smaller prime, p₁=p₂+h, both ≤ N. -/
def jtPairs (N h : ℕ) : ℕ :=
  ((Icc 1 N).filter fun p₂ => p₂.Prime ∧ (p₂+h).Prime ∧ p₂+h ≤ N).card
def overlapPairs (N h : ℕ) : ℕ :=
  ((Icc 1 (N-h)).filter fun p => p.Prime ∧ (p+h).Prime).card

def eligible (d : ℕ) : Prop := Odd d ∧ Squarefree d
/-- h(1) = 1 by the empty product. Ineligible indices have weight zero. -/
def hWeight (d : ℕ) : ℝ :=
  if eligible d then ∏ p ∈ d.primeFactors, (1 / ((p : ℝ)-2)) else 0
def ord (d : ℕ) : ℕ := if d = 1 then 1 else orderOf (2 : ZMod d)
def orderTerm (d : ℕ) : ℝ := hWeight d / (ord d : ℝ)
def sigma : ℝ := ∑' d : ℕ, orderTerm d
/-- d of positive order at most t divides some 2^j-1 with j ≤ t. The endpoint
2^t is just a finite indexing bound for the analytic prefix. -/
def orderPrefix (t : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (2^t)).filter (fun d => eligible d ∧ ord d ≤ t), hWeight d
/-- A_P(k), the positive Euler product for small primes whose order divides k. -/
def orderSample (P k : ℕ) : ℝ :=
  ∏ p ∈ (Icc 3 P).filter (fun p => p.Prime ∧ ord p ∣ k), (1 + 1 / ((p : ℝ)-2))
def localMass (n : ℕ) : ℝ := ∑ d ∈ n.divisors, hWeight d
/-- Full series on the positive even arguments used here, zero elsewhere. -/
def series (n : ℕ) : ℝ := if 0 < n ∧ Even n then 2*C₂*localMass n else 0
def pairEnergy (X : ℕ) : ℝ :=
  ∫ α, ‖F X α‖^2 * ‖zMean (ell (Y X)) α‖^2 ∂haar
def pairConstant : ℝ := (1-1/3 : ℝ)*Real.log 2 + (Cs-1)*2*C₂*sigma

def residueProb (l k d n : ℕ) : ℝ :=
  (((univ : Finset (Fin k → Fin l)).filter (fun t => n ≡ powSum t [MOD d])).card : ℝ) /
    (l : ℝ)^k
def orbitProb (k d n : ℕ) : ℝ := residueProb (ord d) k d n
def meanSeries (N k : ℕ) : ℝ := tuples N k localMass / (ell N : ℝ)^k
def signedMean (N : ℕ) : ℝ := meanSeries N 4 - linear*meanSeries N 3 - bias*meanSeries N 2
def joint (n : ℕ) : ℝ :=
  ∑ d ∈ Nat.divisors 105, hWeight d * (orbitProb 4 d n - linear*orbitProb 3 d n -
    bias*orbitProb 2 d n)
def jointMin : ℝ := 66924869 / 60750000
def mainFloor : ℝ := jointMin - (linear+bias)*(sigma-16/9)
def margin : ℝ := 2*C₂*mainFloor - height*pairConstant

def centeredIntegral (X : ℕ) : ℂ :=
  ∫ α, F X α ^ 2 * zMean (ell (Y X)) α ^ 2 * quad (zMean (ell (Y X)) α) *
    e (-((Y X : ℕ) : ℝ)*α) ∂haar
def centered (X : ℕ) : ℝ := (centeredIntegral X).re
def pieceCount (v w : ℕ → ℂ) (N k : ℕ) : ℝ := tuples N k (fun n => (addCount v w N n).re)
end Linnik

open Linnik

/-- Johnston–Trudgian, Proposition 2 (v2). R(N,h) counts unweighted ordered
pairs of primes p₁,p₂ ≤ N with p₁-p₂=h, equivalently the smaller prime p₂ with
p₂+h prime and p₂+h ≤ N. Positive even natural h<N only, including both endpoints
of the prime interval. One threshold per ε for every such h. C₀ in JT is Linnik.C₂,
the real tprod over all naturals of 1-1/(p-1)^2 at odd primes and 1 otherwise.
The numerator is N, and the product over the distinct odd prime divisors of h is empty
with value one when h is a power of two. -/
def JTPairBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℕ, 0 < h → h < N → Even h →
    (jtPairs N h : ℝ) ≤ (C₁ + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * shiftFactor h

/-! A · region geometry -/
def lk_region : Prop :=
  (∀ γ : ℝ, 0 < γ → γ < 1 → IsCompact (region γ) ∧ Convex ℝ (region γ) ∧
    ∀ z ∈ region γ, ‖z‖ ≤ γ) ∧
  ∀ γ γ' : ℝ, 0 < γ → γ < γ' → γ' < 1 → region γ ⊆ interior (region γ')
def lk_quadratic_max : Prop :=
  IsGreatest ((fun z : ℂ => ‖quad z‖) '' region lam) height

/-! B · deviation, with a single constant for all splits, including either empty block -/
def lk_cutoff : Prop :=
  Tendsto ell atTop atTop ∧
    Tendsto (fun N : ℕ => Real.log N / (ell N : ℝ)) atTop (𝓝 (Real.log 2)) ∧
    (∀ᶠ N : ℕ in atTop, (2 : ℝ)^(ell N) ≤ N / (16*Real.log N^2)) ∧
    ∀ᶠ X : ℕ in atTop, ∀ Z : ℕ, side X Z → blockLength Z ≤ ell (Y X)
def lk_entropy : Prop := rate * Real.log 2 < entropy γ₀
def lk_block_deviation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 0 < i+j →
    haar₂.real (productBad i j γ₀) ≤ C * (2 : ℝ)^(-rate*(i+j : ℕ))
def lk_bad_measure : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (bad (Y X)) ≤ x X ^ (-rate+ε)

/-! C · product convolution, exact zero frequency after lifting, and the row polynomial -/
def lk_product_window : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ i j : ℕ, m₀ ≤ i+j →
    (∀ y, 0 ≤ psi i j y ∧ psi i j y ≤ C ∧ (y ∈ productBad i j lam → 1 ≤ psi i j y)) ∧
    (psiCoeff i j 0 0).re ≤ C * (2 : ℝ)^(-rate*(i+j : ℕ)) ∧
    (∀ y : ℝ × ℝ, (psi i j y : ℂ) = ∑ k ∈ band i, ∑ n ∈ band j,
      psiCoeff i j k n * e ((k : ℝ)*y.1 + (n : ℝ)*y.2)) ∧
    (∑ k ∈ band i, ∑ n ∈ band j, ‖psiCoeff i j k n‖) ≤ C*(2 : ℝ)^((1-rate)*(i+j : ℕ)/2)
def lk_window_lift : Prop :=
  ∀ l m s : ℕ, 0 < m → m ≤ l → s < l →
    let i := lowLen l m s
    let j := highLen l m s
    ∃ ρ : Coeff, (∀ α, poly ρ α = (window l m s α : ℂ)) ∧ ρ 0 = psiCoeff i j 0 0 ∧
      supported ρ (4*2^l) ∧ wiener ρ ≤ ∑ k ∈ band i, ∑ n ∈ band j, ‖psiCoeff i j k n‖
def lk_row_majorant : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Z : ℕ, side X Z →
    let l := ell (Y X)
    ∃ ρ : Coeff, (∀ α, poly ρ α = (omegaRow l Z α : ℂ)) ∧
      (∀ α, 0 ≤ omegaRow l Z α) ∧ (∀ α ∈ bad (Y X), 1 ≤ omegaRow l Z α) ∧
      supported ρ (4*2^l) ∧ (Z : ℝ)*(ρ 0).re ≤ C*l*(Z : ℝ)^(-(3*rate-1)) ∧
      wiener ρ / Z ≤ C*l*(Z : ℝ)^(-(3*rate-1)/2)

/-! D · continuous shell, rectangles, and integrated closing (I) -/
def lk_shell : Prop :=
  DirichletLZerosOnLine → ∀ᶠ X : ℕ in atTop, MeasurableSet (shell X) ∧
    mass (bad (Y X) \ shell X) (F X) ≤ x X ^ (1-slack/2) ∧
    ∀ α ∈ shell X, ∀ d : ℕ, 1 ≤ d → d ≤ X → ‖F X α‖ ≤ 2*‖stepError X d α‖
def lk_boxes : Prop :=
  DirichletLZerosOnLine → ∀ᶠ X : ℕ in atTop, ∃ (n : ℕ) (T : Fin n → Piece),
    (n : ℝ) ≤ x X ^ loss ∧ (∀ i, rectangle X (T i)) ∧
    mass (shell X) (residual X T) ≤ x X ^ (1-slack)
def lk_step_variance : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X d H : ℕ,
    3 ≤ X → 1 ≤ d → 1 ≤ H → d*H ≤ X →
    (∫ α, ‖stepError X d α * negativeBlock H (d*α)‖^2 ∂haar) ≤ C*x X*H*L X^4
def lk_schur : Prop :=
  ∀ (M Z : ℕ) (ρ : Coeff) (E : Set ℝ) (a b : ℕ → ℂ) (A B W : ℝ),
    2 ≤ M → 1 ≤ Z → MeasurableSet E → E ⊆ circle → 0 ≤ W →
    (∀ i, ‖a i‖ ≤ A ∧ ‖b i‖ ≤ B) →
    (∀ α, 0 ≤ (poly ρ α).re) → (∀ α ∈ E, 1 ≤ (poly ρ α).re ∧ row M Z ρ α ≤ W) →
    mass E (bilinSum a b M Z) ≤ 4*M*A^2*B^2*W
def lk_integrated_row : Prop :=
  DirichletLZerosOnLine → ∀ᶠ X : ℕ in atTop, ∀ (M Z : ℕ) (ρ : Coeff),
    2 ≤ M → 1 ≤ Z → Z ≤ X → supported ρ X → (∀ α, (poly ρ α).im = 0) →
    (∫ α in shell X, ‖F X α‖^2 * |row M Z ρ α - (Z : ℝ)^2*(ρ 0).re| ∂haar) ≤
      x X ^ (1+loss) * wiener ρ
def lk_outside_mass : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    mass (bad (Y X)) (F X) ≤ C*x X ^ (1-saving)

/-! E · overlap (10), centered correlations and (11) -/
def lk_jt_overlap : Prop :=
  JTPairBound → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h < N → Even h →
    (overlapPairs N h : ℝ) ≤ (C₁+ε)*C₂*(N : ℝ)/(Real.log N)^2*shiftFactor h
def lk_weighted_overlap : Prop :=
  JTPairBound → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h < N → Even h →
    (subCount vM vM N h).re ≤ (Cs+ε)*N*series h + 4*Real.sqrt N*Real.log N^2
def lk_centering : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ h : ℕ, 0 < h → h ≤ 2^ell (Y X) → Even h →
    |(subCount (f X) (f X) (Y X) h).re - (subCount vM vM (Y X) h).re +
      ((Y X : ℝ)-h)*series h| ≤ ε * Y X
def lk_diagonal : Prop :=
  DirichletLZerosOnLine → Tendsto (fun X : ℕ =>
    (subCount (f X) (f X) (Y X) 0).re / ((Y X : ℝ)*ell (Y X))) atTop
    (𝓝 ((1-1/3 : ℝ)*Real.log 2))
def lk_order_average : Prop :=
  ∀ l : ℕ, 0 < l → (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
    localMass (Nat.dist (2^ν) (2^μ))) ≤ (l : ℝ)^2*sigma
def lk_pair_identity : Prop :=
  ∀ X : ℕ, let l := ell (Y X)
    (l : ℝ)^2 * pairEnergy X = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      (subCount (f X) (f X) (Y X) (Nat.dist (2^ν) (2^μ))).re
def lk_pair_energy : Prop :=
  DirichletLZerosOnLine → JTPairBound → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    pairEnergy X ≤ (pairConstant+ε)*Y X

/-! F · elementary Euler products, order sum and full/truncated model identification -/
def lk_twin : Prop :=
  Multipliable twinFactor ∧ 6601/10000 < C₂ ∧ C₂ < 6602/10000 ∧ Real.log 2 < 694/1000
def lk_order_growth : Prop :=
  ∀ t : ℕ, 2^14 ≤ t → orderPrefix t ≤ 12*Real.log t
def lk_order_sample : Prop :=
  let U := orderSample (2^17)
  let I := Icc 1 (2^14 : ℕ)
  10^9 * (∑ k ∈ I, U k) ≤ 31726406582170 ∧
    10^9 * (∑ k ∈ I, (k : ℝ)*U k) ≤ 259964609693760739
def lk_order_sum : Prop := Summable orderTerm ∧ sigma < 1952/1000
def lk_arithmetic : Prop :=
  (∀ n : ℕ, 0 < n → Even n → localMass n = shiftFactor n) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → (∑ d ∈ Icc 1 t, hWeight d) ≤ C*(1+Real.log t)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y X → Even n →
    |singularTrunc (Q₀ X) n - series n| ≤ ε

/-! G · actual varying targets, limiting cyclic law and the small signed certificate -/
def lk_orbit : Prop :=
  ∀ l k d n : ℕ, 0 < l → eligible d →
    |residueProb l k d n - orbitProb k d n| ≤ (k : ℝ)*ord d/l
def lk_series_tail : Prop :=
  ∀ (D : Finset ℕ), (∀ d ∈ D, eligible d) → ∀ k : ℕ, 1 ≤ k →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      let rem := meanSeries N k - ∑ d ∈ D, hWeight d * residueProb (ell N) k d N
      0 ≤ rem ∧ rem ≤ sigma - (∑ d ∈ D, orderTerm d) + ε
def lk_mod105 : Prop :=
  (∀ n : ℕ, jointMin ≤ joint n) ∧ joint 17 = jointMin ∧
    (∑ d ∈ Nat.divisors 105, orderTerm d) = 16/9
def lk_signed_series : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → mainFloor-ε ≤ signedMean N

/-! H · signed expansion, removal of prime powers, and the two public targets -/
def lk_expansion : Prop :=
  ∀ X : ℕ, 0 < ell (Y X) →
    let N := Y X
    let l := ell N
    let T := signed l (mangoldtCount N)
    T ≤ mangoldtCount N 4 ∧ T = signed l (pieceCount (g X) (g X) N) +
      2*signed l (pieceCount (f X) (g X) N) + (l : ℝ)^4*centered X ∧
      (signed l (pieceCount (f X) (f X) N) : ℂ) = (l : ℂ)^4*centeredIntegral X
def lk_model_main : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed (ell N) (pieceCount (g X) (g X) N) - scale N * (2*C₂*signedMean N)| ≤ ε*scale N
def lk_mixed : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed (ell N) (pieceCount (f X) (g X) N)| ≤ ε*scale N
def lk_centered_cost : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |centered X| ≤ height * pairEnergy X + ε*Y X
def lk_prime_powers : Prop :=
  ∀ N : ℕ, 1 ≤ N → 0 ≤ mangoldtCount N 4 - primeCount N 4 ∧
    mangoldtCount N 4 - primeCount N 4 ≤ (ell N : ℝ)^4 * 4 * Real.sqrt N * Real.log N ^ 2
def lk_margin : Prop := 5/1000 < margin
/-- Eventual coefficient with an arbitrary loss, and an explicit positive lower bound. -/
def lk_quantitative : Prop :=
  DirichletLZerosOnLine → JTPairBound →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (margin-ε)*scale N ≤ primeCount N 4) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (5/1000)*scale N ≤ primeCount N 4
/-- Statement reserved for the future theorem Goldbach.linnik_four_powers. -/
def lk_target : Prop :=
  DirichletLZerosOnLine → JTPairBound → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
      p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ = N

/-!
Dependency map (inputs → consumers). A and F can start independently.

* region + entropy → block_deviation. block_deviation + cutoff → bad_measure.
* region + block_deviation → product_window. Lifting, product_window, convexity
  and cutoff → row_majorant.
* bad_measure + project arc/box estimates → shell and boxes. Full step variance
  + shell → integrated_row. These and schur + row_majorant → outside_mass.
* order_growth + order_sample → order_sum. JT → jt_overlap. jt_overlap + arithmetic → weighted_overlap.
  Centering, diagonal, order_average, pair_identity and weighted_overlap → pair_energy.
  E also uses order_sum and cutoff.
* cutoff + arithmetic + order_sum → series_tail. That tail + orbit + mod105 → signed_series.
* arithmetic + cutoff → model_main. quadratic_max + outside_mass → centered_cost.
  H combines expansion, model_main, mixed, centered_cost, pair_energy, signed_series,
  prime_powers and margin → quantitative. quantitative + cutoff → target.
  The margin uses twin and order_sum with exact rational constants.

The future theorems linnik_four_powers_weighted and linnik_four_powers have types
lk_quantitative and lk_target respectively.
-/
end
end Goldbach
