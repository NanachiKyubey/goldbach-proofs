import Mathlib

/-!
Cut of L-goldbach-cut-5ee239bbc22645370cd2ebee (premise 2/2 of a cut of
L-goldbach-wide-remainder-outer-floor: for even n, eps > 0 and
n >= 2^(60 + 12 ceil(1/eps)), the real integral of S(a)^2 e(-n a) over the
half-period translates of the outer annuli D(n) is at least
r(n) |D(n)| - (eps/3) n).

Notation: theta(k) = log k on primes and 0 otherwise, S(a) the sum of
theta(k) e(k a) over k <= n, r(n) the sum of theta(k) theta(n - k), and D(n)
the wide arcs with denominators up to n^(1/3) minus the wide arcs of the
small denominators and minus the inner arcs. The integration set of the
parent is T = {a : a + 1/2 in D} union {a : a - 1/2 in D}.

Blocker addressed: the parent integrates over the translated set T, whose
points sit near rationals with doubled denominators, while its main term
r(n) |D| is written on D itself. Every estimate for S on arcs is stated on D.
The translation can be removed exactly: since n is even, e(-n(b + 1/2)) =
e(-n b), and S(b + 1/2) is the sum of (-1)^k theta(k) e(k b), whose square is
the square of the sum of (-1)^(k+1) theta(k) e(k b). So the integral over T
equals the integral over D of the twisted sum, in which only the coefficient
of k = 2 changes sign. No estimate is involved.

Three premises, none implying the parent alone:

* child 1 (half-shift identity, no primes beyond the definition, any set):
  for even n and any measurable D inside (0, 1), the integral over
  {a : a + 1/2 in D} union {a : a - 1/2 in D} of S(a)^2 e(-n a) equals the
  integral over D of (sum of (-1)^(k+1) theta(k) e(k b))^2 e(-n b).
* child 2 (arc geometry, no primes): for n >= 2^72 the set D(n) lies inside
  (0, 1) and is measurable. The arcs of denominator 1 are removed with the
  small denominators, and for q >= 2 the width 256 n^(1/3) Q/(q n) is below
  1/q.
* child 3 (the analytic content, on D itself): the floor of the parent with
  the right-hand side replaced by the integral over D(n) of the twisted sum.

Combination proved here: the threshold of the parent is at least 2^72 because
ceil(1/eps) >= 1, so child 2 applies; child 1 rewrites the right-hand side;
child 3 closes. The cut is exact: together the three premises are equivalent
to the parent, and nothing is lost in constants or thresholds.
-/

-- child 1 zh: 半周期平移恒等式（任意集合）：n 为偶数、D 为 (0,1) 内的可测集时，平移集上 S² e(−nα) 的积分实部，等于 D 上扭转和（系数乘 (−1)^(k+1)）平方乘 e(−nβ) 的积分实部。
-- child 1 en: Half-shift identity (any set): for even n and measurable D inside (0, 1), the real integral of S^2 e(-n a) over the half-period translates of D equals the real integral over D of the square of the twisted sum with coefficients (-1)^(k+1) theta(k), times e(-n b).
-- child 2 zh: 弧几何（不涉及素数）：n ≥ 2^72 时外环集 D(n) 含于 (0,1) 且可测。
-- child 2 en: Arc geometry (no primes): for n >= 2^72 the outer annulus set D(n) lies inside (0, 1) and is measurable.
-- child 3 zh: 解析内容（直接写在 D 上）：把父题右端换成 D(n) 上扭转和的积分后的同一下界。
-- child 3 en: Analytic content stated on D itself: the floor of the parent with the right-hand side replaced by the integral over D(n) of the twisted sum.

theorem Conjectures.Cuts.Cut2df85a62abd9391501d3acb1
    (h₁ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); ∀ (x12 : ℕ), Even x12 → ∀ (D : Set ℝ), D ⊆ Set.Ioo (0 : ℝ) (1 : ℝ) → MeasurableSet D → (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x17 : ℝ | x17 + (1 / 2 : ℝ) ∈ D} ∪ {x17 : ℝ | x17 - (1 / 2 : ℝ) ∈ D}).indicator (fun (x13 : ℝ) => (∑ x14 ∈ Finset.range (x12 + (1 : ℕ)), (↑(x1 x14) : ℂ) * x2 ((↑x14 : ℝ) * x13)) ^ (2 : ℕ) * x2 (-(↑x12 : ℝ) * x13)) x17).re = (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), D.indicator (fun (x13 : ℝ) => (∑ x14 ∈ Finset.range (x12 + (1 : ℕ)), (↑((-1 : ℝ) ^ (x14 + (1 : ℕ)) * x1 x14) : ℂ) * x2 ((↑x14 : ℝ) * x13)) ^ (2 : ℕ) * x2 (-(↑x12 : ℝ) * x13)) x17).re))
    (h₂ : (have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑(x3 x4) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 x6 * x3 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x3 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x5 x7 * x3 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => (x6 x8 \ x4 x8) \ (x7 x8 \ x4 x8); have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x5 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x3 x9) : ℝ) * (↑x9 : ℝ) ^ (1 / 6 : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; ∀ (x12 : ℕ), (2 : ℕ) ^ (72 : ℕ) ≤ x12 → x8 x12 \ x9 x12 ⊆ Set.Ioo (0 : ℝ) (1 : ℝ) ∧ MeasurableSet (x8 x12 \ x9 x12)))
    (h₃ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑(x3 x4) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 x6 * x3 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x3 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x5 x7 * x3 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => (x6 x8 \ x4 x8) \ (x7 x8 \ x4 x8); have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x5 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x3 x9) : ℝ) * (↑x9 : ℝ) ^ (1 / 6 : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)), x1 x12 * x1 (x11 - x12); ∀ (x12 : ℕ), Even x12 → ∀ (x14 : ℝ), (0 : ℝ) < x14 → (2 : ℕ) ^ ((60 : ℕ) + (12 : ℕ) * ⌈(1 : ℝ) / x14⌉₊) ≤ x12 → x11 x12 * (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x12 \ x9 x12).indicator (fun (x18 : ℝ) => x2 ((0 : ℝ) * x18)) x17).re - x14 / (3 : ℝ) * (↑x12 : ℝ) ≤ (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x12 \ x9 x12).indicator (fun (x13 : ℝ) => (∑ x14 ∈ Finset.range (x12 + (1 : ℕ)), (↑((-1 : ℝ) ^ (x14 + (1 : ℕ)) * x1 x14) : ℂ) * x2 ((↑x14 : ℝ) * x13)) ^ (2 : ℕ) * x2 (-(↑x12 : ℝ) * x13)) x17).re)) : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑(x3 x4) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 x6 * x3 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x3 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x5 x7 * x3 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => (x6 x8 \ x4 x8) \ (x7 x8 \ x4 x8); have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x5 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x3 x9) : ℝ) * (↑x9 : ℝ) ^ (1 / 6 : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ → ℝ := fun (x10 : ℕ) (x11 : Set ℝ) => (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), x11.indicator (fun (x13 : ℝ) => (∑ x14 ∈ Finset.range (x10 + (1 : ℕ)), (↑(x1 x14) : ℂ) * x2 ((↑x14 : ℝ) * x13)) ^ (2 : ℕ) * x2 (-(↑x10 : ℝ) * x13)) x12).re; have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)), x1 x12 * x1 (x11 - x12); ∀ (x12 : ℕ), Even x12 → ∀ (x14 : ℝ), (0 : ℝ) < x14 → (2 : ℕ) ^ ((60 : ℕ) + (12 : ℕ) * ⌈(1 : ℝ) / x14⌉₊) ≤ x12 → x11 x12 * (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x12 \ x9 x12).indicator (fun (x18 : ℝ) => x2 ((0 : ℝ) * x18)) x17).re - x14 / (3 : ℝ) * (↑x12 : ℝ) ≤ x10 x12 ({x17 : ℝ | x17 + (1 / 2 : ℝ) ∈ x8 x12 \ x9 x12} ∪ {x17 : ℝ | x17 - (1 / 2 : ℝ) ∈ x8 x12 \ x9 x12})) := by
  dsimp only at h₁ h₂ h₃ ⊢
  intro n hev ε hε hthr
  have hc : 1 ≤ ⌈(1 : ℝ) / ε⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr hε)
  have h72 : 2 ^ 72 ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hthr
  obtain ⟨hsub, hmeas⟩ := h₂ n h72
  have hA := h₁ n hev _ hsub hmeas
  have hB := h₃ n hev ε hε hthr
  rw [hA]
  exact hB
