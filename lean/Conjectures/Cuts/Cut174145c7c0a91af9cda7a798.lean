import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 多层加权点覆盖计数：内部不重叠的 17 个单位正方形中，每个站点至多被计一次，故 17q 不超过总权重。
-- child 1 en: Multi-layer weighted-point counting: pairwise disjoint interiors charge every site at most once, so 17q is at most the total weight.
-- child 2 zh: 在边长 4.661 下存在总质量小于 17q 的多层有理加权点证书，使每个合法单位正方形覆盖权重至少 q。
-- child 2 en: At side 4.661 there is a multi-layer rational weighted-point certificate of total mass below 17q whose covered weight is at least q for every admissible unit square.

theorem Conjectures.Cuts.Cut174145c7c0a91af9cda7a798
    (h₁ : let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2;
      ∀ (L : ℕ) (k : Fin L → ℕ) (X Y : (ℓ : Fin L) → Fin (k ℓ) → ℚ) (w : (ℓ : Fin L) → Fin (k ℓ) → ℕ) (q : ℕ)
        (x y a b : Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*((4661/1000:ℝ) - x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*((4661/1000:ℝ) - y i)) →
        (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y) →
        (∀ i, q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (if inside (x i) (y i) (a i) (b i) ((X ℓ) j) ((Y ℓ) j) then (w ℓ) j else 0)) →
        17 * q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (w ℓ) j)
    (h₂ : let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2;
      ∃ (L : ℕ) (k : Fin L → ℕ) (X Y : (ℓ : Fin L) → Fin (k ℓ) → ℚ) (w : (ℓ : Fin L) → Fin (k ℓ) → ℕ) (q : ℕ),
        (∀ x y a b : ℝ,
          (a ^ 2 + b ^ 2 = 1 ∧ |a| + |b| ≤ 2*x ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - x) ∧ |a| + |b| ≤ 2*y ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - y)) →
          q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (if inside x y a b ((X ℓ) j) ((Y ℓ) j) then (w ℓ) j else 0)) ∧
        (∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (w ℓ) j) < 17 * q) :
    (let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2;
     let fits := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ ∃ x y a b : Fin n → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y);
     ¬ fits 17 (4661/1000)) := by
  let sqIn := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2
  change ¬ ((0:ℝ) ≤ (4661/1000:ℝ) ∧ ∃ x y a b : Fin 17 → ℝ,
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*((4661/1000:ℝ) - x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*((4661/1000:ℝ) - y i)) ∧
    (∀ i j, i ≠ j → ∀ X Y : ℝ, sqIn (x i) (y i) (a i) (b i) X Y → ¬ sqIn (x j) (y j) (a j) (b j) X Y))
  intro hfits
  obtain ⟨-, x, y, a, b, hcontain, hsep⟩ := hfits
  obtain ⟨L, k, X, Y, w, q, hcov, hmass⟩ := h₂
  have hcover : ∀ i, q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (if sqIn (x i) (y i) (a i) (b i) ((X ℓ) j) ((Y ℓ) j) then (w ℓ) j else 0) :=
    fun i => hcov (x i) (y i) (a i) (b i) (hcontain i)
  have hle : 17 * q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (w ℓ) j :=
    h₁ L k X Y w q x y a b hcontain hsep hcover
  omega
