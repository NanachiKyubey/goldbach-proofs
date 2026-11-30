import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Cuts.Cuta57b8e01fa71db4b6535860c
    -- child 1 zh: 等长细分时，若两侧每个细块的总质量相对块长的误差至多为 δ，则把细块协方差相加替代整块协方差损失至多为总长度的 2δ² 倍。
    -- child 1 en: If both mass errors on every equal subcell are at most delta times its length, the coarse covariance is at least the sum of the fine covariances minus twice delta squared times the total length.
    (hTransfer : let cov := fun (h o : ℕ) (a b : ℕ → ℝ) =>
        (∑ t ∈ range h, a (o+t)*b (o+t)) -
        (∑ t ∈ range h, a (o+t)) * (∑ t ∈ range h, b (o+t)) / (h:ℝ)
      ∀ J L : ℕ, 0 < J → 0 < L → ∀ a b : ℕ → ℝ, ∀ δ : ℝ, 0 ≤ δ →
        (∀ i ∈ range J,
          |(∑ t ∈ range L, a (i*L+t)) - (L:ℝ)| ≤ δ*L ∧
          |(∑ t ∈ range L, b (i*L+t)) - (L:ℝ)| ≤ δ*L) →
        (∑ i ∈ range J, cov L (i*L) a b) - (2*δ^2)*((J*L:ℕ):ℝ) ≤ cov (J*L) 0 a b)
    -- child 2 zh: 将每个反射块细分为 2 的 k/32 向下取整次幂个等长区间，两侧素数对数质量各与细块长相差至多十六分之一。
    -- child 2 en: On every fine interval of the reflected partition, both prime-log masses are within one sixteenth of its length.
    (hMass : let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
      ∃ K : ℕ, ∀ k ≥ K,
      let n : ℕ := 2^k
      let H : ℕ := 2^(k-k/4)
      let B : ℕ := 2^(k/4-3)
      let J : ℕ := 2^(k/32)
      let L : ℕ := 2^(k-k/4-k/32)
      let a := fun j t : ℕ => w (n/2+j*H+t)
      let b := fun j t : ℕ => w (n-(n/2+j*H+t))
      ∀ j ∈ range B, ∀ i ∈ range J,
        |(∑ t ∈ range L, a j (i*L+t)) - (L:ℝ)| ≤ (L:ℝ)/16 ∧
        |(∑ t ∈ range L, b j (i*L+t)) - (L:ℝ)| ≤ (L:ℝ)/16)
    -- child 3 zh: 对长度约为 n 的 23/32 次幂的细块，将反射素数权的带符号协方差跨所有细块相加，证明下界为负 n/128。
    -- child 3 en: Prove a lower bound of minus n divided by 128 for the signed covariance summed over all fine reflected cells of length comparable to n to the power 23/32.
    (hFine : let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
      let cov := fun (h o : ℕ) (a b : ℕ → ℝ) =>
        (∑ t ∈ range h, a (o+t)*b (o+t)) -
        (∑ t ∈ range h, a (o+t)) * (∑ t ∈ range h, b (o+t)) / (h:ℝ)
      ∃ K : ℕ, ∀ k ≥ K,
      let n : ℕ := 2^k
      let H : ℕ := 2^(k-k/4)
      let B : ℕ := 2^(k/4-3)
      let J : ℕ := 2^(k/32)
      let L : ℕ := 2^(k-k/4-k/32)
      let a := fun j t : ℕ => w (n/2+j*H+t)
      let b := fun j t : ℕ => w (n-(n/2+j*H+t));
      -(n:ℝ)/128 ≤ ∑ j ∈ range B, ∑ i ∈ range J, cov L (i*L) (a j) (b j)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     -↑x5 / (64 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, (∑ x12 ∈ Finset.range x6, x9 x11 x12 * x10 x11 x12 - ((∑ x12 ∈ Finset.range x6, x9 x11 x12) * ∑ x12 ∈ Finset.range x6, x10 x11 x12) / ↑x6)) := by
  classical
  intro w
  obtain ⟨K₁,h₁⟩ := hMass
  obtain ⟨K₂,h₂⟩ := hFine
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk n H B p a b
  let J : ℕ := 2^(k/32)
  let L : ℕ := 2^(k-k/4-k/32)
  let cov := fun (h o : ℕ) (a b : ℕ → ℝ) =>
        (∑ t ∈ range h, a (o+t)*b (o+t)) -
        (∑ t ∈ range h, a (o+t)) * (∑ t ∈ range h, b (o+t)) / (h:ℝ)
  have hJL : J*L = H := by
    dsimp only [J,L,H]
    rw [← pow_add]
    congr 1
    omega
  have hvol : B*H ≤ n := by
    dsimp only [B,H,n]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hsmall (j : ℕ) (hj : j ∈ range B) :
      (∑ i ∈ range J, cov L (i*L) (a j) (b j)) - (H:ℝ)/128 ≤ cov H 0 (a j) (b j) := by
    have h := hTransfer J L hJ hL (a j) (b j) (1/16) (by norm_num) (by
      intro i hi
      obtain ⟨hu,hv⟩ := h₁ k (by omega) j hj i hi
      constructor
      · convert hu using 1
        ring
      · convert hv using 1
        ring)
    change (∑ i ∈ range J, cov L (i*L) (a j) (b j)) -
      (2*(1/16:ℝ)^2)*((J*L:ℕ):ℝ) ≤ cov (J*L) 0 (a j) (b j) at h
    rw [hJL] at h
    convert h using 1
    ring
  have hs := sum_le_sum hsmall
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have hf : -(n:ℝ)/128 ≤ ∑ j ∈ range B, ∑ i ∈ range J, cov L (i*L) (a j) (b j) :=
    h₂ k (by omega)
  have hb : (B:ℝ)*(H:ℝ) ≤ (n:ℝ) := by exact_mod_cast hvol
  have total : -(n:ℝ)/64 ≤ ∑ j ∈ range B, cov H 0 (a j) (b j) := by
    linarith only [hf,hs,hb]
  simpa only [cov, Nat.zero_add] using total
