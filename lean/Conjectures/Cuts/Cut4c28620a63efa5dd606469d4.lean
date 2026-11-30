import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- child 1 zh: 在 L 个二进制高位中选 k 个，至少得到 L 选 k 个中心。附加从零到二的 r 加一次方减二的每个低位偏移，都可精确写成 k+r 个正指数二幂（整体乘二）。
-- child 1 en: Choose k high bits from L positions. Obtain at least binomial(L,k) centers whose entire low block from zero through two to the r+1 minus two is representable, after doubling, by exactly k+r positive powers of two.
-- child 2 zh: 在给定的次幂窗口内选取位数 L。对所有间隔为三十二的区块，十五个连续偶数候选都没有二素数表示的坏中心能够被少于 L 选三项的集合覆盖。
-- child 2 en: Choose a scale within the subpower budget so that fewer than binomial(L,3) centers cover all blocks of fifteen consecutive even targets without any two-prime representation, at spacing thirty-two.

theorem Conjectures.Cuts.Cut4c28620a63efa5dd606469d4
    (blocks : ∀ L k r : ℕ, 0 < k → k ≤ L → ∃ H : Finset ℕ,
      L.choose k ≤ H.card ∧ ∀ h ∈ H, h < 2^L ∧ ∀ j < 2^(r+1)-1,
        ∃ a : Fin (k+r) → ℕ, 2*(2^(r+1)*h+j) = ∑ i, 2^(a i+1))
    (runs : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ L : ℕ, 3 ≤ L ∧ (↑(2*(16*2^L+14):ℕ):ℝ) ≤ (N:ℝ)^ε ∧
        ∃ E : Finset ℕ, E.card < L.choose 3 ∧ ∀ h < 2^L, h ∉ E →
          ∃ j < 15, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q+2*(16*h+j)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 2 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (0 : ℕ) < {x8 ∈ (Finset.range (x5 + (1 : ℕ))).product (Fintype.piFinset fun (x8 : Fin (6 : ℕ)) => Finset.range (x5 + (1 : ℕ))) | Nat.Prime x8.1 ∧ Nat.Prime (x5 - (x8.1 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ)))) ∧ (↑(∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1}.card) := by
  classical
  intro ε hε heps
  obtain ⟨N₀,hN₀⟩ := runs ε hε heps
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  obtain ⟨L,hL,hbudget,E,hE,hgood⟩ := hN₀ N hN hEven
  obtain ⟨H,hcard,hblocks⟩ := blocks L 3 3 (by decide) hL
  have hnsub : ¬ H ⊆ E := fun h => (hE.trans_le hcard).not_ge (Finset.card_le_card h)
  obtain ⟨h,hh,hnot⟩ := Finset.not_subset.mp hnsub
  obtain ⟨hr,hrow⟩ := hblocks h hh
  obtain ⟨j,hj,p,q,hp,hq,hNsum⟩ := hgood h hr hnot
  obtain ⟨a,ha⟩ := hrow j (by simpa using hj)
  change 2*(16*h+j) = ∑ i : Fin 6, 2^(a i+1) at ha
  rw [ha] at hNsum
  apply Finset.card_pos.mpr
  refine ⟨(p,a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hp,?_,?_⟩⟩
  · apply Finset.mem_range.mpr
    omega
  · apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    have hterm : 2^(a i+1) ≤ ∑ b : Fin 6, 2^(a b+1) :=
      Finset.single_le_sum (f := fun z : Fin 6 => (2:ℕ)^(a z+1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hgrowth : a i+1 < 2^(a i+1) := Nat.lt_two_pow_self
    change a i < N+1
    omega
  · change (N - (p + ∑ i : Fin 6, 2^(a i+1))).Prime
    have : N - (p + ∑ i : Fin 6, 2^(a i+1)) = q := by omega
    rwa [this]
  · change (↑(∑ i : Fin 6, 2^(a i+1) : ℕ):ℝ) ≤ (N:ℝ)^ε
    rw [← ha]
    apply le_trans _ hbudget
    exact_mod_cast (show 2*(16*h+j) ≤ 2*(16*2^L+14) by omega)
