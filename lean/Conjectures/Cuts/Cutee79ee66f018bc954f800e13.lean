import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Reduction of L-goldbach-cut-c324835e7d094a04dcfb958b (premise 2 of Cut9f58be7bbc77bbb576522564
on route parent L-goldbach-chen-moving-asymmetric-band, Grimmelt-Teravainen arXiv:2508.16400v2;
GitHub Discussions search for L-goldbach-cut-c324835e7d094a04dcfb958b had no thread yet, and
Discussion 5488 on modulo spacing was consulted).

Blocker and decomposition:
The target squared deficit sum couples three separate mechanisms inside max 0 (series - count / scale):
1. Child 1 isolates an unconditional quadratic upper envelope (27/2) * (P + 1)^2 on the four-class
   truncated singular series product at prime cutoff P (elementary from card >= 2 for primes >= 5).
2. Child 2 isolates positivity and the power upper bound scale X <= 2 * X^(61/96) on the discrete
   short-band scale factor (1 + card(band X)) / (X + 1)^(1/32) (elementary from p^3 <= X^2).
3. Child 3 isolates the pure unnormalized analytic sieve input: all but O(X^(1 - delta)) targets
   n in [X, 2X] with n % 6 = 4 have at least X^(31/48) short-band two-Chen representations, free
   of singular-series products, scale ratios, and one-sided truncation.

Orthogonality to existing cuts:
Prior cuts on the route parent (Cutc209021fe4238918eaa5df49, Cute1762e4b8ffbdcd8f72920d9,
Cut26d53ccf28384e9cf3101595) subdivide the target interval [X, 2X] into sub-intervals. Here we
instead eliminate the singular-series upper envelope and discrete band-scale factor so that
above the threshold count X n >= X^(31/48), count / scale >= (1/2) * X^(1/96) dominates the
polylogarithmic singular series and forces the deficit to vanish identically.
-/

-- child 1 zh: 对任意截断参数 P 与目标数 n，四剩余类截断奇异级数乘积一致不超过 (27/2)·(P+1)²。
-- child 1 en: Uniformly bound the four-class truncated singular series product from above by (27/2)*(P+1)^2 for all cutoff parameters P and targets n.
-- child 2 zh: 对任意正整数 X，短端窗口归一化尺度严格为正且不超过 2·X^(61/96)。
-- child 2 en: Prove that the short-band normalization scale is strictly positive and bounded above by 2*X^(61/96) for every positive integer X.
-- child 3 zh: 在二进区间 [X, 2X] 内模 6 余 4 的目标中，短端陈素数配对数少于 X^(31/48) 的例外个数具有幂次节省。
-- child 3 en: Bound the number of targets n in [X, 2X] with n congruent to 4 mod 6 having fewer than X^(31/48) short-band two-Chen representations with a power saving.

theorem Conjectures.Cuts.Cutee79ee66f018bc954f800e13
    (h₁ : ∀ (P n : ℕ),
      (27 / 2 : ℝ) * (∏ ℓ ∈ Finset.Ico (5 : ℕ) P with Nat.Prime ℓ,
        ((1 : ℝ) - (↑[(0 : ℕ), ℓ - (2 : ℕ), n % ℓ, (n + (2 : ℕ)) % ℓ].toFinset.card : ℝ) / (↑ℓ : ℝ)) /
          ((1 : ℝ) - (1 : ℝ) / (↑ℓ : ℝ)) ^ (4 : ℕ)) ≤
        (27 / 2 : ℝ) * ((↑P : ℝ) + (1 : ℝ)) ^ (2 : ℕ))
    (h₂ : ∀ (X : ℕ), (1 : ℕ) ≤ X →
      have band : Finset ℕ := {p ∈ Finset.Icc (1 : ℕ) X | (2 : ℕ) * X ≤ p ^ (2 : ℕ) ∧ p ^ (3 : ℕ) ≤ X ^ (2 : ℕ)}
      have scale : ℝ := ((1 : ℝ) + (↑band.card : ℝ)) / ((↑X : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ)
      (0 : ℝ) < scale ∧ scale ≤ (2 : ℝ) * (↑X : ℝ) ^ (61 / 96 : ℝ))
    (h₃ :
      let ch : ℕ → Prop := fun (p : ℕ) => Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)
      have band : ℕ → Finset ℕ := fun (X : ℕ) => {p ∈ Finset.Icc (1 : ℕ) X | (2 : ℕ) * X ≤ p ^ (2 : ℕ) ∧ p ^ (3 : ℕ) ≤ X ^ (2 : ℕ)}
      have count : ℕ → ℕ → ℕ := fun (X n : ℕ) => {p ∈ band X | p ≤ n ∧ ch p ∧ ch (n - p)}.card
      have targets : ℕ → Finset ℕ := fun (X : ℕ) => {n ∈ Finset.Icc X ((2 : ℕ) * X) | n % (6 : ℕ) = (4 : ℕ)}
      ∃ (δ C : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ (0 : ℝ) < C ∧ ∃ (T : ℕ), ∀ (X : ℕ), T ≤ X →
        (↑{n ∈ targets X | (↑(count X n) : ℝ) < (↑X : ℝ) ^ (31 / 48 : ℝ)}.card : ℝ) ≤
          C * (↑X : ℝ) ^ ((1 : ℝ) - δ)) : (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - (↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card : ℝ) / (↑x3 : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ)) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + (↑(x3 x6).card : ℝ)) / ((↑x6 : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - (↑(x4 x7 x8) : ℝ) / x6 x7); ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∑ x13 ∈ x5 x11, x7 x11 x13 ^ (2 : ℕ) ≤ x9 * (↑x11 : ℝ) ^ ((1 : ℝ) - x8)) := by
  dsimp only at h₂ h₃ ⊢
  obtain ⟨δ₀, C₀, hδ₀, hδ₀1, hC₀, T₀, hT₀⟩ := h₃
  have hlog_rpow : ∀ (α : ℝ), 0 < α → ∃ K : ℝ, 1 ≤ K ∧ ∀ X : ℕ, 2 ≤ X →
      ((Nat.log 2 (X + 2) : ℝ) + 1) ≤ K * (X : ℝ) ^ α := by
    intro α hα
    have h2α : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    have ht : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr h2α
    let K : ℝ := (1 + 1 / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ α
    have hK1 : 1 ≤ K := by
      have h1 : 1 ≤ 1 + 1 / ((2 : ℝ) ^ α - 1) := le_add_of_nonneg_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le h1 h2α.le
    refine ⟨K, hK1, fun X hX2 => ?_⟩
    set L := Nat.log 2 (X + 2)
    have hpowL : 2 ^ L ≤ X + 2 := Nat.pow_log_le_self 2 (by omega)
    have h2X : X + 2 ≤ 2 * X := by omega
    have hpow2X : ((2 ^ L : ℕ) : ℝ) ≤ (2 * (X : ℝ)) := by
      exact_mod_cast hpowL.trans h2X
    have hrpow : (((2 ^ L : ℕ) : ℝ)) ^ α ≤ (2 * (X : ℝ)) ^ α :=
      Real.rpow_le_rpow (by positivity) hpow2X hα.le
    have hbase : (((2 ^ L : ℕ) : ℝ)) ^ α = ((2 : ℝ) ^ α) ^ L := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num) (L : ℝ) α,
        mul_comm, Real.rpow_mul (by norm_num) α (L : ℝ), Real.rpow_natCast]
    have hbern : 1 + (L : ℝ) * ((2 : ℝ) ^ α - 1) ≤ ((2 : ℝ) ^ α) ^ L := by
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (2 : ℝ) ^ α - 1) L
      simpa [add_sub_cancel] using hb
    have hL_le : (L : ℝ) * ((2 : ℝ) ^ α - 1) ≤ (2 * (X : ℝ)) ^ α := by
      linarith [hbern, hbase ▸ hrpow]
    have hL_div : (L : ℝ) ≤ (1 / ((2 : ℝ) ^ α - 1)) * (2 * (X : ℝ)) ^ α := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]
      exact hL_le
    have h1_le : (1 : ℝ) ≤ (2 * (X : ℝ)) ^ α := by
      apply Real.one_le_rpow _ hα.le
      have : (4 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (show 4 ≤ 2 * X by omega)
      linarith
    have hmul : (2 * (X : ℝ)) ^ α = (2 : ℝ) ^ α * (X : ℝ) ^ α :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
    calc (L : ℝ) + 1
        ≤ (1 / ((2 : ℝ) ^ α - 1)) * (2 * (X : ℝ)) ^ α + 1 * (2 * (X : ℝ)) ^ α := by linarith
      _ = K * (X : ℝ) ^ α := by
          dsimp [K]
          rw [hmul]
          ring
  obtain ⟨K₁, hK₁, hL₁⟩ := hlog_rpow (1 / 256 : ℝ) (by norm_num)
  obtain ⟨K₂, hK₂, hL₂⟩ := hlog_rpow (δ₀ / 8) (by positivity)
  obtain ⟨B₁, hB₁_def⟩ : ∃ B₁ : ℝ, B₁ = 27 * K₁ ^ 2 := ⟨_, rfl⟩
  have hB₁_pos : 0 < B₁ := by rw [hB₁_def]; positivity
  obtain ⟨N₁, hN₁_def⟩ : ∃ N₁ : ℕ, N₁ = ⌈B₁ ^ (384 : ℝ)⌉₊ := ⟨_, rfl⟩
  refine ⟨δ₀ / 2, C₀ * ((729 / 4 : ℝ) * K₂ ^ 4), by linarith, by linarith, by positivity,
    max (max T₀ 2) N₁, ?_⟩
  intro X hX
  have hXT₀ : T₀ ≤ X := le_trans (le_trans (le_max_left T₀ 2) (le_max_left _ N₁)) hX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right T₀ 2) (le_max_left _ N₁)) hX
  have hXN₁ : N₁ ≤ X := le_trans (le_max_right _ N₁) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  obtain ⟨hscale_pos, hscale_le⟩ := h₂ X (by omega)
  set L := Nat.log 2 (X + 2)
  let ch : ℕ → Prop := fun p => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2
  let band : Finset ℕ := {p ∈ Finset.Icc 1 X | 2 * X ≤ p ^ 2 ∧ p ^ 3 ≤ X ^ 2}
  let count : ℕ → ℕ := fun n => {p ∈ band | p ≤ n ∧ ch p ∧ ch (n - p)}.card
  let targets : Finset ℕ := {n ∈ Finset.Icc X (2 * X) | n % 6 = 4}
  let scale : ℝ := (1 + (band.card : ℝ)) / ((X : ℝ) + 1) ^ (1 / 32 : ℝ)
  let series : ℕ → ℝ := fun n =>
    (27 / 2 : ℝ) * ∏ ℓ ∈ Finset.Ico 5 L with Nat.Prime ℓ,
      ((1 : ℝ) - (↑[0, ℓ - 2, n % ℓ, (n + 2) % ℓ].toFinset.card : ℝ) / (ℓ : ℝ)) /
        ((1 : ℝ) - (1 : ℝ) / (ℓ : ℝ)) ^ 4
  let deficit : ℕ → ℝ := fun n => max 0 (series n - (count n : ℝ) / scale)
  change (∑ n ∈ targets, deficit n ^ 2) ≤
    (C₀ * ((729 / 4 : ℝ) * K₂ ^ 4)) * (X : ℝ) ^ (1 - δ₀ / 2)
  have hser_K₁ : ∀ n : ℕ, series n ≤ (1 / 2 : ℝ) * B₁ * (X : ℝ) ^ (1 / 128 : ℝ) := by
    intro n
    have hb1 : series n ≤ (27 / 2 : ℝ) * ((L : ℝ) + 1) ^ 2 := h₁ L n
    have hbL := hL₁ X hX2
    have hsq : ((L : ℝ) + 1) ^ 2 ≤ (K₁ * (X : ℝ) ^ (1 / 256 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbL 2
    have hexp : ((X : ℝ) ^ (1 / 256 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 128 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]
      norm_num
    calc series n
        ≤ (27 / 2 : ℝ) * ((L : ℝ) + 1) ^ 2 := hb1
      _ ≤ (27 / 2 : ℝ) * (K₁ * (X : ℝ) ^ (1 / 256 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (1 / 2 : ℝ) * B₁ * ((X : ℝ) ^ (1 / 256 : ℝ)) ^ 2 := by rw [hB₁_def]; ring
      _ = (1 / 2 : ℝ) * B₁ * (X : ℝ) ^ (1 / 128 : ℝ) := by rw [hexp]
  have hX_dom : B₁ ≤ (X : ℝ) ^ (1 / 384 : ℝ) := by
    have hXN₁' : ⌈B₁ ^ (384 : ℝ)⌉₊ ≤ X := hN₁_def ▸ hXN₁
    have hle : B₁ ^ (384 : ℝ) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hXN₁')
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hB₁_pos.le _) hle (show (0 : ℝ) ≤ 1 / 384 by norm_num)
    have h384 : (384 : ℝ) * (1 / 384 : ℝ) = 1 := by norm_num
    rw [← Real.rpow_mul hB₁_pos.le, h384, Real.rpow_one] at hr
    exact hr
  have hvanish : ∀ n : ℕ, (X : ℝ) ^ (31 / 48 : ℝ) ≤ (count n : ℝ) → deficit n ^ 2 = 0 := by
    intro n hcnt
    have hscale_pos' : 0 < scale := hscale_pos
    have hscale_le' : scale ≤ (2 : ℝ) * (X : ℝ) ^ (61 / 96 : ℝ) := hscale_le
    have hratio : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 96 : ℝ) ≤ (count n : ℝ) / scale := by
      have hstep1 : (X : ℝ) ^ (31 / 48 : ℝ) / ((2 : ℝ) * (X : ℝ) ^ (61 / 96 : ℝ)) ≤
          (count n : ℝ) / ((2 : ℝ) * (X : ℝ) ^ (61 / 96 : ℝ)) :=
        div_le_div_of_nonneg_right hcnt (by positivity)
      have hstep2 : (count n : ℝ) / ((2 : ℝ) * (X : ℝ) ^ (61 / 96 : ℝ)) ≤
          (count n : ℝ) / scale :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hscale_pos' hscale_le'
      have hsub : (X : ℝ) ^ (31 / 48 : ℝ) / (X : ℝ) ^ (61 / 96 : ℝ) = (X : ℝ) ^ (1 / 96 : ℝ) := by
        rw [← Real.rpow_sub hXpos]
        norm_num
      have h2 : (X : ℝ) ^ (31 / 48 : ℝ) / ((2 : ℝ) * (X : ℝ) ^ (61 / 96 : ℝ)) =
          (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 96 : ℝ) := by
        calc (X : ℝ) ^ (31 / 48 : ℝ) / ((2 : ℝ) * (X : ℝ) ^ (61 / 96 : ℝ))
            = (1 / 2 : ℝ) * ((X : ℝ) ^ (31 / 48 : ℝ) / (X : ℝ) ^ (61 / 96 : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 96 : ℝ) := by rw [hsub]
      linarith [hstep1.trans hstep2]
    have hser_le : series n ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 96 : ℝ) := by
      have hsplit : (X : ℝ) ^ (1 / 96 : ℝ) = (X : ℝ) ^ (1 / 384 : ℝ) * (X : ℝ) ^ (1 / 128 : ℝ) := by
        rw [← Real.rpow_add hXpos]
        norm_num
      have hdom_mul : (1 / 2 : ℝ) * B₁ * (X : ℝ) ^ (1 / 128 : ℝ) ≤
          (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 384 : ℝ) * (X : ℝ) ^ (1 / 128 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      calc series n
          ≤ (1 / 2 : ℝ) * B₁ * (X : ℝ) ^ (1 / 128 : ℝ) := hser_K₁ n
        _ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 384 : ℝ) * (X : ℝ) ^ (1 / 128 : ℝ) := hdom_mul
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 96 : ℝ) := by rw [mul_assoc, ← hsplit]
    have hdef0 : deficit n = 0 := max_eq_left (by linarith)
    simp [hdef0]
  have hpoint_cap : ∀ n : ℕ, deficit n ^ 2 ≤ ((729 / 4 : ℝ) * K₂ ^ 4) * (X : ℝ) ^ (δ₀ / 2) := by
    intro n
    have hscale_pos' : 0 < scale := hscale_pos
    have hnonneg_div : 0 ≤ (count n : ℝ) / scale := div_nonneg (Nat.cast_nonneg _) hscale_pos'.le
    have h1n : series n ≤ (27 / 2 : ℝ) * ((L : ℝ) + 1) ^ 2 := h₁ L n
    have hdef_le : deficit n ≤ (27 / 2 : ℝ) * ((L : ℝ) + 1) ^ 2 := by
      change max 0 (series n - (count n : ℝ) / scale) ≤ (27 / 2 : ℝ) * ((L : ℝ) + 1) ^ 2
      apply max_le (by positivity)
      linarith [h1n, hnonneg_div]
    have hdef_nn : 0 ≤ deficit n := le_max_left 0 _
    have hL_bound := hL₂ X hX2
    have hpow4 : ((L : ℝ) + 1) ^ 4 ≤ (K₂ * (X : ℝ) ^ (δ₀ / 8)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hL_bound 4
    have hexp4 : ((X : ℝ) ^ (δ₀ / 8)) ^ 4 = (X : ℝ) ^ (δ₀ / 2) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hXpos.le]
      ring_nf
    calc deficit n ^ 2
        ≤ ((27 / 2 : ℝ) * ((L : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ hdef_nn hdef_le 2
      _ = (729 / 4 : ℝ) * ((L : ℝ) + 1) ^ 4 := by ring
      _ ≤ (729 / 4 : ℝ) * (K₂ * (X : ℝ) ^ (δ₀ / 8)) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (by norm_num)
      _ = ((729 / 4 : ℝ) * K₂ ^ 4) * ((X : ℝ) ^ (δ₀ / 8)) ^ 4 := by ring
      _ = ((729 / 4 : ℝ) * K₂ ^ 4) * (X : ℝ) ^ (δ₀ / 2) := by rw [hexp4]
  let bad : Finset ℕ := {n ∈ targets | (count n : ℝ) < (X : ℝ) ^ (31 / 48 : ℝ)}
  have hsum_eq : ∑ n ∈ targets, deficit n ^ 2 = ∑ n ∈ bad, deficit n ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ targets)
    intro n hnt hnbad
    have hge : (X : ℝ) ^ (31 / 48 : ℝ) ≤ (count n : ℝ) := by
      by_contra hlt
      exact hnbad (Finset.mem_filter.mpr ⟨hnt, not_le.mp hlt⟩)
    exact hvanish n hge
  rw [hsum_eq]
  have hbad_card : (bad.card : ℝ) ≤ C₀ * (X : ℝ) ^ (1 - δ₀) := hT₀ X hXT₀
  calc ∑ n ∈ bad, deficit n ^ 2
      ≤ ∑ _n ∈ bad, ((729 / 4 : ℝ) * K₂ ^ 4) * (X : ℝ) ^ (δ₀ / 2) :=
        Finset.sum_le_sum (fun n _ => hpoint_cap n)
    _ = (bad.card : ℝ) * (((729 / 4 : ℝ) * K₂ ^ 4) * (X : ℝ) ^ (δ₀ / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C₀ * (X : ℝ) ^ (1 - δ₀)) * (((729 / 4 : ℝ) * K₂ ^ 4) * (X : ℝ) ^ (δ₀ / 2)) :=
        mul_le_mul_of_nonneg_right hbad_card (by positivity)
    _ = (C₀ * ((729 / 4 : ℝ) * K₂ ^ 4)) * ((X : ℝ) ^ (1 - δ₀) * (X : ℝ) ^ (δ₀ / 2)) := by ring
    _ = (C₀ * ((729 / 4 : ℝ) * K₂ ^ 4)) * (X : ℝ) ^ (1 - δ₀ / 2) := by
        rw [← Real.rpow_add hXpos]
        ring_nf
