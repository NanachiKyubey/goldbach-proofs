import Goldbach.DoubleSieve3GapAuxModel

/-! # Double sieve 3, module G2: the profile convolution (step c)

Parametrized copy of `DoubleSieveGapAuxProfile` (`ds3Rho = ds3Rho2 + ds3Rho5` enters only through
`ds3_rho_regular`).

`J(n) = Σ_j ρ(j) W⁺(n - j) ≤ MT(τ⁺) Σ_j ρ(j) + η x`. The block means of `ds3_marked_mean` on `N`
equal subintervals of `(X/2, X]` and the positivity of `W⁺` give uniformly small prefix sums of
`W⁺ - MT` (Corollary M1′ in two-sided form); Abel summation against `k ↦ ρ(n - k)` (bounded, of
bounded variation by `ds3_rho_regular`) and `MT ≥ 0` finish. -/

namespace Goldbach

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace DoubleSieve3Gap

lemma sum_Ioc_sub_const (w : ℕ → ℝ) (c : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, (w k - c) = ∑ k ∈ Ioc a b, w k - ((b : ℝ) - a) * c := by
  rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hab]

/-- Uniform prefix sums from block means of a nonnegative sequence. -/
lemma uniform_partial (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ℕ → ℕ) (N : ℕ) (MT η₁ ℓ : ℝ)
    (hMT : 0 ≤ MT) (hη₁ : 0 ≤ η₁) (hℓ : 0 ≤ ℓ)
    (hmono : ∀ i < N, a i ≤ a (i + 1))
    (hlen : ∀ i < N, |((a (i + 1) : ℝ) - a i) - ℓ| ≤ 1)
    (hblock : ∀ i < N, |∑ k ∈ Ioc (a i) (a (i + 1)), w k - MT * ℓ| ≤ η₁ * ℓ) :
    ∀ y, a 0 ≤ y → y ≤ a N → |∑ k ∈ Ioc (a 0) y, (w k - MT)| ≤
      N * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) := by
  let G (y : ℕ) : ℝ := ∑ k ∈ Ioc (a 0) y, (w k - MT)
  have hbase : ∀ m ≤ N, a 0 ≤ a m := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hmono m (by omega))
  -- the values at the block ends
  have hends : ∀ m ≤ N, |G (a m)| ≤ m * (η₁ * ℓ + MT) := by
    intro m
    induction m with
    | zero => intro _; simp [G]
    | succ m ih =>
      intro hm
      have hm' : m < N := by omega
      have hsplit : G (a (m + 1)) = G (a m) + ∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT) := by
        simp only [G]
        rw [← sum_Ioc_consecutive _ (hbase m hm'.le) (hmono m hm')]
      have hblk : |∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT)| ≤ η₁ * ℓ + MT := by
        rw [sum_Ioc_sub_const w MT (hmono m hm')]
        have h1 := hblock m hm'
        have h2 := hlen m hm'
        have h3 : |(((a (m + 1) : ℝ) - a m) - ℓ) * MT| ≤ MT := by
          rw [abs_mul, abs_of_nonneg hMT]
          exact (mul_le_mul_of_nonneg_right h2 hMT).trans_eq (one_mul _)
        calc
          _ = |(∑ k ∈ Ioc (a m) (a (m + 1)), w k - MT * ℓ) -
                (((a (m + 1) : ℝ) - a m) - ℓ) * MT| := by ring_nf
          _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h3)
      rw [hsplit]
      push_cast
      calc
        _ ≤ |G (a m)| + |∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT)| := abs_add_le _ _
        _ ≤ m * (η₁ * ℓ + MT) + (η₁ * ℓ + MT) := add_le_add (ih (by omega)) hblk
        _ = _ := by ring
  have hB0 : 0 ≤ (N : ℝ) * (η₁ * ℓ + MT) := by positivity
  intro y hy0 hyN
  -- induction over the block containing `y`
  have key : ∀ m ≤ N, ∀ y, a 0 ≤ y → y ≤ a m → |G y| ≤
      N * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) := by
    intro m
    induction m with
    | zero =>
      intro _ y h1 h2
      have : y = a 0 := le_antisymm h2 h1
      subst this
      simp only [G, Ioc_self, sum_empty, abs_zero]
      positivity
    | succ m ih =>
      intro hm y h1 h2
      by_cases hy : y ≤ a m
      · exact ih (by omega) y h1 hy
      · have hm' : m < N := by omega
        have hy' : a m ≤ y := by omega
        have hsplit : G y = G (a m) + ∑ k ∈ Ioc (a m) y, (w k - MT) := by
          simp only [G]
          rw [← sum_Ioc_consecutive _ (hbase m hm'.le) hy']
        have hS0 : 0 ≤ ∑ k ∈ Ioc (a m) y, w k := sum_nonneg fun k _ => hw k
        have hS1 : ∑ k ∈ Ioc (a m) y, w k ≤ ∑ k ∈ Ioc (a m) (a (m + 1)), w k :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h2) (fun k _ _ => hw k)
        have hblk := abs_le.mp (hblock m hm')
        have hlen' := abs_le.mp (hlen m hm')
        have hyc : ((y : ℝ) - a m) ≤ ((a (m + 1) : ℝ) - a m) := by
          have : (y : ℝ) ≤ a (m + 1) := by exact_mod_cast h2
          linarith
        have hyc0 : 0 ≤ ((y : ℝ) - a m) := by
          have : (a m : ℝ) ≤ y := by exact_mod_cast hy'
          linarith
        have hloc : |∑ k ∈ Ioc (a m) y, (w k - MT)| ≤ (MT + η₁) * ℓ + MT * (ℓ + 1) := by
          rw [sum_Ioc_sub_const w MT hy', abs_le]
          constructor
          · have hyc2 : (y : ℝ) - a m ≤ ℓ + 1 := by linarith [hlen'.2]
            nlinarith [mul_le_mul_of_nonneg_left hyc2 hMT]
          · nlinarith [mul_nonneg hyc0 hMT]
        have hGm := hends m hm'.le
        have hGm' : |G (a m)| ≤ N * (η₁ * ℓ + MT) :=
          hGm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm'.le) (by positivity))
        rw [hsplit]
        calc
          _ ≤ |G (a m)| + |∑ k ∈ Ioc (a m) y, (w k - MT)| := abs_add_le _ _
          _ ≤ _ := by linarith
  exact key N le_rfl y hy0 hyN

lemma floor_half (X : ℕ) : ⌊(1 / 2 : ℝ) * (X : ℝ)⌋₊ = X / 2 := by
  rw [show (1 / 2 : ℝ) * (X : ℝ) = (X : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_div_eq_div]

lemma floor_diff (u v : ℝ) (hv : 0 ≤ v) (huv : v ≤ u) :
    |(((⌊u⌋₊ : ℕ) : ℝ) - ((⌊v⌋₊ : ℕ) : ℝ)) - (u - v)| ≤ 1 := by
  have h1 := Nat.floor_le (hv.trans huv)
  have h2 := Nat.lt_floor_add_one u
  have h3 := Nat.floor_le hv
  have h4 := Nat.lt_floor_add_one v
  rw [abs_le]
  constructor <;> linarith

end DoubleSieve3Gap

open DoubleSieve3Gap

theorem ds3_profile_convolution_of (hMean : ds3_marked_mean) (hRho : ds3_rho_regular) :
    ds3_profile_convolution := by
  intro H τm τp hτm hτp hSigns η hη
  obtain ⟨C, hC, hRhoAt⟩ := hRho
  obtain ⟨Xρ, hXρ, hρ⟩ := hRhoAt τm hτm
  obtain ⟨Xs, _, hsign⟩ := hSigns
  set MT := ds3Limit τp with hMTdef
  -- the limit of a nonnegative mean is nonnegative
  have hMT : 0 ≤ MT := by
    have hT := hMean H τp hτp true (1 / 2) 1 (by simp) (by norm_num) (by simp)
    refine ge_of_tendsto hT (eventually_atTop.2 ⟨Xs, fun X hX => ?_⟩)
    apply div_nonneg _ (by unfold x; positivity)
    exact sum_nonneg fun k _ => (hsign X hX k).2.1
  set η' := η / (2 * C) with hη'def
  have hη' : 0 < η' := by positivity
  set η₁ := η' / 4 with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  set N : ℕ := ⌈4 * MT / η'⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hMTN : MT ≤ N * η' / 4 := by
    have h1 : 4 * MT / η' ≤ N := by
      rw [hNdef]; push_cast; linarith [Nat.le_ceil (4 * MT / η')]
    rw [div_le_iff₀ hη'] at h1
    linarith
  let β : ℕ → ℝ := fun i => 1 / 2 + (i : ℝ) / (2 * N)
  have hβstep : ∀ i : ℕ, β (i + 1) - β i = 1 / (2 * N) := by
    intro i
    simp only [β]
    field_simp
    push_cast
    ring
  have hβ0 : 0 ≤ β 0 := by simp only [β]; positivity
  have hblocks : ∀ᶠ X : ℕ in atTop, ∀ i : Fin N,
      |dsMassIv (ds3W τp true) X ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊ /
          ((β (i + 1) - β i) * x X) - MT| < η₁ := by
    rw [eventually_all]
    intro i
    have hi : (i : ℕ) + 1 ≤ N := i.isLt
    have hlo : (if true = true then (1 / 2 : ℝ) else 1 / 4) ≤ β i := by
      simp only [if_true, β]
      have : (0 : ℝ) ≤ (i : ℝ) / (2 * N) := by positivity
      linarith
    have hlt : β i < β (i + 1) := by
      have := hβstep i
      have : (0 : ℝ) < 1 / (2 * N) := by positivity
      linarith
    have hhi : β (i + 1) ≤ (if true = true then (1 : ℝ) else 1 / 2) := by
      simp only [if_true, β]
      have hc : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      have : ((i + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hT := hMean H τp hτp true (β i) (β (i + 1)) hlo hlt hhi
    exact (Metric.tendsto_nhds.mp hT η₁ hη₁).mono fun X hX => by
      rwa [Real.dist_eq] at hX
  obtain ⟨Xb, hXb⟩ := eventually_atTop.1 hblocks
  let Xg : ℕ := ⌈2 * ((N : ℝ) + 1) * MT / η'⌉₊
  refine ⟨max Xρ (max Xs (max Xb Xg)), hXρ.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨_, hn2X⟩, -, -, hnlo, _⟩ := target_mem hn
  obtain ⟨hρpt, hvar⟩ := hρ X (by omega)
  have hρabs : ∀ j, |ds3Rho τm X j| ≤ C := fun j =>
    abs_le.mpr ⟨by linarith [(hρpt j).1], (hρpt j).2.1⟩
  have hsupp : ∀ k, k ∉ dsIv true X → ds3W τp true X k = 0 := fun k hk =>
    (hsign X (by omega) k).1 hk
  have hw : ∀ k, 0 ≤ ds3W τp true X k := fun k => (hsign X (by omega) k).2.1
  -- block ends and lengths
  let a : ℕ → ℕ := fun i => ⌊β i * x X⌋₊
  let ℓ : ℝ := x X / (2 * N)
  have hℓ : 0 ≤ ℓ := by positivity
  have hstepx : ∀ i : ℕ, (β (i + 1) - β i) * x X = ℓ := by
    intro i; rw [hβstep]; simp only [ℓ]; ring
  have ha0 : a 0 = X / 2 := by
    simp only [a, β, Nat.cast_zero, zero_div, add_zero]
    exact floor_half X
  have haN : a N = X := by
    simp only [a, β]
    rw [show (1 / 2 + (N : ℝ) / (2 * N)) * x X = (X : ℝ) by
      unfold x; field_simp; ring]
    exact Nat.floor_natCast X
  have hmono : ∀ i < N, a i ≤ a (i + 1) := by
    intro i _
    apply Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_right _ hx.le
    have := hβstep i
    have : (0 : ℝ) < 1 / (2 * N) := by positivity
    linarith
  have hβnn : ∀ i : ℕ, 0 ≤ β i * x X := by
    intro i; simp only [β]; positivity
  have hlen : ∀ i < N, |((a (i + 1) : ℝ) - a i) - ℓ| ≤ 1 := by
    intro i _
    rw [← hstepx i, sub_mul]
    refine floor_diff _ _ (hβnn i) ?_
    apply mul_le_mul_of_nonneg_right _ hx.le
    have := hβstep i
    have : (0 : ℝ) < 1 / (2 * N) := by positivity
    linarith
  have hblock : ∀ i < N, |∑ k ∈ Ioc (a i) (a (i + 1)), ds3W τp true X k - MT * ℓ| ≤ η₁ * ℓ := by
    intro i hi
    have h := hXb X (by omega) ⟨i, hi⟩
    simp only at h
    rw [hstepx i] at h
    have hℓpos : 0 < ℓ := by positivity
    have : ∑ k ∈ Ioc (a i) (a (i + 1)), ds3W τp true X k - MT * ℓ =
        (dsMassIv (ds3W τp true) X ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊ / ℓ - MT) * ℓ := by
      simp only [dsMassIv, a]
      field_simp
    rw [this, abs_mul, abs_of_pos hℓpos]
    exact mul_le_mul_of_nonneg_right h.le hℓ
  have hunif := uniform_partial (ds3W τp true X) hw a N MT η₁ ℓ hMT hη₁.le hℓ hmono hlen hblock
  -- the uniform bound is at most `η' x`
  have hXg : 2 * ((N : ℝ) + 1) * MT / η' ≤ x X := by
    exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast (show Xg ≤ X by omega) : ((Xg : ℕ) : ℝ) ≤ (X : ℝ))
  have hNℓ : (N : ℝ) * ℓ = x X / 2 := by simp only [ℓ]; field_simp
  have hℓle : ℓ ≤ x X / 2 := by
    simp only [ℓ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith
  have hbound : (N : ℝ) * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) ≤ η' * x X := by
    have h1 : ((N : ℝ) + 1) * MT ≤ η' * x X / 2 := by
      rw [div_le_iff₀ hη'] at hXg
      linarith
    have h2 : MT * ℓ ≤ η' * x X / 8 := by
      have : MT * ℓ = MT / N * (x X / 2) := by simp only [ℓ]; field_simp
      rw [this]
      have : MT / N ≤ η' / 4 := by rw [div_le_iff₀ hNpos]; linarith
      nlinarith
    have h3 : η₁ * ℓ ≤ η₁ * (x X / 2) := mul_le_mul_of_nonneg_left hℓle hη₁.le
    have h4 : (N : ℝ) * (η₁ * ℓ) = η₁ * (x X / 2) := by rw [← mul_assoc, mul_comm (N : ℝ),
      mul_assoc, hNℓ]
    nlinarith
  have hB : ∀ y, X / 2 ≤ y → y ≤ X →
      |∑ k ∈ Ioc (X / 2) y, (ds3W τp true X k - MT)| ≤ η' * x X := by
    intro y h1 h2
    have := hunif y (by rw [ha0]; exact h1) (by rw [haN]; exact h2)
    rw [ha0] at this
    exact this.trans hbound
  have habel := abel_profile_real (fun k => ds3W τp true X k - MT) (ds3Rho τm X) hnlo hn2X
    hB hρabs hvar
  have hJ := sum_plus_real hnlo hn2X hsupp (ds3Rho τm X)
  -- the shifted profile mass is part of the total mass
  have hshift : ∑ k ∈ Ioc (X / 2) X, ds3Rho τm X (n - k) ≤ ∑ j ∈ Icc 1 (Y X), ds3Rho τm X j := by
    have hinj : Set.InjOn (fun k => n - k) (Ioc (X / 2) X : Set ℕ) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, mem_Ioc] at hu hv
      simp only at huv
      omega
    rw [← sum_image (f := ds3Rho τm X) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => (hρpt j).1)
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  have hsplit : ∑ k ∈ Ioc (X / 2) X, ds3Rho τm X (n - k) * ds3W τp true X k =
      ∑ k ∈ Ioc (X / 2) X, (ds3W τp true X k - MT) * ds3Rho τm X (n - k) +
        MT * ∑ k ∈ Ioc (X / 2) X, ds3Rho τm X (n - k) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hηx : η' * x X * (2 * C) = η * x X := by
    simp only [η']; field_simp
  rw [hJ, hsplit]
  have h1 := (abs_le.mp habel).2
  have h2 := mul_le_mul_of_nonneg_left hshift hMT
  linarith

end
end Goldbach
