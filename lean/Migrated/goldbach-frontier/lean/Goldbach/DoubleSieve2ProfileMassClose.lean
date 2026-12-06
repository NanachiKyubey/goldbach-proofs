import Goldbach.DoubleSieve2ProfileMassCells

/-! # Double sieve 2 · A2m: telescoping over the trapezoid window and the closing argument

`Σ κ · dsRw(n) (F n - F (n-1)) ≤ κ (F B - F A)` for a monotone `F`, with
`A = ⌊x/4 - x/1024⌋`, `B = ⌈x/2 + x/1024⌉` (`rho_sum_gen`); and from
`S X ≤ (B - A)(M + E/log x)` the statement `S X ≤ ((129/128) M + η) x/4` for large `X`
(`close_gen`). -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds2Am

/-- The ends of the window. -/
def Aw (X : ℕ) : ℝ := ((⌊x X / 4 - x X / 1024⌋₊ : ℕ) : ℝ)
def Bw (X : ℕ) : ℝ := ((⌈x X / 2 + x X / 1024⌉₊ : ℕ) : ℝ)

lemma telescope (F : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (F n - F ((n : ℝ) - 1)) = F b - F a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih]
    have : ((b + 1 : ℕ) : ℝ) - 1 = (b : ℝ) := by push_cast; ring
    rw [this]
    ring

lemma AB_facts {X : ℕ} (hx100 : 100 ≤ x X) :
    0 < Aw X ∧ Aw X ≤ Bw X ∧ x X ≤ 5 * Aw X ∧ Aw X ≤ x X ∧ Bw X ≤ 3 * Aw X ∧
      Bw X - Aw X ≤ 129 / 128 * (x X / 4) + 2 := by
  have hA1 : x X / 4 - x X / 1024 - 1 < Aw X := Nat.sub_one_lt_floor _
  have hA2 : Aw X ≤ x X / 4 - x X / 1024 := Nat.floor_le (by linarith)
  have hB1 : x X / 2 + x X / 1024 ≤ Bw X := Nat.le_ceil _
  have hB2 : Bw X < x X / 2 + x X / 1024 + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Telescoping over the trapezoid window. -/
lemma rho_sum_gen {X : ℕ} (hX : 16 ≤ X) {F : ℝ → ℝ} (hF : Monotone F) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∑ n ∈ Finset.Icc 1 (Y X), κ * dsRw X n * (F n - F ((n : ℝ) - 1)) ≤
      κ * (F (Bw X) - F (Aw X)) := by
  have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  unfold Aw Bw
  set a := ⌊x X / 4 - x X / 1024⌋₊ with ha
  set b := ⌈x X / 2 + x X / 1024⌉₊ with hb
  have haR : (a : ℝ) ≤ x X / 4 - x X / 1024 := Nat.floor_le (by linarith)
  have hbR : x X / 2 + x X / 1024 ≤ b := Nat.le_ceil _
  have hbR' : (b : ℝ) < x X / 2 + x X / 1024 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hsub : Finset.Ioc a b ⊆ Finset.Icc 1 (Y X) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have : (n : ℝ) ≤ 2 * x X := by
      have : (n : ℝ) ≤ b := by exact_mod_cast h2
      linarith
    unfold Y
    have : (n : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by push_cast; unfold x at this; linarith
    exact_mod_cast this
  have hpt : ∀ n ∈ Finset.Icc 1 (Y X), κ * dsRw X n * (F n - F ((n : ℝ) - 1)) ≤ κ *
      (if n ∈ Finset.Ioc a b then F n - F ((n : ℝ) - 1) else 0) := by
    intro n _
    have hΔ : 0 ≤ F n - F ((n : ℝ) - 1) := sub_nonneg.mpr (hF (by linarith))
    have w0 := DsM1.dsRw_nonneg X n
    have w1 := DsM1.dsRw_le_one X n
    by_cases hw : dsRw X n = 0
    · rw [hw, mul_zero, zero_mul]
      split_ifs <;> positivity
    · obtain ⟨h1, h2⟩ := DsM1.dsRw_support (by omega) hw
      have hin : n ∈ Finset.Ioc a b := by
        refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
        · have : (a : ℝ) < n := by linarith
          exact_mod_cast this
        · have : (n : ℝ) ≤ b := by linarith
          exact_mod_cast this
      rw [if_pos hin]
      calc κ * dsRw X n * (F n - F ((n : ℝ) - 1)) ≤ κ * 1 * (F n - F ((n : ℝ) - 1)) := by gcongr
        _ = _ := by ring
  calc ∑ n ∈ Finset.Icc 1 (Y X), κ * dsRw X n * (F n - F ((n : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Icc 1 (Y X), κ *
        (if n ∈ Finset.Ioc a b then F n - F ((n : ℝ) - 1) else 0) := Finset.sum_le_sum hpt
    _ = κ * ∑ n ∈ Finset.Ioc a b, (F n - F ((n : ℝ) - 1)) := by
        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    _ = _ := by rw [telescope F hab]

/-- The closing argument. -/
theorem close_gen {M E : ℝ} (hM : 0 ≤ M) (hE : 0 < E) (S : ℕ → ℝ)
    (hS : ∀ X : ℕ, 100 ≤ X → S X ≤ (Bw X - Aw X) * (M + E / Real.log (x X))) {η : ℝ}
    (hη : 0 < η) : sr2Eventually fun X => S X ≤ (129 / 128 * M + η) * (x X / 4) := by
  set K1 : ℝ := 2 * (129 / 128) * E / η with hK1
  have hK1pos : 0 < K1 := by positivity
  set N0 : ℕ := ⌈Real.exp 1⌉₊
  set N1 : ℕ := ⌈Real.exp K1⌉₊
  set N2 : ℕ := ⌈16 * (M + E) / η⌉₊
  refine ⟨max 100 (max N0 (max N1 N2)), le_trans (by norm_num) (le_max_left _ _),
    fun X hX => ?_⟩
  have hX100 : 100 ≤ X := (le_max_left _ _).trans hX
  have hXN0 : N0 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXN1 : N1 ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXN2 : N2 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hx100 : (100 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX100
  have hx : 1 < x X := by linarith
  have hx0 : 0 < x X := by linarith
  have hl := Real.log_pos hx
  set ℓ := Real.log (x X) with hℓ
  have hlogge : ∀ (K : ℝ) (N : ℕ), N = ⌈Real.exp K⌉₊ → N ≤ X → K ≤ ℓ := by
    intro K N hN hNX
    have : Real.exp K ≤ x X := by
      have h1 : Real.exp K ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
      have h2 : (N : ℝ) ≤ x X := by unfold x; exact_mod_cast hNX
      linarith
    have := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at this
  have hℓ1 : 1 ≤ ℓ := hlogge 1 N0 rfl hXN0
  have hℓK : K1 ≤ ℓ := hlogge K1 N1 rfl hXN1
  have hxN2 : 16 * (M + E) / η ≤ x X := by
    have h1 : 16 * (M + E) / η ≤ (N2 : ℝ) := Nat.le_ceil _
    have h2 : (N2 : ℝ) ≤ x X := by unfold x; exact_mod_cast hXN2
    linarith
  obtain ⟨hApos, hAB, -, -, -, hBA⟩ := AB_facts hx100
  have hcore := hS X hX100
  rw [← hℓ] at hcore
  have hEl : E / ℓ ≤ η / (2 * (129 / 128)) := by
    rw [div_le_div_iff₀ hl (by positivity)]
    have : E * (2 * (129 / 128)) = K1 * η := by rw [hK1]; field_simp
    nlinarith
  have hEl1 : E / ℓ ≤ E := div_le_self hE.le hℓ1
  have hEl0 : 0 ≤ E / ℓ := by positivity
  have h2 : 2 * (M + E / ℓ) ≤ η / 2 * (x X / 4) := by
    have : 16 * (M + E) ≤ η * x X := by
      rw [div_le_iff₀ hη] at hxN2; linarith
    have e : η / 2 * (x X / 4) = (η * x X) / 8 := by ring
    rw [e]
    calc 2 * (M + E / ℓ) ≤ 2 * (M + E) := by
          have := hEl1; nlinarith
      _ = 16 * (M + E) / 8 := by ring
      _ ≤ η * x X / 8 := div_le_div_of_nonneg_right this (by norm_num)
  calc S X ≤ (Bw X - Aw X) * (M + E / ℓ) := hcore
    _ ≤ (129 / 128 * (x X / 4) + 2) * (M + E / ℓ) :=
        mul_le_mul_of_nonneg_right hBA (by positivity)
    _ = 129 / 128 * M * (x X / 4) + 129 / 128 * (x X / 4) * (E / ℓ) +
          2 * (M + E / ℓ) := by ring
    _ ≤ 129 / 128 * M * (x X / 4) + 129 / 128 * (x X / 4) * (η / (2 * (129 / 128))) +
          η / 2 * (x X / 4) := by gcongr
    _ = (129 / 128 * M + η) * (x X / 4) := by field_simp; ring

end Ds2Am

end

end Goldbach
