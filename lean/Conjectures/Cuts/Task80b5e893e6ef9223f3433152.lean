import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

private lemma half_dist (a b : ℝ) : |(a + b) / 2 - a| = |a - b| / 2 := by
  have e : (a + b) / 2 - a = (b - a) / 2 := by ring
  rw [e, abs_div, abs_sub_comm, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma half_dist' (a b : ℝ) : |(a + b) / 2 - b| = |a - b| / 2 := by
  have e : (a + b) / 2 - b = (a - b) / 2 := by ring
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma floor_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have hlo_a : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  have hlo_b : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb
  have hhi_a : a < (⌊a⌋₊ : ℝ) + 1 := by simpa using Nat.lt_floor_add_one a
  have hhi_b : b < (⌊b⌋₊ : ℝ) + 1 := by simpa using Nat.lt_floor_add_one b
  rw [h] at hlo_a hhi_a
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem Conjectures.Cuts.Task80b5e893e6ef9223f3433152 : (∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x4 x5 = (0 : ℝ)) → (∀ (x6 : Fin (17 : ℕ)), x3 x6 ≥ |x4 x6|) → (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * x1 x7 ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x7) ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * x2 x7 ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x7)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x3 x8 * (x11 - x1 x8) + x4 x8 * (x12 - x2 x8)| < (1 / 2 : ℝ) ∧ |-x4 x8 * (x11 - x1 x8) + x3 x8 * (x12 - x2 x8)| < (1 / 2 : ℝ) → ¬(|x3 x9 * (x11 - x1 x9) + x4 x9 * (x12 - x2 x9)| < (1 / 2 : ℝ) ∧ |-x4 x9 * (x11 - x1 x9) + x3 x9 * (x12 - x2 x9)| < (1 / 2 : ℝ))) → False) := by
  intro x1 x2 x3 x4 hzero hge hbox hsep
  have hx3 : ∀ i, x3 i = 1 := by
    intro i
    have hz : x4 i = 0 := hzero i
    have hn : x3 i ^ 2 + x4 i ^ 2 = 1 := (hbox i).1
    have hnn : 0 ≤ x3 i := by
      have hg := hge i
      rw [hz] at hg
      simpa using hg
    have hsq : x3 i ^ 2 = 1 := by
      rw [hz] at hn
      linarith
    have hfac : (x3 i - 1) * (x3 i + 1) = 0 := by nlinarith [hsq]
    have hp1 : 0 < x3 i + 1 := by linarith [hnn]
    have hsub : x3 i - 1 = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · linarith
    linarith
  have hbx : ∀ i, (1 / 2 : ℝ) ≤ x1 i ∧ x1 i ≤ (467553 / 100000 : ℝ) - 1 / 2 := by
    intro i
    have h := hbox i
    have hw : |x3 i| + |x4 i| = 1 := by rw [hx3 i, hzero i]; simp
    rw [hw] at h
    exact ⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩
  have hby : ∀ i, (1 / 2 : ℝ) ≤ x2 i ∧ x2 i ≤ (467553 / 100000 : ℝ) - 1 / 2 := by
    intro i
    have h := hbox i
    have hw : |x3 i| + |x4 i| = 1 := by rw [hx3 i, hzero i]; simp
    rw [hw] at h
    exact ⟨by linarith [h.2.2.2.1], by linarith [h.2.2.2.2]⟩
  have hdisj : ∀ i j, i ≠ j → |x1 i - x1 j| ≥ 1 ∨ |x2 i - x2 j| ≥ 1 := by
    intro i j hij
    by_contra hc
    simp only [not_or, not_le] at hc
    obtain ⟨hdx, hdy⟩ := hc
    have hi : |x3 i * ((x1 i + x1 j) / 2 - x1 i) + x4 i * ((x2 i + x2 j) / 2 - x2 i)| < 1 / 2 ∧
        |-x4 i * ((x1 i + x1 j) / 2 - x1 i) + x3 i * ((x2 i + x2 j) / 2 - x2 i)| < 1 / 2 := by
      have e1 : x3 i * ((x1 i + x1 j) / 2 - x1 i) + x4 i * ((x2 i + x2 j) / 2 - x2 i)
          = ((x1 i + x1 j) / 2 - x1 i) := by rw [hx3 i, hzero i]; ring
      have e2 : -x4 i * ((x1 i + x1 j) / 2 - x1 i) + x3 i * ((x2 i + x2 j) / 2 - x2 i)
          = ((x2 i + x2 j) / 2 - x2 i) := by rw [hx3 i, hzero i]; ring
      rw [e1, e2]
      constructor
      · rw [half_dist]
        linarith
      · rw [half_dist]
        linarith
    have hj : |x3 j * ((x1 i + x1 j) / 2 - x1 j) + x4 j * ((x2 i + x2 j) / 2 - x2 j)| < 1 / 2 ∧
        |-x4 j * ((x1 i + x1 j) / 2 - x1 j) + x3 j * ((x2 i + x2 j) / 2 - x2 j)| < 1 / 2 := by
      have f1 : x3 j * ((x1 i + x1 j) / 2 - x1 j) + x4 j * ((x2 i + x2 j) / 2 - x2 j)
          = ((x1 i + x1 j) / 2 - x1 j) := by rw [hx3 j, hzero j]; ring
      have f2 : -x4 j * ((x1 i + x1 j) / 2 - x1 j) + x3 j * ((x2 i + x2 j) / 2 - x2 j)
          = ((x2 i + x2 j) / 2 - x2 j) := by rw [hx3 j, hzero j]; ring
      rw [f1, f2]
      constructor
      · rw [half_dist']
        linarith
      · rw [half_dist']
        linarith
    exact hsep i j hij _ _ hi hj
  let kx : Fin 17 → Fin 4 := fun i =>
    ⟨⌊x1 i - 1 / 2⌋₊, by
      have hu : (0 : ℝ) ≤ x1 i - 1 / 2 := by linarith [(hbx i).1]
      have hl : x1 i - 1 / 2 < 4 := by
        have h2 := (hbx i).2
        have e : (467553 / 100000 : ℝ) - 1 < 4 := by norm_num
        linarith
      by_contra hc
      simp only [not_lt] at hc
      have hle := (Nat.le_floor_iff hu).mp hc
      linarith⟩
  let ky : Fin 17 → Fin 4 := fun i =>
    ⟨⌊x2 i - 1 / 2⌋₊, by
      have hu : (0 : ℝ) ≤ x2 i - 1 / 2 := by linarith [(hby i).1]
      have hl : x2 i - 1 / 2 < 4 := by
        have h2 := (hby i).2
        have e : (467553 / 100000 : ℝ) - 1 < 4 := by norm_num
        linarith
      by_contra hc
      simp only [not_lt] at hc
      have hle := (Nat.le_floor_iff hu).mp hc
      linarith⟩
  let F : Fin 17 → Fin 4 × Fin 4 := fun i => (kx i, ky i)
  have hinj : Function.Injective F := by
    intro i j heq
    by_contra hij
    have hfst : kx i = kx j := congrArg Prod.fst heq
    have hsnd : ky i = ky j := congrArg Prod.snd heq
    have hxk : ⌊x1 i - 1 / 2⌋₊ = ⌊x1 j - 1 / 2⌋₊ := by
      simpa [kx] using congrArg Fin.val hfst
    have hyk : ⌊x2 i - 1 / 2⌋₊ = ⌊x2 j - 1 / 2⌋₊ := by
      simpa [ky] using congrArg Fin.val hsnd
    have hdx' : |(x1 i - 1 / 2) - (x1 j - 1 / 2)| < 1 :=
      floor_diff (a := x1 i - 1 / 2) (b := x1 j - 1 / 2)
        (by linarith [(hbx i).1]) (by linarith [(hbx j).1]) hxk
    have hdx : |x1 i - x1 j| < 1 := by
      rw [show x1 i - x1 j = (x1 i - 1 / 2) - (x1 j - 1 / 2) by ring]
      exact hdx'
    have hdy' : |(x2 i - 1 / 2) - (x2 j - 1 / 2)| < 1 :=
      floor_diff (a := x2 i - 1 / 2) (b := x2 j - 1 / 2)
        (by linarith [(hby i).1]) (by linarith [(hby j).1]) hyk
    have hdy : |x2 i - x2 j| < 1 := by
      rw [show x2 i - x2 j = (x2 i - 1 / 2) - (x2 j - 1 / 2) by ring]
      exact hdy'
    have hsd := hdisj i j hij
    rcases hsd with h | h
    · linarith
    · linarith
  have hcard : Fintype.card (Fin 17) ≤ Fintype.card (Fin 4 × Fin 4) :=
    Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  omega
