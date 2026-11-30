import Mathlib

open Finset

private lemma layer_mass (n j : ℕ) (hj : j ≤ n) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : (n : ℝ) * p = j) :
    1 ≤ ((n : ℝ) + 1) * (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) := by
  let w (i : ℕ) : ℝ := p ^ i * (1 - p) ^ (n - i) * n.choose i
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have hw (i : ℕ) : 0 ≤ w i := by
    dsimp [w]
    positivity
  have step (i : ℕ) (hi : i < n) :
      w i * (((n : ℝ) - i) * p) = w (i + 1) * (((i : ℝ) + 1) * (1 - p)) := by
    have hc : (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
        (n.choose i : ℝ) * ((n : ℝ) - i) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le] using
        congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n i)
    have hpow : (1 - p) ^ (n - i) = (1 - p) ^ (n - (i + 1)) * (1 - p) := by
      rw [← pow_succ]
      congr 1
      omega
    dsimp only [w]
    rw [pow_succ p, hpow]
    linear_combination -(p ^ i * p * (1 - p) ^ (n - (i + 1)) * (1 - p)) * hc
  have up : MonotoneOn w (Set.Iic j) := by
    apply monotoneOn_of_le_succ (Set.ordConnected_Iic)
    intro i _ _ hs
    have hij : i + 1 ≤ j := hs
    have hin : i < n := by omega
    have hir : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hjr : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hpp : 0 < p := lt_of_le_of_ne hp (fun he => by rw [← he, mul_zero] at hm; linarith)
    have hnr : (i : ℝ) < n := by exact_mod_cast hin
    apply le_of_mul_le_mul_right (a := ((n : ℝ) - i) * p) _ (mul_pos (sub_pos.mpr hnr) hpp)
    rw [step i hin]
    apply mul_le_mul_of_nonneg_left _ (hw _)
    nlinarith only [hm, hir, hp]
  have down : AntitoneOn w (Set.Icc j n) := by
    apply antitoneOn_of_succ_le (Set.ordConnected_Icc)
    intro i _ hi hs
    change w (i + 1) ≤ w i
    have hji : j ≤ i := hi.1
    have hin : i < n := hs.2
    have hir : (j : ℝ) ≤ i := by exact_mod_cast hji
    have hjr : (j : ℝ) < n := by exact_mod_cast (show j < n by omega)
    have hqq : 0 < 1 - p := by
      by_contra! h
      have he : p = 1 := by linarith
      rw [he, mul_one] at hm
      linarith
    apply le_of_mul_le_mul_right (a := ((i : ℝ) + 1) * (1 - p)) _ (mul_pos (by positivity) hqq)
    rw [← step i hin]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    nlinarith only [hm, hir, hp']
  have peak (i : ℕ) (hi : i ≤ n) : w i ≤ w j := by
    rcases le_total i j with h | h
    · exact up (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr (le_refl j)) h
    · exact down ⟨le_rfl, hj⟩ ⟨h, hi⟩ h
  have htotal : 1 = ∑ i ∈ range (n + 1), w i := by
    simpa only [show p + (1 - p) = 1 by ring, one_pow, w] using add_pow p (1 - p) n
  calc
    1 = _ := htotal
    _ ≤ ∑ _i ∈ range (n + 1), w j := sum_le_sum fun i hi => peak i (by simpa using hi)
    _ = _ := by simp [w]; ring

theorem Conjectures.Cuts.Task3ef62e8d91c8419cf94cb861 : (∀ (x1 x2 x3 : ℕ),   x3 ≤ x2 →     ∀ (x5 : Finset ℕ),       have x6 : ℝ := ↑x3 / ↑x2;       have x7 : Finset (Finset ℕ) := Finset.powersetCard x3 (Finset.range x2);       ↑{x8 ∈ x7 | ∑ x9 ∈ x8, x1 ^ x9 ∈ x5}.card ≤ (↑x2 + (1 : ℝ)) * ↑(x2.choose x3) * ∑ x8 ∈ (Finset.range x2).powerset with ∑ x9 ∈ x8, x1 ^ x9 ∈ x5, x6 ^ x8.card * ((1 : ℝ) - x6) ^ (x2 - x8.card)) := by
  intro b n j hj targets
  let p : ℝ := (j : ℝ) / n
  let mass (i : ℕ) := p ^ i * (1 - p) ^ (n - i)
  let hits (s : Finset ℕ) := ∑ i ∈ s, b ^ i ∈ targets
  let layer := ((range n).powersetCard j).filter hits
  let allHits := (range n).powerset.filter hits
  change (layer.card : ℝ) ≤ ((n : ℝ) + 1) * n.choose j * ∑ s ∈ allHits, mass s.card
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hjr : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hp' : p ≤ 1 := by
    by_cases hn : n = 0
    · simp [p, hn]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr hjr
  have hm : (n : ℝ) * p = j := by
    by_cases hn : n = 0
    · have hj0 : j = 0 := by omega
      simp [hn, hj0]
    · dsimp [p]
      field_simp
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have hsub : layer ⊆ allHits := by
    intro s hs
    obtain ⟨hsj, ht⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp hsj).1, ht⟩
  have hsum : (layer.card : ℝ) * mass j ≤ ∑ s ∈ allHits, mass s.card := by
    calc
      (layer.card : ℝ) * mass j = ∑ _s ∈ layer, mass j := by simp
      _ = ∑ s ∈ layer, mass s.card := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_powersetCard.mp (mem_filter.mp hs).1).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => by dsimp [mass]; positivity
  have hpeak := layer_mass n j hj p hp hp' hm
  calc
    (layer.card : ℝ) = (layer.card : ℝ) * 1 := (mul_one _).symm
    _ ≤ (layer.card : ℝ) * (((n : ℝ) + 1) * n.choose j * mass j) :=
      mul_le_mul_of_nonneg_left hpeak (by positivity)
    _ = ((n : ℝ) + 1) * n.choose j * ((layer.card : ℝ) * mass j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
