import Mathlib

namespace Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux

private lemma binom_sum (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  calc
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
        = ∑ m ∈ Finset.range (N + 1), p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = 1 := h.symm

private lemma choose_mul_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ m =>
      have hz : Nat.choose 1 (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hz]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := Nat.choose_succ_succ m j
      rw [Nat.choose_succ_succ (m + 1) (j + 1)]
      nlinarith [h1, h2, h3]

private lemma binom_mean (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) =
      (N : ℝ) * p := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
          (1 - p) ^ (n + 1 - (k + 1)) =
        ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      intro k _
      have hchR : ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast choose_mul_succ n k
      rw [Nat.succ_sub_succ, pow_succ]
      calc
        ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (n - k)
            = (((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ)) *
                (p ^ k * p * (1 - p) ^ (n - k)) := by ring
        _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) * (p ^ k * p * (1 - p) ^ (n - k)) := by
            rw [hchR]
        _ = ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binom_sum n p, mul_one]

private lemma binom_excess (a : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (a + 1),
        (((j - 2 : ℕ) : ℝ)) * (a.choose j : ℝ) * p ^ j * (1 - p) ^ (a - j) =
      (a : ℝ) * p - 2 + 2 * (1 - p) ^ a + (a : ℝ) * p * (1 - p) ^ (a - 1) := by
  cases a with
  | zero => simp
  | succ n =>
    have hpt : ∀ j ∈ Finset.range (n + 2),
        (((j - 2 : ℕ) : ℝ)) * ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) =
        ((j : ℝ) * ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) -
          2 * (((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j))) +
        ((if j = 0 then 2 * (1 - p) ^ (n + 1) else 0) +
          (if j = 1 then ((n + 1 : ℕ) : ℝ) * p * (1 - p) ^ n else 0)) := by
      intro j _
      by_cases hj0 : j = 0
      · subst hj0
        simp
      · by_cases hj1 : j = 1
        · subst hj1
          simp [Nat.choose_one_right]
          ring
        · have hj2 : 2 ≤ j := by omega
          have hsub : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by
            rw [Nat.cast_sub hj2]
            norm_num
          simp only [hj0, hj1, ite_false]
          rw [hsub]
          ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmean := binom_mean (n + 1) p
    have hsum := binom_sum (n + 1) p
    have h0 : ∑ j ∈ Finset.range (n + 2), (if j = 0 then 2 * (1 - p) ^ (n + 1) else (0 : ℝ)) =
        2 * (1 - p) ^ (n + 1) := by
      rw [Finset.sum_ite_eq']
      simp
    have h1 : ∑ j ∈ Finset.range (n + 2),
        (if j = 1 then ((n + 1 : ℕ) : ℝ) * p * (1 - p) ^ n else (0 : ℝ)) =
        ((n + 1 : ℕ) : ℝ) * p * (1 - p) ^ n := by
      rw [Finset.sum_ite_eq']
      have hmem : 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
      simp [hmem]
    rw [hmean, hsum, h0, h1]
    simp only [Nat.add_sub_cancel]
    ring

private lemma hypergeom_sum (M a : ℕ) (ha : a ≤ M) (p : ℝ) :
    ∑ k ∈ Finset.Icc 3 M,
      p ^ k * (1 - p) ^ (M - k) *
        ((∑ j ∈ Finset.range (k + 1), (j - 2) * (a.choose j * (M - a).choose (k - j)) : ℕ) : ℝ) =
      (a : ℝ) * p - 2 + 2 * (1 - p) ^ a + (a : ℝ) * p * (1 - p) ^ (a - 1) := by
  have hext :
      ∑ k ∈ Finset.Icc 3 M,
        p ^ k * (1 - p) ^ (M - k) *
          ((∑ j ∈ Finset.range (k + 1), (j - 2) * (a.choose j * (M - a).choose (k - j)) : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (M + 1),
        p ^ k * (1 - p) ^ (M - k) *
          ((∑ j ∈ Finset.range (k + 1), (j - 2) * (a.choose j * (M - a).choose (k - j)) : ℕ) : ℝ) := by
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hnot
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hnot
      have hklt : k < 3 := by omega
      have hzero : ∑ j ∈ Finset.range (k + 1), (j - 2) * (a.choose j * (M - a).choose (k - j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        have : j - 2 = 0 := by omega
        simp [this]
      simp [hzero]
  rw [hext]
  let g : ℕ × ℕ → ℝ := fun x =>
    ((x.1 - 2 : ℕ) : ℝ) * (a.choose x.1 : ℝ) * ((M - a).choose x.2 : ℝ) *
      p ^ (x.1 + x.2) * (1 - p) ^ (M - (x.1 + x.2))
  have h1 :
      ∑ k ∈ Finset.range (M + 1),
        p ^ k * (1 - p) ^ (M - k) *
          ((∑ j ∈ Finset.range (k + 1), (j - 2) * (a.choose j * (M - a).choose (k - j)) : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g (j, k - j) := by
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hadd : j + (k - j) = k := by omega
    dsimp only [g]
    rw [hadd]
    ring
  rw [h1]
  have hsig :
      ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g (j, k - j) =
      ∑ x ∈ (Finset.range (M + 1)).sigma (fun k => Finset.range (k + 1)), g (x.2, x.1 - x.2) :=
    Finset.sum_sigma' (Finset.range (M + 1)) (fun k => Finset.range (k + 1))
      (fun k j => g (j, k - j))
  rw [hsig]
  let Tri : Finset (ℕ × ℕ) :=
    (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun x => x.1 + x.2 ≤ M)
  have hbij :
      ∑ x ∈ (Finset.range (M + 1)).sigma (fun k => Finset.range (k + 1)), g (x.2, x.1 - x.2) =
      ∑ y ∈ Tri, g y := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx1 hx2
      simp only [Prod.mk.injEq] at heq
      rcases x1 with ⟨k1, j1⟩
      rcases x2 with ⟨k2, j2⟩
      dsimp only at hx1 hx2 heq
      have hj : j1 = j2 := heq.1
      have hk : k1 = k2 := by omega
      subst hj hk
      rfl
    · intro y hy
      simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
      refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp only
        omega
      · ext
        · rfl
        · dsimp only
          omega
    · intro x _
      rfl
  rw [hbij]
  let Box : Finset (ℕ × ℕ) := Finset.range (a + 1) ×ˢ Finset.range (M - a + 1)
  have hbox : ∑ y ∈ Tri, g y = ∑ y ∈ Box, g y := by
    symm
    apply Finset.sum_subset
    · intro y hy
      simp only [Box, Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy ⊢
      omega
    · intro y hy hnot
      simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
      simp only [Box, Finset.mem_product, Finset.mem_range] at hnot
      dsimp only [g]
      by_cases hja : a < y.1
      · simp [Nat.choose_eq_zero_of_lt hja]
      · have hlb : M - a < y.2 := by omega
        simp [Nat.choose_eq_zero_of_lt hlb]
  rw [hbox]
  have hfactor :
      ∑ y ∈ Box, g y =
      (∑ j ∈ Finset.range (a + 1),
        ((j - 2 : ℕ) : ℝ) * (a.choose j : ℝ) * p ^ j * (1 - p) ^ (a - j)) *
      (∑ l ∈ Finset.range (M - a + 1),
        ((M - a).choose l : ℝ) * p ^ l * (1 - p) ^ (M - a - l)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro y hy
    simp only [Box, Finset.mem_product, Finset.mem_range] at hy
    have hexp : M - (y.1 + y.2) = (a - y.1) + (M - a - y.2) := by omega
    dsimp only [g]
    rw [pow_add, hexp, pow_add]
    ring
  rw [hfactor, binom_excess a p, binom_sum (M - a) p, mul_one]

private lemma oblique_sum (M : ℕ) (hM : 3 ≤ M) (p : ℝ) :
    ∑ k ∈ Finset.Icc 3 M, p ^ k * (1 - p) ^ (M - k) * ((M - 3).choose (k - 3) : ℝ) = p ^ 3 := by
  have hbij :
      ∑ k ∈ Finset.Icc 3 M, p ^ k * (1 - p) ^ (M - k) * ((M - 3).choose (k - 3) : ℝ) =
      ∑ l ∈ Finset.range (M - 3 + 1),
        p ^ 3 * (((M - 3).choose l : ℝ) * p ^ l * (1 - p) ^ (M - 3 - l)) := by
    refine Finset.sum_bij (fun k _ => k - 3) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro l hl
      rw [Finset.mem_range] at hl
      refine ⟨l + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hpow : p ^ k = p ^ 3 * p ^ (k - 3) := by
        rw [← pow_add, show 3 + (k - 3) = k by omega]
      have hsub : M - k = M - 3 - (k - 3) := by omega
      rw [hpow, hsub]
      ring
  rw [hbij, ← Finset.mul_sum, binom_sum (M - 3) p, mul_one]

private lemma geom_sum_mul (M : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.Icc 1 M, p ^ i) * (1 - p) = p - p ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_mul, ih]
    ring

private lemma mul_pow_le_div (M : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (M : ℝ) * p ^ M ≤ p / (1 - p) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [le_div_iff₀ hq]
  have hsum_le : (M : ℝ) * p ^ M ≤ ∑ i ∈ Finset.Icc 1 M, p ^ i := by
    have hcard : (Finset.Icc 1 M).card = M := by simp
    calc
      (M : ℝ) * p ^ M = ∑ _i ∈ Finset.Icc 1 M, p ^ M := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Icc 1 M, p ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact pow_le_pow_of_le_one hp0.le hp1.le hi.2
  have hpow_nonneg : 0 ≤ p ^ (M + 1) := pow_nonneg hp0.le _
  calc
    (M : ℝ) * p ^ M * (1 - p) ≤ (∑ i ∈ Finset.Icc 1 M, p ^ i) * (1 - p) :=
      mul_le_mul_of_nonneg_right hsum_le hq.le
    _ = p - p ^ (M + 1) := geom_sum_mul M p
    _ ≤ p := by linarith

end Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux

theorem Conjectures.Cuts.Taske05f01ae661eb967d322b77e : (∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)) (x3 x4 : ℝ),   have x5 : ℕ := {x5 ∈ (x2 ×ˢ x2) ×ˢ x2 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card;   have x6 : (ℕ × ℕ → ℕ) → ℕ → ℕ := fun (x6 : ℕ × ℕ → ℕ) (x7 : ℕ) => {x8 ∈ x2 | x6 x8 = x7}.card;   have x7 : ℕ → ℝ := fun (x7 : ℕ) => (↑x7 : ℝ) * x3 - (2 : ℝ) + (2 : ℝ) * ((1 : ℝ) - x3) ^ x7 + (↑x7 : ℝ) * x3 * ((1 : ℝ) - x3) ^ (x7 - (1 : ℕ));   have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => ∑ x10 ∈ Finset.range (x8 + (1 : ℕ)), (x10 - (2 : ℕ)) * (x9.choose x10 * (x2.card - x9).choose (x8 - x10));   (∀ x9 ∈ x2, x9.1 < x1 ∧ x9.2 < x1) → (4 : ℕ) ≤ x2.card → (0 : ℝ) < x3 → x3 < (1 : ℝ) → (2 : ℝ) ≤ x4 → x4 + x3 / ((1 : ℝ) - x3) < x3 * (↑x2.card : ℝ) - ∑ x14 ∈ Finset.range x1, x7 (x6 Prod.fst x14) - ∑ x14 ∈ Finset.range x1, x7 (x6 Prod.snd x14) - x3 ^ (3 : ℕ) * (↑x5 : ℝ) → ∃ (x15 : ℕ), (3 : ℕ) ≤ x15 ∧ x15 < x2.card ∧ x4 * (↑(x2.card.choose x15) : ℝ) + (↑(∑ x16 ∈ Finset.range x1, x8 x15 (x6 Prod.fst x16) + ∑ x16 ∈ Finset.range x1, x8 x15 (x6 Prod.snd x16) + x5 * (x2.card - (3 : ℕ)).choose (x15 - (3 : ℕ))) : ℝ) ≤ (↑x15 : ℝ) * (↑(x2.card.choose x15) : ℝ)) := by
  intro x1 x2 p t
  dsimp only
  intro _hbound hM4 hp0 hp1 ht2 hsurplus
  let M : ℕ := x2.card
  let E : ℕ := {x5 ∈ (x2 ×ˢ x2) ×ˢ x2 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧
    x5.1.1.2 ≠ x5.1.2.2 ∧
    ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) =
      ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card
  let cnt : (ℕ × ℕ → ℕ) → ℕ → ℕ := fun f r => {z ∈ x2 | f z = r}.card
  let excess : ℕ → ℝ := fun a =>
    (a : ℝ) * p - 2 + 2 * (1 - p) ^ a + (a : ℝ) * p * (1 - p) ^ (a - 1)
  let hloss : ℕ → ℕ → ℕ := fun k a =>
    ∑ j ∈ Finset.range (k + 1), (j - 2) * (a.choose j * (M - a).choose (k - j))
  let L : ℕ → ℕ := fun k =>
    ∑ r ∈ Finset.range x1, hloss k (cnt Prod.fst r) +
    ∑ r ∈ Finset.range x1, hloss k (cnt Prod.snd r) +
    E * (M - 3).choose (k - 3)
  let w : ℕ → ℝ := fun k => p ^ k * (1 - p) ^ (M - k)
  let D : ℕ → ℝ := fun k => ((k : ℝ) - t) * (M.choose k : ℝ) - (L k : ℝ)
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hw_pos : ∀ k, 0 < w k := fun k => mul_pos (pow_pos hp0 k) (pow_pos hq0 (M - k))
  have hmain_ge :
      p * (M : ℝ) - t ≤ ∑ k ∈ Finset.Icc 3 M, w k * (((k : ℝ) - t) * (M.choose k : ℝ)) := by
    have hfull :
        ∑ k ∈ Finset.range (M + 1), w k * (((k : ℝ) - t) * (M.choose k : ℝ)) = p * (M : ℝ) - t := by
      have hterm : ∀ k ∈ Finset.range (M + 1),
          w k * (((k : ℝ) - t) * (M.choose k : ℝ)) =
          (k : ℝ) * (M.choose k : ℝ) * p ^ k * (1 - p) ^ (M - k) -
            t * ((M.choose k : ℝ) * p ^ k * (1 - p) ^ (M - k)) := by
        intro k _
        dsimp only [w]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux.binom_mean M p,
        Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux.binom_sum M p]
      ring
    have hsplit :
        ∑ k ∈ Finset.range (M + 1), w k * (((k : ℝ) - t) * (M.choose k : ℝ)) =
        ∑ k ∈ Finset.range 3, w k * (((k : ℝ) - t) * (M.choose k : ℝ)) +
        ∑ k ∈ Finset.Icc 3 M, w k * (((k : ℝ) - t) * (M.choose k : ℝ)) := by
      have hunion : Finset.range (M + 1) = Finset.range 3 ∪ Finset.Icc 3 M := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 M) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Icc] at hk2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hsmall_le :
        ∑ k ∈ Finset.range 3, w k * (((k : ℝ) - t) * (M.choose k : ℝ)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k hk
      rw [Finset.mem_range] at hk
      have hkt : (k : ℝ) - t ≤ 0 := by
        have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (hw_pos k).le
        (mul_nonpos_of_nonpos_of_nonneg hkt (Nat.cast_nonneg _))
    linarith
  have hloss_sum :
      ∑ k ∈ Finset.Icc 3 M, w k * (L k : ℝ) =
      ∑ r ∈ Finset.range x1, excess (cnt Prod.fst r) +
      ∑ r ∈ Finset.range x1, excess (cnt Prod.snd r) +
      p ^ 3 * (E : ℝ) := by
    have hsplitL : ∀ k ∈ Finset.Icc 3 M,
        w k * (L k : ℝ) =
        (∑ r ∈ Finset.range x1, w k * (hloss k (cnt Prod.fst r) : ℝ)) +
        (∑ r ∈ Finset.range x1, w k * (hloss k (cnt Prod.snd r) : ℝ)) +
        (E : ℝ) * (w k * ((M - 3).choose (k - 3) : ℝ)) := by
      intro k _
      dsimp only [L]
      push_cast
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hsplitL, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 3 M), ← Finset.mul_sum]
    have hfst :
        ∑ r ∈ Finset.range x1, ∑ k ∈ Finset.Icc 3 M, w k * (hloss k (cnt Prod.fst r) : ℝ) =
        ∑ r ∈ Finset.range x1, excess (cnt Prod.fst r) := by
      apply Finset.sum_congr rfl
      intro r _
      exact Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux.hypergeom_sum M (cnt Prod.fst r)
        (Finset.card_filter_le x2 _) p
    have hsnd :
        ∑ r ∈ Finset.range x1, ∑ k ∈ Finset.Icc 3 M, w k * (hloss k (cnt Prod.snd r) : ℝ) =
        ∑ r ∈ Finset.range x1, excess (cnt Prod.snd r) := by
      apply Finset.sum_congr rfl
      intro r _
      exact Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux.hypergeom_sum M (cnt Prod.snd r)
        (Finset.card_filter_le x2 _) p
    have hobl :
        ∑ k ∈ Finset.Icc 3 M, w k * ((M - 3).choose (k - 3) : ℝ) = p ^ 3 :=
      Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux.oblique_sum M (by omega) p
    rw [hfst, hsnd, hobl]
    ring
  have hD_Icc :
      p * (M : ℝ) - t - ∑ r ∈ Finset.range x1, excess (cnt Prod.fst r) -
        ∑ r ∈ Finset.range x1, excess (cnt Prod.snd r) - p ^ 3 * (E : ℝ) ≤
      ∑ k ∈ Finset.Icc 3 M, w k * D k := by
    have hrew :
        ∑ k ∈ Finset.Icc 3 M, w k * D k =
        ∑ k ∈ Finset.Icc 3 M, w k * (((k : ℝ) - t) * (M.choose k : ℝ)) -
        ∑ k ∈ Finset.Icc 3 M, w k * (L k : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [D]
      ring
    rw [hrew, hloss_sum]
    linarith
  have hIcc_split :
      ∑ k ∈ Finset.Icc 3 M, w k * D k =
      ∑ k ∈ Finset.Ico 3 M, w k * D k + w M * D M := by
    have hunion : Finset.Icc 3 M = insert M (Finset.Ico 3 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot : M ∉ Finset.Ico 3 M := by simp
    rw [hunion, Finset.sum_insert hnot, add_comm]
  have hDM_le : w M * D M ≤ p / (1 - p) := by
    have hwM : w M = p ^ M := by simp [w]
    have hDle : D M ≤ (M : ℝ) := by
      dsimp only [D]
      rw [Nat.choose_self, Nat.cast_one]
      have hL0 : (0 : ℝ) ≤ (L M : ℝ) := Nat.cast_nonneg _
      linarith
    calc
      w M * D M = p ^ M * D M := by rw [hwM]
      _ ≤ p ^ M * (M : ℝ) := mul_le_mul_of_nonneg_left hDle (pow_nonneg hp0.le M)
      _ = (M : ℝ) * p ^ M := mul_comm _ _
      _ ≤ p / (1 - p) := Conjectures.Cuts.Taske05f01ae661eb967d322b77e_aux.mul_pow_le_div M p hp0 hp1
  have hIco_pos : 0 < ∑ k ∈ Finset.Ico 3 M, w k * D k := by
    linarith
  by_contra hnone
  simp only [not_exists, not_and, not_le] at hnone
  have hIco_nonpos : ∑ k ∈ Finset.Ico 3 M, w k * D k ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hlt := hnone k hk.1 hk.2
    have hDneg : D k ≤ 0 := by
      dsimp only [D, L, M, E, hloss, cnt] at hlt ⊢
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (hw_pos k).le hDneg
  linarith
