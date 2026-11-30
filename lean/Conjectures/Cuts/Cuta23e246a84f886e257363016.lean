import Mathlib

open scoped BigOperators

-- child 1 zh: 在无回绕的有限陈数卷积上，大弧主项低于 X 的可容许平方样本具有幂节省。
-- child 1 en: A power saving for square samples whose finite Chen convolution major arc term is below X.
-- child 2 zh: 对同一陈数卷积和大弧补集，可容许平方样本上的次弧二阶矩具有幂节省。
-- child 2 en: A power saving for the minor arc second moment on the same square samples and Chen convolution.

theorem Conjectures.Cuts.Cuta23e246a84f886e257363016 (h₁ :
    let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime ((6 : ℕ) * x1 + (5 : ℕ)) ∧ ((6 : ℕ) * x1 + (7 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
    ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ x2 < (1 : ℝ) ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, let x6 : ℕ := (2 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ);
    let x7 : ZMod x6 → ℂ := fun (x7 : ZMod x6) => (↑{x8 ∈ Finset.range (x7.val + (1 : ℕ)) | x8 < x4 ^ (2 : ℕ) ∧ x7.val - x8 < x4 ^ (2 : ℕ) ∧ x1 x8 ∧ x1 (x7.val - x8)}.card : ℂ);
    let x8 : Finset (ZMod x6) := (Finset.Icc (1 : ℕ) x4.sqrt).biUnion fun (x8 : ℕ) => {x9 : ZMod x6 | Min.min ((x9.val * x8).mod x6) (x6 - (x9.val * x8).mod x6) ≤ x4.sqrt};
    let x9 : ℕ → ℝ := fun (x9 : ℕ) => ((↑x6 : ℂ)⁻¹ * ∑ x10 ∈ x8, (ZMod.stdAddChar : ZMod x6 → ℂ) ((x9 ^ (2 : ℕ) - (1 : ℕ)) • x10) * (ZMod.dft : (ZMod x6 → ℂ) → ZMod x6 → ℂ) x7 x10).re;
    (↑{x10 ∈ Finset.Icc (1 : ℕ) x4 | ¬((x10 ^ (2 : ℕ) = (1 : ℕ) ∨ (3 : ℕ) ∣ x10 ^ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x10 ^ (2 : ℕ) + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x10 ^ (2 : ℕ) + (1 : ℕ))) ∧ x9 x10 < (↑x4 : ℝ)}.card : ℝ) ≤ (↑x4 : ℝ) ^ ((1 : ℝ) - x2) / (2 : ℝ)) (h₂ :
    let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime ((6 : ℕ) * x1 + (5 : ℕ)) ∧ ((6 : ℕ) * x1 + (7 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
    ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ x2 < (1 : ℝ) ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, let x6 : ℕ := (2 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ);
    have x7 : ZMod x6 → ℂ := fun (x7 : ZMod x6) => (↑{x8 ∈ Finset.range (x7.val + (1 : ℕ)) | x8 < x4 ^ (2 : ℕ) ∧ x7.val - x8 < x4 ^ (2 : ℕ) ∧ x1 x8 ∧ x1 (x7.val - x8)}.card : ℂ);
    have x8 : Finset (ZMod x6) := (Finset.Icc (1 : ℕ) x4.sqrt).biUnion fun (x8 : ℕ) => {x9 : ZMod x6 | Min.min ((x9.val * x8).mod x6) (x6 - (x9.val * x8).mod x6) ≤ x4.sqrt};
    have x9 : ℕ → ℝ := fun (x9 : ℕ) => ((↑x6 : ℂ)⁻¹ * ∑ x10 ∈ x8ᶜ, (ZMod.stdAddChar : ZMod x6 → ℂ) ((x9 ^ (2 : ℕ) - (1 : ℕ)) • x10) * (ZMod.dft : (ZMod x6 → ℂ) → ZMod x6 → ℂ) x7 x10).re;
    ∑ x10 ∈ Finset.Icc (1 : ℕ) x4 with ¬((x10 ^ (2 : ℕ) = (1 : ℕ) ∨ (3 : ℕ) ∣ x10 ^ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x10 ^ (2 : ℕ) + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x10 ^ (2 : ℕ) + (1 : ℕ))), x9 x10 ^ (2 : ℕ) ≤ (↑x4 : ℝ) ^ (2 : ℕ) * (↑x4 : ℝ) ^ ((1 : ℝ) - x2) / (2 : ℝ)) : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => ¬((x2 = (1 : ℕ) ∨ (3 : ℕ) ∣ x2) ∧ Nat.Prime ((6 : ℕ) * x2 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 + (1 : ℕ))) ∧ ¬{x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ))}.Nonempty; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc (1 : ℕ) (x5 ^ (2 : ℕ)) | x7.sqrt ^ (2 : ℕ) = x7 ∧ x2 x7}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  let w : ℕ → Prop := fun a => Nat.Prime (6 * a + 5) ∧
    (6 * a + 7).primeFactorsList.length ≤ 2
  let G : ℕ → Prop := fun t => ¬((t ^ 2 = 1 ∨ 3 ∣ t ^ 2) ∧
    Nat.Prime (6 * t ^ 2 + 1) ∧ Nat.Prime (2 * t ^ 2 + 1))
  let n := fun X : ℕ => 2 * X ^ 2 + 1
  let r := fun X : ℕ => fun a : ZMod (n X) =>
    (↑{b ∈ Finset.range (a.val + 1) | b < X ^ 2 ∧ a.val - b < X ^ 2 ∧ w b ∧ w (a.val - b)}.card : ℂ)
  let A := fun X : ℕ => (Finset.Icc 1 X.sqrt).biUnion fun q =>
    Finset.univ.filter fun k : ZMod (n X) =>
      min (Nat.mod (k.val * q) (n X)) (n X - Nat.mod (k.val * q) (n X)) ≤ X.sqrt
  let F := fun (X : ℕ) (s : Finset (ZMod (n X))) (t : ℕ) =>
    (((n X : ℕ) : ℂ)⁻¹ * ∑ k ∈ s,
      ZMod.stdAddChar (((t ^ 2 - 1 : ℕ) • k)) * ZMod.dft (r X) k).re
  let M := fun X t => F X (A X) t
  let E := fun X t => F X (A X)ᶜ t
  change ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ N : ℕ, ∀ X ≥ N,
    (↑{t ∈ Finset.Icc 1 X | G t ∧ M X t < X}.card : ℝ) ≤
      (X : ℝ) ^ (1 - d) / 2 at h₁
  change ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ N : ℕ, ∀ X ≥ N,
    ∑ t ∈ Finset.Icc 1 X with G t, (E X t) ^ 2 ≤
      (X : ℝ) ^ 2 * (X : ℝ) ^ (1 - d) / 2 at h₂
  obtain ⟨d₁, hd₁, hd₁', N₁, h₁⟩ := h₁
  obtain ⟨d₂, hd₂, hd₂', N₂, h₂⟩ := h₂
  let d := min d₁ d₂
  refine ⟨d, lt_min hd₁ hd₂, (min_le_left _ _).trans_lt hd₁',
    max 1 (max N₁ N₂), ?_⟩
  intro X hX
  have hX₁ : 1 ≤ X := (le_max_left _ _).trans hX
  have hXN₁ : N₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXN₂ : N₂ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX₁
  have hXp : 0 < (X : ℝ) ^ 2 := pow_pos (by linarith) _
  have hsplit (t : ℕ) (ht : t ∈ Finset.Icc 1 X) :
      M X t + E X t =
        (↑{a ∈ Finset.range (t ^ 2) | w a ∧ w (t ^ 2 - 1 - a)}.card : ℝ) := by
    have ht₁ := (Finset.mem_Icc.mp ht).1
    have htX := (Finset.mem_Icc.mp ht).2
    have htp : 1 ≤ t ^ 2 := by nlinarith
    have htl : t ^ 2 - 1 < n X := by
      have := Nat.pow_le_pow_left htX 2
      dsimp [n]
      omega
    have htXX : t ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left htX 2
    have htadd : t ^ 2 - 1 + 1 = t ^ 2 := Nat.sub_add_cancel htp
    calc
      M X t + E X t =
          (((n X : ℕ) : ℂ)⁻¹ * ∑ k : ZMod (n X),
            ZMod.stdAddChar (((t ^ 2 - 1 : ℕ) • k)) * ZMod.dft (r X) k).re := by
        dsimp [M, E, F]
        rw [← Complex.add_re, ← mul_add, Finset.sum_add_sum_compl]
      _ = (r X (↑(t ^ 2 - 1 : ℕ))).re := by
        have hi := congrFun (ZMod.dft.symm_apply_apply (r X)) (↑(t ^ 2 - 1 : ℕ))
        rw [ZMod.invDFT_apply, smul_eq_mul] at hi
        simpa only [nsmul_eq_mul, smul_eq_mul, mul_comm] using congrArg Complex.re hi
      _ = _ := by
        have hf : {b ∈ Finset.range (t ^ 2) |
            b < X ^ 2 ∧ t ^ 2 - 1 - b < X ^ 2 ∧ w b ∧ w (t ^ 2 - 1 - b)} =
            {b ∈ Finset.range (t ^ 2) | w b ∧ w (t ^ 2 - 1 - b)} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hb, _, _, hw⟩
            exact ⟨hb, hw⟩
          · rintro ⟨hb, hw⟩
            exact ⟨hb, by omega, by omega, hw⟩
        simp only [r, ZMod.val_natCast_of_lt htl, htadd, hf, Complex.natCast_re]
  let U := {t ∈ Finset.Icc 1 X | G t}
  let S := {t ∈ U | M X t < X}
  let V := {t ∈ U | (X : ℝ) ^ 2 ≤ (E X t) ^ 2}
  let B := {t ∈ U | ¬{a ∈ Finset.range (t ^ 2) |
    w a ∧ w (t ^ 2 - 1 - a)}.Nonempty}
  have hS : (S.card : ℝ) ≤ (X : ℝ) ^ (1 - d₁) / 2 := by
    simpa only [S, U, Finset.filter_filter] using h₁ X hXN₁
  have hV : (V.card : ℝ) ≤ (X : ℝ) ^ (1 - d₂) / 2 := by
    apply (mul_le_mul_iff_right₀ hXp).mp
    calc
      (X : ℝ) ^ 2 * V.card = ∑ _t ∈ V, (X : ℝ) ^ 2 := by simp; ring
      _ ≤ ∑ t ∈ V, (E X t) ^ 2 := Finset.sum_le_sum fun t ht =>
        (Finset.mem_filter.mp ht).2
      _ ≤ ∑ t ∈ U, (E X t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro t _ _
          exact sq_nonneg _)
      _ ≤ (X : ℝ) ^ 2 * (X : ℝ) ^ (1 - d₂) / 2 := h₂ X hXN₂
      _ = (X : ℝ) ^ 2 * ((X : ℝ) ^ (1 - d₂) / 2) := by ring
  have hB : B ⊆ S ∪ V := by
    intro t ht
    obtain ⟨htu, hzero⟩ := Finset.mem_filter.mp ht
    by_cases hm : M X t < X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htu, hm⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨htu, ?_⟩
      have hrep := hsplit t (Finset.mem_filter.mp htu).1
      rw [Finset.not_nonempty_iff_eq_empty.mp hzero, Finset.card_empty, Nat.cast_zero] at hrep
      have hm' : (X : ℝ) ≤ M X t := le_of_not_gt hm
      have he : E X t = -M X t := by linarith
      rw [he, neg_sq]
      nlinarith
  have hBc : (B.card : ℝ) ≤ (X : ℝ) ^ (1 - d) := by
    have hc : B.card ≤ S.card + V.card :=
      (Finset.card_le_card hB).trans (Finset.card_union_le _ _)
    have hcR : (B.card : ℝ) ≤ S.card + V.card := by exact_mod_cast hc
    have hp₁ : (X : ℝ) ^ (1 - d₁) ≤ (X : ℝ) ^ (1 - d) :=
      Real.rpow_le_rpow_of_exponent_le hXR (by dsimp [d]; linarith [min_le_left d₁ d₂])
    have hp₂ : (X : ℝ) ^ (1 - d₂) ≤ (X : ℝ) ^ (1 - d) :=
      Real.rpow_le_rpow_of_exponent_le hXR (by dsimp [d]; linarith [min_le_right d₁ d₂])
    linarith
  have hcard :
      {s ∈ Finset.Icc 1 (X ^ 2) | s.sqrt ^ 2 = s ∧
        ¬((s = 1 ∨ 3 ∣ s) ∧ Nat.Prime (6 * s + 1) ∧ Nat.Prime (2 * s + 1)) ∧
        ¬{a ∈ Finset.range s | w a ∧ w (s - 1 - a)}.Nonempty}.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Nat.sqrt
    · intro s hs
      obtain ⟨hsI, hsq, hG, hnone⟩ := Finset.mem_filter.mp hs
      have hs₁ := (Finset.mem_Icc.mp hsI).1
      have hsX := (Finset.mem_Icc.mp hsI).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · apply Finset.mem_Icc.mpr
        constructor <;> nlinarith
      · simpa only [G, hsq] using hG
      · simpa only [hsq] using hnone
    · intro a ha b hb hab
      have hsa := (Finset.mem_filter.mp ha).2.1
      have hsb := (Finset.mem_filter.mp hb).2.1
      nlinarith
  have hcardR :
      (↑{s ∈ Finset.Icc 1 (X ^ 2) | s.sqrt ^ 2 = s ∧
        ¬((s = 1 ∨ 3 ∣ s) ∧ Nat.Prime (6 * s + 1) ∧ Nat.Prime (2 * s + 1)) ∧
        ¬{a ∈ Finset.range s | w a ∧ w (s - 1 - a)}.Nonempty}.card : ℝ) ≤ B.card := by
    exact_mod_cast hcard
  convert hcardR.trans hBc using 1
