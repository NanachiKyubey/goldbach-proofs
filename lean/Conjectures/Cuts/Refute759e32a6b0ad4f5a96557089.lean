import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Refute759e32a6b0ad4f5a96557089Aux

private lemma two_pow_mul_choose_le (K : ℕ) : ∀ t : ℕ, 2 ^ t * K.choose t ≤ (2 * K).choose t
  | 0 => by simp
  | t + 1 => by
    have ih := two_pow_mul_choose_le K t
    have h1 : (t + 1) * K.choose (t + 1) = (K - t) * K.choose t := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    have h2 : (t + 1) * (2 * K).choose (t + 1) = (2 * K - t) * (2 * K).choose t := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    have hmul : (t + 1) * (2 ^ (t + 1) * K.choose (t + 1)) ≤ (t + 1) * (2 * K).choose (t + 1) := by
      calc (t + 1) * (2 ^ (t + 1) * K.choose (t + 1))
          = 2 ^ (t + 1) * ((t + 1) * K.choose (t + 1)) := by ring
        _ = 2 ^ (t + 1) * ((K - t) * K.choose t) := by rw [h1]
        _ = (2 * (K - t)) * (2 ^ t * K.choose t) := by
            rw [pow_succ]; ring
        _ ≤ (2 * K - t) * (2 * K).choose t :=
            Nat.mul_le_mul (by omega) ih
        _ = (t + 1) * (2 * K).choose (t + 1) := h2.symm
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos t)

private def counterMatrix (K : ℕ) : Matrix (Fin (2 * K)) (Fin 1000) ℝ :=
  Matrix.of fun i j =>
    if i.val < 1000 then
      if i.val = j.val then 1 else 0
    else if i.val < K + 999 then
      1
    else
      0

private lemma counterMatrix_bool (K : ℕ) (i : Fin (2 * K)) (j : Fin 1000) :
    counterMatrix K i j = (0 : ℝ) ∨ counterMatrix K i j = (1 : ℝ) := by
  dsimp [counterMatrix]
  split_ifs <;> simp

private lemma counterMatrix_rank (K : ℕ) (hK : 1000 ≤ K) :
    (counterMatrix K).rank = 1000 := by
  have hinj : Function.Injective (counterMatrix K).mulVecLin := by
    intro u v huv
    funext j
    have hij : ((counterMatrix K).mulVecLin u) ⟨j.val, by omega⟩ =
        ((counterMatrix K).mulVecLin v) ⟨j.val, by omega⟩ :=
      congrFun huv ⟨j.val, by omega⟩
    have heval : ∀ w : Fin 1000 → ℝ,
        ((counterMatrix K).mulVecLin w) ⟨j.val, by omega⟩ = w j := by
      intro w
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have hrow : ∀ k : Fin 1000,
          counterMatrix K ⟨j.val, by omega⟩ k * w k = if k = j then w j else 0 := by
        intro k
        dsimp [counterMatrix]
        have hjlt : j.val < 1000 := j.isLt
        by_cases hkj : k = j
        · subst hkj; simp [hjlt]
        · have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          simp [hjlt, hkj, hne]
      simp_rw [hrow]
      simp
    rw [heval u, heval v] at hij
    exact hij
  change Module.finrank ℝ (LinearMap.range (counterMatrix K).mulVecLin) = 1000
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

private lemma counterMatrix_ones_card (K : ℕ) (hK : 1000 ≤ K) (j : Fin 1000) :
    (Finset.univ.filter (fun i : Fin (2 * K) => counterMatrix K i j = (1 : ℝ))).card = K := by
  classical
  let f : Fin K → Fin (2 * K) := fun a =>
    if a.val = 0 then ⟨j.val, by omega⟩ else ⟨999 + a.val, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab
      dsimp at hval
      omega
    · simp only [ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab
      dsimp at hval
      omega
    · simp only [ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab
      dsimp at hval
      exact Fin.ext (by omega)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun i : Fin (2 * K) => counterMatrix K i j = (1 : ℝ)) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩
      dsimp [f, counterMatrix]
      by_cases ha : a.val = 0
      · have hjlt : j.val < 1000 := j.isLt
        simp [ha, hjlt]
      · have h1 : ¬ (999 + a.val < 1000) := by omega
        have h2 : 999 + a.val < K + 999 := by omega
        simp [ha, h1, h2]
    · intro hi
      dsimp [counterMatrix] at hi
      by_cases hlt : i.val < 1000
      · simp only [hlt, ↓reduceIte] at hi
        by_cases heq : i.val = j.val
        · refine ⟨⟨0, by omega⟩, ?_⟩
          dsimp [f]
          exact Fin.ext heq.symm
        · simp only [heq, ↓reduceIte] at hi
          norm_num at hi
      · simp only [hlt, ↓reduceIte] at hi
        by_cases hlt2 : i.val < K + 999
        · refine ⟨⟨i.val - 999, by omega⟩, ?_⟩
          dsimp [f]
          have hne : i.val - 999 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          apply Fin.ext
          dsimp
          omega
        · simp only [hlt2, ↓reduceIte] at hi
          norm_num at hi
  rw [← himg, Finset.card_image_of_injective _ hfinj]
  simp

private lemma counterMatrix_zeros_card (K : ℕ) (hK : 1000 ≤ K) (j : Fin 1000) :
    (Finset.univ.filter (fun i : Fin (2 * K) => counterMatrix K i j = (0 : ℝ))).card = K := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin (2 * K) => counterMatrix K i j = (0 : ℝ)))
      (Finset.univ.filter (fun i : Fin (2 * K) => counterMatrix K i j = (1 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have e0 : counterMatrix K i j = (0 : ℝ) := (Finset.mem_filter.mp h0).2
    have e1 : counterMatrix K i j = (1 : ℝ) := (Finset.mem_filter.mp h1).2
    linarith
  have hunion :
      Finset.univ.filter (fun i : Fin (2 * K) => counterMatrix K i j = (0 : ℝ)) ∪
      Finset.univ.filter (fun i : Fin (2 * K) => counterMatrix K i j = (1 : ℝ)) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact counterMatrix_bool K i j
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, counterMatrix_ones_card K hK j] at hsum
  omega

private lemma counterMatrix_sum (K : ℕ) (hK : 1000 ≤ K) :
    ∑ i : Fin (2 * K), ∑ j : Fin 1000, counterMatrix K i j = (2 * K : ℝ) * (1000 : ℝ) / (2 : ℝ) := by
  classical
  have hcomm :
      (∑ i : Fin (2 * K), ∑ j : Fin 1000, counterMatrix K i j) =
      ∑ j : Fin 1000, ∑ i : Fin (2 * K), counterMatrix K i j :=
    Finset.sum_comm
  rw [hcomm]
  have hcol : ∀ j : Fin 1000, ∑ i : Fin (2 * K), counterMatrix K i j = (K : ℝ) := by
    intro j
    have hpt : ∀ i : Fin (2 * K),
        counterMatrix K i j = if counterMatrix K i j = (1 : ℝ) then (1 : ℝ) else 0 := by
      intro i
      rcases counterMatrix_bool K i j with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.sum_filter]
    simp [counterMatrix_ones_card K hK j]
  simp_rw [hcol]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Refute759e32a6b0ad4f5a96557089Aux

open Refute759e32a6b0ad4f5a96557089Aux in
theorem Conjectures.Cuts.Refute759e32a6b0ad4f5a96557089 :
    ¬ (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),       (0 : ℕ) < x2 →         (1000 : ℕ) < x2 →           (0 : ℕ) < x3 →             (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) →               (999 : ℕ) ≤ x4.rank →                 ∑ x10 : Fin x2, ∑ x11 : Fin x3, x4 x10 x11 ≤ ↑x2 * ↑x3 / (2 : ℝ) →                   have x11 : ℝ → Fin x3 → Finset (Fin x2) := fun (x11 : ℝ) (x12 : Fin x3) => {x13 : Fin x2 | x4 x13 x12 = x11};                   ∃ (x12 : ℝ) (x13 : ℕ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (1 : ℕ) ≤ x13 ∧ x13 ≤ x2 ∧ ↑x2 * ↑x3 * ↑(x2.choose x13) ≤ ↑x13 * ↑(∑ x14 : Fin x3, (x11 x12 x14).card.choose x13) * (2 : ℝ) ^ (x1 * ↑x4.rank ^ (49999 / 100000 : ℝ))) := by
  classical
  rintro ⟨C, hC, hAll⟩
  let B : ℝ := (2 : ℝ) ^ (C * (1000 : ℝ) ^ (49999 / 100000 : ℝ))
  let K : ℕ := max 1000 (Nat.ceil B + 1)
  have hK1000 : 1000 ≤ K := le_max_left _ _
  have hBK : B < (K : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : Nat.ceil B + 1 ≤ K := le_max_right _ _
    have h3 : (Nat.ceil B : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h2
    linarith
  have hrank : (counterMatrix K).rank = 1000 := counterMatrix_rank K hK1000
  have hsum : ∑ i : Fin (2 * K), ∑ j : Fin 1000, counterMatrix K i j ≤
      (↑(2 * K) : ℝ) * (↑(1000 : ℕ) : ℝ) / (2 : ℝ) := by
    have hs := counterMatrix_sum K hK1000
    push_cast at hs ⊢
    linarith
  obtain ⟨v, t, hv, ht1, ht2, hineq⟩ :=
    hAll (2 * K) 1000 (counterMatrix K) (by omega) (by omega) (by norm_num)
      (counterMatrix_bool K) (by omega) hsum
  have hcard_v : ∀ j : Fin 1000,
      ({i : Fin (2 * K) | counterMatrix K i j = v} : Finset (Fin (2 * K))).card = K := by
    intro j
    rcases hv with rfl | rfl
    · simpa using counterMatrix_zeros_card K hK1000 j
    · simpa using counterMatrix_ones_card K hK1000 j
  have hsum_choose :
      (∑ j : Fin 1000, ({i : Fin (2 * K) | counterMatrix K i j = v} : Finset (Fin (2 * K))).card.choose t) =
      1000 * K.choose t := by
    simp_rw [hcard_v]
    simp
  rw [hsum_choose, hrank] at hineq
  by_cases htk : t ≤ K
  · have hch_pos : (0 : ℝ) < (K.choose t : ℝ) := by
      exact_mod_cast Nat.choose_pos htk
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      exact_mod_cast (show 0 < t by omega)
    have hcomb_nat : t * K.choose t ≤ (2 * K).choose t := by
      calc t * K.choose t
          ≤ 2 ^ t * K.choose t :=
            Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self)
        _ ≤ (2 * K).choose t := two_pow_mul_choose_le K t
    have hcomb : (t : ℝ) * (K.choose t : ℝ) ≤ ((2 * K).choose t : ℝ) := by
      exact_mod_cast hcomb_nat
    have hscale : (0 : ℝ) ≤ (↑(2 * K) : ℝ) * (↑(1000 : ℕ) : ℝ) := by positivity
    have hmul : (↑(2 * K) : ℝ) * (↑(1000 : ℕ) : ℝ) * ((t : ℝ) * (K.choose t : ℝ)) ≤
        (↑(2 * K) : ℝ) * (↑(1000 : ℕ) : ℝ) * ((2 * K).choose t : ℝ) :=
      mul_le_mul_of_nonneg_left hcomb hscale
    have hineq' : (↑(2 * K) : ℝ) * (↑(1000 : ℕ) : ℝ) * ((2 * K).choose t : ℝ) ≤
        (t : ℝ) * ((1000 : ℝ) * (K.choose t : ℝ)) * B := by
      simpa [B, Nat.cast_mul] using hineq
    have htot : (↑(2 * K) : ℝ) * ((1000 : ℝ) * (t : ℝ) * (K.choose t : ℝ)) ≤
        B * ((1000 : ℝ) * (t : ℝ) * (K.choose t : ℝ)) := by
      have hmid := hmul.trans hineq'
      have hL : (↑(2 * K) : ℝ) * (↑(1000 : ℕ) : ℝ) * ((t : ℝ) * (K.choose t : ℝ)) =
          (↑(2 * K) : ℝ) * ((1000 : ℝ) * (t : ℝ) * (K.choose t : ℝ)) := by
        push_cast; ring
      have hR : (t : ℝ) * ((1000 : ℝ) * (K.choose t : ℝ)) * B =
          B * ((1000 : ℝ) * (t : ℝ) * (K.choose t : ℝ)) := by ring
      linarith
    have hfac : (0 : ℝ) < (1000 : ℝ) * (t : ℝ) * (K.choose t : ℝ) := by positivity
    have hleB : (↑(2 * K) : ℝ) ≤ B := le_of_mul_le_mul_right htot hfac
    have h2K : (K : ℝ) ≤ (↑(2 * K) : ℝ) := by
      push_cast; linarith
    linarith
  · have hzero : K.choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero] at hineq
    have hpos : (0 : ℝ) < (↑(2 * K) : ℝ) * (↑(1000 : ℕ) : ℝ) * ((2 * K).choose t : ℝ) := by
      have h1 : (0 : ℝ) < (↑(2 * K) : ℝ) := by exact_mod_cast (show 0 < 2 * K by omega)
      have h2 : (0 : ℝ) < (↑(1000 : ℕ) : ℝ) := by norm_num
      have h3 : (0 : ℝ) < ((2 * K).choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht2
      positivity
    simp only [mul_zero, Nat.cast_zero, zero_mul] at hineq
    linarith
