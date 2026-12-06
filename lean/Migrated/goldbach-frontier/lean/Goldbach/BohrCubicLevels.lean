import Goldbach.BogolyubovAuxContainment

/-! Tilted level sets of the average of the sumset indicator. A geometric
weight gives a growth bound at every subsequent level of the mesh. -/

namespace Goldbach.BohrCubic

open Finset Bogolyubov
open scoped Classical Pointwise BigOperators

variable {G : Type*} [Fintype G]

abbrev mesh (t : ℕ) := 2000 * (t + 1)

noncomputable abbrev tilt : ℝ := 1 + 1/1000

noncomputable def threshold (b i : ℕ) : ℝ := 1 - (i : ℝ) / b

noncomputable def level (g : G → ℝ) (b i : ℕ) : Finset G :=
  univ.filter fun x => threshold b i ≤ g x

@[simp] theorem mem_level {g : G → ℝ} {b i : ℕ} {x : G} :
    x ∈ level g b i ↔ threshold b i ≤ g x := by simp [level]

theorem level_mono (g : G → ℝ) (b : ℕ) {i j : ℕ} (h : i ≤ j) : level g b i ⊆ level g b j := by
  intro x hx
  rw [mem_level] at hx ⊢
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg b)) _) hx

theorem level_full {g : G → ℝ} (hg : ∀ x, 0 ≤ g x) {b i : ℕ} (hb : 0 < b) (hi : b ≤ i) :
    level g b i = univ := by
  apply eq_univ_of_forall
  intro x
  rw [mem_level, threshold]
  have hh : (1 : ℝ) ≤ (i : ℝ) / b := (one_le_div (by positivity)).mpr (by exact_mod_cast hi)
  linarith only [hh, hg x]

/-- Maximize the cardinality after multiplication by `tilt^(-j)`. The initial
level has density at least `2^(-t)`, which keeps the maximizer away from the
bottom of the mesh. -/
theorem tilted_level (g : G → ℝ) (hg : ∀ x, 0 ≤ g x) (t : ℕ)
    (hden : Fintype.card G ≤ 2 ^ t * (level g (mesh t) 0).card)
    (h₀ : (level g (mesh t) 0).Nonempty) :
    ∃ j : ℕ, j + 2 < mesh t ∧ ∀ l : ℕ,
      ((level g (mesh t) (j+l)).card : ℝ) ≤ tilt ^ l * (level g (mesh t) j).card := by
  let b := mesh t
  let V := level g b
  let score (i : ℕ) := ((V i).card : ℝ) / tilt ^ i
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range (b+1)) score (by simp)
  have hb : 0 < b := by dsimp [b, mesh]; omega
  have ht0 : (0 : ℝ) < tilt := by norm_num [tilt]
  have ht1 : (1 : ℝ) ≤ tilt := by norm_num [tilt]
  have hscore (i : ℕ) : score i ≤ score j := by
    by_cases hi : i ≤ b
    · exact hmax i (mem_range.mpr (by omega))
    · have hfull : V i = V b := by
        dsimp only [V]; rw [level_full hg hb (by omega : b ≤ i), level_full hg hb le_rfl]
      apply le_trans _ (hmax b (mem_range.mpr (by omega)))
      dsimp only [score]
      rw [hfull]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos ht0 _) (pow_le_pow_right₀ ht1 (by omega))
  have h0j := hscore 0
  change ((V 0).card : ℝ) / tilt ^ 0 ≤ ((V j).card : ℝ) / tilt ^ j at h0j
  simp only [pow_zero, div_one, le_div_iff₀ (pow_pos ht0 _)] at h0j
  have hnj : (V j).card ≤ Fintype.card G := card_le_univ _
  have htj : tilt ^ j ≤ (2 : ℝ) ^ t := by
    apply le_of_mul_le_mul_left (a := ((V 0).card : ℝ)) _ (Nat.cast_pos.mpr h₀.card_pos)
    change Fintype.card G ≤ 2 ^ t * (V 0).card at hden
    rw [Nat.mul_comm] at hden
    exact h0j.trans (by exact_mod_cast hnj.trans hden)
  have hblock : (2 : ℝ) ≤ tilt ^ (1000 : ℕ) := by
    calc (2 : ℝ) = 1 + (↑(1000 : ℕ) : ℝ) * (1/1000) := by norm_num
         _ ≤ _ := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/1000) 1000
  have hj' : j < 1000 * (t+1) := by
    by_contra! hj'
    have hp := pow_le_pow_left₀ (by norm_num) hblock (t+1)
    rw [← pow_mul] at hp
    have := hp.trans ((pow_le_pow_right₀ ht1 hj').trans htj)
    rw [pow_succ] at this
    linarith only [this, pow_pos (by norm_num : (0 : ℝ) < 2) t]
  refine ⟨j, by dsimp [mesh]; omega, fun l => ?_⟩
  have h := hscore (j+l)
  dsimp only [score] at h
  rw [div_le_div_iff₀ (pow_pos ht0 _) (pow_pos ht0 _), pow_add] at h
  apply le_of_mul_le_mul_right (a := tilt ^ j) _ (pow_pos ht0 _)
  linarith only [h]

variable [AddCommGroup G]

/-- The positive levels lie in `2A-A`, and the initial level contains `A`. -/
theorem level_support (A : Finset G) (hA : A.Nonempty) (b : ℕ) (hb : 0 < b) :
    A ⊆ level (averageShift A (sumIndicator A)) b 0 ∧
    ∀ i < b, level (averageShift A (sumIndicator A)) b i ⊆ (A+A)-A := by
  constructor
  · intro x hx
    have h : averageShift A (sumIndicator A) x = 1 := by
      unfold averageShift
      calc _ = (𝔼 _a ∈ A, (1 : ℝ)) := expect_congr rfl (fun a ha => if_pos (add_mem_add hx ha))
           _ = _ := expect_const hA _
    simp [mem_level, threshold, h]
  · intro i hi x hx
    by_contra hbad
    have hz : averageShift A (sumIndicator A) x = 0 := by
      unfold averageShift
      apply expect_eq_zero
      intro a ha
      apply if_neg
      exact fun h => hbad (by simpa using sub_mem_sub h ha)
    have h := mem_level.mp hx
    rw [hz, threshold] at h
    have hh := (div_lt_one (by positivity : (0 : ℝ) < b)).mpr (show (i : ℝ) < b by exact_mod_cast hi)
    linarith

end Goldbach.BohrCubic
