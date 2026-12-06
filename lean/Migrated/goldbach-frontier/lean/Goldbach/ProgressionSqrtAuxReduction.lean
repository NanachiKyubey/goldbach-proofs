import Goldbach.ProgressionAuxReduction

namespace Goldbach.ProgressionSqrt

open Finset Progression
open scoped Classical

/-- An injective relabeling that preserves and reflects equal sums preserves energy. -/
lemma addEnergy_image_eq (A : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (A : Set ℕ))
    (hsum : ∀ ⦃a b c d : ℕ⦄, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      (f a + f c = f b + f d ↔ a + c = b + d)) :
    addEnergy (A.image f) (A.image f) = addEnergy A A := by
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let F := Prod.map (Prod.map f f) (Prod.map f f)
  have hprod : Q.image F = ((A.image f ×ˢ A.image f) ×ˢ (A.image f ×ˢ A.image f)) := by
    simp only [Q, F, prodMap_image_product]
  have hF : Set.InjOn F (Q : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨a,b⟩,c,d⟩ h₁ ⟨⟨a',b'⟩,c',d'⟩ h₂ h
    simp only [Q, mem_coe, mem_product] at h₁ h₂
    simp only [F, Prod.map_apply, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (hf h₁.1.1 h₂.1.1 h.1.1) (hf h₁.1.2 h₂.1.2 h.1.2))
      (Prod.ext (hf h₁.2.1 h₂.2.1 h.2.1) (hf h₁.2.2 h₂.2.2 h.2.2))
  have hp : (Q.filter fun p => (F p).1.1 + (F p).2.1 = (F p).1.2 + (F p).2.2) =
      Q.filter (fun p => p.1.1 + p.2.1 = p.1.2 + p.2.2) := by
    refine filter_congr ?_
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [Q, mem_product] at h
    exact hsum h.1.1 h.1.2 h.2.1 h.2.2
  unfold addEnergy
  rw [← hprod, filter_image, hp, card_image_of_injOn (hF.mono (filter_subset _ _))]

lemma addEnergy_le_card_cube (A : Finset ℕ) : addEnergy A A ≤ A.card ^ 3 := by
  have hcard : (A ×ˢ A ×ˢ A).card = A.card ^ 3 := by simp only [card_product]; ring
  rw [← hcard, addEnergy]
  refine card_le_card_of_injOn (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.1, p.1.2, p.2.1)) ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.1⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h₁ ⟨⟨a',b'⟩,c',d'⟩ h₂ h
    simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1, h.2.1⟩, h.2.2, by omega⟩

lemma card_pow_four_of_card_le {X H N : ℕ} (hX : 3 ≤ X) (hH : 0 < H)
    (A : Finset ℕ) (hA : A.card ≤ N) (B : ℕ) :
    (A.card : ℝ) ^ 4 ≤
      (N : ℝ) ^ 2 * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ) := by
  have hE : (A.card : ℝ) ^ 2 ≤ (addEnergy A A : ℝ) := by exact_mod_cast le_addEnergy_self (s := A)
  have hC : (A.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hA) 2
  have hs : 1 ≤ Real.sqrt (H : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ H from hH))
  have hl : 1 ≤ Real.log (2 * (X : ℝ)) ^ B := one_le_pow₀ (log_scale_ge_one hX)
  calc
    _ = (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * (addEnergy A A : ℝ) := mul_le_mul hC hE (sq_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact (le_mul_of_one_le_right (sq_nonneg _) hs).trans
        (le_mul_of_one_le_right (by positivity) hl)

/-- A largest piece of a short-interval subdivision carries at least a fixed fraction
of the indices. Its translation can only decrease the energy relative to the full set. -/
theorem reduce_energy_to_short {E : ℕ → Finset ℕ} (hE : ∀ X, E X ⊆ Icc X (2 * X))
    {C : ℝ} {B : ℕ} (hC : 1 ≤ C)
    (hshort : ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d → 0 < H → 32 * (d * H) ≤ X →
      X ≤ n₀ → n₀ ≤ 2 * X → A ⊆ hits (E X) n₀ d H →
      (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ)) :
    ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d → A ⊆ hits (E X) n₀ d H →
      (A.card : ℝ) ^ 4 ≤ (64 : ℝ) ^ 4 * C * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B *
        (addEnergy A A : ℝ) := by
  intro X n₀ d H A hX hd hsub
  let L := Real.log (2 * (X : ℝ))
  have hL : 1 ≤ L := log_scale_ge_one hX
  rcases A.eq_empty_or_nonempty with rfl | hA₀
  · simp
  have hA (j : ℕ) (hj : j ∈ A) : j < H ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X := by
    have h := mem_filter.mp (hsub hj)
    exact ⟨mem_range.mp h.1, mem_Icc.mp (hE X h.2)⟩
  let j₀ := A.min' hA₀
  have hj₀ : j₀ ∈ A := min'_mem _ _
  have hH : 0 < H := (Nat.zero_le j₀).trans_lt (hA j₀ hj₀).1
  have hgap (j : ℕ) (hj : j ∈ A) : d * (j - j₀) ≤ X := by
    have hmin : j₀ ≤ j := min'_le _ _ hj
    have hbound := (hA j hj).2.2
    have hstart := (hA j₀ hj₀).2.1
    rw [Nat.mul_sub_left_distrib]
    omega
  let K := X / (32 * d)
  have hdiv : X < 32 * d * (K + 1) := Nat.lt_mul_div_succ X (Nat.mul_pos (by decide) hd)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have hsmall : X < 32 * d := by simpa [hK] using hdiv
    have hcard : A.card ≤ 32 := by
      rw [← card_range 32]
      apply card_le_card_of_injOn (fun j => j - j₀)
      · intro j hj
        apply mem_range.mpr
        have hm : d * (j - j₀) < d * 32 := by
          simpa [Nat.mul_comm d 32] using (hgap j hj).trans_lt hsmall
        exact Nat.lt_of_mul_lt_mul_left hm
      · intro i hi j hj hij
        have hi' : j₀ ≤ i := min'_le _ _ hi
        have hj' : j₀ ≤ j := min'_le _ _ hj
        change i - j₀ = j - j₀ at hij
        omega
    have hc : (32 : ℝ) ^ 2 ≤ (64 : ℝ) ^ 4 * C := by
      calc
        _ ≤ (64 : ℝ) ^ 4 := by norm_num
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hC
    exact (card_pow_four_of_card_le hX hH A hcard B).trans (by
      gcongr
      simpa only [Nat.cast_ofNat] using hc)
  let bucket (j : ℕ) := (j - j₀) / K
  let piece (k : ℕ) := A.filter (fun j => bucket j = k)
  have hmem (j : ℕ) (hj : j ∈ A) : bucket j ∈ range 64 := by
    apply mem_range.mpr
    have hKK : K + 1 ≤ 2 * K := by omega
    have hb : X < d * (64 * K) := hdiv.trans_le (by
      calc
        32 * d * (K + 1) ≤ 32 * d * (2 * K) := Nat.mul_le_mul_left _ hKK
        _ = _ := by ring)
    have h := Nat.lt_of_mul_lt_mul_left ((hgap j hj).trans_lt hb)
    exact (Nat.div_lt_iff_lt_mul hK).mpr (by simpa [Nat.mul_comm K 64] using h)
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range 64) (fun k => (piece k).card) ⟨0, by decide⟩
  let D := piece k
  have hcount : A.card ≤ 64 * D.card := by
    calc
      A.card = ∑ l ∈ range 64, (piece l).card := card_eq_sum_card_fiberwise hmem
      _ ≤ ∑ _l ∈ range 64, D.card := sum_le_sum fun l hl => hmax l hl
      _ = _ := by simp
  have hD : D.Nonempty := card_pos.mp (by have := hA₀.card_pos; omega)
  let i := D.min' hD
  have hi : i ∈ D := min'_mem _ _
  have hiA := (mem_filter.mp hi).1
  have hiH := (hA i hiA).1
  have hij₀ : j₀ ≤ i := min'_le _ _ hiA
  let J := min H K
  have hJ : 0 < J := lt_min hH hK
  have hdJ : 32 * (d * J) ≤ X := by
    calc
      32 * (d * J) ≤ 32 * (d * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_right _ _))
      _ = X / (32 * d) * (32 * d) := by dsimp [K]; ring
      _ ≤ X := Nat.div_mul_le_self _ _
  let A' := D.image (fun j => j - i)
  have hsub' : A' ⊆ hits (E X) (n₀ + d * i) d J := by
    rintro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    have hjA := (mem_filter.mp hj).1
    have hjH := (hA j hjA).1
    have hij : i ≤ j := min'_le _ _ hj
    have hj₀' : j₀ ≤ j := min'_le _ _ hjA
    have hlow : k * K ≤ i - j₀ := by
      apply (Nat.le_div_iff_mul_le hK).mp
      exact le_of_eq (mem_filter.mp hi).2.symm
    have hhigh : j - j₀ < (k + 1) * K := by
      apply (Nat.div_lt_iff_lt_mul hK).mp
      exact (mem_filter.mp hj).2 ▸ Nat.lt_succ_self k
    have hlt : j - i < J := by
      apply lt_min
      · omega
      · rw [Nat.add_mul, Nat.one_mul] at hhigh
        omega
    have htarget : n₀ + d * i + d * (j - i) = n₀ + d * j := by
      rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hij]
    exact mem_filter.mpr ⟨mem_range.mpr hlt, htarget ▸ (mem_filter.mp (hsub hjA)).2⟩
  have hinj : Set.InjOn (fun j => j - i) (D : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : i ≤ x := min'_le _ _ hx
    have hy' : i ≤ y := min'_le _ _ hy
    change x - i = y - i at hxy
    omega
  have hcard' : A'.card = D.card := card_image_of_injOn hinj
  have hEnergy : addEnergy A' A' ≤ addEnergy A A := by
    have he := addEnergy_image_eq D (fun j => j - i) hinj (by
      intro a b c e ha hb hc he
      have ha' : i ≤ a := min'_le _ _ ha
      have hb' : i ≤ b := min'_le _ _ hb
      have hc' : i ≤ c := min'_le _ _ hc
      have he' : i ≤ e := min'_le _ _ he
      omega)
    exact he.le.trans (addEnergy_mono (filter_subset _ _) (filter_subset _ _))
  have hp := hshort X (n₀ + d * i) d J A' hX hd hJ hdJ (hA i hiA).2.1 (hA i hiA).2.2 hsub'
  rw [hcard'] at hp
  have hcast : (A.card : ℝ) ≤ 64 * (D.card : ℝ) := by exact_mod_cast hcount
  have hlen : Real.sqrt (J : ℝ) ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_left _ _))
  have henergy : (addEnergy A' A' : ℝ) ≤ (addEnergy A A : ℝ) := Nat.cast_le.mpr hEnergy
  have hp' : (D.card : ℝ) ^ 4 ≤ C * Real.sqrt H * L ^ B * (addEnergy A A : ℝ) :=
    hp.trans (by gcongr)
  calc
    _ ≤ (64 * (D.card : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
    _ = (64 : ℝ) ^ 4 * (D.card : ℝ) ^ 4 := by rw [mul_pow]
    _ ≤ (64 : ℝ) ^ 4 * (C * Real.sqrt H * L ^ B * (addEnergy A A : ℝ)) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by ring

end Goldbach.ProgressionSqrt
