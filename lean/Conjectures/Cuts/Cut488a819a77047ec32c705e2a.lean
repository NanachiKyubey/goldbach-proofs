import Mathlib

open scoped BigOperators Classical

-- child 1 zh: 无界素数四抛物线的可变奇数阶 Bonferroni 正性证书，截断阶数至多为冲突数的一半。
-- child 1 en: Variable odd-order Bonferroni certificates for four parabolas at unbounded primes, truncated at most halfway.
-- child 2 zh: 任意有限三元冲突族的奇数阶 Bonferroni 和，不超过无冲突定长子集数。
-- child 2 en: Odd Bonferroni sums lower-bound the number of fixed-size subsets avoiding every finite triple event.

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cut488a819a77047ec32c705e2a
  (h₁ : ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p ∧
    ∃ a b : ZMod p, a ≠ 0 ∧ ∃ c : Fin 4 → ZMod p, Function.Injective c ∧
      let X : Fin p × Fin 4 → ZMod p := fun u => (u.1.val : ZMod p)
      let Y : Fin p × Fin 4 → ZMod p := fun u => a * X u ^ 2 + b * X u + c u.2
      let point : Fin p × Fin 4 → ℕ × ℕ := fun u => (u.1.val, (Y u).val)
      let col : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun u v w =>
        ((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ)) =
          ((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ))
      let E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × (Fin p × Fin 4)) :=
        Finset.univ.filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
            col (point t.1) (point t.2.1) (point t.2.2))
      ∃ k r : ℕ, (3 / 2 + δ : ℝ) * (p : ℝ) ≤ (k : ℝ) ∧
        2 * (2 * r + 1) ≤ E.card ∧ 0 < (∑ F ∈ E.powerset.filter (fun F => F.card ≤ 2 * r + 1),
          (-1 : ℤ) ^ F.card *
            (let u := (F.biUnion (fun t => {t.1, t.2.1, t.2.2})).card
             if u ≤ k then (Nat.choose (4 * p - u) (k - u) : ℤ) else 0)))
  (h₂ : ∀ (p k r : ℕ)
    (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × (Fin p × Fin 4))),
    (∑ F ∈ E.powerset.filter (fun F => F.card ≤ 2 * r + 1),
          (-1 : ℤ) ^ F.card *
            (let u := (F.biUnion (fun t => {t.1, t.2.1, t.2.2})).card
             if u ≤ k then (Nat.choose (4 * p - u) (k - u) : ℤ) else 0)) ≤ (Nat.card { S : Finset (Fin p × Fin 4) //
        S.card = k ∧ ∀ t ∈ E, ¬ (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S) } : ℤ)) :
  (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℕ),       ∃ (x3 : ℕ),         x2 < x3 ∧           Nat.Prime x3 ∧             ∃ (x4 : ZMod x3) (x5 : ZMod x3),               x4 ≠ (0 : ZMod x3) ∧                 ∃ (x6 : Fin (4 : ℕ) → ZMod x3),                   Function.Injective x6 ∧                     ∃ (x7 : Finset (Fin x3 × Fin (4 : ℕ))),                       (↑x7.card : ℝ) ≤ ((5 / 2 : ℝ) - x1) * (↑x3 : ℝ) ∧                         have x8 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x8 : Fin x3 × Fin (4 : ℕ)) => (↑(↑x8.1 : ℕ) : ZMod x3);                         have x9 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x9 : Fin x3 × Fin (4 : ℕ)) => x4 * x8 x9 ^ (2 : ℕ) + x5 * x8 x9 + x6 x9.2;                         have x10 : Fin x3 × Fin (4 : ℕ) → ℕ × ℕ := fun (x10 : Fin x3 × Fin (4 : ℕ)) => ((↑x10.1 : ℕ), (x9 x10).val);                         have x11 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x11 x12 x13 : ℕ × ℕ) => ((↑x12.1 : ℤ) - (↑x11.1 : ℤ)) * ((↑x13.2 : ℤ) - (↑x11.2 : ℤ)) = ((↑x12.2 : ℤ) - (↑x11.2 : ℤ)) * ((↑x13.1 : ℤ) - (↑x11.1 : ℤ));                         have x12 : Fin x3 × Fin (4 : ℕ) → Fin x3 × Fin (4 : ℕ) → Fin x3 × Fin (4 : ℕ) → Prop := fun (x12 x13 x14 : Fin x3 × Fin (4 : ℕ)) =>                           if x12.1 = x13.1 then x14.1 = x12.1                           else                             have x15 : ZMod x3 := (x9 x13 - x9 x12) * (x8 x13 - x8 x12)⁻¹;                             have x16 : ZMod x3 := x9 x12 - x15 * x8 x12;                             ((2 : ZMod x3) * x4 * x8 x14 + x5 - x15) ^ (2 : ℕ) = (x5 - x15) ^ (2 : ℕ) - (4 : ZMod x3) * x4 * (x6 x14.2 - x16);                         ∀ (x13 x14 x15 : Fin x3 × Fin (4 : ℕ)), x13 ≠ x14 → x13 ≠ x15 → x14 ≠ x15 → x12 x13 x14 x15 → x11 (x10 x13) (x10 x14) (x10 x15) → x13 ∈ x7 ∨ x14 ∈ x7 ∨ x15 ∈ x7) := by
  classical
  rcases h₁ with ⟨δ, hδ, hfamily⟩
  refine ⟨δ, hδ, ?_⟩
  intro B
  rcases hfamily B with ⟨p, hBp, hp, a, b, ha, c, hc, hdata⟩
  let X : Fin p × Fin 4 → ZMod p := fun u => (u.1.val : ZMod p)
  let Y : Fin p × Fin 4 → ZMod p := fun u => a * X u ^ 2 + b * X u + c u.2
  let point : Fin p × Fin 4 → ℕ × ℕ := fun u => (u.1.val, (Y u).val)
  let col : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun u v w =>
    ((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ)) =
      ((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ))
  let cand : (Fin p × Fin 4) → (Fin p × Fin 4) → (Fin p × Fin 4) → Prop :=
    fun u v w => if u.1 = v.1 then w.1 = u.1 else
      let slope : ZMod p := (Y v - Y u) * (X v - X u)⁻¹
      let intercept : ZMod p := Y u - slope * X u
      (2 * a * X w + b - slope) ^ 2 =
        (b - slope) ^ 2 - 4 * a * (c w.2 - intercept)
  let E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × (Fin p × Fin 4)) :=
    Finset.univ.filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        col (point t.1) (point t.2.1) (point t.2.2))
  rcases hdata with ⟨k, r, hk, _hcut, hpositive⟩
  have hbound := h₂ p k r E
  dsimp only at hbound
  have hcount := lt_of_lt_of_le (a := (0 : ℤ))
    (by simpa only [E, col, point, Y, X] using hpositive) hbound
  obtain ⟨⟨S, hcard, hsafe⟩⟩ :=
    (Nat.card_pos_iff.mp (Int.natCast_pos.mp hcount)).1
  refine ⟨p, hBp, hp, a, b, ha, c, hc, Sᶜ, ?_, ?_⟩
  · have htotal : S.card + Sᶜ.card = 4 * p := by
      simp [Fintype.card_prod, Nat.mul_comm]
    have htotalR : (S.card : ℝ) + (Sᶜ.card : ℝ) = 4 * (p : ℝ) := by
      exact_mod_cast htotal
    rw [hcard] at htotalR
    linarith
  · change ∀ u v w : Fin p × Fin 4, u ≠ v → u ≠ w → v ≠ w →
      cand u v w → col (point u) (point v) (point w) →
        u ∈ Sᶜ ∨ v ∈ Sᶜ ∨ w ∈ Sᶜ
    intro u v w huv huw hvw _hcan hcol
    have hevent : (u, v, w) ∈ E := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huv, huw, hvw, hcol⟩
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · by_cases hw : w ∈ S
        · exact False.elim (hsafe (u, v, w) hevent ⟨hu, hv, hw⟩)
        · exact Or.inr (Or.inr (Finset.mem_compl.mpr hw))
      · exact Or.inr (Or.inl (Finset.mem_compl.mpr hv))
    · exact Or.inl (Finset.mem_compl.mpr hu)
