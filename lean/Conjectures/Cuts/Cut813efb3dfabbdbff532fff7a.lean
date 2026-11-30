import Mathlib

-- child 1 en: Unconditional cardinality bound for quadratic-value prime-pair deficit indices when the exponent excess epsilon is at least 4/7.
-- child 1 zh: 当指数容差参数 epsilon 不小于 4/7 时，证明二次多项式素数对表示稀疏指标个数的无条件上界。
-- child 2 en: O(N^(3/7 + epsilon)) bound for quadratic-value prime-pair deficit indices in the small-excess regime 0 < epsilon < 4/7.
-- child 2 zh: 在参数区间 0 < epsilon < 4/7 内，证明二次多项式素数对表示稀疏指标个数的 O(N^(3/7 + epsilon)) 上界。

theorem Conjectures.Cuts.Cut813efb3dfabbdbff532fff7a
    (h_large :
      let reps := fun z : ℤ => ((Finset.Icc 2 z.toNat).filter (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat - p))).card;
      ∀ (P : Polynomial ℤ) (c : ℝ) (ε : ℝ), (4 / 7 : ℝ) ≤ ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        let bad := fun n : ℕ => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ)) ^ 2;
        (Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} : ℝ) ≤ C * (N : ℝ) ^ ((3 : ℝ) / 7 + ε))
    (h_small :
      let reps := fun z : ℤ => ((Finset.Icc 2 z.toNat).filter (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat - p))).card;
      ∀ P : Polynomial ℤ, P.natDegree = 2 → 0 < P.leadingCoeff → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < (4 / 7 : ℝ) → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        let bad := fun n : ℕ => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ)) ^ 2;
        (Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} : ℝ) ≤ C * (N : ℝ) ^ ((3 : ℝ) / 7 + ε)) :
    (by
  classical
  let reps := fun z : ℤ => ((Finset.Icc 2 z.toNat).filter (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat-p))).card
  exact ∀ P : Polynomial ℤ, P.natDegree = 2 → 0 < P.leadingCoeff → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    (((Finset.Icc 1 N).filter (fun n => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ))^2)).card : ℝ) ≤ C*(N : ℝ)^((3 : ℝ)/7+ε)) := by
  classical
  intro reps P hdeg hlead
  obtain ⟨c, hc, hs⟩ := h_small P hdeg hlead
  let pNat : ℕ → Prop := fun n : ℕ => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ)) ^ 2
  have hcard_bridge : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun n => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ))^2)).card : ℝ) ≤
      (Nat.card {x : ↥(Finset.Icc 1 N) // pNat (x : ℕ)} : ℝ) := by
    intro N
    let Sℤ := (Finset.Icc 1 N).filter (fun n => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ))^2)
    let g : ↥Sℤ → {x : ↥(Finset.Icc 1 N) // pNat (x : ℕ)} := fun u =>
      ⟨⟨u.1.toNat, by
          have hu := u.2
          rw [Finset.mem_filter] at hu
          have hmem : ∃ a ∈ Finset.Icc 1 N, (a : ℤ) = u.1 := by simpa [Bind.bind, Pure.pure] using hu.1
          rcases hmem with ⟨a, ha, hax⟩
          rw [← hax, Int.toNat_natCast]
          exact ha⟩,
       by
          have hu := u.2
          rw [Finset.mem_filter] at hu
          have hmem : ∃ a ∈ Finset.Icc 1 N, (a : ℤ) = u.1 := by simpa [Bind.bind, Pure.pure] using hu.1
          rcases hmem with ⟨a, _, hax⟩
          have hu2 := hu.2
          rw [← hax] at hu2
          dsimp only [pNat]
          simpa [← hax, Int.toNat_natCast] using hu2⟩
    have hg_inj : Function.Injective g := by
      intro u₁ u₂ heq
      have hv : u₁.1.toNat = u₂.1.toNat := congrArg (fun w => (w.1 : ℕ)) heq
      have hu₁ := u₁.2; have hu₂ := u₂.2
      rw [Finset.mem_filter] at hu₁ hu₂
      have hm₁ : ∃ a₁ ∈ Finset.Icc 1 N, (a₁ : ℤ) = u₁.1 := by simpa [Bind.bind, Pure.pure] using hu₁.1
      have hm₂ : ∃ a₂ ∈ Finset.Icc 1 N, (a₂ : ℤ) = u₂.1 := by simpa [Bind.bind, Pure.pure] using hu₂.1
      rcases hm₁ with ⟨a₁, _, ha₁⟩; rcases hm₂ with ⟨a₂, _, ha₂⟩
      apply Subtype.ext
      rw [← ha₁, ← ha₂]
      simp only [← ha₁, ← ha₂, Int.toNat_natCast] at hv
      rw [hv]
    have hnat : Sℤ.card ≤ Nat.card {x : ↥(Finset.Icc 1 N) // pNat (x : ℕ)} := by
      have hc1 : Sℤ.card = Nat.card ↥Sℤ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hc1]
      exact Nat.card_le_card_of_injective g hg_inj
    exact_mod_cast hnat
  refine ⟨c, hc, fun ε hε => ?_⟩
  rcases le_or_gt (4 / 7 : ℝ) ε with hge | hlt
  · obtain ⟨C, hC, hN⟩ := h_large P c ε hge
    exact ⟨C, hC, fun N hN2 => le_trans (hcard_bridge N) (hN N hN2)⟩
  · obtain ⟨C, hC, hN⟩ := hs ε hε hlt
    exact ⟨C, hC, fun N hN2 => le_trans (hcard_bridge N) (hN N hN2)⟩
