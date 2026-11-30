import Mathlib

-- child 1 en: Unconditional cardinality bound for quartic progression Goldbach deficit indices when the exponent excess epsilon is at least 1/4.
-- child 1 zh: 当指数容差参数 epsilon 不小于 1/4 时，证明四次多项式同余类素数对例外指标个数的无条件上界。
-- child 2 en: O(N^(3/4 + epsilon)) bound for quartic progression Goldbach deficit indices in the small-excess regime 0 < epsilon < 1/4.
-- child 2 zh: 在参数区间 0 < epsilon < 1/4 内，证明四次多项式同余类素数对例外指标个数的 O(N^(3/4 + epsilon)) 上界。

theorem Conjectures.Cuts.Cutf4da92377ca82b3b0b8d98c1
    (h_large :
      ∀ (P : Polynomial ℤ) (ε : ℝ), (1 / 4 : ℝ) ≤ ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ,
        let bad := fun n : ℕ => let m := 2 * P.eval (n : ℤ); ((d : ℤ) ∣ m - (a : ℤ) - (b : ℤ)) ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ HMod.hMod p d = a ∧ HMod.hMod q d = b;
        (Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} : ℝ) ≤ C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε))
    (h_small :
      ∀ P : Polynomial ℤ, P.natDegree = 4 → 0 < P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ε < (1 / 4 : ℝ) →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ, 1 ≤ d → (d : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ k →
          a < d → b < d → a.Coprime d → b.Coprime d →
          let bad := fun n : ℕ => let m := 2 * P.eval (n : ℤ); ((d : ℤ) ∣ m - (a : ℤ) - (b : ℤ)) ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ HMod.hMod p d = a ∧ HMod.hMod q d = b;
          (Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} : ℝ) ≤ C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε)) :
    (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 1≤d → (d:ℝ) ≤ (1+Real.log (N:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ HMod.hMod p d=a ∧ HMod.hMod q d=b; (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε)) := by
  classical
  intro P hdeg hlead k ε hε
  have hbridge : ∀ (N d a b : ℕ),
      let bad := fun n : ℕ => let m := 2 * P.eval (n : ℤ); ((d : ℤ) ∣ m - (a : ℤ) - (b : ℤ)) ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ HMod.hMod p d = a ∧ HMod.hMod q d = b
      (((Finset.Icc 1 N).filter bad).card : ℝ) ≤ (Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} : ℝ) := by
    intro N d a b bad
    let g : ↥((Finset.Icc 1 N).filter bad) → {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} :=
      fun u => ⟨⟨u.1, (Finset.mem_filter.mp u.2).1⟩, (Finset.mem_filter.mp u.2).2⟩
    have hg : Function.Injective g := fun u₁ u₂ heq =>
      Subtype.ext (congrArg (fun w => (w.1 : ℕ)) heq)
    have hnat : ((Finset.Icc 1 N).filter bad).card ≤ Nat.card {x : ↥(Finset.Icc 1 N) // bad (x : ℕ)} := by
      have hc : ((Finset.Icc 1 N).filter bad).card = Nat.card ↥((Finset.Icc 1 N).filter bad) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hc]
      exact Nat.card_le_card_of_injective g hg
    exact_mod_cast hnat
  rcases le_or_gt (1 / 4 : ℝ) ε with hge | hlt
  · obtain ⟨C, hC, hN⟩ := h_large P ε hge
    refine ⟨C, hC, fun N hN2 d a b _ _ _ _ _ _ => ?_⟩
    intro bad
    exact le_trans (hbridge N d a b) (hN N hN2 d a b)
  · obtain ⟨C, hC, hN⟩ := h_small P hdeg hlead k ε hε hlt
    refine ⟨C, hC, fun N hN2 d a b hd hlog ha hb hca hcb => ?_⟩
    intro bad
    exact le_trans (hbridge N d a b) (hN N hN2 d a b hd hlog ha hb hca hcb)
