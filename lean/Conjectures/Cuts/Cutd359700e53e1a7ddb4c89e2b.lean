import Mathlib

-- child 1 en: For every compatible integer target, a prime representation prescribing both residues exists exactly when one prescribing the first residue exists.
-- child 1 zh: 对任意相容整数目标，指定两个素数剩余类的表示存在，当且仅当只指定第一个素数剩余类的表示存在。
-- child 2 en: For compatible quartic targets and moduli at least two, bound the exceptional indices uniformly when only the first prime residue is prescribed.
-- child 2 zh: 对模数至少为二的相容四次目标，只指定第一个素数的剩余类，统一估计例外指标数。

theorem Conjectures.Cuts.Cutd359700e53e1a7ddb4c89e2b
    (h₁ : ∀ (m : ℤ) (d a b : ℕ), a < d → b < d → (d : ℤ) ∣ m - a - b →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a ∧ q % d = b) ↔
       (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a)))
    (h₂ : ∀ P : Polynomial ℤ, P.natDegree = 4 → 0 < P.leadingCoeff →
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log N) ^ k →
      a < d → b < d → a.Coprime d → b.Coprime d →
      let bad := fun n : ℕ =>
        let m := 2 * P.eval (n : ℤ)
        (d : ℤ) ∣ m - a - b ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
      ∀ [DecidablePred bad], (((Finset.Icc 1 N).filter bad).card : ℝ) ≤ C * N ^ (3/4 + ε)) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℕ) (x5 : ℝ),         (0 : ℝ) < x5 →           ∃ (x7 : ℝ),             (0 : ℝ) < x7 ∧               ∀ (x8 : ℕ),                 (2 : ℕ) ≤ x8 →                   ∀ (x10 x11 x12 : ℕ),                     (2 : ℕ) ≤ x10 →                       ↑x10 ≤ ((1 : ℝ) + Real.log ↑x8) ^ x4 →                         x11 < x10 →                           x12 < x10 →                             x11.Coprime x10 →                               x12.Coprime x10 →                                 have x19 : ℕ → Prop := fun (x19 : ℕ) =>                                   have x20 : ℤ := (2 : ℤ) * Polynomial.eval (↑x19) x1;                                   ↑x10 ∣ x20 - ↑x11 - ↑x12 ∧ ¬∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ ↑x21 + ↑x22 = x20 ∧ x21 % x10 = x11 ∧ x22 % x10 = x12;                                 ∀ [x20 : DecidablePred x19], ↑(Finset.filter x19 (Finset.Icc (1 : ℕ) x8)).card ≤ x7 * ↑x8 ^ ((3 / 4 : ℝ) + x5)) := by
  classical
  intro P degree lead k ε he
  obtain ⟨C, hC, estimate⟩ := h₂ P degree lead k ε he
  refine ⟨C, hC, ?_⟩
  intro N hN d a b hd size ha hb hda hdb
  let target (n : ℕ) : ℤ := 2 * P.eval (n : ℤ)
  let single := fun n : ℕ =>
    (d : ℤ) ∣ target n - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = target n ∧ p % d = a
  let both := fun n : ℕ =>
    (d : ℤ) ∣ target n - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = target n ∧ p % d = a ∧ q % d = b
  change ∀ [DecidablePred both], (((Finset.Icc 1 N).filter both).card : ℝ) ≤ _
  intro dec
  have equiv (n : ℕ) : both n ↔ single n := by
    constructor
    · rintro ⟨hc, miss⟩
      exact ⟨hc, fun h => miss ((h₁ (target n) d a b ha hb hc).mpr h)⟩
    · rintro ⟨hc, miss⟩
      exact ⟨hc, fun h => miss ((h₁ (target n) d a b ha hb hc).mp h)⟩
  have same : (Finset.Icc 1 N).filter both = (Finset.Icc 1 N).filter single := by
    ext n
    simp only [Finset.mem_filter, equiv]
  rw [same]
  exact estimate N hN d a b hd size ha hb hda hdb
