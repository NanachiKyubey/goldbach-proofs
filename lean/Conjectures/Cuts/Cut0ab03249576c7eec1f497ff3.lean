import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- child 1 zh: 解析核心：偶数 x2 至少为 14 时，x2 减 10 有一个哥德巴赫表示，且见证不超过 x2。
-- child 1 en: Analytic core: for an even x2 at least 14, x2 minus 10 has a Goldbach representation
-- whose witness is at most x2.
-- child 2 zh: 记账：五个指数全取 0 时，2 的幂之和等于 10。
-- child 2 en: Bookkeeping: with all five exponents equal to 0 the sum of powers of two is 10.

theorem Conjectures.Cuts.Cut0ab03249576c7eec1f497ff3
    (h₁ : ∀ (x2 : ℕ), Even x2 → (14 : ℕ) ≤ x2 → ∃ (x5 : ℕ), x5 ≤ x2 ∧ Nat.Prime x5 ∧ Nat.Prime (x2 - (10 : ℕ) - x5))
    (h₂ : ∀ (x2 : ℕ), (14 : ℕ) ≤ x2 → (∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ ((fun (_ : Fin (5 : ℕ)) => (0 : ℕ)) x6 + (1 : ℕ))) = (10 : ℕ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card) := by
  refine ⟨14, ?_⟩
  intro x2 hx hev
  obtain ⟨p, hp, hpr1, hpr2⟩ := h₁ x2 hev hx
  have hsum := h₂ x2 hx
  have hmem1 : p ∈ Finset.range (x2 + (1 : ℕ)) := Finset.mem_range.mpr (by omega)
  have hmem2 : (fun (_ : Fin (5 : ℕ)) => (0 : ℕ)) ∈
      Fintype.piFinset (fun (_ : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) :=
    Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (by omega))
  have hmem : (p, fun (_ : Fin (5 : ℕ)) => (0 : ℕ)) ∈
      (Finset.range (x2 + (1 : ℕ))).product
        (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) :=
    Finset.mem_product.mpr ⟨hmem1, hmem2⟩
  refine Finset.card_pos.mpr ⟨(p, fun (_ : Fin (5 : ℕ)) => (0 : ℕ)),
    Finset.mem_filter.mpr ⟨hmem, hpr1, ?_⟩⟩
  rw [hsum]
  have hsub : x2 - (p + (10 : ℕ)) = x2 - (10 : ℕ) - p := by omega
  rw [hsub]
  exact hpr2
