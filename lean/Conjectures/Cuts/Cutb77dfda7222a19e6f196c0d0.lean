import Mathlib

/- L-goldbach-cut-beb0a2ac68700a43ff11315b, module Conjectures.Cuts.Cutb77dfda7222a19e6f196c0d0.
   child 1 zh: 解析核心：对至少为 24 的偶数 x2，存在不超过 x2 的素数 p，使 x2 - 10 - p 与 x2 - 20 - p 两者至少有一个为素数。
   child 1 en: Analytic core: for an even x2 at least 24, there is a prime p at most x2 such that at least one of x2 - 10 - p and x2 - 20 - p is prime.
   child 2 zh: 记账：五个指数全取 0 时，五个二幂之和等于 10。
   child 2 en: Bookkeeping: with all five exponents equal to 0 the sum of the five powers of two is 10.
   child 3 zh: 记账：五个指数全取 1 时，五个二幂之和等于 20。
   child 3 en: Bookkeeping: with all five exponents equal to 1 the sum of the five powers of two is 20.
   The witness picks the all-zero vector when x2 - 10 - p is prime and the
   all-one vector otherwise, using the matching bookkeeping sum, so the
   disjunctive analytic core plus the two identities imply the parent. -/


theorem Conjectures.Cuts.Cutb77dfda7222a19e6f196c0d0
    (h₁ : ∀ (x2 : ℕ), Even x2 → (24 : ℕ) ≤ x2 → ∃ (p : ℕ), p ≤ x2 ∧ Nat.Prime p ∧
      (Nat.Prime (x2 - (10 : ℕ) - p) ∨ Nat.Prime (x2 - (20 : ℕ) - p)))
    (h₂ : ∀ (_x2 : ℕ), (∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ ((fun (_ : Fin (5 : ℕ)) => (0 : ℕ)) x6 + (1 : ℕ))) = (10 : ℕ))
    (h₃ : ∀ (_x2 : ℕ), (∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ ((fun (_ : Fin (5 : ℕ)) => (1 : ℕ)) x6 + (1 : ℕ))) = (20 : ℕ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card) := by
  refine ⟨24, fun x2 hx hev => ?_⟩
  obtain ⟨p, hple, hpp, hdisj⟩ := h₁ x2 hev hx
  have hmem1 : p ∈ Finset.range (x2 + (1 : ℕ)) := Finset.mem_range.mpr (by omega)
  rcases hdisj with hq | hq
  · -- all-zero exponents: power sum 10
    have hsum := h₂ 0
    have hmem2 : (fun (_ : Fin (5 : ℕ)) => (0 : ℕ)) ∈
        Fintype.piFinset (fun (_ : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) :=
      Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (by omega))
    have hmem : (p, fun (_ : Fin (5 : ℕ)) => (0 : ℕ)) ∈
        (Finset.range (x2 + (1 : ℕ))).product
          (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) :=
      Finset.mem_product.mpr ⟨hmem1, hmem2⟩
    refine Finset.card_pos.mpr ⟨(p, fun (_ : Fin (5 : ℕ)) => (0 : ℕ)),
      Finset.mem_filter.mpr ⟨hmem, hpp, ?_⟩⟩
    rw [hsum]
    have hsub : x2 - (p + (10 : ℕ)) = x2 - (10 : ℕ) - p := by omega
    rw [hsub]
    exact hq
  · -- all-one exponents: power sum 20
    have hsum := h₃ 0
    have hmem2 : (fun (_ : Fin (5 : ℕ)) => (1 : ℕ)) ∈
        Fintype.piFinset (fun (_ : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) :=
      Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (by omega))
    have hmem : (p, fun (_ : Fin (5 : ℕ)) => (1 : ℕ)) ∈
        (Finset.range (x2 + (1 : ℕ))).product
          (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) :=
      Finset.mem_product.mpr ⟨hmem1, hmem2⟩
    refine Finset.card_pos.mpr ⟨(p, fun (_ : Fin (5 : ℕ)) => (1 : ℕ)),
      Finset.mem_filter.mpr ⟨hmem, hpp, ?_⟩⟩
    rw [hsum]
    have hsub : x2 - (p + (20 : ℕ)) = x2 - (20 : ℕ) - p := by omega
    rw [hsub]
    exact hq
