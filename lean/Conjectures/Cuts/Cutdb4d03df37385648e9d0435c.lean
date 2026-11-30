import Mathlib

open Classical
open scoped BigOperators

-- child 1 zh: 在 GRH 下，自对偶特征族的中心化加权实迹至少为负的族大小乘冻结误差预算。
-- child 1 en: Under GRH the centered weighted real trace over self-dual characters is bounded below by minus its cardinality times the frozen error budget.
-- child 2 zh: 在 GRH 下，非自对偶特征族的中心化加权实迹满足相应下界，允许族内抵消。
-- child 2 en: Under GRH the complementary non-self-dual family satisfies the analogous lower real-trace bound, retaining cancellation within the family.

theorem Conjectures.Cuts.Cutdb4d03df37385648e9d0435c
    (hSelf :
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (a : ℕ),
        (100 : ℝ) ≤ x → 3 ≤ q → a.Coprime q →
        -(Nat.card {χ : DirichletCharacter ℂ q // χ ^ (2 : ℕ) = 1} : ℝ) *
          (Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))) ≤
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ^ (2 : ℕ) = 1),
          (χ ((a : ZMod q)⁻¹) *
            ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
              if χ = 1 then (x : ℂ) else 0)).re)
    (hNonSelf :
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (a : ℕ),
        (100 : ℝ) ≤ x → 3 ≤ q → a.Coprime q →
        -(Nat.card {χ : DirichletCharacter ℂ q // χ ^ (2 : ℕ) ≠ 1} : ℝ) *
          (Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))) ≤
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ^ (2 : ℕ) ≠ 1),
          (χ ((a : ZMod q)⁻¹) *
            ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
              if χ = 1 then (x : ℂ) else 0)).re) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → -(√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) ≤ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient) := by
  classical
  intro hGRH x q a hx hq hcop
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  let S : Finset ℕ := Finset.Icc 1 ⌊x⌋₊
  let B : ℝ := Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
    Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
    (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))
  let F : DirichletCharacter ℂ q → ℝ := fun χ =>
    (χ ((a : ZMod q)⁻¹) *
      ((∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        if χ = 1 then (x : ℂ) else 0)).re
  let A := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ^ (2 : ℕ) = 1)
  let C := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ^ (2 : ℕ) ≠ 1)
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have hweighted :
      (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) =
      (q.totient : ℂ) *
        ∑ n ∈ S.filter (fun n => Nat.ModEq q n a), (ArithmeticFunction.vonMangoldt n : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have ho := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q)
    have heq : ((a : ZMod q) = (n : ZMod q)) ↔ Nat.ModEq q n a := by
      rw [eq_comm]
      exact ZMod.natCast_eq_natCast_iff n a q
    simp only [heq] at ho
    calc
      (∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) =
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ hχ
        ring
      _ = if Nat.ModEq q n a then (q.totient : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0 := by
        rw [ho]
        by_cases h : Nat.ModEq q n a <;> simp [h, mul_comm]
  have hone : (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) = 1 := by
    have h := congrArg (fun z : ZMod q => (1 : DirichletCharacter ℂ q) z)
      (ZMod.inv_mul_of_unit (a : ZMod q) hunit)
    simpa only [map_mul, map_one, MulChar.one_apply hunit, mul_one] using h
  have hcenter :
      (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * (if χ = 1 then (x : ℂ) else 0)) = (x : ℂ) := by
    simp [mul_ite, hone]
  have htraceC :
      (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) *
          ((∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
            if χ = 1 then (x : ℂ) else 0)) =
      (q.totient : ℂ) *
        (∑ n ∈ S.filter (fun n => Nat.ModEq q n a), (ArithmeticFunction.vonMangoldt n : ℂ)) -
        (x : ℂ) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hweighted, hcenter]
  have htraceR : (∑ χ : DirichletCharacter ℂ q, F χ) =
      (q.totient : ℝ) *
        (∑ n ∈ S.filter (fun n => Nat.ModEq q n a), ArithmeticFunction.vonMangoldt n) - x := by
    have h := congrArg Complex.re htraceC
    simpa [F, map_sum] using h
  have hsum : (∑ χ ∈ A, F χ) + (∑ χ ∈ C, F χ) = ∑ χ : DirichletCharacter ℂ q, F χ :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ ^ (2 : ℕ) = 1) F
  have hcount : (A.card : ℝ) + (C.card : ℝ) = (q.totient : ℝ) := by
    have hn : A.card + C.card = Fintype.card (DirichletCharacter ℂ q) := by
      simpa [A, C] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
        (fun χ : DirichletCharacter ℂ q => χ ^ (2 : ℕ) = 1)
    have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    exact_mod_cast hn.trans hc
  have hself := hSelf hGRH x q a hx hq hcop
  have hnonself := hNonSelf hGRH x q a hx hq hcop
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hself hnonself
  change -(A.card : ℝ) * B ≤ ∑ χ ∈ A, F χ at hself
  change -(C.card : ℝ) * B ≤ ∑ χ ∈ C, F χ at hnonself
  have htotal : -(q.totient : ℝ) * B ≤
      (q.totient : ℝ) *
        (∑ n ∈ S.filter (fun n => Nat.ModEq q n a), ArithmeticFunction.vonMangoldt n) - x := by
    have h := add_le_add hself hnonself
    rw [hsum, htraceR] at h
    nlinarith [congrArg (fun t : ℝ => t * B) hcount]
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  change -B ≤ (∑ n ∈ S.filter (fun n => Nat.ModEq q n a), ArithmeticFunction.vonMangoldt n) -
    x / (q.totient : ℝ)
  apply (mul_le_mul_iff_right₀ hphi).mp
  calc
    (q.totient : ℝ) * (-B) = -(q.totient : ℝ) * B := by ring
    _ ≤ (q.totient : ℝ) *
        (∑ n ∈ S.filter (fun n => Nat.ModEq q n a), ArithmeticFunction.vonMangoldt n) - x := htotal
    _ = (q.totient : ℝ) *
        ((∑ n ∈ S.filter (fun n => Nat.ModEq q n a), ArithmeticFunction.vonMangoldt n) -
          x / (q.totient : ℝ)) := by
      field_simp [ne_of_gt hphi]
