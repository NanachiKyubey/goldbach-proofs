import Mathlib

open MeasureTheory

-- child 1 zh: 对正首项四次多项式，从二进指标块内各值窗口的单余类例外计数一致界推出全段例外计数界。
-- child 1 en: Recover the global single-residue exception bound for positive-leading quartics from uniform counts in value windows on dyadic index blocks.
-- child 2 zh: 对任意四次整系数多项式和任意指标子集，证明其指数和的八阶矩至多为区间长度的一加任意正数次幂乘以子集大小的四次方及常数。
-- child 2 en: Bound the eighth moment of a quartic exponential sum on any subset by its fourth power of cardinality times the interval length to the power one plus any positive slack.
-- child 3 zh: 对每个值窗口内相容且无指定素数表示的指标子集，用其四次指数和八阶矩乘以指标尺度的二加任意正数次幂，统一控制其基数的八次方。
-- child 3 en: For every subset of compatible single-residue exceptions in one value window, bound its eighth power of cardinality by its quartic Fourier eighth moment times the index scale to the power two plus any positive slack.

theorem Conjectures.Cuts.Cuta490c0aff63ad1c67964ea37
    (blockWindow :
      ∀ (P : Polynomial ℤ), P.natDegree = 4 → 0 < P.leadingCoeff →
        let tgt := fun n : ℕ => 2 * P.eval (n : ℤ)
        let bad := fun (d a b n : ℕ) => (d : ℤ) ∣ tgt n - a - b ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = tgt n ∧ p % d = a
        let adm := fun (k M d a b : ℕ) => 2 ≤ d ∧ (d : ℝ) ≤ (1 + Real.log M) ^ k ∧
          a < d ∧ b < d ∧ a.Coprime d ∧ b.Coprime d
        let cost := fun (t : Finset ℕ) (d a b : ℕ) (v : ℝ) =>
          ∀ [DecidablePred (bad d a b)], ((t.filter (bad d a b)).card : ℝ) ≤ v
        let win := fun (M X : ℕ) => (Finset.Ico M (2*M)).filter fun n =>
          (X : ℤ) < 2 * tgt n ∧ tgt n ≤ X
        let U := 16 * (2 * P.leadingCoeff.natAbs + 1)
        let size := fun (C : ℝ) (N : ℕ) (e : ℝ) => C * (N : ℝ) ^ (3/4 + e)
        (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, ∃ L : ℕ, 0 < C ∧
          ∀ M X d a b : ℕ, (L ≤ M ∧ 2 ≤ M ∧ M^4 ≤ X ∧ X ≤ U*M^4 ∧ adm k M d a b) →
          cost (win M X) d a b (size C M η)) →
        ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ N d a b : ℕ, (2 ≤ N ∧ adm k N d a b) →
          cost (Finset.Icc 1 N) d a b (size C N ε))
    (moment :
      ∀ P : Polynomial ℤ, P.natDegree = 4 → ∀ η : ℝ, 0 < η →
        ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          (∫ t in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ A, Complex.exp ((((-(2 * P.eval (n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (t : ℂ))‖ ^ (8 : ℕ)) ≤ B * (N : ℝ) ^ (1 + η) * (A.card : ℝ) ^ (4 : ℕ))
    (exceptional :
      ∀ P : Polynomial ℤ, P.natDegree = 4 → 0 < P.leadingCoeff →
      ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ D : ℝ, 0 < D ∧ ∃ M₀ : ℕ,
        ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
        X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
        ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
        a < d → b < d → a.Coprime d → b.Coprime d →
        ∀ A : Finset ℕ, A ⊆ Finset.Ico M (2 * M) →
        (∀ n ∈ A, let m : ℤ := 2 * P.eval (n : ℤ)
          (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
            ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a) →
        (A.card : ℝ) ^ (8 : ℕ) ≤ D * (M : ℝ) ^ (2 + η) * (∫ t in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ A, Complex.exp ((((-(2 * P.eval (n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (t : ℂ))‖ ^ (8 : ℕ))) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℕ) (x5 : ℝ),         (0 : ℝ) < x5 →           ∃ (x7 : ℝ),             (0 : ℝ) < x7 ∧               ∀ (x8 : ℕ),                 (2 : ℕ) ≤ x8 →                   ∀ (x10 x11 x12 : ℕ),                     (2 : ℕ) ≤ x10 →                       ↑x10 ≤ ((1 : ℝ) + Real.log ↑x8) ^ x4 →                         x11 < x10 →                           x12 < x10 →                             x11.Coprime x10 →                               x12.Coprime x10 →                                 have x19 : ℕ → Prop := fun (x19 : ℕ) =>                                   have x20 : ℤ := (2 : ℤ) * Polynomial.eval (↑x19) x1;                                   ↑x10 ∣ x20 - ↑x11 - ↑x12 ∧ ¬∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ ↑x21 + ↑x22 = x20 ∧ x21 % x10 = x11;                                 ∀ [x20 : DecidablePred x19], ↑(Finset.filter x19 (Finset.Icc (1 : ℕ) x8)).card ≤ x7 * ↑x8 ^ ((3 / 4 : ℝ) + x5)) := by
  classical
  have blocks :
      ∀ P : Polynomial ℤ, P.natDegree = 4 → 0 < P.leadingCoeff →
            (
              ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
                ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
                X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
                ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
                a < d → b < d → a.Coprime d → b.Coprime d →
                let localBad := fun n : ℕ =>
                  let m : ℤ := 2 * P.eval (n : ℤ)
                  (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
                    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
                ∀ [DecidablePred localBad],
                  (((Finset.Ico M (2 * M)).filter localBad).card : ℝ) ≤ C * (M : ℝ) ^ (3/4 + η) ) →
            ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
              ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log N) ^ k →
              a < d → b < d → a.Coprime d → b.Coprime d →
              let bad := fun n : ℕ =>
                let m : ℤ := 2 * P.eval (n : ℤ)
                (d : ℤ) ∣ m - a - b ∧
                  ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
              ∀ [DecidablePred bad],
                (((Finset.Icc 1 N).filter bad).card : ℝ) ≤ C * (N : ℝ) ^ (3/4 + ε) := by
    intro P degree lead winOld k e he
    have hh := blockWindow P degree lead
    dsimp only at hh
    obtain ⟨C,cp,global⟩ := hh (by
      intro k η he
      obtain ⟨C,cp,L,row⟩ := winOld k η he
      refine ⟨C,L,cp,?_⟩
      rintro M X d a b ⟨lm,m2,xlo,xhi,d2,dm,ha,hb,ac,bc⟩
      intro dec
      apply le_trans _ (row M lm m2 X xlo xhi d a b d2 dm ha hb ac bc)
      apply le_of_eq
      apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
      ext n
      simp only [Finset.mem_filter, and_assoc]) k e he
    refine ⟨C,cp,?_⟩
    intro N n2 d a b d2 dm ha hb ac bc
    dsimp only
    intro dec
    exact global N d a b ⟨n2,d2,dm,ha,hb,ac,bc⟩
  intro P deg lead
  apply blocks P deg lead
  intro k η eta
  obtain ⟨B, bpos, eb⟩ := moment P deg η eta
  obtain ⟨D, dpos, M₀, cross⟩ := exceptional P deg lead k η eta
  refine ⟨1 + D * B * (2 : ℝ) ^ (1 + η), by positivity, M₀, ?_⟩
  intro M m₀ m₂ X xlo xhi d a b hd dlog ha hb ac bc
  dsimp only
  intro inst
  let localBad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  let A := (Finset.Ico M (2 * M)).filter localBad
  change (A.card : ℝ) ≤ _
  have loc : A ⊆ Finset.Ico M (2 * M) := Finset.filter_subset _ _
  have box : A ⊆ Finset.Icc 1 (2 * M) := by
    intro n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp (loc hn)
    exact Finset.mem_Icc.mpr ⟨by omega, hi.le⟩
  have ex := cross M m₀ m₂ X xlo xhi d a b hd dlog ha hb ac bc A loc
    (fun _ hn => (Finset.mem_filter.mp hn).2)
  have up := eb (2 * M) (by omega) A box
  have cancel_dense_block (M : ℕ) (hM : 2 ≤ M) (η K B D Z : ℝ)
      (hη : 0 < η) (hB : 0 < B) (hD : 0 < D) (hZ : 0 ≤ Z)
      (h8 : Z ^ 8 ≤ D * (M : ℝ) ^ (2 + η) * K)
      (hK : K ≤ B * ((2 * M : ℕ) : ℝ) ^ (1 + η) * Z ^ 4) :
      Z ≤ (1 + D * B * (2 : ℝ) ^ (1 + η)) * (M : ℝ) ^ (3 / 4 + η) := by
    let c := D * B * (2 : ℝ) ^ (1 + η)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hm : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hm0 : 0 < (M : ℝ) := zero_lt_one.trans_le hm
    change Z ≤ (1 + c) * (M : ℝ) ^ (3 / 4 + η)
    by_cases zero : Z = 0
    · rw [zero]
      positivity
    have zpos : 0 < Z := lt_of_le_of_ne hZ (Ne.symm zero)
    have hprod : Z ^ 4 * Z ^ 4 ≤ Z ^ 4 * (c * (M : ℝ) ^ (3 + 2 * η)) := by
      calc
        _ = Z ^ 8 := by ring
        _ ≤ _ := h8
        _ ≤ D * (M : ℝ) ^ (2 + η) * (B * ((2 * M : ℕ) : ℝ) ^ (1 + η) * Z ^ 4) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
        _ = _ := by
          push_cast
          have split : (M : ℝ) ^ (3 + 2 * η) = (M : ℝ) ^ (2 + η) * (M : ℝ) ^ (1 + η) := by
            rw [← Real.rpow_add hm0]
            congr 1
            ring
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hm0.le, split]
          dsimp [c]
          ring
    have hcoef : c ≤ (1 + c) ^ 4 := by
      calc
        c ≤ 1 + c := by linarith
        _ = (1 + c) ^ 1 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + c) (by decide : 1 ≤ 4)
    have hexp : (M : ℝ) ^ (3 + 2 * η) ≤ ((M : ℝ) ^ (3 / 4 + η)) ^ 4 := by
      rw [← Real.rpow_mul_natCast hm0.le]
      exact Real.rpow_le_rpow_of_exponent_le hm (by push_cast; linarith)
    apply (pow_le_pow_iff_left₀ hZ (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [mul_pow]
    exact (le_of_mul_le_mul_left hprod (pow_pos zpos 4)).trans
      (mul_le_mul hcoef hexp (by positivity) (by positivity))
  exact cancel_dense_block M m₂ η _ B D (A.card : ℝ) eta bpos dpos (Nat.cast_nonneg _) ex up
