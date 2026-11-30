import Mathlib
import Conjectures.Cuts.Task6714f23562a7153bc9829e85

open Classical Finset Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

private theorem allCollisions (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (x3 : ℝ)
    (hx3 : 0 < x3) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ((Finset.univ.filter (Good P A)).card : ℝ) ≤ C * (M : ℝ)^x3 * (A.card : ℝ)^3 := by
  classical
  obtain ⟨Cc, hCc, hτ⟩ := tau_bound P hdeg x3 hx3
  refine ⟨2 * (P.natDegree : ℝ) * Cc + ((P.natDegree : ℝ) + 1) ^ 2, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ 2 * (P.natDegree : ℝ) * Cc :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCc
    have h2 : (0 : ℝ) < ((P.natDegree : ℝ) + 1) ^ 2 := by positivity
    linarith
  intro M hM A hA
  have hcard := card_good P A hdeg
  have h1 : ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) => Good P A z)).card : ℝ) ≤
      2 * (P.natDegree : ℝ) * (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card : ℝ)) +
        ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 := by
    calc ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) => Good P A z)).card : ℝ)
        ≤ ((2 * P.natDegree * (∑ k : ↥A × ↥A × ↥A, (kN P A k).natAbs.divisors.card) +
            (P.natDegree + 1) ^ 2 * A.card ^ 3 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = 2 * (P.natDegree : ℝ) * (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card : ℝ)) +
          ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 := by
          push_cast
          ring_nf
  have hsum : (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card : ℝ)) ≤
      (A.card : ℝ) ^ 3 * Cc * (M : ℝ) ^ x3 := by
    calc (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card : ℝ))
        ≤ ∑ k : ↥A × ↥A × ↥A, Cc * (M : ℝ) ^ x3 := sum_le_sum fun k _ => hτ M hM A hA k
      _ = (A.card : ℝ) ^ 3 * Cc * (M : ℝ) ^ x3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
            nsmul_eq_mul]
          push_cast
          ring
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ x3 := by
    refine Real.one_le_rpow ?_ hx3.le
    exact_mod_cast (show 1 ≤ M by omega)
  calc
    ((univ.filter (Good P A)).card : ℝ) ≤ 2 * (P.natDegree : ℝ) * (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card : ℝ)) +
          ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 := h1
    _ ≤ 2 * (P.natDegree : ℝ) * ((A.card : ℝ) ^ 3 * Cc * (M : ℝ) ^ x3) +
          ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ x3 := by
        have ha : 2 * (P.natDegree : ℝ) *
            (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card : ℝ)) ≤
            2 * (P.natDegree : ℝ) * ((A.card : ℝ) ^ 3 * Cc * (M : ℝ) ^ x3) :=
          mul_le_mul_of_nonneg_left hsum
            (mul_nonneg (by norm_num) (Nat.cast_nonneg P.natDegree))
        have hnn : (0 : ℝ) ≤ ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 := by positivity
        have hb : ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 ≤
            ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ x3 := by
          calc ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3
              = ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 * 1 := by ring
            _ ≤ ((P.natDegree : ℝ) + 1) ^ 2 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ x3 :=
                mul_le_mul_of_nonneg_left hM1 hnn
        linarith
    _ = (2 * (P.natDegree : ℝ) * Cc + ((P.natDegree : ℝ) + 1) ^ 2) * (M : ℝ) ^ x3 *
          (A.card : ℝ) ^ 3 := by ring


theorem Conjectures.Cuts.Task4edb8ce3c289dd5d6f7d3d0d : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ (∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14) ∧ ∑ x14 : Fin (3 : ℕ), x13.1 x14 = ∑ x14 : Fin (3 : ℕ), x13.2 x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C, hC, hb⟩ := allCollisions P (by omega) ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM _ A hA
  let T := Fintype.piFinset (fun _ : Fin 3 => A)
  let w (v : Fin 3 → ℕ) := ∑ i, P.eval (v i : ℤ)
  let S := (T.product T).filter (fun z => w z.1 = w z.2 ∧
    (∀ e : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ e) ∧ ∑ i, z.1 i = ∑ i, z.2 i)
  change (S.card : ℝ) ≤ _
  have mems (z : ↥S) := Finset.mem_product.mp (Finset.mem_filter.mp z.property).1
  let pack (z : ↥S) : (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
    (fun i => ⟨z.val.1 i, Fintype.mem_piFinset.mp (mems z).1 i⟩,
     fun i => ⟨z.val.2 i, Fintype.mem_piFinset.mp (mems z).2 i⟩)
  have bound : S.card ≤ (univ.filter (Good P A)).card := by
    rw [← Finset.card_attach (s := S)]
    apply Finset.card_le_card_of_injOn pack
    · intro z hz
      have hz' := (Finset.mem_filter.mp z.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.1, hz'.2.2⟩
    · intro z _ y _ h
      apply Subtype.ext
      exact Prod.ext (funext fun i => congrArg (fun b : (Fin 3 → ↥A) × (Fin 3 → ↥A) => (b.1 i : ℕ)) h)
        (funext fun i => congrArg (fun b : (Fin 3 → ↥A) × (Fin 3 → ↥A) => (b.2 i : ℕ)) h)
  have hexp : (A.card : ℝ)^3 ≤ (A.card : ℝ)^(if P.natDegree = 3 then 4 else 3 : ℕ) := by
    split
    · by_cases h0 : A.card = 0
      · simp [h0]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ A.card by omega)) (by decide)
    · exact le_rfl
  have hcast : (S.card : ℝ) ≤ ((univ.filter (Good P A)).card : ℝ) := by exact_mod_cast bound
  exact hcast.trans ((hb M hM A hA).trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
