import Mathlib

-- child 1 en: For each positive ε, bound the number of ordered triples in [1,M] with prescribed sum and sum of squares uniformly by Cε M^ε.
-- child 1 zh: 对任意正 ε，区间 [1,M] 中和与平方和均给定的有序三元组数一致不超过 Cε M^ε。
-- child 2 en: Bound the residual cubic collisions by C M^ε |A|⁵ when the two quadruples differ in total index sum or in total squared-index sum.
-- child 2 zh: 当两侧四元组的指标总和或指标平方总和不等时，证明剩余三次碰撞数不超过 C M^ε |A|⁵。

theorem Conjectures.Cuts.Cutee9bc2d9648648dae643e8f5
  (h₁ : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 2 ≤ M → ∀ s q : ℕ,
    let U := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 M)
    ((U.filter (fun t => (∑ i, t i) = s ∧ (∑ i, t i ^ 2) = q)).card : ℝ) ≤ D * (M : ℝ)^ε)
  (h₂ : ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let v (a : ℕ) : ℤ := P.eval (a : ℤ)
    let T := Fintype.piFinset (fun _ : Fin 4 => A)
    let w (x : Fin 4 → ℕ) := ∑ i, v (x i)
    let S := (T.product T).filter (fun z => w z.1 = w z.2 ∧
      ∀ ij : Fin 4 × Fin 4, z.1 ij.1 ≠ z.2 ij.2)
    let R := S.filter (fun z => ∀ ij kl : Fin 4 × Fin 4, ij.1 ≠ ij.2 → kl.1 ≠ kl.2 →
      z.1 ij.1 + z.1 ij.2 ≠ z.2 kl.1 + z.2 kl.2 ∧
      z.1 ij.1 ^ 2 + z.1 ij.2 ^ 2 ≠ z.2 kl.1 ^ 2 + z.2 kl.2 ^ 2)
    let One (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := ∃ ij : Fin 4 × Fin 4,
      v (z.1 ij.1) = v (z.2 ij.2)
    let Two (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := ∃ ij kl : Fin 4 × Fin 4,
      ij.1 ≠ ij.2 ∧ kl.1 ≠ kl.2 ∧
      v (z.1 ij.1) + v (z.1 ij.2) = v (z.2 kl.1) + v (z.2 kl.2)
    ((R.filter (fun z => (¬ One z ∧ ¬ Two z) ∧ ¬ ((∑ i, z.1 i) = ∑ i, z.2 i ∧
      (∑ i, z.1 i ^ 2) = ∑ i, z.2 i ^ 2))).card : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^5) : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   let x10 : ℕ → ℤ := fun (x10 : ℕ) => Polynomial.eval (↑x10 : ℤ) x1;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x10 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x10 (x15.1 x16.1) = x10 (x15.2 x16.2);                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 ∧ x18.1 ≠ x18.2 ∧ x10 (x16.1 x17.1) + x10 (x16.1 x17.2) = x10 (x16.2 x18.1) + x10 (x16.2 x18.2);                   (↑{x17 ∈ x14 | ¬x15 x17 ∧ ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨D, hD, ht⟩ := h₁ ε hε
  obtain ⟨C, hC, hrest⟩ := h₂ P hP ε hε
  refine ⟨D+C, add_pos hD hC, ?_⟩
  intro M hM A hA
  let v (a : ℕ) : ℤ := P.eval (a : ℤ)
  let T := Fintype.piFinset (fun _ : Fin 4 => A)
  let w (x : Fin 4 → ℕ) := ∑ i, v (x i)
  let S := (T.product T).filter (fun z => w z.1 = w z.2 ∧
    ∀ ij : Fin 4 × Fin 4, z.1 ij.1 ≠ z.2 ij.2)
  let R := S.filter (fun z => ∀ ij kl : Fin 4 × Fin 4, ij.1 ≠ ij.2 → kl.1 ≠ kl.2 →
    z.1 ij.1 + z.1 ij.2 ≠ z.2 kl.1 + z.2 kl.2 ∧
    z.1 ij.1 ^ 2 + z.1 ij.2 ^ 2 ≠ z.2 kl.1 ^ 2 + z.2 kl.2 ^ 2)
  let One (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := ∃ ij : Fin 4 × Fin 4,
    v (z.1 ij.1) = v (z.2 ij.2)
  let Two (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := ∃ ij kl : Fin 4 × Fin 4,
    ij.1 ≠ ij.2 ∧ kl.1 ≠ kl.2 ∧
    v (z.1 ij.1) + v (z.1 ij.2) = v (z.2 kl.1) + v (z.2 kl.2)
  let Z := R.filter (fun z => ¬ One z ∧ ¬ Two z)
  let balanced (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    (∑ i, z.1 i) = ∑ i, z.2 i ∧ (∑ i, z.1 i ^ 2) = ∑ i, z.2 i ^ 2
  change (Z.card : ℝ) ≤ _
  have hbad : ((Z.filter (fun z => ¬ balanced z)).card : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^5 := by
    simpa only [Z, R, S, T, One, Two, w, v, balanced, Finset.filter_filter, and_assoc] using hrest M hM A hA
  let B := Z.filter balanced
  let key (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := (z.1, z.2 0)
  have memT {z} (hz : z ∈ B) : z.1 ∈ T ∧ z.2 ∈ T := by
    exact Finset.mem_product.mp ((Finset.mem_filter.mp ((Finset.mem_filter.mp
      ((Finset.mem_filter.mp ((Finset.mem_filter.mp hz).1)).1)).1)).1)
  have hmaps {z} (hz : z ∈ B) : key z ∈ T.product A := by
    exact Finset.mem_product.mpr ⟨(memT hz).1, Fintype.mem_piFinset.mp (memT hz).2 0⟩
  have hfiber (b : (Fin 4 → ℕ) × ℕ) :
      (((B.filter (fun z => key z = b)).card : ℝ)) ≤ D * (M : ℝ)^ε := by
    let U := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 M)
    let E := U.filter (fun t =>
      (∑ i, t i) = (∑ i, b.1 i) - b.2 ∧ (∑ i, t i ^ 2) = (∑ i, b.1 i ^ 2) - b.2 ^ 2)
    have hinj : (B.filter (fun z => key z = b)).card ≤ E.card := by
      apply Finset.card_le_card_of_injOn (fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Fin.tail z.2)
      · intro z hz
        obtain ⟨hzB, hk⟩ := Finset.mem_filter.mp hz
        obtain ⟨hL, hR⟩ := Prod.mk.inj (show (z.1, z.2 0) = (b.1,b.2) from hk)
        obtain ⟨hs,hq⟩ := (Finset.mem_filter.mp hzB).2
        apply Finset.mem_filter.mpr
        refine ⟨Fintype.mem_piFinset.mpr (fun i => hA (Fintype.mem_piFinset.mp (memT hzB).2 i.succ)), ?_⟩
        rw [← hL, ← hR, hs, hq]
        constructor
        · rw [Fin.sum_univ_succ (fun i => z.2 i)]
          simp [Fin.tail]
        · rw [Fin.sum_univ_succ (fun i => z.2 i ^ 2)]
          simp [Fin.tail]
      · intro z hz u hu he
        have ke := (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hu).2.symm
        obtain ⟨hL,hR⟩ := Prod.mk.inj (show (z.1,z.2 0) = (u.1,u.2 0) from ke)
        apply Prod.ext hL
        funext i
        exact Fin.cases hR (fun j => congrFun he j) i
    exact le_trans (Nat.cast_le.mpr hinj) (ht M hM _ _)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := key) (s := B) (t := T.product A) (fun _ h => hmaps h)
  have hgood : (B.card : ℝ) ≤ D * (M : ℝ)^ε * (A.card : ℝ)^5 := by
    calc
      (B.card : ℝ) = ∑ b ∈ T.product A, ((B.filter (fun z => key z = b)).card : ℝ) := by exact_mod_cast hsum
      _ ≤ ∑ _b ∈ T.product A, D * (M : ℝ)^ε := Finset.sum_le_sum (fun b _ => hfiber b)
      _ = D * (M : ℝ)^ε * (A.card : ℝ)^5 := by
        simp [T, Fintype.card_piFinset, Finset.card_product]; ring
  have hp : B.card + (Z.filter (fun z => ¬ balanced z)).card = Z.card :=
    Finset.card_filter_add_card_filter_not (s := Z) balanced
  have hp' : (B.card : ℝ) + ((Z.filter (fun z => ¬ balanced z)).card : ℝ) = Z.card := by exact_mod_cast hp
  rw [← hp', add_mul, add_mul]
  exact add_le_add hgood hbad
