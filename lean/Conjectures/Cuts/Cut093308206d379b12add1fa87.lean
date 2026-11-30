import Mathlib

open scoped BigOperators
open Finset


-- child 1 zh: 任意非常数整系数多项式的四项等和碰撞总数至多为次数乘支撑大小的七次方。
-- child 1 en: For every nonconstant integer polynomial, all ordered four-sum collisions are at most its degree times the seventh power of the support size.
-- child 2 zh: 在支撑基数的三次方超过 M 的 epsilon 次幂时，证明原来的残余碰撞界；小支撑情形由第一个前提自动控制。
-- child 2 en: Prove the original residual collision bound when the cube of the support size exceeds M to epsilon; smaller supports are controlled by the first premise.

theorem Conjectures.Cuts.Cut093308206d379b12add1fa87 (hcount : ∀ (P : Polynomial ℤ), 0 < P.natDegree → ∀ (A : Finset ℕ),
  let V : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A);
  ((V.product V).filter (fun z => (∑ i : Fin 4, P.eval (z.1 i : ℤ)) =
    ∑ i : Fin 4, P.eval (z.2 i : ℤ))).card ≤ P.natDegree * A.card^7) (hDense : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ x3 ≤ (1 : ℝ),       (0 : ℝ) < x3 →         ∃ (x6 : ℝ),           (0 : ℝ) < x6 ∧             ∀ (x7 : ℕ),               (2 : ℕ) ≤ x7 →                 ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (↑x7 : ℝ) ^ x3 < (↑x9.card : ℝ) ^ (3 : ℕ) →                   have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11) x1;                   have x12 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (4 : ℕ)) => x9;                   have x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), x11 (x13 x14);                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 x15.1 ≠ x14.2 x15.2};                   have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x14 | ∀ (x16 x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 → x17.1 ≠ x17.2 → x15.1 x16.1 + x15.1 x16.2 ≠ x15.2 x17.1 + x15.2 x17.2 ∧ x15.1 x16.1 ^ (2 : ℕ) + x15.1 x16.2 ^ (2 : ℕ) ≠ x15.2 x17.1 ^ (2 : ℕ) + x15.2 x17.2 ^ (2 : ℕ)};                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11 (x16.1 x17.1) = x11 (x16.2 x17.2);                   let x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x19 : Fin (4 : ℕ) × Fin (4 : ℕ)), x18.1 ≠ x18.2 ∧ x19.1 ≠ x19.2 ∧ x11 (x17.1 x18.1) + x11 (x17.1 x18.2) = x11 (x17.2 x19.1) + x11 (x17.2 x19.2);                   ↑{x18 ∈ x15 | ¬x16 x18 ∧ ¬x17 x18}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (4 : ℕ)) : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ x3 ≤ (1 : ℝ),       (0 : ℝ) < x3 →         ∃ (x6 : ℝ),           (0 : ℝ) < x6 ∧             ∀ (x7 : ℕ),               (2 : ℕ) ≤ x7 →                 ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                   have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11) x1;                   have x12 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (4 : ℕ)) => x9;                   have x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), x11 (x13 x14);                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 x15.1 ≠ x14.2 x15.2};                   have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x14 | ∀ (x16 x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 → x17.1 ≠ x17.2 → x15.1 x16.1 + x15.1 x16.2 ≠ x15.2 x17.1 + x15.2 x17.2 ∧ x15.1 x16.1 ^ (2 : ℕ) + x15.1 x16.2 ^ (2 : ℕ) ≠ x15.2 x17.1 ^ (2 : ℕ) + x15.2 x17.2 ^ (2 : ℕ)};                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11 (x16.1 x17.1) = x11 (x16.2 x17.2);                   let x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x19 : Fin (4 : ℕ) × Fin (4 : ℕ)), x18.1 ≠ x18.2 ∧ x19.1 ≠ x19.2 ∧ x11 (x17.1 x18.1) + x11 (x17.1 x18.2) = x11 (x17.2 x19.1) + x11 (x17.2 x19.2);                   ↑{x18 ∈ x15 | ¬x16 x18 ∧ ¬x17 x18}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (4 : ℕ)) := by
  classical

  let tuples (A : Finset ℕ) := Fintype.piFinset (fun _ : Fin 4 => A)
  let value (P : Polynomial ℤ) (v : Fin 4 → ℕ) := ∑ i, P.eval (v i : ℤ)
  let allCollisions (P : Polynomial ℤ) (A : Finset ℕ) :=
    ((tuples A).product (tuples A)).filter (fun z => value P z.1 = value P z.2)

  let residual (P : Polynomial ℤ) (A : Finset ℕ) :
      Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
    classical
    let ev : ℕ → ℤ := fun n => P.eval (n : ℤ)
    let V := tuples A
    let v := value P
    let D := (V.product V).filter (fun z => v z.1 = v z.2 ∧ ∀ ij : Fin 4 × Fin 4, z.1 ij.1 ≠ z.2 ij.2)
    let E := D.filter (fun z => ∀ ij kl : Fin 4 × Fin 4, ij.1 ≠ ij.2 → kl.1 ≠ kl.2 →
      z.1 ij.1 + z.1 ij.2 ≠ z.2 kl.1 + z.2 kl.2 ∧
      z.1 ij.1^2 + z.1 ij.2^2 ≠ z.2 kl.1^2 + z.2 kl.2^2)
    let one := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ∃ ij : Fin 4 × Fin 4, ev (z.1 ij.1) = ev (z.2 ij.2)
    let two := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => ∃ ij kl : Fin 4 × Fin 4,
      ij.1 ≠ ij.2 ∧ kl.1 ≠ kl.2 ∧ ev (z.1 ij.1) + ev (z.1 ij.2) = ev (z.2 kl.1) + ev (z.2 kl.2)
    exact E.filter (fun z => ¬one z ∧ ¬two z)

  have residual_subset (P : Polynomial ℤ) (A : Finset ℕ) : residual P A ⊆ allCollisions P A := by
    classical
    intro z hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hz, he, _⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, he⟩
  intro P hP ε hε1 hε
  obtain ⟨C, hC, hD⟩ := hDense P hP ε hε1 hε
  have hdeg : (0 : ℝ) < P.natDegree := by exact_mod_cast (show 0 < P.natDegree by omega)
  refine ⟨C + P.natDegree, by positivity, ?_⟩
  intro M hM A hA
  change ((residual P A).card : ℝ) ≤
    (C + P.natDegree) * (M : ℝ)^ε * (A.card : ℝ)^4
  by_cases hs : (A.card : ℝ)^3 ≤ (M : ℝ)^ε
  · have hh := hcount P (show 0 < P.natDegree by omega) A
    change (allCollisions P A).card ≤ P.natDegree * A.card^7 at hh
    have hb : ((residual P A).card : ℝ) ≤
        (P.natDegree : ℝ) * (A.card : ℝ)^7 := by
      exact_mod_cast (Finset.card_le_card (residual_subset P A)).trans hh
    calc
      _ ≤ (P.natDegree : ℝ) * (A.card : ℝ)^7 := hb
      _ = (P.natDegree : ℝ) * (A.card : ℝ)^3 * (A.card : ℝ)^4 := by ring
      _ ≤ (P.natDegree : ℝ) * (M : ℝ)^ε * (A.card : ℝ)^4 := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have hd := hD M hM A hA (lt_of_not_ge hs)
    change ((residual P A).card : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^4 at hd
    exact hd.trans (by gcongr; linarith)
