import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith.Frontend

-- child 1 zh: 对原斜向三元组分别删去一种颜色。单色三元组存于两个补集，恰双色的存于一个，全异色的不存于任何补集。
-- child 1 en: Count all three color erasures: a monochromatic oblique triple survives twice, a two-color triple once, and a rainbow triple never.
-- child 2 zh: 在无界网格中取三张逐列不交的置换图，要求三种两图并集的斜向三元组总数相对边长有固定线性余量。
-- child 2 en: On unbounded grids find three pointwise disjoint permutations whose three pairwise graph unions have a fixed linear saving in their total oblique triple count.

theorem Conjectures.Cuts.Cut970cb701151900df17d9dc30
    (recount :
      let T (V : Finset (ℕ × ℕ)) := ((V ×ˢ V) ×ˢ V).filter (fun z =>
        z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
          ((z.1.2.1 : ℤ) - (z.1.1.1 : ℤ)) * ((z.2.2 : ℤ) - (z.1.1.2 : ℤ)) =
          ((z.1.2.2 : ℤ) - (z.1.1.2 : ℤ)) * ((z.2.1 : ℤ) - (z.1.1.1 : ℤ)))
      ∀ (S : Finset (ℕ × ℕ)) (χ : ℕ × ℕ → Fin 3),
        let allT := T S
        let oneT := allT.filter (fun z => χ z.1.1 = χ z.1.2 ∧ χ z.1.2 = χ z.2)
        let threeT := allT.filter (fun z =>
          χ z.1.1 ≠ χ z.1.2 ∧ χ z.1.1 ≠ χ z.2 ∧ χ z.1.2 ≠ χ z.2)
        (∑ c : Fin 3, (T (S.filter (fun p => χ p ≠ c))).card) + threeT.card = allT.card + oneT.card)
    (templates :
      let T (V : Finset (ℕ × ℕ)) := ((V ×ˢ V) ×ˢ V).filter (fun z =>
        z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
          ((z.1.2.1 : ℤ) - (z.1.1.1 : ℤ)) * ((z.2.2 : ℤ) - (z.1.1.2 : ℤ)) =
          ((z.1.2.2 : ℤ) - (z.1.1.2 : ℤ)) * ((z.2.1 : ℤ) - (z.1.1.1 : ℤ)))
      let pair (n : ℕ) (σ : Fin 3 → Equiv.Perm (Fin n)) (c : Fin 3) : Finset (ℕ × ℕ) :=
        (((Finset.univ : Finset (Fin 3)).erase c) ×ˢ (Finset.univ : Finset (Fin n))).image (fun a : Fin 3 × Fin n => (a.2.val, (σ a.1 a.2).val))
      ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ σ : Fin 3 → Equiv.Perm (Fin n),
        (∀ i : Fin n, Function.Injective (fun c : Fin 3 => σ c i)) ∧
        ((∑ c : Fin 3, (T (pair n σ c)).card : ℕ) : ℝ) ≤ (3 / 2 - 3 * d) * (n : ℝ)) :
    (have x1 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x1 : Finset (ℕ × ℕ)) => {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 ≠ x2.1.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℕ),       ∃ (x4 : ℕ),         x3 < x4 ∧           ∃ (x5 : Finset (ℕ × ℕ)) (x6 : ℕ × ℕ → Fin (3 : ℕ)),             (∀ x7 ∈ x5, x7.1 < x4 ∧ x7.2 < x4) ∧               (∀ (x7 : Fin (3 : ℕ)),                   have x8 : Finset (ℕ × ℕ) := {x8 ∈ x5 | x6 x8 ≠ x7};                   x8.card = (2 : ℕ) * x4 ∧ (∀ (x9 : ℕ), {x10 ∈ x8 | x10.1 = x9}.card ≤ (2 : ℕ)) ∧ ∀ (x9 : ℕ), {x10 ∈ x8 | x10.2 = x9}.card ≤ (2 : ℕ)) ∧                 have x7 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := x1 x5;                 have x8 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := {x8 ∈ x7 | x6 x8.1.1 = x6 x8.1.2 ∧ x6 x8.1.2 = x6 x8.2};                 have x9 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := {x9 ∈ x7 | x6 x9.1.1 ≠ x6 x9.1.2 ∧ x6 x9.1.1 ≠ x6 x9.2 ∧ x6 x9.1.2 ≠ x6 x9.2};                 (↑x7.card : ℝ) + (↑x8.card : ℝ) + (3 : ℝ) * x2 * (↑x4 : ℝ) ≤ (↑x9.card : ℝ) + (3 / 2 : ℝ) * (↑x4 : ℝ)) := by
  classical
  dsimp only
  obtain ⟨d, hd, large⟩ := templates
  refine ⟨d, hd, ?_⟩
  intro N
  obtain ⟨n, hn, σ, separated, budget⟩ := large N
  refine ⟨n, hn, ?_⟩
  let point : Fin 3 × Fin n → ℕ × ℕ := fun a : Fin 3 × Fin n => (a.2.val, (σ a.1 a.2).val)
  have injectivePoint : Function.Injective point := by
    rintro ⟨b, i⟩ ⟨c, j⟩ h
    have hij : i = j := Fin.ext (congrArg Prod.fst h)
    subst j
    have hbc : b = c := separated i (Fin.ext (congrArg Prod.snd h))
    subst c
    rfl
  let S := (Finset.univ : Finset (Fin 3 × Fin n)).image point
  let χ : ℕ × ℕ → Fin 3 := Function.extend point Prod.fst (fun _ => 0)
  have tag (a : Fin 3 × Fin n) : χ (point a) = a.1 := injectivePoint.extend_apply _ _ a
  let D (c : Fin 3) : Finset (Fin 3 × Fin n) := ((Finset.univ : Finset (Fin 3)).erase c) ×ˢ (Finset.univ : Finset (Fin n))
  let U (c : Fin 3) := (D c).image point
  have eraseColor (c : Fin 3) : S.filter (fun p => χ p ≠ c) = U c := by
    change ((Finset.univ : Finset (Fin 3 × Fin n)).image point).filter _ = (D c).image point
    rw [Finset.filter_image]
    apply congrArg (fun V : Finset (Fin 3 × Fin n) => V.image point)
    ext a
    simp [D, tag, Finset.mem_product]
  have twoColors (c : Fin 3) : ((Finset.univ : Finset (Fin 3)).erase c).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have size (c : Fin 3) : (U c).card = 2 * n := by
    calc
      (U c).card = (D c).card := Finset.card_image_of_injective (D c) injectivePoint
      _ = 2 * n := by simp only [D, Finset.card_product, twoColors, Finset.card_univ, Fintype.card_fin]
  have fiber (c : Fin 3) (axis : ℕ × ℕ → ℕ)
      (hinj : ∀ b : Fin 3, Function.Injective (fun i : Fin n => axis (point (b, i)))) (x : ℕ) :
      ((U c).filter (fun p => axis p = x)).card ≤ 2 := by
    change (((D c).image point).filter (fun p => axis p = x)).card ≤ 2
    rw [Finset.filter_image, Finset.card_image_of_injective _ injectivePoint, ← twoColors c]
    apply Finset.card_le_card_of_injOn (fun a : Fin 3 × Fin n => a.1)
    · intro a ha
      have hD : a ∈ D c := (Finset.mem_filter.mp ha).1
      exact (Finset.mem_product.mp hD).1
    · rintro ⟨b, i⟩ hi ⟨e, j⟩ hj hbe
      change b = e at hbe
      subst e
      have hi' : axis (point (b, i)) = x := (Finset.mem_filter.mp hi).2
      have hj' : axis (point (b, j)) = x := (Finset.mem_filter.mp hj).2
      have hij : i = j := hinj b (hi'.trans hj'.symm)
      subst j
      rfl
  refine ⟨S, χ, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨b, i⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i.isLt, (σ b i).isLt⟩
  · intro c
    rw [eraseColor c]
    refine ⟨size c, ?_, ?_⟩
    · intro x
      refine fiber c Prod.fst ?_ x
      intro b i j e
      exact Fin.ext e
    · intro y
      refine fiber c Prod.snd ?_ y
      intro b i j e
      exact (σ b).injective (Fin.ext e)
  · let T (V : Finset (ℕ × ℕ)) := ((V ×ˢ V) ×ˢ V).filter (fun z =>
      z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
        ((z.1.2.1 : ℤ) - (z.1.1.1 : ℤ)) * ((z.2.2 : ℤ) - (z.1.1.2 : ℤ)) =
        ((z.1.2.2 : ℤ) - (z.1.1.2 : ℤ)) * ((z.2.1 : ℤ) - (z.1.1.1 : ℤ)))
    let allT := T S
    let oneT := allT.filter (fun z => χ z.1.1 = χ z.1.2 ∧ χ z.1.2 = χ z.2)
    let threeT := allT.filter (fun z =>
      χ z.1.1 ≠ χ z.1.2 ∧ χ z.1.1 ≠ χ z.2 ∧ χ z.1.2 ≠ χ z.2)
    let E : ℕ := ∑ c : Fin 3, (T (U c)).card
    have original : (∑ c : Fin 3, (T (S.filter (fun p => χ p ≠ c))).card) + threeT.card =
        allT.card + oneT.card := recount S χ
    have eqN : E + threeT.card = allT.card + oneT.card := by
      simpa only [eraseColor] using original
    have eqR : (E : ℝ) + (threeT.card : ℝ) = (allT.card : ℝ) + (oneT.card : ℝ) := by
      exact_mod_cast eqN
    have hE : (E : ℝ) ≤ (3 / 2 - 3 * d) * (n : ℝ) := budget
    change (allT.card : ℝ) + (oneT.card : ℝ) + 3 * d * (n : ℝ) ≤
      (threeT.card : ℝ) + (3 / 2 : ℝ) * (n : ℝ)
    linarith only [eqR, hE]
