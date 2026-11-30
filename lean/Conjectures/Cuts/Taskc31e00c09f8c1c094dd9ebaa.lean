import Mathlib
import Conjectures.Goldbach.CubicFixedLinearDefect

open Finset

private def tripleFiber (P : Polynomial ℤ) (A : Finset ℕ) (S V : ℤ) :
    Finset (Fin 3 → ↥A) :=
  univ.filter fun y => (∑ i, ((y i : ℕ) : ℤ)) = S ∧
    (∑ i, P.eval ((y i : ℕ) : ℤ)) = V

private theorem uniform_fibers (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ S V : ℤ,
      ((tripleFiber P A S V).card : ℝ) ≤ C * (M : ℝ)^ε := by
  classical
  let a := P.coeff 3
  let b := P.coeff 2
  let K := (9*a.natAbs + 2*b.natAbs)^3
  let Z := 3*(2*b.natAbs+1)^2
  have ha : a ≠ 0 := CubicDefect.leading_ne_zero P hP
  obtain ⟨C, hC, hτ⟩ := CubicDivisor.uniform K ε hε
  refine ⟨C + Z, by positivity, ?_⟩
  intro M hM A hA S V
  let Y := tripleFiber P A S V
  change (Y.card : ℝ) ≤ _
  by_cases hn : Y.Nonempty
  · obtain ⟨r, hr⟩ := hn
    let val := fun y : Fin 3 → ↥A => fun i => (y i : ℕ)
    let d := ∏ i, CubicDefect.factor a b (val r) i
    have sl (y) (hy : y ∈ Y) : (∑ i, ((y i : ℕ) : ℤ)) = S :=
      (mem_filter.mp hy).2.1
    have wt (y) (hy : y ∈ Y) : (∑ i, P.eval ((y i : ℕ) : ℤ)) = V :=
      (mem_filter.mp hy).2.2
    have pr (y) (hy : y ∈ Y) : (∏ i, (3*a*(S - ((y i : ℕ):ℤ)) + 2*b)) = d := by
      have eqn := CubicDefect.factors_equal P hP (val y) (val r)
        ((sl y hy).trans (sl r hr).symm) ((wt y hy).trans (wt r hr).symm)
      change (∏ i, (3*a*((∑ j, ((y j : ℕ) : ℤ)) - ((y i : ℕ):ℤ)) + 2*b)) = d at eqn
      rwa [sl y hy] at eqn
    by_cases hd : d = 0
    · have incl : Y ⊆ (univ : Finset (Fin 3 → ↥A)).filter (fun y =>
          (∑ i, ((y i : ℕ) : ℤ)) = S ∧ ∃ i, 3*a*(S - ((y i : ℕ):ℤ)) + 2*b = 0) := by
        intro y hy
        obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp ((pr y hy).trans hd)
        exact mem_filter.mpr ⟨mem_univ _, sl y hy, i, hi⟩
      have hz : Y.card ≤ Z := (card_le_card incl).trans (CubicDefect.zero_fiber_bound a b S ha A)
      have hpow : 1 ≤ (M : ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) hε.le
      calc
        (Y.card : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hz
        _ ≤ C + Z := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
    · have hnz := CubicDefect.nonzero_fiber a b S d ha hd A Y sl pr
      have hg : d.natAbs ≤ K*M^3 := CubicDefect.product_growth a b (val r) M hM
        (fun i => (mem_Icc.mp (hA (r i).property)).2)
      calc
        (Y.card : ℝ) ≤ (2*(d.natAbs.divisors.card:ℝ))^2 := by exact_mod_cast hnz
        _ ≤ C*(M:ℝ)^ε := hτ M hM d hg
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp only [card_empty, Nat.cast_zero]
    positivity

private theorem slice_injection (P : Polynomial ℤ) (A : Finset ℕ)
    (E : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)))
    (good : ∀ z ∈ E,
      (∀ i, z.2 i ∈ A) ∧ (∑ i, (z.1 i : ℤ)) = ∑ i, (z.2 i : ℤ) ∧
      (∑ i, P.eval (z.1 i : ℤ)) = ∑ i, P.eval (z.2 i : ℤ))
    (x : Fin 4 → ℕ) (b : ℕ) :
    (E.filter (fun z => (z.1, z.2 0) = (x,b))).card ≤
      (tripleFiber P A ((∑ i, (x i : ℤ)) - b) ((∑ i, P.eval (x i : ℤ)) - P.eval (b : ℤ))).card := by
  classical
  let F := E.filter (fun z => (z.1, z.2 0) = (x,b))
  let Y := tripleFiber P A ((∑ i, (x i : ℤ)) - b) ((∑ i, P.eval (x i : ℤ)) - P.eval (b : ℤ))
  have facts (z : ↥F) := good z.val (mem_filter.mp z.property).1
  have frame (z : ↥F) : (z.val.1, z.val.2 0) = (x,b) := (mem_filter.mp z.property).2
  let tail (z : ↥F) (i : Fin 3) : ↥A := ⟨z.val.2 i.succ, (facts z).1 _⟩
  have inside (z : ↥F) : tail z ∈ Y := by
    obtain ⟨_, hl, hw⟩ := facts z
    have hx : z.val.1 = x := congrArg Prod.fst (frame z)
    have hb : z.val.2 0 = b := congrArg Prod.snd (frame z)
    rw [hx, Fin.sum_univ_succ (fun i => (z.val.2 i : ℤ)), hb] at hl
    rw [hx, Fin.sum_univ_succ (fun i => P.eval (z.val.2 i : ℤ)), hb] at hw
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simpa [tail] using (eq_sub_of_add_eq' hl.symm),
      by simpa [tail] using (eq_sub_of_add_eq' hw.symm)⟩
  let pack (z : ↥F) : ↥Y := ⟨tail z, inside z⟩
  have hinj : Function.Injective pack := by
    intro z w h
    have he : tail z = tail w := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun t : (Fin 4 → ℕ) × ℕ => t.1) ((frame z).trans (frame w).symm)
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg Prod.snd ((frame z).trans (frame w).symm)
      · exact congrArg Subtype.val (congrFun he j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pack hinj


theorem Conjectures.Cuts.Taskc31e00c09f8c1c094dd9ebaa : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   (↑x6 : ℝ) ^ (x3 / (3 : ℝ)) < (↑x8.card : ℝ) →                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                     let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;                     have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                     have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ;                     (↑{x16 ∈ x14 | (x15 x16).card = (8 : ℕ) ∧ ∑ x17 : Fin (4 : ℕ), x16.1 x17 = ∑ x17 : Fin (4 : ℕ), x16.2 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C, hC, hF⟩ := uniform_fibers P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA _ W wt disjointTerms clean indices
  let E := clean.filter fun z => (indices z).card = 8 ∧
    (∑ i, z.1 i) = ∑ i, z.2 i
  change (E.card : ℝ) ≤ _
  have dataOf (z) (hz : z ∈ E) : z.1 ∈ W ∧ z.2 ∈ W ∧
      (∑ i, (z.1 i : ℤ)) = ∑ i, (z.2 i : ℤ) ∧ wt z.1 = wt z.2 := by
    obtain ⟨hc, _, he⟩ := mem_filter.mp hz
    obtain ⟨hd, _⟩ := mem_filter.mp hc
    obtain ⟨hw, heq, _⟩ := mem_filter.mp hd
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    exact ⟨h1,h2,by exact_mod_cast he,heq⟩
  let frame := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => (z.1,z.2 0)
  have maps : Set.MapsTo frame (E : Set _) (W.product A : Finset _) := by
    intro z hz
    have h := dataOf z hz
    exact mem_product.mpr ⟨h.1, Fintype.mem_piFinset.mp h.2.1 0⟩
  have slice (v : (Fin 4 → ℕ) × ℕ) :
      ((E.filter (fun z => frame z = v)).card : ℝ) ≤ C*(M:ℝ)^ε := by
    rcases v with ⟨x,b⟩
    have h := slice_injection P A E (fun z hz =>
      ⟨Fintype.mem_piFinset.mp (dataOf z hz).2.1, (dataOf z hz).2.2⟩) x b
    exact (Nat.cast_le.mpr h).trans (hF M hM A hA _ _)
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  calc
    _ ≤ ∑ _v ∈ W.product A, C*(M:ℝ)^ε := sum_le_sum fun v _ => slice v
    _ = _ := by
      simp [W, Fintype.card_piFinset]
      ring
