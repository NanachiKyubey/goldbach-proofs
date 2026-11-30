import Mathlib
import Conjectures.Goldbach.CubicFixedLinearDefect

/-!
Cut `L-goldbach-cut-4d282a1201f9723a6d3bd6b7` (route `exceptions`), large-range premise of
`L-goldbach-polynomial-eighth-moment-support`.

Method.  The counted finset is a filtered subset of `x11.product x11`, and the filters only shrink
it, so it is enough to bound the number of pairs of four-tuples `f, g` over `x9` with equal cubic
weight `∑ P(f i) = ∑ P(g i)`.  Fixing `f` (`x9.card ^ 4` choices) and the first entry `g 0`
(`x9.card` choices), the three remaining entries are a triple of `x9` with prescribed linear sum
`S` (which lies in `Icc 3 (3 * x7)`, at most `3 * x7` values) and prescribed cubic weight; that
triple count is at most `C * x7 ^ ε` by the accepted depressed-cubic divisor argument
(`Conjectures.Goldbach.CubicFixedLinearDefect`, helper `uniform_fibers` adapted from
`Conjectures.Cuts.Taskc31e00c09f8c1c094dd9ebaa`).  Multiplying gives `3 * C * x7 ^ (1 + ε) *
x9.card ^ 5`, and `1 + ε ≤ x3` for `ε = (x3 - 1) / 2` because `1 < x3`.

The pair-sum / pair-sum-of-squares disjointness, the coordinate separation `f i ≠ g i` and the
condition `7 ≤ (image f ∪ image g).card` are never used: they only make the counted set smaller.

Self-contained apart from the one accepted community module named above.
-/

namespace Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7_aux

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

end Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7_aux

open Finset

theorem Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (1 : ℝ) < x3 →         (0 : ℝ) < x3 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                     have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ;                     ↑{x16 ∈ x14 | (7 : ℕ) ≤ (x15 x16).card}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (5 : ℕ) := by
  classical
  intro P hP x3 hx3 _
  obtain ⟨C, hC, hF⟩ := Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7_aux.uniform_fibers
    P hP ((x3 - 1) / 2) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro M hM A hA a11 a12 a13 a14 a15
  let E : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := {z ∈ a14 | (7 : ℕ) ≤ (a15 z).card}
  change (E.card : ℝ) ≤ 3 * C * (M : ℝ) ^ x3 * (A.card : ℝ) ^ (5 : ℕ)
  have hmemA : ∀ z ∈ E, (∀ i, z.1 i ∈ A) ∧ (∀ i, z.2 i ∈ A) ∧ a12 z.1 = a12 z.2 := by
    intro z hz
    have h14 : z ∈ a14 := (mem_filter.mp hz).1
    have h13 : z ∈ a13 := (mem_filter.mp h14).1
    obtain ⟨h11, hsum, _⟩ := mem_filter.mp h13
    obtain ⟨h1, h2⟩ := mem_product.mp h11
    exact ⟨Fintype.mem_piFinset.mp h1, Fintype.mem_piFinset.mp h2, hsum⟩
  -- triples in `A` with a prescribed cubic weight
  let T : ℤ → Finset (Fin 3 → ↥A) := fun V =>
    univ.filter (fun y => (∑ i, P.eval ((y i : ℕ) : ℤ)) = V)
  have hT : ∀ V : ℤ, ((T V).card : ℝ) ≤ 3 * (M : ℝ) * C * (M : ℝ) ^ ((x3 - 1) / 2) := by
    intro V
    have hsub : T V ⊆ (Icc 3 (3 * M)).biUnion (fun S =>
        Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7_aux.tripleFiber P A S V) := by
      intro y hy
      have hV : (∑ i, P.eval ((y i : ℕ) : ℤ)) = V := (mem_filter.mp hy).2
      refine mem_biUnion.mpr ⟨∑ i, (y i : ℕ), ?_, ?_⟩
      · rw [mem_Icc]
        constructor
        · have h1 : ∀ i, 1 ≤ (y i : ℕ) := fun i => (mem_Icc.mp (hA (y i).property)).1
          calc (3 : ℕ) = ∑ _i : Fin 3, 1 := by simp
            _ ≤ ∑ i, (y i : ℕ) := sum_le_sum (fun i _ => h1 i)
        · calc ∑ i, (y i : ℕ) ≤ ∑ _i : Fin 3, M :=
              sum_le_sum (fun i _ => (mem_Icc.mp (hA (y i).property)).2)
            _ = 3 * M := by simp
      · exact mem_filter.mpr ⟨mem_univ _, by simp, hV⟩
    have hcard : (T V).card ≤
        ∑ S ∈ Icc 3 (3 * M),
          (Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7_aux.tripleFiber P A S V).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hIcc : (Icc 3 (3 * M)).card ≤ 3 * M := by rw [Nat.card_Icc]; omega
    calc ((T V).card : ℝ)
        ≤ ((∑ S ∈ Icc 3 (3 * M),
            (Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7_aux.tripleFiber P A S V).card : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = ∑ S ∈ Icc 3 (3 * M),
            ((Conjectures.Cuts.Task4d282a1201f9723a6d3bd6b7_aux.tripleFiber P A S V).card : ℝ) := by
          rw [Nat.cast_sum]
      _ ≤ ∑ _S ∈ Icc 3 (3 * M), C * (M : ℝ) ^ ((x3 - 1) / 2) :=
          sum_le_sum (fun S _ => hF M hM A hA S V)
      _ = ((Icc 3 (3 * M)).card : ℝ) * (C * (M : ℝ) ^ ((x3 - 1) / 2)) := by simp
      _ ≤ 3 * (M : ℝ) * C * (M : ℝ) ^ ((x3 - 1) / 2) := by
          have h2 : ((Icc 3 (3 * M)).card : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hIcc
          calc _ ≤ 3 * (M : ℝ) * (C * (M : ℝ) ^ ((x3 - 1) / 2)) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = _ := by ring
  -- the packing map
  let base : Finset ((Fin 4 → ℕ) × ℕ) := a11.product A
  let G : Finset (Σ v : (Fin 4 → ℕ) × ℕ, Fin 3 → ↥A) :=
    base.sigma (fun v => T (a12 v.1 - P.eval ((v.2 : ℕ) : ℤ)))
  let pack : ↥E → ↥G := fun z =>
    ⟨⟨(z.val.1, z.val.2 0), fun i => ⟨z.val.2 i.succ, (hmemA z.val z.property).2.1 i.succ⟩⟩, by
      refine mem_sigma.mpr ⟨?_, ?_⟩
      · exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (hmemA z.val z.property).1,
          (hmemA z.val z.property).2.1 0⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hsplit : a12 z.val.2 =
            P.eval ((z.val.2 0 : ℕ) : ℤ) + ∑ i : Fin 3, P.eval ((z.val.2 i.succ : ℕ) : ℤ) := by
          rw [show a12 z.val.2 = ∑ i : Fin 4, P.eval ((z.val.2 i : ℕ) : ℤ) from rfl,
            Fin.sum_univ_succ]
        have heq := (hmemA z.val z.property).2.2
        rw [hsplit] at heq
        change (∑ i : Fin 3, P.eval ((z.val.2 i.succ : ℕ) : ℤ)) = _
        linarith⟩
  have hinj : Function.Injective pack := by
    intro z w h
    have hfst : (z.val.1, z.val.2 0) = (w.val.1, w.val.2 0) := congrArg Sigma.fst (congrArg Subtype.val h)
    have hsnd := congrArg Sigma.snd (congrArg Subtype.val h)
    have h2 : ∀ i : Fin 3, z.val.2 i.succ = w.val.2 i.succ :=
      fun i => congrArg Subtype.val (congrFun hsnd i)
    have hf : z.val.1 = w.val.1 :=
      congrArg (fun p : (Fin 4 → ℕ) × ℕ => p.1) hfst
    have h0 : z.val.2 0 = w.val.2 0 :=
      congrArg (fun p : (Fin 4 → ℕ) × ℕ => p.2) hfst
    have hg : z.val.2 = w.val.2 := by
      funext j
      fin_cases j
      · exact h0
      · exact h2 0
      · exact h2 1
      · exact h2 2
    exact Subtype.ext (Prod.ext hf hg)
  have hcardE : E.card ≤ G.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pack hinj
  have hsumG : G.card = ∑ v ∈ base, (T (a12 v.1 - P.eval ((v.2 : ℕ) : ℤ))).card :=
    card_sigma base _
  have hbase : base.card = A.card ^ (5 : ℕ) := by
    have h1 : base.card = a11.card * A.card := Finset.card_product a11 A
    have h2 : a11.card = A.card ^ (4 : ℕ) := by
      rw [Fintype.card_piFinset]
      simp
    rw [h1, h2]
    ring
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hexp : (1 : ℝ) + (x3 - 1) / 2 ≤ x3 := by linarith
  have hrpow : (M : ℝ) * (M : ℝ) ^ ((x3 - 1) / 2) ≤ (M : ℝ) ^ x3 := by
    have hadd : (M : ℝ) * (M : ℝ) ^ ((x3 - 1) / 2) = (M : ℝ) ^ ((1 : ℝ) + (x3 - 1) / 2) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [hadd]
    exact Real.rpow_le_rpow_of_exponent_le hM1 hexp
  calc (E.card : ℝ)
      ≤ ((∑ v ∈ base, (T (a12 v.1 - P.eval ((v.2 : ℕ) : ℤ))).card : ℕ) : ℝ) := by
        exact_mod_cast (hcardE.trans_eq hsumG)
    _ = ∑ v ∈ base, ((T (a12 v.1 - P.eval ((v.2 : ℕ) : ℤ))).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _v ∈ base, 3 * (M : ℝ) * C * (M : ℝ) ^ ((x3 - 1) / 2) :=
        sum_le_sum (fun v _ => hT _)
    _ = (base.card : ℝ) * (3 * (M : ℝ) * C * (M : ℝ) ^ ((x3 - 1) / 2)) := by simp
    _ = (A.card : ℝ) ^ (5 : ℕ) * (3 * (M : ℝ) * C * (M : ℝ) ^ ((x3 - 1) / 2)) := by
        rw [hbase]; push_cast; ring
    _ ≤ (A.card : ℝ) ^ (5 : ℕ) * (3 * C * (M : ℝ) ^ x3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc 3 * (M : ℝ) * C * (M : ℝ) ^ ((x3 - 1) / 2)
            = 3 * C * ((M : ℝ) * (M : ℝ) ^ ((x3 - 1) / 2)) := by ring
          _ ≤ 3 * C * (M : ℝ) ^ x3 := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = 3 * C * (M : ℝ) ^ x3 * (A.card : ℝ) ^ (5 : ℕ) := by ring
