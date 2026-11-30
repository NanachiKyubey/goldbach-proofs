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
    (offset : ℤ) (good : ∀ z ∈ E,
      (∀ i, z.2 i ∈ A) ∧ ((∑ i, (z.1 i : ℤ)) - ∑ i, (z.2 i : ℤ)) = offset ∧
      (∑ i, P.eval (z.1 i : ℤ)) = ∑ i, P.eval (z.2 i : ℤ))
    (x : Fin 4 → ℕ) (b : ℕ) :
    (E.filter (fun z => (z.1, z.2 0) = (x,b))).card ≤
      (tripleFiber P A ((∑ i, (x i : ℤ)) - b - offset) ((∑ i, P.eval (x i : ℤ)) - P.eval (b : ℤ))).card := by
  classical
  let F := E.filter (fun z => (z.1, z.2 0) = (x,b))
  let Y := tripleFiber P A ((∑ i, (x i : ℤ)) - b - offset) ((∑ i, P.eval (x i : ℤ)) - P.eval (b : ℤ))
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
    exact ⟨mem_univ _, by dsimp only [tail]; omega,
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


theorem Conjectures.Cuts.Taska087b75def5a37f3eef1209d : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   have x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), (↑(x13 x14) : ℤ);                   (↑{x14 ∈ x10.product x10 | x12 x14.1 = x12 x14.2 ∧ (↑(x13 x14.1 - x13 x14.2).natAbs : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (2 : ℝ))}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,hF⟩ := uniform_fibers P hP (ε/2) (by positivity)
  refine ⟨3*C,by positivity,?_⟩
  intro M hM A hA W v wt lin
  let R := (M:ℝ)^(ε/2)
  let r := ⌊R⌋₊
  let offsets := Icc (-(r:ℤ)) (r:ℤ)
  let d := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => lin z.1 - lin z.2
  let E := (W.product W).filter fun z => wt z.1 = wt z.2 ∧ ((d z).natAbs : ℝ) ≤ R
  change (E.card : ℝ) ≤ _
  have dataOf (z) (hz : z ∈ E) : z.1 ∈ W ∧ z.2 ∈ W ∧ wt z.1 = wt z.2 ∧
      ((d z).natAbs : ℝ) ≤ R := by
    obtain ⟨hp,hw,he⟩ := mem_filter.mp hz
    exact ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,hw,he⟩
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) (by positivity)
  have hd : Set.MapsTo d (E : Set _) offsets := by
    intro z hz
    have hle : (d z).natAbs ≤ r := Nat.le_floor (dataOf z hz).2.2.2
    have hZ : ((d z).natAbs : ℤ) ≤ r := by exact_mod_cast hle
    rw [Int.natCast_natAbs] at hZ
    exact mem_Icc.mpr (abs_le.mp hZ)
  have hcNat : offsets.card = 2*r+1 := by
    simp only [offsets, Int.card_Icc]
    omega
  have hc : (offsets.card : ℝ) ≤ 3*R := by
    rw [hcNat]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ R by linarith)]
  let frame := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => (z.1,z.2 0)
  have fixed (h : ℤ) : ((E.filter (fun z => d z = h)).card : ℝ) ≤
      C * R * (A.card : ℝ)^5 := by
    let G := E.filter fun z => d z = h
    change (G.card : ℝ) ≤ _
    have maps : Set.MapsTo frame (G : Set _) (W.product A : Finset _) := by
      intro z hz
      have p := dataOf z (mem_filter.mp hz).1
      exact mem_product.mpr ⟨p.1,Fintype.mem_piFinset.mp p.2.1 0⟩
    have slice (t : (Fin 4 → ℕ) × ℕ) : ((G.filter (fun z => frame z = t)).card : ℝ) ≤ C*R := by
      obtain ⟨x,b⟩ := t
      have bound := slice_injection P A G h (fun z hz => by
        obtain ⟨hzE,hdz⟩ := mem_filter.mp hz
        have a := dataOf z hzE
        exact ⟨Fintype.mem_piFinset.mp a.2.1,hdz,a.2.2.1⟩) x b
      exact (Nat.cast_le.mpr bound).trans (hF M hM A hA _ _)
    rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
    calc
      _ ≤ ∑ _t ∈ W.product A, C*R := sum_le_sum fun t _ => slice t
      _ = _ := by simp [W, Fintype.card_piFinset]; ring
  rw [card_eq_sum_card_fiberwise hd,Nat.cast_sum]
  have hR2 : R*R = (M:ℝ)^ε := by
    dsimp only [R]
    rw [← Real.rpow_add (show 0 < (M:ℝ) by positivity),add_halves]
  calc
    _ ≤ ∑ _h ∈ offsets, C*R*(A.card:ℝ)^5 := sum_le_sum fun h _ => fixed h
    _ = (offsets.card:ℝ)*(C*R*(A.card:ℝ)^5) := by simp
    _ ≤ (3*R)*(C*R*(A.card:ℝ)^5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← hR2]; ring
