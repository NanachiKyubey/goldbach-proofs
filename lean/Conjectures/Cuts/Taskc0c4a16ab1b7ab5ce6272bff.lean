import Conjectures.Cuts.Task6714f23562a7153bc9829e85

open scoped BigOperators

namespace PolynomialTripleEnergy

open Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

private abbrev Pair := ℕ × ℕ
private abbrev Row := Fin 3 → Pair

private def evalAt (P : Polynomial ℤ) (a : ℕ) : ℤ := P.eval (a : ℤ)

private def diff (P : Polynomial ℤ) (w : Pair) : ℤ := evalAt P w.2 - evalAt P w.1

private def pairs (P : Polynomial ℤ) (A : Finset ℕ) (u : ℤ) : Finset Pair :=
  (A.product A).filter (fun w => diff P w = u)

private def signed (u : ℤ) : Finset ℤ :=
  (u.natAbs.divisors.image (fun h : ℕ => (h : ℤ))) ∪
    (u.natAbs.divisors.image (fun h : ℕ => -(h : ℤ)))

private theorem signed_mem {h u : ℤ} (hu : u ≠ 0) (hh : h ∣ u) : h ∈ signed u := by
  have ha := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hh, Int.natAbs_ne_zero.mpr hu⟩
  by_cases hn : 0 ≤ h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.natAbs, ha, Int.natAbs_of_nonneg hn⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h.natAbs, ha,
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)).symm⟩)

private theorem signed_card (u : ℤ) : (signed u).card ≤ 2 * u.natAbs.divisors.card := by
  unfold signed
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

-- The coordinate gap divides the nonzero value difference. For each gap,
-- the starting coordinate is a root of a nonzero shifted polynomial.
private theorem count_nonzero (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    (A : Finset ℕ) (u : ℤ) (hu : u ≠ 0) :
    (pairs P A u).card ≤ (2 * u.natAbs.divisors.card) * P.natDegree := by
  let T := (signed u).sigma (fun h => (differencePolynomial P h u).roots.toFinset)
  let key (w : Pair) : Σ _h : ℤ, ℤ := ⟨(w.2 : ℤ) - (w.1 : ℤ), w.1⟩
  have hinj : (pairs P A u).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (f := key)
    · intro w hw
      have he := (Finset.mem_filter.mp hw).2
      change P.eval (w.2 : ℤ) - P.eval (w.1 : ℤ) = u at he
      let h : ℤ := (w.2 : ℤ) - (w.1 : ℤ)
      have hh : h ≠ 0 := by
        intro hz
        have hcast : (w.2 : ℤ) = (w.1 : ℤ) := sub_eq_zero.mp hz
        simp [hcast] at he
        exact hu he.symm
      have hd : h ∣ u := he ▸ Polynomial.sub_dvd_eval_sub _ _ P
      refine Finset.mem_sigma.mpr ⟨signed_mem hu hd, ?_⟩
      change (w.1 : ℤ) ∈ (differencePolynomial P h u).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (differencePolynomial_ne_zero P h u hP hh)]
      change (differencePolynomial P h u).eval (w.1 : ℤ) = 0
      rw [differencePolynomial_eval, show (w.1 : ℤ) + h = (w.2 : ℤ) by dsimp [h]; omega, he, sub_self]
    · intro x _ y _ h
      have ha := congrArg (fun z : Σ _h : ℤ, ℤ => z.2) h
      have hd := congrArg (fun z : Σ _h : ℤ, ℤ => z.1) h
      dsimp only [key] at ha hd
      exact Prod.ext (by omega) (by omega)
  refine hinj.trans ?_
  calc
    T.card = ∑ h ∈ signed u, (differencePolynomial P h u).roots.toFinset.card :=
      Finset.card_sigma _ _
    _ ≤ ∑ _h ∈ signed u, P.natDegree := Finset.sum_le_sum (fun h _ =>
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (differencePolynomial_natDegree_le P h u)))
    _ ≤ _ := by
      simp only [Finset.sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (signed_card u)

private theorem count_zero (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (A : Finset ℕ) :
    (pairs P A 0).card ≤ A.card * P.natDegree := by
  let Q (a : ℕ) := P - Polynomial.C (evalAt P a)
  let T := A.sigma (fun a => (Q a).roots.toFinset)
  have hinj : (pairs P A 0).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (f := fun w : Pair => (⟨w.1, (w.2 : ℤ)⟩ : Σ _a : ℕ, ℤ))
    · intro w hw
      obtain ⟨ha, h⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp ha).1, ?_⟩
      have hdeg (a : ℕ) : (Q a).natDegree = P.natDegree := Polynomial.natDegree_sub_C
      have hnz : Q w.1 ≠ 0 := by
        intro hz
        have hh := hdeg w.1
        rw [hz, Polynomial.natDegree_zero] at hh
        omega
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz]
      change (Q w.1).eval (w.2 : ℤ) = 0
      simpa [Q, diff, evalAt] using h
    · intro x _ y _ h
      have hcast : (x.2 : ℤ) = (y.2 : ℤ) := congrArg (fun z : Σ _a : ℕ, ℤ => z.2) h
      exact Prod.ext (congrArg (fun z : Σ _a : ℕ, ℤ => z.1) h) (by exact_mod_cast hcast)
  refine hinj.trans ?_
  calc
    T.card = ∑ a ∈ A, (Q a).roots.toFinset.card := Finset.card_sigma _ _
    _ ≤ ∑ _a ∈ A, P.natDegree := Finset.sum_le_sum (fun a _ =>
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (show (Q a).natDegree ≤ P.natDegree from Polynomial.natDegree_sub_C.le)))
    _ = _ := by simp only [Finset.sum_const, Nat.nsmul_eq_mul]

private def rows (A : Finset ℕ) : Finset Row :=
  Fintype.piFinset (fun _ : Fin 3 => A.product A)

private def total (P : Polynomial ℤ) (v : Row) : ℤ := ∑ i, diff P (v i)

private def energy (P : Polynomial ℤ) (A : Finset ℕ) : Finset Row :=
  (rows A).filter (fun v => total P v = 0)

private def marked (P : Polynomial ℤ) (A : Finset ℕ) (i : Fin 3) : Finset Row :=
  (energy P A).filter (fun v => diff P (v i) ≠ 0)

private def offset (P : Polynomial ℤ) (w : Pair × Pair) : ℤ :=
  -(diff P w.1 + diff P w.2)

private theorem marked_le (P : Polynomial ℤ) (A : Finset ℕ) (i : Fin 3) :
    (marked P A i).card ≤ (marked P A 2).card := by
  let e := Equiv.swap i (2 : Fin 3)
  apply Finset.card_le_card_of_injOn (f := fun v : Row => v ∘ e)
  · intro v hv
    obtain ⟨hV, hne⟩ := Finset.mem_filter.mp hv
    obtain ⟨hRows, hsum⟩ := Finset.mem_filter.mp hV
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Fintype.mem_piFinset.mpr (fun j => (Fintype.mem_piFinset.mp hRows) (e j))
    · change (∑ j : Fin 3, diff P (v (e j))) = 0
      rw [Equiv.sum_comp e (fun j => diff P (v j))]
      exact hsum
    · simpa only [Function.comp_apply, e, Equiv.swap_apply_right] using hne
  · intro v _ w _ h
    funext j
    have hj := congrFun h (e.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj

private theorem marked_bound (P : Polynomial ℤ) (A : Finset ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ w ∈ (A.product A).product (A.product A), offset P w ≠ 0 →
      ((pairs P A (offset P w)).card : ℝ) ≤ B) :
    ((marked P A 2).card : ℝ) ≤ (A.card : ℝ) ^ 4 * B := by
  let H := (A.product A).product (A.product A)
  let T := H.sigma (fun w => (pairs P A (offset P w)).filter (fun _ => offset P w ≠ 0))
  have hInj : (marked P A 2).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (f := fun v : Row =>
      (⟨(v 0, v 1), v 2⟩ : Σ _w : Pair × Pair, Pair))
    · intro v hv
      obtain ⟨hV, hnz⟩ := Finset.mem_filter.mp hv
      obtain ⟨hR, he⟩ := Finset.mem_filter.mp hV
      have hR' := Fintype.mem_piFinset.mp hR
      have he' : diff P (v 2) = offset P (v 0, v 1) := by
        change (∑ j : Fin 3, diff P (v j)) = 0 at he
        rw [Fin.sum_univ_three] at he
        dsimp [offset]
        omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hR' 0, hR' 1⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hR' 2, he'⟩, he' ▸ hnz⟩
    · intro v _ w _ he
      funext j
      fin_cases j
      · exact congrArg (fun t : Σ _w : Pair × Pair, Pair => t.1.1) he
      · exact congrArg (fun t : Σ _w : Pair × Pair, Pair => t.1.2) he
      · exact congrArg (fun t : Σ _w : Pair × Pair, Pair => t.2) he
  have hH : (H.card : ℝ) = (A.card : ℝ) ^ 4 := by
    have h₁ : (A.product A).card = A.card * A.card := Finset.card_product _ _
    have h₂ : H.card = (A.product A).card * (A.product A).card := Finset.card_product _ _
    rw [h₂, h₁]
    push_cast
    ring
  calc
    _ ≤ (T.card : ℝ) := by exact_mod_cast hInj
    _ = ∑ w ∈ H, (((pairs P A (offset P w)).filter (fun _ => offset P w ≠ 0)).card : ℝ) := by
      dsimp [T]
      rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _w ∈ H, B := by
      refine Finset.sum_le_sum fun w hw => ?_
      by_cases hu : offset P w = 0
      · simpa [hu] using hB0
      · simpa [hu] using hB w hw hu
    _ = _ := by simp [nsmul_eq_mul, hH]

-- A collision either has three zero coordinate differences or has a marked coordinate.
private theorem energy_bound (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    (A : Finset ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ w ∈ (A.product A).product (A.product A), offset P w ≠ 0 →
      ((pairs P A (offset P w)).card : ℝ) ≤ B) :
    ((energy P A).card : ℝ) ≤ (A.card : ℝ) ^ 3 * (P.natDegree : ℝ) ^ 3 +
      3 * ((A.card : ℝ) ^ 4 * B) := by
  let Z := Fintype.piFinset (fun _ : Fin 3 => pairs P A 0)
  let U := (Finset.univ : Finset (Fin 3)).biUnion (marked P A)
  have hCover : energy P A ⊆ Z ∪ U := by
    intro v hv
    by_cases hm : ∃ i : Fin 3, diff P (v i) ≠ 0
    · obtain ⟨i, hi⟩ := hm
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv, hi⟩⟩)
    · have hrow := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
      exact Finset.mem_union_left _ (Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_filter.mpr ⟨hrow i, not_ne_iff.mp fun h => hm ⟨i, h⟩⟩)
  have hz : (Z.card : ℝ) ≤ (A.card : ℝ) ^ 3 * (P.natDegree : ℝ) ^ 3 := by
    have h : Z.card ≤ (A.card * P.natDegree) ^ 3 := by
      dsimp only [Z]
      rw [Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left (count_zero P hP A) 3
    rw [← mul_pow]
    exact_mod_cast h
  have hm (i : Fin 3) : ((marked P A i).card : ℝ) ≤ (A.card : ℝ) ^ 4 * B :=
    (by exact_mod_cast marked_le P A i : ((marked P A i).card : ℝ) ≤
      ((marked P A 2).card : ℝ)).trans (marked_bound P A B hB0 hB)
  have hu : (U.card : ℝ) ≤ 3 * ((A.card : ℝ) ^ 4 * B) := by
    calc
      _ ≤ ∑ i : Fin 3, ((marked P A i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 3))) (t := marked P A))
      _ ≤ ∑ _i : Fin 3, (A.card : ℝ) ^ 4 * B := Finset.sum_le_sum (fun i _ => hm i)
      _ = _ := by simp [nsmul_eq_mul]
  have hcard : (energy P A).card ≤ Z.card + U.card :=
    (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  exact (by exact_mod_cast hcard : ((energy P A).card : ℝ) ≤ Z.card + (U.card : ℝ)).trans
    (add_le_add hz hu)

private def evalSum (P : Polynomial ℤ) (v : Fin 3 → ℕ) : ℤ := ∑ i, evalAt P (v i)

private noncomputable def targets (P : Polynomial ℤ) (A : Finset ℕ) :
    Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A)).filter
    (fun v => evalSum P v.1 = evalSum P v.2 ∧
      ∀ e : Equiv.Perm (Fin 3), v.2 ≠ v.1 ∘ e)

private theorem targets_le (P : Polynomial ℤ) (A : Finset ℕ) :
    (targets P A).card ≤ (energy P A).card := by
  apply Finset.card_le_card_of_injOn (f := fun v : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
    (fun i => (v.1 i, v.2 i) : Row))
  · intro v hv
    obtain ⟨h, he, _⟩ := Finset.mem_filter.mp hv
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp h₁ i, Fintype.mem_piFinset.mp h₂ i⟩, ?_⟩
    change (∑ i : Fin 3, (evalAt P (v.2 i) - evalAt P (v.1 i))) = 0
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he.symm
  · intro v _ w _ h
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
      (funext fun i => congrArg Prod.snd (congrFun h i))

private def coeffMass (P : Polynomial ℤ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)|

private theorem offset_bound (P : Polynomial ℤ) (M : ℕ) (hM : 2 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (w : Pair × Pair) (hw : w ∈ (A.product A).product (A.product A)) :
    ((offset P w).natAbs : ℝ) ≤ (4 * (1 + coeffMass P)) * (M : ℝ) ^ P.natDegree := by
  have hf (a : ℕ) (ha : a ∈ A) :
      |(evalAt P a : ℝ)| ≤ coeffMass P * (M : ℝ) ^ P.natDegree := by
    have hAM := (Finset.mem_Icc.mp (hA ha)).2
    apply abs_eval_le
    · exact_mod_cast (show 1 ≤ M by omega)
    · simp only [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast hAM
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hw
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp h₁
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp h₂
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp only [offset, diff, Int.cast_neg, Int.cast_add, Int.cast_sub, abs_neg]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_
  have hh := add_le_add (add_le_add (hf _ hb) (hf _ ha)) (add_le_add (hf _ hd) (hf _ hc))
  have hMp : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
  nlinarith only [hh, hMp]

private theorem main (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (ε : ℝ) (hε : 1 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ((targets P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  let d := P.natDegree
  let δ : ℝ := (ε - 1) / d
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < P.natDegree by omega)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hε) hd
  obtain ⟨C, hC, hDiv⟩ := divisor_bound δ hδ
  let K := 4 * (1 + coeffMass P)
  have hmass : 0 ≤ coeffMass P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hK : 0 < K := by dsimp [K]; positivity
  let D := 2 * C * (K ^ δ) * (d : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(d : ℝ) ^ 3 + 3 * D, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hMp : 0 < (M : ℝ) := zero_lt_one.trans_le hM1
  have hδeq : (d : ℝ) * δ = ε - 1 := by
    dsimp only [δ]
    field_simp
  have hPow : ((M : ℝ) ^ d) ^ δ = (M : ℝ) ^ (ε - 1) := by
    rw [← Real.rpow_natCast_mul hMp.le, hδeq]
  have hb : ∀ w ∈ (A.product A).product (A.product A), offset P w ≠ 0 →
      ((pairs P A (offset P w)).card : ℝ) ≤ D * (M : ℝ) ^ (ε - 1) := by
    intro w hw hw0
    let u := offset P w
    have hsize : (u.natAbs : ℝ) ≤ K * (M : ℝ) ^ d := offset_bound P M hM A hA w hw
    have huPow := Real.rpow_le_rpow (Nat.cast_nonneg u.natAbs) hsize hδ.le
    have htau := (hDiv u.natAbs).trans (mul_le_mul_of_nonneg_left huPow hC.le)
    calc
      _ ≤ (2 * (u.natAbs.divisors.card : ℝ)) * (d : ℝ) := by
        exact_mod_cast count_nonzero P hP A u hw0
      _ ≤ (2 * (C * (K * (M : ℝ) ^ d) ^ δ)) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau (by norm_num)) hd.le
      _ = _ := by rw [Real.mul_rpow hK.le (by positivity), hPow]; dsimp only [D]; ring
  have hAcard : (A.card : ℝ) ≤ (M : ℝ) := by
    have hh := Finset.card_le_card hA
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  have hGain : (A.card : ℝ) ^ 4 * (D * (M : ℝ) ^ (ε - 1)) ≤
      D * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    calc
      _ = (D * (M : ℝ) ^ (ε - 1) * (A.card : ℝ) ^ 3) * (A.card : ℝ) := by ring
      _ ≤ (D * (M : ℝ) ^ (ε - 1) * (A.card : ℝ) ^ 3) * M :=
        mul_le_mul_of_nonneg_left hAcard (by positivity)
      _ = D * ((M : ℝ) ^ (ε - 1) * (M : ℝ) ^ (1 : ℝ)) * (A.card : ℝ) ^ 3 := by
        rw [Real.rpow_one]
        ring
      _ = _ := by rw [← Real.rpow_add hMp, sub_add_cancel]
  have hZero : (A.card : ℝ) ^ 3 * (d : ℝ) ^ 3 ≤
      (d : ℝ) ^ 3 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have hOne := Real.one_le_rpow hM1 (show 0 ≤ ε by linarith)
    calc
      _ = (d : ℝ) ^ 3 * 1 * (A.card : ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOne (by positivity))
        (by positivity)
  calc
    _ ≤ ((energy P A).card : ℝ) := by exact_mod_cast targets_le P A
    _ ≤ _ := energy_bound P hP A _ (by positivity) hb
    _ ≤ (d : ℝ) ^ 3 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 +
        3 * (D * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by linarith only [hZero, hGain]
    _ = _ := by ring

end PolynomialTripleEnergy

theorem Conjectures.Cuts.Taskc0c4a16ab1b7ab5ce6272bff : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (1 : ℝ) < x4 →           (0 : ℝ) < x4 →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_i : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x7 * ↑x8 ^ x4 * ↑x10.card ^ (3 : ℕ)) := by
  intro P hP _ e he _
  exact PolynomialTripleEnergy.main P (by omega) e he
