import Goldbach.PowerSavingDefs

/-! The one-coordinate arithmetic functions of a box and their grouped convolutions. -/

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

variable {X : ℕ} (B : Box X)

theorem side_pos (i : Fin (B.j+B.j)) : 0 < B.D i := by unfold Box.D; positivity

theorem slot_count : B.j + B.j ≤ 8 := by
  have h := B.level.isLt
  unfold kHB at h
  unfold Box.j
  omega

def raw : Fin (B.j+B.j) → ℕ → ℝ :=
  Fin.append (fun _ n => if n ≤ z X then (ArithmeticFunction.moebius n : ℝ) else 0)
    (fun i n => if i = 0 then Real.log n else 1)

def slot (i : Fin (B.j+B.j)) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ J_N (B.D i) then raw B i n else 0, by
    rw [if_neg]
    intro h
    exact Nat.not_le_of_gt (side_pos B i) (mem_Ico.mp h).1⟩

def signedBinom : ℂ := (-1 : ℂ)^B.level.val * (kHB.choose B.j : ℂ)

theorem signedBinom_bound : ‖signedBinom B‖ ≤ 16 := by
  simp only [signedBinom, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  exact_mod_cast Nat.choose_le_two_pow kHB B.j

theorem box_coeff (q : ℕ) :
    (∑ t ∈ B.tuples q, B.weight t) = (∏ i, slot B i) q := by
  rw [prod_arithmeticFunction_apply]
  simp only [Box.tuples, sum_filter, heathBrownFactorizations, sum_map, Equiv.toEmbedding_apply,
    Fin.appendEquiv, Equiv.coe_fn_symm_mk, Box.weight]
  apply sum_congr rfl
  intro t ht
  have hre : Fin.append (fun i => t (Fin.castAdd B.j i)) (fun i => t (Fin.natAdd B.j i)) = t := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
  simp only [hre]
  by_cases hd : ∀ i, t i ∈ J_N (B.D i)
  · simp only [hd, if_true, slot, ArithmeticFunction.coe_mk]
    conv_rhs => rw [Fin.prod_univ_add]
    simp only [raw, Fin.append_left, Fin.append_right]
    by_cases hz : ∀ i, t (Fin.castAdd B.j i) ≤ z X
    · simp [hz, Finset.prod_ite_eq']
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      rw [if_neg hz, prod_eq_zero (mem_univ i) (if_neg hi), zero_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp hd
    simp only [hd, if_false, ite_self]
    exact (prod_eq_zero (mem_univ i) (show slot B i (t i) = 0 from if_neg hi)).symm

theorem val_convolution (I : Finset (Fin (B.j + B.j))) (α : ℝ) :
    B.val α = signedBinom B * ∑ q ∈ Icc 1 (Y X),
      ((((∏ i ∈ Iᶜ, slot B i) * (∏ i ∈ I, slot B i)) q : ℝ) : ℂ) * e ((q:ℝ)*α) := by
  rw [mul_comm (∏ i ∈ Iᶜ, slot B i), prod_mul_prod_compl]
  simp only [Box.val, signedBinom, box_coeff]

theorem L_one (hX : 1 ≤ X) : 1 ≤ L X := by
  have h : (1 : ℝ) ≤ 2 * x X := by unfold x; exact_mod_cast (show 1 ≤ 2*X by omega)
  unfold L
  linarith [Real.log_nonneg h]

private lemma slot_bound (hX : 1 ≤ X) (i : Fin (B.j + B.j)) {n : ℕ}
    (hn : 1 ≤ n) (hnY : n ≤ Y X) : |slot B i n| ≤ L X := by
  have hL := L_one hX
  change |if n ∈ J_N (B.D i) then raw B i n else 0| ≤ L X
  split_ifs
  · refine Fin.addCases (motive := fun i => |raw B i n| ≤ L X) (fun j => ?_) (fun j => ?_) i
    · simp only [raw, Fin.append_left]
      split_ifs
      · exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) hL
      · simpa using (zero_le_one.trans hL)
    · simp only [raw, Fin.append_right]
      split_ifs
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [abs_of_nonneg (Real.log_nonneg hn')]
        have hle : (n : ℝ) ≤ 2*x X := by unfold x; exact_mod_cast hnY
        unfold L
        linarith [Real.log_le_log (by positivity : (0:ℝ) < n) hle]
      · simpa using hL
  · simpa using (zero_le_one.trans hL)

variable {ι : Type*}

private def enumerate (I : Finset ι) : Fin I.card ≃ I :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm

private theorem prod_enumerate {R : Type*} [CommMonoid R] (I : Finset ι) (f : ι → R) :
    (∏ i ∈ I, f i) = ∏ j : Fin I.card, f (enumerate I j) := by
  rw [prod_subtype I (p := (· ∈ I)) (fun _ => Iff.rfl)]
  exact (Fintype.prod_equiv (enumerate I) _ _ fun _ => rfl).symm

def base (I : Finset (Fin (B.j+B.j))) := ∏ i ∈ I, B.D i

theorem base_pos (I : Finset (Fin (B.j+B.j))) : 0 < base B I := prod_pos fun i _ => side_pos B i

theorem card_le_eight (I : Finset (Fin (B.j+B.j))) : I.card ≤ 8 :=
  (I.card_le_univ.trans_eq (Fintype.card_fin _)).trans (slot_count B)

theorem group_support (I : Finset (Fin (B.j+B.j))) (hI : I.Nonempty) {q : ℕ}
    (hq : (∏ i ∈ I, slot B i) q ≠ 0) : q ∈ Ico (base B I) (2^8 * base B I) := by
  rw [prod_enumerate, prod_arithmeticFunction_apply] at hq
  obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero hq
  have hprod := (mem_orderedFactorizations.mp ht).1
  let D := fun j : Fin I.card => B.D (enumerate I j)
  have hd (j : Fin I.card) : t j ∈ J_N (D j) := by
    by_contra h
    exact hne (prod_eq_zero (mem_univ j)
      (show slot B (enumerate I j) (t j) = 0 from if_neg h))
  have hbase : base B I = ∏ j, D j := prod_enumerate I B.D
  rw [mem_Ico, ← hprod, hbase]
  have hi : (univ : Finset (Fin I.card)).Nonempty := ⟨⟨0, hI.card_pos⟩, mem_univ _⟩
  refine ⟨prod_le_prod' fun i _ => (mem_Ico.mp (hd i)).1, ?_⟩
  calc
    (∏ j, t j) < ∏ j, (2 * D j) := prod_lt_prod_of_nonempty
      (fun i _ => (side_pos B _).trans_le (mem_Ico.mp (hd i)).1)
      (fun i _ => (mem_Ico.mp (hd i)).2) hi
    _ = 2^I.card * ∏ j, D j := by simp [prod_mul_distrib]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (card_le_eight B I))

theorem group_bound (I : Finset (Fin (B.j+B.j))) (hI : I.Nonempty) (p : PSExponents)
    (hX : 1 ≤ X) (q : ℕ) (hqY : q ≤ Y X)
    (hdiv : ∀ j, 1 ≤ j → j ≤ 8 → ((orderedFactorizations j q).card : ℝ) ≤ x X ^ (ξ p/2)) :
    |(∏ i ∈ I, slot B i) q| ≤ x X ^ (ξ p/2) * L X ^ 8 := by
  rw [prod_enumerate, prod_arithmeticFunction_apply]
  calc
    _ ≤ ∑ t ∈ orderedFactorizations I.card q, |∏ j, slot B (enumerate I j) (t j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ orderedFactorizations I.card q, L X ^ 8 := by
      apply sum_le_sum
      intro t ht
      rw [abs_prod]
      calc
        _ ≤ ∏ _j : Fin I.card, L X := by
          apply prod_le_prod (fun _ _ => abs_nonneg _)
          intro j _
          have hj := mem_divisors_of_mem_orderedFactorizations ht j
          exact slot_bound B hX _ (Nat.pos_of_mem_divisors hj) ((Nat.divisor_le hj).trans hqY)
        _ ≤ _ := by simpa using pow_le_pow_right₀ (L_one hX) (card_le_eight B I)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hdiv _ hI.card_pos (card_le_eight B I))
        (pow_nonneg (zero_le_one.trans (L_one hX)) _)

end
end Goldbach.Boxes
