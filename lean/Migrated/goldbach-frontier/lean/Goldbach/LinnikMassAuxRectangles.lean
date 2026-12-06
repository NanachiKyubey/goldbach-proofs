import Goldbach.LinnikMassAuxShell
import Goldbach.PowerSavingBoxes

/-! Group Heath–Brown slots at the short-side exponents and separate the product cutoff. -/

namespace Goldbach.LinnikMass

open Finset Linnik Filter Boxes
open scoped Classical

noncomputable section

private lemma clipped_bound {X : ℕ} (hX : 1 ≤ X) (B : Box X) (I : Finset (Fin (B.j+B.j)))
    (hi : I.Nonempty) (p : PSExponents) (d : ℂ) (hd : ‖d‖ ≤ 16)
    (hlog : 16 * L X ^ 8 ≤ x X ^ (ξ p / 2))
    (hdiv : ∀ q, 1 ≤ q → q ≤ 4*X → ∀ j, 1 ≤ j → j ≤ 8 →
      ((orderedFactorizations j q).card : ℝ) ≤ x X ^ (ξ p / 2)) (t : ℕ) :
    ‖clip (Y X) d (∏ i ∈ I, slot B i) t‖ ≤ Bcoef X p := by
  have hx : 0 < x X := by unfold x; exact_mod_cast hX
  unfold clip Bcoef
  split_ifs with ht
  · obtain ⟨ht1,htY⟩ := mem_Icc.mp ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := group_bound B I hi p hX t htY (hdiv t ht1 (by unfold Y at htY; omega))
    calc
      _ ≤ 16 * (x X ^ (ξ p / 2) * L X ^ 8) :=
        mul_le_mul hd hb (abs_nonneg _) (by norm_num)
      _ = (16 * L X ^ 8) * x X ^ (ξ p / 2) := by ring
      _ ≤ x X ^ (ξ p / 2) * x X ^ (ξ p / 2) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  · rw [norm_zero]; exact Real.rpow_nonneg hx.le _

private lemma mode_log_bound {X N : ℕ} (hX : 3 ≤ X) (hN : N ≤ Y X) :
    6 * (1 + Real.log (U_N N)) ≤ 16 * L X ^ 8 := by
  have hx : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hn : (N : ℝ) ≤ 2*x X := by unfold x; unfold Y at hN; exact_mod_cast hN
  have hy : ((U_N N : ℕ) : ℝ) ≤ (2*x X)^2 := by
    unfold U_N
    push_cast
    nlinarith [sq_nonneg (x X - 1)]
  have hlog := Real.log_le_log (show (0:ℝ) < U_N N by unfold U_N; positivity) hy
  rw [Real.log_pow] at hlog
  have hL := L_one (show 1 ≤ X by omega)
  have hpow : L X ≤ L X ^ 8 := by
    simpa using pow_le_pow_right₀ hL (show 1 ≤ 8 by decide)
  calc
    _ ≤ 16 * L X := by
      unfold L at hL ⊢
      norm_num1 at hlog
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)

private lemma crossing {ι : Type*} [DecidableEq ι] (D : ι → ℝ) {R : ℝ} (hR : 1 < R)
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ R) (S : Finset ι) (hS : R ≤ ∏ i ∈ S, D i) :
    ∃ I ⊆ S, R ≤ ∏ i ∈ I, D i ∧ (∏ i ∈ I, D i) ≤ R * R := by
  induction S using Finset.induction_on with
  | empty => simp at hS; linarith
  | @insert i S hi ih =>
    by_cases h : R ≤ ∏ j ∈ S, D j
    · obtain ⟨I, hI, hlo, hhi⟩ := ih h
      exact ⟨I, hI.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨_, Subset.rfl, hS, ?_⟩
      rw [prod_insert hi]
      exact mul_le_mul (hD i).2 (le_of_not_ge h) (prod_nonneg fun j _ => (hD j).1) (by linarith)

private lemma mass_group_lengths {X : ℕ} (hX : 3 ≤ X) (box : Box X)
    (hlarge : x X ^ shortMax < (box.U : ℝ))
    (hsmall : ∀ i, (box.D i : ℝ) ≤ x X ^ typeI) :
    ∃ I : Finset (Fin (box.j+box.j)), I.Nonempty ∧ Iᶜ.Nonempty ∧
      x X ^ shortMin ≤ (base box I : ℝ) ∧ (base box I : ℝ) ≤ x X ^ shortMax ∧
      2 ≤ base box Iᶜ := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hR : 1 < x X ^ shortMin := Real.one_lt_rpow hx (by norm_num [shortMin, shortMax])
  have hfull : x X ^ shortMax < ∏ i, (box.D i : ℝ) := by simpa [Box.U] using hlarge
  have hprod : ∃ I : Finset (Fin (box.j+box.j)),
      x X ^ shortMin ≤ ∏ i ∈ I, (box.D i : ℝ) ∧
      (∏ i ∈ I, (box.D i : ℝ)) ≤ x X ^ shortMax := by
    by_cases hl : ∃ i, x X ^ shortMin ≤ (box.D i : ℝ)
    · obtain ⟨i, hi⟩ := hl
      refine ⟨{i}, by simpa using hi, ?_⟩
      simpa using (hsmall i).trans (Real.rpow_le_rpow_of_exponent_le hx.le
        (by norm_num [typeI, shortMax]))
    · push Not at hl
      obtain ⟨I, _, hlo, hhi⟩ := crossing (fun i => (box.D i : ℝ)) hR
        (fun i => ⟨Nat.cast_nonneg _, (hl i).le⟩) univ
        ((Real.rpow_le_rpow_of_exponent_le hx.le
          (by norm_num [shortMin, shortMax])).trans hfull.le)
      refine ⟨I, hlo, hhi.trans_eq ?_⟩
      rw [← Real.rpow_add (zero_lt_one.trans hx)]
      congr 1
      unfold shortMin
      ring
  obtain ⟨I, hlo, hhi⟩ := hprod
  have hp : 1 < ∏ i ∈ Iᶜ, (box.D i : ℝ) := by
    rw [← prod_mul_prod_compl I] at hfull
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (prod_nonneg fun (i : Fin (box.j+box.j))
      (_ : i ∈ I) => Nat.cast_nonneg (box.D i))
    linarith
  refine ⟨I, ?_, ?_, by simpa [base] using hlo, by simpa [base] using hhi, ?_⟩
  · by_contra! h
    simp [h] at hlo
    linarith
  · by_contra! h
    simp [h] at hp
  · have h : 1 < (base box Iᶜ : ℝ) := by simpa [base] using hp
    exact_mod_cast h

theorem mass_box_rectangles :
    ∀ᶠ X : ℕ in atTop, ∀ B : Box X, x X ^ shortMax < (B.U : ℝ) →
      (∀ i, (B.D i : ℝ) ≤ x X ^ typeI) →
      ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
        (∀ i, rectangle X (T i)) ∧ ∀ α, B.val α = ∑ i, (T i).val α := by
  obtain ⟨Xd, _, hd⟩ := ps_divisor_budget_of massExponents
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop Xd,
    eventually_log_le 16 (loss/2) 8 (by norm_num [loss, slack])] with X hX hXd hlog B hlarge hsmall
  have hX1 : 1 ≤ X := by omega
  have hx := one_le_x_of_three hX
  have hbudget : 16 * L X ^ 8 ≤ x X ^ (loss/2) := by simpa using hlog
  obtain ⟨I, hi, hc, hmin, hmax, hcomp⟩ := mass_group_lengths hX B hlarge hsmall
  let M := base B Iᶜ
  let N := base B I
  have hM : 2 ≤ M := hcomp
  have hN : 0 < N := base_pos B _
  have hlo : x X ^ shortMin ≤ (N:ℝ) := by simpa [N,base] using hmin
  have hhi : (N:ℝ) ≤ x X ^ shortMax := by simpa [N,base] using hmax
  let E := rectangleSet (Y X) M N
  let mlen := fun j : ℕ × ℕ => 2^j.1*M
  let nlen := fun j : ℕ × ℕ => 2^j.2*N
  have hm (j) : 2 ≤ mlen j := hM.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn (j) : N ≤ nlen j := Nat.le_mul_of_pos_left _ (by positivity)
  let f := clip (Y X) (signedBinom B) (∏ i ∈ Iᶜ, slot B i)
  let g := clip (Y X) 1 (∏ i ∈ I, slot B i)
  have hdiv := fun q hq h4 => (hd X hXd q hq h4).2
  have hf := clipped_bound hX1 B Iᶜ hc massExponents _ (signedBinom_bound B) hbudget hdiv
  have hb := clipped_bound hX1 B I hi massExponents (1:ℂ) (by norm_num) hbudget hdiv
  choose co hnorm hcut hsum using fun j => ps_cutoff_modes_of ps_interval_geom_of (Y X) (nlen j) (hN.trans_le (hn j))
  let T := fun j => makePiece (mlen j) (nlen j) f g (co j)
  have had (j : ℕ × ℕ) (hj : j ∈ E) : rectangle X (T j) := by
    obtain ⟨hab, hprod⟩ := mem_filter.mp hj
    have hj8 : j.2 < 8 := mem_range.mp (mem_product.mp hab).2
    have hmn : mlen j * nlen j ≤ Y X := hprod
    have hnY : nlen j ≤ Y X :=
      (Nat.le_mul_of_pos_left _ (by have := hm j; omega)).trans hmn
    refine ⟨hm j, hN.trans_le (hn j), hmn, ⟨hlo.trans (by exact_mod_cast hn j), ?_⟩,
      (by simpa only [Bcoef, massExponents_xi] using makePiece_bounds _ _ f g _ _ hf hb (hnorm j)), ?_⟩
    · have hfac : (2:ℝ)^j.2 ≤ 256 := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj8.le : 2^j.2 ≤ 2^8)
      calc
        ((nlen j : ℕ) : ℝ) = (2:ℝ)^j.2 * N := by simp [nlen]
        _ ≤ 256 * x X ^ shortMax := mul_le_mul hfac hhi (Nat.cast_nonneg _) (by norm_num)
    · exact (hsum j).trans ((mode_log_bound hX hnY).trans (hbudget.trans
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [loss, slack]))))
  let en : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  refine ⟨E.card, fun i => T (en i), rectangle_count _ _ _, fun i => had _ (en i).property, ?_⟩
  intro α
  rw [val_convolution B I α, convolution_grid (Y X) (signedBinom B) _ _
    (Ico M (2^8*M)) (Ico N (2^8*N)) (fun _ => group_support B Iᶜ hc)
    (fun _ => group_support B I hi) (fun m hm' => (by omega : 0 < M).trans_le (mem_Ico.mp hm').1)
    (fun n hn' => hN.trans_le (mem_Ico.mp hn').1), rect_sum]
  calc
    _ = ∑ j ∈ E, (T j).val α := sum_congr rfl fun j _ =>
      (makePiece_val _ _ _ f g (co j) (by have := hm j; omega) (hcut j) α).symm
    _ = ∑ j : E, (T j).val α := sum_subtype E (fun _ => Iff.rfl) _
    _ = _ := (Fintype.sum_equiv en _ _ fun _ => rfl).symm

theorem concatenate_rectangles {ι : Type*} (R : Finset ι) (ok : Piece → Prop) (Z : ι → ℝ → ℂ)
    (rect : ∀ B : R, ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, ok (T i)) ∧ ∀ α, Z B α = ∑ i, (T i).val α) :
    ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 * R.card ∧ (∀ i, ok (T i)) ∧
      ∀ α, (∑ i, (T i).val α) = ∑ B ∈ R, Z B α := by
  choose size family hsize had hval using rect
  let Index := Σ B : R, Fin (size B)
  let en := (Fintype.equivFin Index).symm
  let T := fun i : Fin (Fintype.card Index) => family (en i).1 (en i).2
  refine ⟨_, T, ?_, fun i => had (en i).1 (en i).2, ?_⟩
  · calc
      Fintype.card Index = ∑ B : R, size B := by simp [Index]
      _ ≤ ∑ _B : R, 64 := sum_le_sum fun B _ => hsize B
      _ = 64 * R.card := by simp [Nat.mul_comm]
  · intro α
    calc
      _ = ∑ j : Index, (family j.1 j.2).val α := Fintype.sum_equiv en _ _ fun _ => rfl
      _ = ∑ B : R, ∑ j, (family B j).val α :=
        Fintype.sum_sigma' (fun (B : R) (j : Fin (size B)) => (family B j).val α)
      _ = ∑ B : R, Z B α := sum_congr rfl fun B _ => (hval B α).symm
      _ = _ := (sum_subtype R (fun _ => Iff.rfl) (fun B => Z B α)).symm

end
end Goldbach.LinnikMass
