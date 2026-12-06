import Goldbach.PowerSavingBoxesAuxFactors
import Goldbach.PowerSavingBoxesAuxGrid
import Goldbach.PowerSavingBoxesAuxModes

/-! Assembly of the admissible rectangles for one retained box. -/

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

theorem xi_pos (p : PSExponents) : 0 < ξ p := by unfold ξ s; linarith [p.s_pos]

theorem target_size {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : Targets X A p) :
    x X ^ a p ≤ m A := by
  unfold m
  rw [hA.2]
  exact Nat.le_ceil _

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

theorem rectangles (logs : ps_log_budget) (divs : ps_divisor_budget) (geom : ps_interval_geom) :
    ps_box_rectangles := by
  intro p
  obtain ⟨Xg, hg3, hg⟩ := group_lengths p
  obtain ⟨Xd, _, hd⟩ := divs p
  obtain ⟨Xl, _, hl⟩ := logs 16 (ξ p / 2) 8 (half_pos (xi_pos p))
  obtain ⟨Xs, _, hs⟩ := logs 256 p.s 0 p.s_pos
  refine ⟨max (max Xg Xd) (max Xl Xs), by omega, ?_⟩
  intro X hX A B hA hlarge _ hsmall
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast hX1
  have hx0 : 0 < x X := by linarith
  have hbudget : 16 * L X^8 ≤ x X ^ (ξ p/2) := by simpa using hl X (by omega)
  have hscale : (256:ℝ) ≤ x X ^ p.s := by simpa using hs X (by omega)
  have hlen := (hg X (by omega) (B.j+B.j) B.D (by dsimp [Box.j]; omega) (slot_count B)
    (fun i => ⟨side_pos B i, hsmall i⟩) (by exact_mod_cast hlarge))
  obtain ⟨I, hi, hc, hmin, hmax, hcomp⟩ := hlen
  let M := base B Iᶜ
  let N := base B I
  have hM : 2 ≤ M := hcomp
  have hN : 0 < N := base_pos B _
  have hlo : x X ^ r p ≤ (N:ℝ) := by simpa [N,base] using hmin
  have hhi : (N:ℝ) ≤ x X ^ u p := by simpa [N,base] using hmax
  let E := rectangleSet (Y X) M N
  let mlen := fun j : ℕ × ℕ => 2^j.1*M
  let nlen := fun j : ℕ × ℕ => 2^j.2*N
  have hm (j) : 2 ≤ mlen j := hM.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn (j) : N ≤ nlen j := Nat.le_mul_of_pos_left _ (by positivity)
  let f := clip (Y X) (signedBinom B) (∏ i ∈ Iᶜ, slot B i)
  let g := clip (Y X) 1 (∏ i ∈ I, slot B i)
  have hdiv := fun q hq h4 => (hd X (by omega) q hq h4).2
  have hf := clipped_bound hX1 B Iᶜ hc p _ (signedBinom_bound B) hbudget hdiv
  have hb := clipped_bound hX1 B I hi p (1:ℂ) (by norm_num) hbudget hdiv
  choose co hnorm hcut hsum using fun j => cutoff_modes geom (Y X) (nlen j) (hN.trans_le (hn j))
  let T := fun j => makePiece (mlen j) (nlen j) f g (co j)
  have had (j : ℕ × ℕ) (hj : j ∈ E) : Admissible X A (T j) p := by
    obtain ⟨hab, hprod⟩ := mem_filter.mp hj
    have hj8 : j.2 < 8 := mem_range.mp (mem_product.mp hab).2
    have hmn : mlen j * nlen j ≤ Y X := hprod
    have hnY : nlen j ≤ Y X :=
      (Nat.le_mul_of_pos_left _ (by have := hm j; omega)).trans hmn
    refine ⟨hm j, hN.trans_le (hn j), hmn, hlo.trans (by exact_mod_cast hn j), ?_,
      makePiece_bounds _ _ f g _ _ hf hb (hnorm j), ?_⟩
    · have hfac : (2:ℝ)^j.2 ≤ 256 := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj8.le : 2^j.2 ≤ 2^8)
      calc
        ((nlen j : ℕ) : ℝ) = (2:ℝ)^j.2 * N := by simp [nlen]
        _ ≤ 256 * x X ^ u p := mul_le_mul hfac hhi (Nat.cast_nonneg _) (by norm_num)
        _ ≤ x X ^ p.s * x X ^ u p := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hx0.le _)
        _ = x X ^ a p * x X ^ (-p.s) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          unfold u
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (target_size hA) (Real.rpow_nonneg hx0.le _)
    · exact (hsum j).trans ((mode_log_bound hX3 hnY).trans (hbudget.trans
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith [xi_pos p]))))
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

end
end Goldbach.Boxes
