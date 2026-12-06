import Goldbach.GeneralShell
import Goldbach.PowerSavingBoxes

/-! The dyadic rectangles and the residual with a power-saving shell budget. -/

namespace Goldbach.GeneralTargets

open Finset Boxes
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

theorem box_rectangles (logs : ps_log_budget) (divs : ps_divisor_budget) (geom : ps_interval_geom) :
    BoxRectangles := by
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
        _ ≤ _ := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx0.le _)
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

private theorem concatenate {ι : Type*} (R : Finset ι) (ok : Piece → Prop) (Z : ι → ℝ → ℂ)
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

/-- The retained rectangles approximate the centered sum in shell mean square. -/
theorem box_package (logs : ps_log_budget) (divs : ps_divisor_budget)
    (geom : ps_interval_geom) (hb : ps_hb_boxes) (discard : ps_box_discard) : BoxPackage := by
  intro p
  obtain ⟨Xr, hr3, hr⟩ := box_rectangles logs divs geom p
  obtain ⟨Xd, _, hd⟩ := discard p
  obtain ⟨Xc, _, hcount⟩ := logs 65536 (ξ p) 8 (Boxes.xi_pos p)
  obtain ⟨Xz, _, hmob⟩ := logs 2 (b p - 1/4) 0 (by unfold b; linarith [p.c_pos, p.s_pos])
  have hmargin : 0 < 2 * p.s - 2 * ξ p - 2 * ξ p - coefficientSaving p := by
    unfold coefficientSaving ξ s
    linarith only [p.s_pos]
  obtain ⟨Xa, _, habs⟩ := logs 1024 _ 0 hmargin
  refine ⟨max (max Xr Xd) (max Xc (max Xz Xa)), by omega, ?_⟩
  intro X hX A hA hShell
  have hX3 : 3 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  obtain ⟨hHB,hcard⟩ := hb X hX3
  have hscale := Boxes.count_budget p hX3 hcard (by simpa using hcount X (by omega))
  have hz := Boxes.z_bound p hx0 (by simpa using hmob X (by omega))
  let R := (boxes X).filter fun B => x X^u p < (B.U:ℝ) ∧ ∀ i, (B.D i : ℝ) ≤ x X^b p
  have hsub : R ⊆ boxes X := filter_subset _ _
  have hbox (B : Box X) (hB : B ∈ boxes X) : B.U ≤ Y X := (mem_filter.mp hB).2
  have rect (B : R) : ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, B.val.val α = ∑ i, (T i).val α := by
    obtain ⟨hB, hU, hD⟩ := mem_filter.mp B.property
    exact hr X (by omega) A B hA hU (hbox _ hB) hD
  obtain ⟨l, T, hlen, had, hsum⟩ := concatenate R (fun t => Admissible X A t p) Box.val rect
  have htotal := hlen.trans (Nat.mul_le_mul_left 64 (card_le_card hsub))
  refine ⟨l, T, (by exact_mod_cast htotal : (l:ℝ) ≤ 64*((boxes X).card:ℝ)).trans hscale, had, ?_⟩
  have hres (α : ℝ) : residual X T α = (∑ B ∈ boxes X \ R, B.val α) - Sg X α := by
    rw [residual, Boxes.centered_eq, hHB, hsum, ← sum_sdiff hsub]
    abel
  refine (discarded_shell_mean (Z := residual X T) hx0 hA hShell (filter_subset _ _) (ξ p) ?_).trans ?_
  · intro k hk
    obtain ⟨hkS, hkB⟩ := mem_filter.mp hk
    have hkg : k < P X := mem_range.mp (mem_filter.mp hkS).1
    have hV := Real.rpow_nonneg hx0.le (dStar p)
    change 0 ≤ V X p at hV
    have discarded (B : Box X) (hB : B ∈ boxes X \ R) : ‖B.val (α_k X k)‖ ≤ V X p := by
      obtain ⟨hB, hNR⟩ := mem_sdiff.mp hB
      have hdis := hd X (by omega) B k (hbox _ hB) hkg hkB
      by_cases hshort : (B.U:ℝ) ≤ x X ^ u p
      · exact hdis (Or.inl hshort)
      · have hnall : ¬∀ i, (B.D i:ℝ) ≤ x X ^ b p :=
          fun h => hNR (mem_filter.mpr ⟨hB, lt_of_not_ge hshort, h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hnall
        by_cases hs : B.j ≤ i.val
        · exact hdis (Or.inr ⟨i, hs, (lt_of_not_ge hi).le⟩)
        · have hzi : (z X : ℝ) < B.D i := hz.trans_lt (lt_of_not_ge hi)
          rw [Boxes.val_zero_of_mobius B i (lt_of_not_ge hs) (by exact_mod_cast hzi),
            norm_zero]
          exact hV
    have hdc := norm_sum_le_of_le (boxes X \ R) discarded
    rw [sum_const, nsmul_eq_mul] at hdc
    have hdc' : (((boxes X \ R).card : ℕ) : ℝ) ≤ (boxes X).card := by
      exact_mod_cast card_le_card (sdiff_subset : boxes X \ R ⊆ boxes X)
    have hsize' : ((boxes X).card : ℝ) ≤ x X ^ ξ p := by
      have : (0 : ℝ) ≤ (boxes X).card := Nat.cast_nonneg _
      linarith
    have hone : 1 ≤ x X ^ ξ p := Real.one_le_rpow hx (Boxes.xi_pos p).le
    rw [hres]
    calc
      _ ≤ ‖∑ B ∈ boxes X \ R, B.val (α_k X k)‖ + ‖Sg X (α_k X k)‖ := norm_sub_le _ _
      _ ≤ (x X ^ ξ p) * V X p + V X p := add_le_add
        (hdc.trans (mul_le_mul_of_nonneg_right (hdc'.trans hsize') hV))
        ((hShell.2 k hk).trans (Boxes.model_le_V p hx))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hone hV]

  · exact mass_budget p hx0 (C := 4) (K := 256) (by norm_num)
      (by simpa [show (4 : ℝ) * 256 = 1024 by norm_num] using habs X (by omega))

end
end Goldbach.GeneralTargets
