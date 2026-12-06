import Goldbach.PowerSavingDefs
import Goldbach.PowerSavingBoxesAuxRectangles
import Goldbach.PowerSavingBoxesAuxResidual

/-! The four box interfaces for the finite-grid power saving, §3. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

/-- Split the dyadic endpoints at the first crossing of the required lower length. -/
theorem ps_group_lengths_of : ps_group_lengths :=
  Boxes.group_lengths

/-- Fourier inversion on the odd grid exactly recovers the product cutoff. -/
theorem ps_cutoff_modes_of (geom : ps_interval_geom) : ps_cutoff_modes :=
  Boxes.cutoff_modes geom

/-- Each retained box is a sum of at most 64 admissible pieces. -/
theorem ps_box_rectangles_of (logs : ps_log_budget) (divs : ps_divisor_budget)
    (geom : ps_interval_geom) : ps_box_rectangles :=
  Boxes.rectangles logs divs geom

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

/-- Concatenate the retained rectangles and control the discarded boxes and model on the shell. -/
theorem ps_box_package_of (logs : ps_log_budget) (divs : ps_divisor_budget)
    (geom : ps_interval_geom) (hb : ps_hb_boxes) (discard : ps_box_discard)
    (shell : ps_shell_mass) : ps_box_package := by
  intro H p
  obtain ⟨Xr, hr3, hr⟩ := ps_box_rectangles_of logs divs geom p
  obtain ⟨Xd, _, hd⟩ := discard p
  obtain ⟨Xm, _, hm⟩ := shell H p
  obtain ⟨Xc, _, hcount⟩ := logs 65536 (ξ p) 8 (Boxes.xi_pos p)
  obtain ⟨Xz, _, hmob⟩ := logs 2 (b p - 1/4) 0 (by unfold b; linarith [p.c_pos, p.s_pos])
  obtain ⟨Xa, _, habs⟩ := logs 32 (p.s - 2*ξ p) 0 (by unfold ξ s; linarith [p.s_pos])
  refine ⟨max (max (max Xr Xd) (max Xm Xc)) (max Xz Xa), by omega, ?_⟩
  intro X hX A hA
  have hX3 : 3 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  obtain ⟨hHB,hcard⟩ := hb X hX3
  obtain ⟨hspec,_,hmodel⟩ := hm X (by omega) A hA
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
  apply Boxes.residual_bound p hx0 (Boxes.target_size hA) hspec (by simpa using habs X (by omega)) (residual X T)
  intro k hk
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
      ((hmodel k hk).trans (Boxes.model_le_V p hx))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hone hV]

end
end Goldbach
