import Goldbach.EnergyKShell

/-!
# Admissible rectangles and the residual on an arbitrary shell set

The rectangle decomposition of a retained box does not depend on the targets: its short side
satisfies `x^r ≤ N ≤ 256 x^u ≤ x^(a-s)`. It is applied to the reference set `refA X p` of size
`⌈x^a⌉`, so the pieces are admissible relative to `refA` whatever the size of the targets.
The residual estimate holds on every grid set of relative size `x^(2ξ-a)` inside the arcs with
`B ≥ B₀` on which the model is bounded.
-/

namespace Goldbach.EnergyK

open Finset Boxes
open scoped Classical
noncomputable section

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

/-- One family of pieces, admissible relative to `refA`, with a small residual on the shell set. -/
theorem box_package_k (p : PSExponents) : ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ Sh : Finset ℕ, Sh ⊆ grid (P X) → (∀ j ∈ Sh, B₀ X p ≤ B_k X j) →
      ((Sh.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p)) →
      (∀ j ∈ Sh, ‖Sg X (α_k X j)‖ ≤ x X ^ (1 - a p + p.s + ξ p)) →
      ∃ (l : ℕ) (T : Fin l → Piece), (l : ℝ) ≤ x X ^ ξ p ∧
        (∀ i, Admissible X (refA X p) (T i) p) ∧
        gridMean (P X) Sh (residual X T) ≤ x X / 256 := by
  obtain ⟨Xr, hr3, hr⟩ := GeneralTargets.box_rectangles ps_log_budget_of ps_divisor_budget_of
    ps_interval_geom_of p
  obtain ⟨Xd, _, hd⟩ := ps_box_discard_of ps_log_budget_of ps_divisor_budget_of
    ps_interval_geom_of p
  obtain ⟨Xc, _, hcount⟩ := ps_log_budget_of 65536 (ξ p) 8 (Boxes.xi_pos p)
  obtain ⟨Xz, _, hmob⟩ := ps_log_budget_of 2 (b p - 1/4) 0
    (by unfold b; linarith [p.c_pos, p.s_pos])
  have hmargin : 0 < 2 * p.s - 2 * ξ p - 2 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  obtain ⟨Xa, _, habs⟩ := ps_log_budget_of 1024 _ 0 hmargin
  refine ⟨max (max Xr Xd) (max Xc (max Xz Xa)), by omega, ?_⟩
  intro X hX Sh hSh hArc hc hModel
  have hX3 : 3 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  obtain ⟨hHB, hcard⟩ := ps_hb_boxes_of X hX3
  have hscale := Boxes.count_budget p hX3 hcard (by simpa using hcount X (by omega))
  have hz := Boxes.z_bound p hx0 (by simpa using hmob X (by omega))
  let R := (boxes X).filter fun B => x X ^ u p < (B.U : ℝ) ∧ ∀ i, (B.D i : ℝ) ≤ x X ^ b p
  have hsub : R ⊆ boxes X := filter_subset _ _
  have hbox (B : Box X) (hB : B ∈ boxes X) : B.U ≤ Y X := (mem_filter.mp hB).2
  have rect (B : R) : ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, Admissible X (refA X p) (T i) p) ∧ ∀ α : ℝ, B.val.val α = ∑ i, (T i).val α := by
    obtain ⟨hB, hU, hD⟩ := mem_filter.mp B.property
    exact hr X (by omega) (refA X p) B (refA_card_lower X p) hU (hbox _ hB) hD
  obtain ⟨l, T, hlen, had, hsum⟩ :=
    concatenate R (fun t => Admissible X (refA X p) t p) Box.val rect
  have htotal := hlen.trans (Nat.mul_le_mul_left 64 (card_le_card hsub))
  refine ⟨l, T, (by exact_mod_cast htotal : (l : ℝ) ≤ 64 * ((boxes X).card : ℝ)).trans hscale,
    had, ?_⟩
  have hres (α : ℝ) : residual X T α = (∑ B ∈ boxes X \ R, B.val α) - Sg X α := by
    rw [residual, Boxes.centered_eq, hHB, hsum, ← sum_sdiff hsub]
    abel
  refine (discarded_mean_k (Z := residual X T) hx0 hc (ξ p) ?_).trans ?_
  · intro j hj
    have hjg : j < P X := mem_range.mp (hSh hj)
    have hjB := hArc j hj
    have hV := Real.rpow_nonneg hx0.le (dStar p)
    change 0 ≤ V X p at hV
    have discarded (B : Box X) (hB : B ∈ boxes X \ R) : ‖B.val (α_k X j)‖ ≤ V X p := by
      obtain ⟨hB, hNR⟩ := mem_sdiff.mp hB
      have hdis := hd X (by omega) B j (hbox _ hB) hjg hjB
      by_cases hshort : (B.U : ℝ) ≤ x X ^ u p
      · exact hdis (Or.inl hshort)
      · have hnall : ¬∀ i, (B.D i : ℝ) ≤ x X ^ b p :=
          fun h => hNR (mem_filter.mpr ⟨hB, lt_of_not_ge hshort, h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hnall
        by_cases hs : B.j ≤ i.val
        · exact hdis (Or.inr ⟨i, hs, (lt_of_not_ge hi).le⟩)
        · have hzi : (z X : ℝ) < B.D i := hz.trans_lt (lt_of_not_ge hi)
          rw [Boxes.val_zero_of_mobius B i (lt_of_not_ge hs) (by exact_mod_cast hzi), norm_zero]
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
      _ ≤ ‖∑ B ∈ boxes X \ R, B.val (α_k X j)‖ + ‖Sg X (α_k X j)‖ := norm_sub_le _ _
      _ ≤ (x X ^ ξ p) * V X p + V X p := add_le_add
        (hdc.trans (mul_le_mul_of_nonneg_right (hdc'.trans hsize') hV))
        ((hModel j hj).trans (Boxes.model_le_V p hx))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hone hV]
  · have h1024 : 1024 ≤ x X ^ (2 * p.s - 2 * ξ p - 2 * ξ p) := by
      simpa using habs X (by omega)
    rw [Real.rpow_sub hx0, Real.rpow_one]
    have hd' : x X / x X ^ (2 * p.s - 2 * ξ p - 2 * ξ p) ≤ x X / 1024 :=
      div_le_div_of_nonneg_left hx0.le (by norm_num) h1024
    linarith

end
end Goldbach.EnergyK
