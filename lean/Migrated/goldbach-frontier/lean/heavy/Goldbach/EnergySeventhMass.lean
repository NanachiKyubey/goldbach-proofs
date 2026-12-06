import Goldbach.EnergySeventhRows
import Batteries.Tactic.OpenPrivate

/-!
# Weighted Schur for the `2k`-th moment row, and concentration on the good rows

`sr4_bad_rectangle_of` and `sr4_good_mass_of` for energy targets. The spectral majorant
`|Â|²/(ηm)²` of the Schur test becomes `|Â|^(2k)/(ηm)^(2k)`: the transform of the tuple sums is
`Â^k`, bounded below by `c₀ = (ηm)^k` on the spectrum. With the row height `v N m^(2k)` the Schur
quotient is `v N / η^(2k)`, and `8/η^(2k) = 8 L^(10k) ≤ x^ε`.
-/

namespace Goldbach

open Finset
open SieveRange4Closing (four_mul_r_le_gap r_le_cap)
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos eps_pos usable_subset_grid)
open scoped Classical

namespace EnergySeventh

open EnergyK

noncomputable section

open private gridMean_complex_sum_le rect_count_le eventually_L_ge mixed_average_sq_le
  gridMean_biUnion_le from Goldbach.SieveRange4ClosingAuxMass

/-- Each outer mode has the same sides, so its inner modes all obey the same row bound. -/
theorem bad_rectangle7 (hSizes : sr4_rect_sizes) (R : SR4Rectangle) (hModes : sr4Modes R)
    (k : ℕ) : Bad7 R k := by
  intro p
  let p₀ := p.primeSide
  obtain ⟨Xs, hXs, hsizes⟩ := hSizes p
  obtain ⟨Xm, _, hmodes⟩ := hModes p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of 8 (srEps p₀) (10 * k) (eps_pos p₀)
  refine ⟨max Xs (max Xm (max Xl k)), hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb E hE hrow
  simp only [max_le_iff] at hX
  obtain ⟨hxs, hxm, hxl, hkX⟩ := hX
  have hX3 := hXs.trans hxs
  have hx := x_pos hX3
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hL := L_pos X
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hηk : 0 < srEta X ^ (2 * k) := pow_pos hη _
  have hm := m_pos hA.2.1
  have hmk : 0 < m A ^ (2 * k) := pow_pos hm _
  have hsupp := support_of_failures hA.1
  have hgrid : E ⊆ range (P X) := hE.trans (filter_subset _ _)
  let c₀ : ℝ := (srEta X * m A) ^ k
  have hc₀ : 0 < c₀ := pow_pos (mul_pos hη hm) _
  have hc₀sq : c₀ ^ 2 = srEta X ^ (2 * k) * m A ^ (2 * k) := by
    simp only [c₀]
    rw [← pow_mul, mul_pow, mul_comm k 2]
  have hspec : ∀ j ∈ E, c₀ ≤ ‖gridFourierMap (tuples A k) tupleSum (P X) j‖ := by
    intro j hj
    rw [gridFourierMap_tuples, norm_pow]
    exact pow_le_pow_left₀ (mul_nonneg hη.le hm.le) (mem_filter.mp (hE hj)).2 k
  obtain ⟨hM, hN, hprod, _, _⟩ := (hsizes X hxs).2 b hb
  obtain ⟨T, hexpand, hsides, houter, hinner⟩ := hmodes X hxm b hb
  have hprod' : (b.1 : ℝ) * (b.2 : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  let B : ℝ := x X ^ srEps p₀
  have hB : 0 ≤ B := Real.rpow_nonneg hx.le _
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  let bound : ℝ := 8 * x X * B ^ 4 * srV X p₀ / srEta X ^ (2 * k)
  have hbound : 0 ≤ bound := by positivity
  let Z (h j : ℕ) (α : ℝ) := bilinSum ((T h).a j) ((T h).b j) b.1 b.2 α
  have hmode (h : ℕ) (hh : h ∈ range (srCmpMod X)) (j : ℕ) :
      gridMean (P X) E (Z h j) ≤ bound := by
    have hcoeff := (hsides h hh).2.2
    have hs := weighted_schur_map (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) (P X) b.1 b.2
      (fun t ht => tupleSum_mem hsupp ht) (grid_no_wrap_k (by omega) hkX hprod) hM hN E hgrid
      c₀ (height7 X p₀ A k b.2) hc₀ (by unfold height7; positivity) hspec hrow
      ((T h).a j) ((T h).b j) B B (fun i => (hcoeff j i).1) (fun i => (hcoeff j i).2)
    calc
      _ ≤ (4 * (b.1 : ℝ) * B ^ 2 * B ^ 2 * (P X : ℝ) * height7 X p₀ A k b.2 / c₀ ^ 2) /
          (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Z, gridPoint] using hs
      _ = 4 * ((b.1 : ℝ) * (b.2 : ℝ)) * B ^ 4 * srV X p₀ / srEta X ^ (2 * k) := by
        rw [height7, hc₀sq]
        field_simp [hP.ne', hηk.ne', hmk.ne']
      _ ≤ 4 * (2 * x X) * B ^ 4 * srV X p₀ / srEta X ^ (2 * k) := by gcongr
      _ = bound := by dsimp only [bound]; ring
  have hweight (j : ℕ) (hj : j ∈ range (U_N b.2)) : 0 ≤ modeWeight b.2 j := by
    have hj' : (j : ℝ) ≤ (U_N b.2 : ℝ) := Nat.cast_le.mpr (mem_range.mp hj).le
    unfold modeWeight
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one
      (le_min (Nat.cast_nonneg j) (sub_nonneg.mpr hj')))
  have hpiece (h : ℕ) (hh : h ∈ range (srCmpMod X)) :
      gridMean (P X) E (T h).val ≤ B ^ 2 * bound := by
    obtain ⟨hTM, hTN, _⟩ := hsides h hh
    have heq : (T h).val = fun α => ∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) * Z h j α := by
      funext α
      simp only [Piece.val, hTM, hTN, Z]
    calc
      _ ≤ (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ^ 2 * bound := by
        rw [heq]
        exact Rows.gridMean_weighted_sum_le (P X) E (range (U_N b.2)) _ (Z h) bound
          hweight (fun j _ => hmode h hh j)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hbound
        exact pow_le_pow_left₀ (sum_nonneg hweight) hinner 2
  have hscale : 8 / srEta X ^ (2 * k) ≤ B := calc
    _ = 8 * L X ^ (10 * k) := div_eta_pow X k 8
    _ ≤ _ := by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)] using hlogs X hxl
  have hrect : R X p b = fun α =>
      ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α := funext hexpand
  calc
    _ ≤ (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ^ 2 * (B ^ 2 * bound) := by
      rw [hrect]
      exact gridMean_complex_sum_le (P X) E _ _ _ _ hpiece
    _ ≤ B ^ 2 * (B ^ 2 * bound) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) houter 2)
        (by positivity)
    _ = (x X * B ^ 8 * srV X p₀) * (8 / srEta X ^ (2 * k)) := by dsimp only [bound]; ring
    _ ≤ (x X * B ^ 8 * srV X p₀) * B := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (x X ^ (1 : ℝ) * (x X ^ srEps p₀) ^ (9 : ℕ)) * srV X p₀ := by
      rw [Real.rpow_one]
      dsimp only [B]
      ring
    _ = _ := by
      change _ = x X ^ (1 + 9 * srEps p₀) * srV X p₀
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      norm_num [mul_comm (srEps p₀)]

private lemma typeI_budget7 {X k : ℕ} {p : SRParams4} {A : Finset ℕ}
    (hX : 3 ≤ X) (hA : ETargets X p k A) :
    x X ^ (1 + 4 * srEps p.primeSide) *
        (x X ^ (sr4Theta + 2 * srR p.primeSide) / effSize k A + 1 / srBmin X p.primeSide +
          1 / effSize k A) ≤
      3 * x X ^ (1 - srEps p.primeSide) := by
  let p₀ := p.primeSide
  have hx := x_pos hX
  have hr : srR p₀ ≤ 1 / 60 := r_le_cap p
  have hgap : 4 * srR p₀ ≤ p.a - sr4Theta := four_mul_r_le_gap p
  have hε : srEps p₀ ≤ 1 / 60000 := by
    unfold srEps srLambda
    linarith only [hr]
  have ha : (1 / 8 : ℝ) < p.a :=
    (by norm_num [sr4Theta] : (1 / 8 : ℝ) < sr4Theta).trans p.gap
  have hquot (u v M : ℝ) (hM : x X ^ v ≤ M) (hmargin : u - v ≤ -5 * srEps p₀) :
      x X ^ u / M ≤ x X ^ (-5 * srEps p₀) := calc
    _ ≤ x X ^ u / x X ^ v := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hx.le _) (Real.rpow_pos_of_pos hx _) hM
    _ = x X ^ (u - v) := (Real.rpow_sub hx _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX) hmargin
  have hfirst := hquot (sr4Theta + 2 * srR p₀) p.a (effSize k A) (targets_effSize hA) (by
    unfold srEps srLambda
    linarith only [hgap, r_pos p₀])
  have hsecond : 1 / srBmin X p₀ ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 (srNu p₀ / 2) (srBmin X p₀) le_rfl (by
      change 0 - (4 / 15 / 8 / 2 : ℝ) ≤ -5 * srEps p₀
      linarith only [hε])
  have hthird : 1 / effSize k A ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 p.a (effSize k A) (targets_effSize hA) (by
      linarith only [ha, hε])
  calc
    _ ≤ x X ^ (1 + 4 * srEps p₀) * (3 * x X ^ (-5 * srEps p₀)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfirst, hsecond, hthird]) (by positivity)
    _ = 3 * (x X ^ (1 + 4 * srEps p₀) * x X ^ (-5 * srEps p₀)) := by ring
    _ = _ := by rw [← Real.rpow_add hx, show 1 + 4 * srEps p₀ + -5 * srEps p₀ = 1 - srEps p₀ by ring]

/-- Mixed mass on the union of good rows forces one rectangle with large prime-side mass. -/
theorem good_mass7 (hSizes : sr4_rect_sizes) {W : SR4Weight} {T : SR4Type} {R : SR4Rectangle}
    {c : ℝ} (hc : 0 < c) (k : ℕ) (hUsable : Usable7 W c k) (hNorm : sr4Norm W)
    (hDecomp : sr4Decomp W T R) (hTypeI : TypeMass7 T k) (hBad : Bad7 R k)
    (H : DirichletLZerosOnLine) (p : SRParams4) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ETargets X p k A → ∃ b ∈ sr4Rects X p,
      x X / L X ^ 5 ≤ gridMean (P X) (good7 X p.primeSide A k b) (srF₀ X p.primeSide) := by
  let p₀ := p.primeSide
  let gap := c / 64
  let weightSq : ℝ := 14000 ^ 2
  have hgap : 0 < gap := div_pos hc (by norm_num)
  let K := max 4 (32 / gap ^ 2)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨Xn, hXn, hnorms⟩ := sr_global_norms_of sr_signs_of p₀
  obtain ⟨Xw, _, hweight⟩ := hNorm
  obtain ⟨Xu, _, husable⟩ := hUsable H p
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xd, _, hdecomp⟩ := hDecomp p
  obtain ⟨Xi, _, htypeI⟩ := hTypeI p
  obtain ⟨Xb, _, hbad⟩ := hBad p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of K (srEps p₀) 2 (eps_pos p₀)
  obtain ⟨Xf, _, hLlarge⟩ := eventually_L_ge (4 * weightSq / gap ^ 2 + 1)
  refine ⟨max Xn (max Xw (max Xu (max Xs (max Xd (max Xi (max Xb (max Xl Xf))))))),
    hXn.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxu, hxs, hxd, hxi, hxb, hxl, hxf⟩ := hX
  have hX3 := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hAne : A.Nonempty := hA.2.1
  let G := (sr4Rects X p).biUnion (good7 X p₀ A k)
  let E := srUsable X p₀ A \ G
  have hG : G ⊆ srUsable X p₀ A := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hEupper : E ⊆ srUpper X A (srBmin X p₀) := sdiff_subset.trans (filter_subset _ _)
  have hEspec : E ⊆ srSpec X A := hEupper.trans (filter_subset _ _)
  have hF := (hnorms X hxn).1
  have hW := hweight X hxw
  have hUgrid := usable_subset_grid X p₀ A
  have hlogbudget : K * L X ^ 2 ≤ x X ^ srEps p₀ := by
    simpa only [abs_of_nonneg hK] using hlogs X hxl
  have hcard : ((sr4Rects X p).card : ℝ) ≤ 4 * L X ^ 2 := rect_count_le hX3 (hsizes X hxs).1
  have hcardpower : ((sr4Rects X p).card : ℝ) ≤ x X ^ srEps p₀ := hcard.trans
    ((mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (32 / gap ^ 2)) (sq_nonneg _)).trans hlogbudget)
  have hrows (b : ℕ × ℕ) (hb : b ∈ sr4Rects X p) (j : ℕ) (hj : j ∈ E) :
      row7 X A k b j ≤ height7 X p₀ A k b.2 := by
    obtain ⟨hju, hjG⟩ := mem_sdiff.mp hj
    exact le_of_not_ge (fun hrow => hjG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hju, hrow⟩⟩))
  let rectSum : ℝ → ℂ := fun α => ∑ b ∈ sr4Rects X p, R X p b α
  have hrectSum : gridMean (P X) E rectSum ≤ x X ^ (1 - srEps p₀) := calc
    _ ≤ ((sr4Rects X p).card : ℝ) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) := by
      simpa only [rectSum, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        Rows.gridMean_weighted_sum_le (P X) E (sr4Rects X p) (fun _ => 1) (R X p)
          (x X ^ (1 + 9 * srEps p₀) * srV X p₀) (fun _ _ => zero_le_one)
          (fun b hb => hbad X hxb A hA b hb E hEspec (hrows b hb))
    _ ≤ (x X ^ srEps p₀) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardpower 2)
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
    _ = x X ^ (srEps p₀ * (2 : ℕ) + (1 + 9 * srEps p₀ + -srLambda p₀)) := by
      rw [srV, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (one_le_x hX3)
      unfold srEps
      norm_num
      linarith only [lambda_pos p₀]
  have htype : gridMean (P X) E (T X p) ≤ 3 * x X ^ (1 - srEps p₀) :=
    (Rows.gridMean_mono (P X) hEupper _).trans
      ((htypeI X hxi A hAne (targets_subset hA)).trans (typeI_budget7 hX3 hA))
  have hWbad : gridMean (P X) E (sr4What W X) ≤ 8 * x X ^ (1 - srEps p₀) := by
    have heq : sr4What W X = fun α => T X p α + rectSum α :=
      funext (hdecomp X hxd)
    rw [heq]
    linarith only [Rows.gridMean_add_le (P X) E (T X p) rectSum, htype, hrectSum]
  have hbadMixed : srAvg X E (sr4Mixed W X p) ≤ gap * x X := by
    have hFbad : gridMean (P X) E (srF₀ X p₀) ≤ 4 * x X * L X ^ 2 :=
      (Rows.gridMean_mono (P X) (sdiff_subset.trans hUgrid) (srF₀ X p₀)).trans hF
    have hbudget : (32 / gap ^ 2) * L X ^ 2 * x X ^ (1 - srEps p₀) ≤ x X := calc
      _ ≤ x X ^ srEps p₀ * x X ^ (1 - srEps p₀) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (32 / gap ^ 2)) (sq_nonneg _)).trans hlogbudget)
          (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx, show srEps p₀ + (1 - srEps p₀) = 1 by ring, Real.rpow_one]
    have hnonneg : 0 ≤ srAvg X E (sr4Mixed W X p) := by
      unfold srAvg sr4Mixed
      exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
    apply (sq_le_sq₀ hnonneg (by positivity)).mp
    calc
      _ ≤ (4 * x X * L X ^ 2) * (8 * x X ^ (1 - srEps p₀)) :=
        (mixed_average_sq_le W X p E).trans (mul_le_mul hFbad hWbad
          (Rows.gridMean_nonneg (P X) E (sr4What W X)) (by positivity))
      _ = (gap ^ 2 * x X) * ((32 / gap ^ 2) * L X ^ 2 * x X ^ (1 - srEps p₀)) := by
        field_simp [hgap.ne']
        ring
      _ ≤ (gap ^ 2 * x X) * x X := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hsplit : srAvg X E (sr4Mixed W X p) + srAvg X G (sr4Mixed W X p) =
      srAvg X (srUsable X p₀ A) (sr4Mixed W X p) := by
    simp only [srAvg, E, ← add_div, sum_sdiff hG]
  have hU : 2 * (gap * x X) ≤ srAvg X (srUsable X p₀ A) (sr4Mixed W X p) := calc
    _ = c * x X / 32 := by dsimp only [gap]; ring
    _ ≤ _ := husable X hxu A hA
  have hgoodMixed : gap * x X ≤ srAvg X G (sr4Mixed W X p) := by
    linarith only [hsplit, hbadMixed, hU]
  have hprime : (gap * x X) ^ 2 ≤ gridMean (P X) G (srF₀ X p₀) * (weightSq * x X * L X ^ 2) := calc
    _ ≤ srAvg X G (sr4Mixed W X p) ^ 2 := pow_le_pow_left₀ (by positivity) hgoodMixed 2
    _ ≤ gridMean (P X) G (srF₀ X p₀) * gridMean (P X) G (sr4What W X) := mixed_average_sq_le W X p G
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Rows.gridMean_mono (P X) (hG.trans hUgrid) _).trans hW)
      (Rows.gridMean_nonneg (P X) G (srF₀ X p₀))
  by_contra! hnone
  have hcover : gridMean (P X) G (srF₀ X p₀) ≤ (4 * L X ^ 2) * (x X / L X ^ 5) := calc
    _ ≤ ∑ b ∈ sr4Rects X p, gridMean (P X) (good7 X p₀ A k b) (srF₀ X p₀) :=
      gridMean_biUnion_le (P X) _ _ _
    _ ≤ ∑ _b ∈ sr4Rects X p, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
    _ = ((sr4Rects X p).card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbig : 4 * weightSq / gap ^ 2 < L X := by linarith only [hLlarge X hxf]
  have hsmall : ((4 * L X ^ 2) * (x X / L X ^ 5)) * (weightSq * x X * L X ^ 2) < (gap * x X) ^ 2 := calc
    _ = 4 * weightSq * x X ^ 2 / L X := by field_simp [hL.ne']
    _ < _ := (div_lt_iff₀ hL).mpr (by
      calc
        _ < (L X * gap ^ 2) * x X ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hgap)).mp hbig) (sq_pos_of_pos hx)
        _ = _ := by ring)
  exact (not_lt_of_ge hprime) ((mul_le_mul_of_nonneg_right hcover (by positivity)).trans_lt hsmall)

end
end EnergySeventh
end Goldbach
