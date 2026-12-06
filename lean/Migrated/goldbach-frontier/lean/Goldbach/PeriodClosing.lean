import Goldbach.WeightedRow

/-!
# Closing the period count on a finite grid

Average the fine triples, count the distinct multiples of their good quotients,
and use the Fejér kernel and grid Parseval to bound the number of those multiples.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- The quotient `(a - a')/n'` of a triple. -/
def tripleQuot (t : (ℤ × ℤ) × ℕ) : ℤ := (t.1.1 - t.1.2) / (t.2 : ℤ)

private noncomputable def periodPhase (P : ℕ) (u : ℤ) (k : ℕ) : ℝ := (u : ℝ) * ((k : ℝ) / P)

private noncomputable def closePoints (P : ℕ) (Θ : Finset ℕ) (w : ℝ) (u : ℤ) : Finset ℕ :=
  Θ.filter fun k => |periodPhase P u k - round (periodPhase P u k)| ≤ w

private noncomputable def periodFourier (P : ℕ) (Θ : Finset ℕ) (u : ℤ) : ℂ :=
  ∑ k ∈ Θ, e (periodPhase P u k)

private lemma periodPhase_mul (P : ℕ) (a b : ℤ) (k : ℕ) :
    periodPhase P (a * b) k = (a : ℝ) * periodPhase P b k := by
  simp only [periodPhase, Int.cast_mul, mul_assoc]

/-! ## Averaging and counting the product fibers -/

private lemma tripleQuot_bounds {A : Finset ℤ} {D : ℤ} {N : ℕ}
    (hA : A ⊆ Icc 0 D) (hN : 1 ≤ N) {t : (ℤ × ℤ) × ℕ} (ht : t ∈ tripleSet A N) :
    tripleQuot t ≠ 0 ∧ |tripleQuot t| ≤ D := by
  obtain ⟨ht, hne, hdvd⟩ := mem_filter.mp ht
  obtain ⟨hab, hn⟩ := mem_product.mp ht
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have ha' := mem_Icc.mp (hA ha)
  have hb' := mem_Icc.mp (hA hb)
  have hn' : (1 : ℤ) ≤ t.2 := by exact_mod_cast hN.trans (mem_Ico.mp hn).1
  have hmul : tripleQuot t * (t.2 : ℤ) = t.1.1 - t.1.2 := Int.ediv_mul_cancel hdvd
  constructor
  · intro h
    rw [h, zero_mul] at hmul
    exact hne (sub_eq_zero.mp hmul.symm)
  · calc
      |tripleQuot t| ≤ |tripleQuot t| * (t.2 : ℤ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hn' (abs_nonneg (tripleQuot t))
      _ = |t.1.1 - t.1.2| := by rw [← hmul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ D := abs_le.mpr ⟨by omega, by omega⟩

private lemma sum_fineTriples_eq_sum_closePoints (P N : ℕ) (A : Finset ℤ) (Θ : Finset ℕ) (w : ℝ) :
    ∑ k ∈ Θ, ((fineTriples A N ((k : ℝ) / P) w).card : ℝ) =
      ∑ t ∈ tripleSet A N, ((closePoints P Θ w (tripleQuot t)).card : ℝ) := by
  simp only [fineTriples, closePoints, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  exact sum_comm

private lemma good_card {ι : Type*} (T : Finset ι) (c : ι → ℝ) (R g ρ : ℝ)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hmean : (T.card : ℝ) * ρ = g / 2)
    (hc : ∀ t ∈ T, c t ≤ R) (hsum : g * R ≤ ∑ t ∈ T, c t) :
    g / 2 ≤ ((T.filter (fun t => ρ * R ≤ c t)).card : ℝ) := by
  let good := T.filter (fun t => ρ * R ≤ c t)
  let bad := T.filter (fun t => ¬ ρ * R ≤ c t)
  have hsplit : (∑ t ∈ good, c t) + (∑ t ∈ bad, c t) = ∑ t ∈ T, c t :=
    sum_filter_add_sum_filter_not T (fun t => ρ * R ≤ c t) c
  have hgood : ∑ t ∈ good, c t ≤ (good.card : ℝ) * R := by
    calc
      _ ≤ ∑ _ ∈ good, R := sum_le_sum (fun t ht => hc t (mem_filter.mp ht).1)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hbad : ∑ t ∈ bad, c t ≤ g / 2 * R := by
    calc
      _ ≤ ∑ _ ∈ bad, ρ * R := sum_le_sum fun t ht => (le_of_not_ge (mem_filter.mp ht).2)
      _ = (bad.card : ℝ) * (ρ * R) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (T.card : ℝ) * (ρ * R) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (mul_nonneg hρ hR.le)
      _ = _ := by rw [← mul_assoc, hmean]
  change g / 2 ≤ (good.card : ℝ)
  apply le_of_mul_le_mul_right _ hR
  linarith only [hsplit, hsum, hgood, hbad]

private lemma card_le_image_mul {ι κ : Type*} [DecidableEq κ] (S : Finset ι)
    (f : ι → κ) (B : ℝ)
    (hB : ∀ y ∈ S.image f, ((S.filter (fun x => f x = y)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ ((S.image f).card : ℝ) * B := by
  calc
    _ = ∑ y ∈ S.image f, ((S.filter (fun x => f x = y)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image f S
    _ ≤ ∑ _ ∈ S.image f, B := sum_le_sum hB
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private def periodProduct (p : ℕ × ℤ) : ℤ := (p.1 : ℤ) * p.2

private lemma product_fiber_card_le {S : Finset (ℕ × ℤ)} {L : Finset ℕ}
    (hL : ∀ p ∈ S, p.1 ∈ L) {v : ℤ} (hv : v ≠ 0) :
    (S.filter (fun p => periodProduct p = v)).card ≤
      (L.filter (fun l : ℕ => (l : ℤ) ∣ v)).card := by
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun a ha b hb he => ?_)
  · obtain ⟨hp, hprod⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hL p hp, ⟨p.2, hprod.symm⟩⟩
  · have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    change (a.1 : ℤ) * a.2 = v at ha'
    change (b.1 : ℤ) * b.2 = v at hb'
    have ha0 : (a.1 : ℤ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at ha'
      exact hv ha'.symm
    apply Prod.ext he
    apply mul_left_cancel₀ ha0
    change a.1 = b.1 at he
    rw [ha', he, hb']

private lemma closePoints_subset_multiple {P J K j : ℕ} {Θ : Finset ℕ} {w : ℝ}
    (hw : 0 ≤ w) (hj : j ≤ J) (hJw : (J : ℝ) * w ≤ 1 / (4 * (K : ℝ))) (h : ℤ) :
    closePoints P Θ w h ⊆ closePoints P Θ (1 / (4 * (K : ℝ))) ((j : ℤ) * h) := by
  intro k hk
  obtain ⟨hkΘ, hdist⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hkΘ, ?_⟩
  rw [periodPhase_mul, Int.cast_natCast]
  apply (round_le _ ((j : ℤ) * round (periodPhase P h k))).trans
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
  exact (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg j)).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hw).trans hJw)

/-! ## A large Fourier coefficient from the Fejér kernel -/

private lemma e_int (n : ℤ) : e (n : ℝ) = 1 := (Fourier.e_eq_one_iff _).2 ⟨n, rfl⟩

private lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have he : e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs, abs_mul, abs_two]

private lemma fejerKernel_lower (K : ℕ) (hK : 0 < K) (x : ℝ)
    (hx : |x - round x| ≤ 1 / (4 * (K : ℝ))) :
    4 * (K : ℝ) / Real.pi ^ 2 ≤ fejerKernel K x := by
  have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  let y : ℝ := x - round x
  have hshift (n : ℕ) : e ((n : ℝ) * x) = e ((n : ℝ) * y) := by
    rw [show (n : ℝ) * x = (n : ℝ) * y + (((n : ℤ) * round x : ℤ) : ℝ) by
      dsimp [y]
      push_cast
      ring, Fourier.e_add, e_int, mul_one]
  rw [fejerKernel_eq_norm_sq_div K hK, sum_congr rfl fun n _ => hshift n]
  have hnorm : 2 * (K : ℝ) / Real.pi ≤ ‖∑ n ∈ range K, e ((n : ℝ) * y)‖ := by
    by_cases hy : y = 0
    · have e0 : e 0 = 1 := by simpa only [Int.cast_zero] using e_int 0
      simp only [hy, mul_zero, e0, sum_const, card_range, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
      rw [div_le_iff₀ Real.pi_pos]
      simpa only [mul_comm Real.pi (K : ℝ)] using mul_le_mul_of_nonneg_right Real.two_le_pi hKr.le
    · have hcap : (K : ℝ) * |y| ≤ 1 / 4 := by
        have h := (le_div_iff₀ (by positivity : 0 < 4 * (K : ℝ))).mp hx
        change |y| * (4 * (K : ℝ)) ≤ 1 at h
        linarith only [h]
      have habs : |Real.pi * ((K : ℝ) * y)| = Real.pi * ((K : ℝ) * |y|) := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hKr]
      have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * ((K : ℝ) * y)) (by
        rw [habs]
        linarith only [mul_le_mul_of_nonneg_left hcap Real.pi_pos.le, Real.pi_pos])
      rw [habs, ← mul_assoc (2 / Real.pi), div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
      have hgeom : (∑ n ∈ range K, e ((n : ℝ) * y)) * (e y - 1) = e ((K : ℝ) * y) - 1 := by
        simp_rw [mul_comm (_ : ℝ) y, Fourier.e_mul_nat]
        exact geom_sum_mul (e y) K
      have hden : ‖e y - 1‖ ≤ 2 * (Real.pi * |y|) := by
        have hsin' := Real.abs_sin_le_abs (x := Real.pi * y)
        rw [abs_mul, abs_of_pos Real.pi_pos] at hsin'
        rw [norm_e_sub_one]
        exact mul_le_mul_of_nonneg_left hsin' (by norm_num)
      have hmul : 4 * ((K : ℝ) * |y|) ≤
          ‖∑ n ∈ range K, e ((n : ℝ) * y)‖ * (2 * (Real.pi * |y|)) := by
        calc
          _ ≤ 2 * |Real.sin (Real.pi * ((K : ℝ) * y))| := by linarith only [hsin]
          _ = ‖∑ n ∈ range K, e ((n : ℝ) * y)‖ * ‖e y - 1‖ := by
            rw [← norm_mul, hgeom, norm_e_sub_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      rw [div_le_iff₀ Real.pi_pos]
      apply le_of_mul_le_mul_right _ (show 0 < 2 * |y| from mul_pos (by norm_num) (abs_pos.mpr hy))
      nlinarith only [hmul]
  calc
    4 * (K : ℝ) / Real.pi ^ 2 = (2 * (K : ℝ) / Real.pi) ^ 2 / (K : ℝ) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm 2) hKr.le

private lemma two_card_lt_sum_fejer (P K : ℕ) (hK : 0 < K) (Θ : Finset ℕ) (u : ℤ) (ρ : ℝ)
    (hR : 0 < (Θ.card : ℝ)) (hρ : 5 ≤ (K : ℝ) * ρ)
    (hclose : ρ * (Θ.card : ℝ) ≤ ((closePoints P Θ (1 / (4 * (K : ℝ))) u).card : ℝ)) :
    2 * (Θ.card : ℝ) < ∑ k ∈ Θ, fejerKernel K (periodPhase P u k) := by
  let C := closePoints P Θ (1 / (4 * (K : ℝ))) u
  have hπsq : Real.pi ^ 2 < 10 := by
    have h := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num : 2 ≠ 0)
    exact h.trans (by norm_num)
  have hnum : 2 < 20 / Real.pi ^ 2 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ < (20 / Real.pi ^ 2) * (Θ.card : ℝ) := mul_lt_mul_of_pos_right hnum hR
    _ ≤ (4 * (K : ℝ) / Real.pi ^ 2) * (ρ * (Θ.card : ℝ)) := by
      calc
        _ = 5 * ((4 / Real.pi ^ 2) * (Θ.card : ℝ)) := by ring
        _ ≤ ((K : ℝ) * ρ) * ((4 / Real.pi ^ 2) * (Θ.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hρ (by positivity)
        _ = _ := by ring
    _ ≤ (4 * (K : ℝ) / Real.pi ^ 2) * (C.card : ℝ) :=
      mul_le_mul_of_nonneg_left hclose (by positivity)
    _ = ∑ _ ∈ C, 4 * (K : ℝ) / Real.pi ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ C, fejerKernel K (periodPhase P u k) :=
      sum_le_sum fun k hk => fejerKernel_lower K hK _ (mem_filter.mp hk).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => fejerKernel_nonneg K _)

private lemma norm_periodFourier_neg (P : ℕ) (Θ : Finset ℕ) (u : ℤ) :
    ‖periodFourier P Θ (-u)‖ = ‖periodFourier P Θ u‖ := by
  rw [← Complex.norm_conj (periodFourier P Θ u)]
  simp only [periodFourier, map_sum, Fourier.conj_e, periodPhase, Int.cast_neg, neg_mul]

private lemma exists_large_periodFourier (P K : ℕ) (hK : 2 ≤ K) (Θ : Finset ℕ) (u : ℤ)
    (hFejer : 2 * (Θ.card : ℝ) < ∑ k ∈ Θ, fejerKernel K (periodPhase P u k)) :
    ∃ l ∈ Ico 1 K, (Θ.card : ℝ) / (2 * (K : ℝ)) ≤ ‖periodFourier P Θ ((l : ℤ) * u)‖ := by
  by_contra! hsmall
  have hKr : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let L := Icc (-(K : ℤ)) (K : ℤ)
  let term (l : ℤ) := fejerW K l * (periodFourier P Θ (l * u)).re
  have hzero : (0 : ℤ) ∈ L := mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm0 : term 0 = (Θ.card : ℝ) := by
    have e0 : e 0 = 1 := by simpa only [Int.cast_zero] using e_int 0
    simp [term, fejerW, periodFourier, periodPhase, e0]
  have hexpand : ∑ k ∈ Θ, fejerKernel K (periodPhase P u k) = ∑ l ∈ L, term l := by
    simp only [fejerKernel]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [term, periodFourier, Complex.re_sum, mul_sum, periodPhase_mul]
  have hbound (l : ℤ) (hl : l ∈ L.erase 0) : term l ≤ (Θ.card : ℝ) / (2 * (K : ℝ)) := by
    have ⟨hl0, hlL⟩ := mem_erase.mp hl
    have habs : |l| ≤ (K : ℤ) := abs_le.mpr (mem_Icc.mp hlL)
    by_cases hend : l.natAbs = K
    · have hcast : |(l : ℝ)| = (K : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, hend, Int.cast_natCast]
      simp only [term, fejerW, hcast, div_self hKr.ne', sub_self, max_self, zero_mul]
      positivity
    · have hl' : l.natAbs ∈ Ico 1 K := by
        have hle : l.natAbs ≤ K := by exact_mod_cast (Int.natCast_natAbs l).trans_le habs
        exact mem_Ico.mpr ⟨Int.natAbs_pos.mpr hl0, lt_of_le_of_ne hle hend⟩
      have hnorm : ‖periodFourier P Θ ((l.natAbs : ℤ) * u)‖ = ‖periodFourier P Θ (l * u)‖ := by
        rw [Int.natCast_natAbs]
        rcases le_or_gt 0 l with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_mul, norm_periodFourier_neg]
      have hw0 : 0 ≤ fejerW K l := le_max_left _ _
      have hw1 : fejerW K l ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
      calc
        term l ≤ fejerW K l * ‖periodFourier P Θ (l * u)‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw0
        _ ≤ ‖periodFourier P Θ (l * u)‖ := mul_le_of_le_one_left (norm_nonneg _) hw1
        _ ≤ _ := by rw [← hnorm]; exact (hsmall l.natAbs hl').le
  have hcard : (L.erase 0).card = 2 * K := by
    rw [card_erase_of_mem hzero]
    change ((Icc (-(K : ℤ)) (K : ℤ)).card - 1) = _
    rw [Int.card_Icc]
    omega
  have hsum : ∑ k ∈ Θ, fejerKernel K (periodPhase P u k) ≤ 2 * (Θ.card : ℝ) := by
    rw [hexpand, ← add_sum_erase _ _ hzero, hterm0]
    calc
      _ ≤ (Θ.card : ℝ) + ∑ _ ∈ L.erase 0, (Θ.card : ℝ) / (2 * (K : ℝ)) :=
        add_le_add (le_refl _) (sum_le_sum hbound)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_mul, Nat.cast_ofNat,
          mul_div_cancel₀ _ (by positivity : (2 * (K : ℝ)) ≠ 0)]
        ring
  exact (not_lt_of_ge hsum) hFejer

/-! ## Parseval and distinct residues of the integer frequencies -/

private lemma periodFourier_parseval (P : ℕ) (hP : 0 < P) (Θ : Finset ℕ) (hΘ : Θ ⊆ range P) :
    ∑ u ∈ range P, ‖periodFourier P Θ u‖ ^ 2 = (P : ℝ) * (Θ.card : ℝ) := by
  have h := Fourier.parseval_gen P hP Θ (fun _ => (1 : ℂ)) (fun k => (k : ℤ)) (by
    intro a ha b hb hdvd
    have ha' := mem_range.mp (hΘ ha)
    have hb' := mem_range.mp (hΘ hb)
    have hlt : |(a : ℤ) - (b : ℤ)| < (P : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hz := Int.eq_zero_of_abs_lt_dvd hdvd hlt
    omega)
  simpa only [periodFourier, periodPhase, Int.cast_natCast, one_mul, norm_one, one_pow,
    sum_const, nsmul_eq_mul, mul_one, mul_div_assoc, mul_comm] using h

private lemma periodFourier_eq_of_dvd_sub (P : ℕ) (hP : 0 < P) (Θ : Finset ℕ) {u v : ℤ}
    (h : (P : ℤ) ∣ u - v) : periodFourier P Θ u = periodFourier P Θ v := by
  obtain ⟨m, hm⟩ := h
  have hu : u = v + (P : ℤ) * m := by omega
  have hPr : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  refine sum_congr rfl fun k _ => ?_
  have hshift : periodPhase P u k = periodPhase P v k + ((m * (k : ℤ) : ℤ) : ℝ) := by
    simp only [periodPhase, hu, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [hshift, Fourier.e_add, e_int, mul_one]

private lemma large_periodFourier_energy (P : ℕ) (hP : 0 < P) (Θ : Finset ℕ) (hΘ : Θ ⊆ range P)
    (U : Finset ℤ) (δ : ℝ) (hδ : 0 ≤ δ) (hU : ∀ u ∈ U, 2 * |u| < (P : ℤ))
    (hlarge : ∀ u ∈ U, δ ≤ ‖periodFourier P Θ u‖) :
    (U.card : ℝ) * δ ^ 2 ≤ (P : ℝ) * (Θ.card : ℝ) := by
  let residue (u : ℤ) := (u % (P : ℤ)).toNat
  have hPz : 0 < (P : ℤ) := by exact_mod_cast hP
  have hcast (u : ℤ) : (residue u : ℤ) = u % (P : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hPz.ne')
  have hrange : U.image residue ⊆ range P := by
    intro r hr
    obtain ⟨u, _, rfl⟩ := mem_image.mp hr
    have h := Int.emod_lt_of_pos u hPz
    rw [← hcast] at h
    exact mem_range.mpr (by exact_mod_cast h)
  have hinj : Set.InjOn residue U := by
    intro u hu v hv he
    change u ∈ U at hu
    change v ∈ U at hv
    have hmod : v ≡ u [ZMOD (P : ℤ)] := by
      change v % (P : ℤ) = u % (P : ℤ)
      rw [← hcast, ← hcast, he]
    have hlt : |u - v| < (P : ℤ) := by
      have hu' := hU u hu
      have hv' := hU v hv
      have := le_abs_self u
      have := neg_le_abs u
      have := le_abs_self v
      have := neg_le_abs v
      exact abs_lt.mpr ⟨by omega, by omega⟩
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hmod) hlt)
  have hfrequency (u : ℤ) : periodFourier P Θ u = periodFourier P Θ (residue u) := by
    apply periodFourier_eq_of_dvd_sub P hP Θ
    refine Int.modEq_iff_dvd.mp ?_
    change (residue u : ℤ) % (P : ℤ) = u % (P : ℤ)
    rw [hcast, Int.emod_emod]
  calc
    _ = ∑ _ ∈ U.image residue, δ ^ 2 := by rw [sum_const, nsmul_eq_mul, card_image_of_injOn hinj]
    _ ≤ ∑ r ∈ U.image residue, ‖periodFourier P Θ r‖ ^ 2 := by
      refine sum_le_sum fun r hr => pow_le_pow_left₀ hδ ?_ 2
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
      rw [← hfrequency]
      exact hlarge u hu
    _ ≤ ∑ r ∈ range P, ‖periodFourier P Θ r‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hrange (fun _ _ _ => sq_nonneg _)
    _ = _ := periodFourier_parseval P hP Θ hΘ

private lemma period_products_card (P K : ℕ) (hP : 0 < P) (hK : 2 ≤ K) (B : ℤ)
    (hsize : 2 * (K : ℤ) * B < (P : ℤ)) (Θ : Finset ℕ) (hΘ : Θ ⊆ range P)
    (hR : 0 < (Θ.card : ℝ)) (V : Finset ℤ) (hV : ∀ v ∈ V, v ≠ 0 ∧ |v| ≤ B)
    (hlarge : ∀ v ∈ V, ∃ l ∈ Ico 1 K,
      (Θ.card : ℝ) / (2 * (K : ℝ)) ≤ ‖periodFourier P Θ ((l : ℤ) * v)‖) :
    (V.card : ℝ) * (Θ.card : ℝ) ≤ 4 * (K : ℝ) ^ 3 * P := by
  let R : ℝ := Θ.card
  let δ : ℝ := R / (2 * (K : ℝ))
  let L := Ico 1 K
  let S := (L ×ˢ V).filter fun p => δ ≤ ‖periodFourier P Θ (periodProduct p)‖
  let U := S.image periodProduct
  have hKr : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hVcard : V.card ≤ S.card := by
    apply card_le_card_of_surjOn Prod.snd
    intro v hv
    obtain ⟨l, hl, h⟩ := hlarge v hv
    exact ⟨(l, v), mem_filter.mpr ⟨mem_product.mpr ⟨hl, hv⟩, h⟩, rfl⟩
  have hU (u : ℤ) (hu : u ∈ U) :
      u ≠ 0 ∧ 2 * |u| < (P : ℤ) ∧ δ ≤ ‖periodFourier P Θ u‖ := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨hp', hpLarge⟩ := mem_filter.mp hp
    obtain ⟨hl, hv⟩ := mem_product.mp hp'
    have hl' := mem_Ico.mp hl
    have hlPos : (0 : ℤ) < p.1 := by omega
    have hlLe : (p.1 : ℤ) ≤ (K : ℤ) := by omega
    obtain ⟨hv0, hvLe⟩ := hV p.2 hv
    have habs : |periodProduct p| ≤ (K : ℤ) * B := by
      rw [periodProduct, abs_mul, abs_of_pos hlPos]
      exact mul_le_mul hlLe hvLe (abs_nonneg _) (Int.natCast_nonneg _)
    exact ⟨mul_ne_zero hlPos.ne' hv0, by linarith only [habs, hsize], hpLarge⟩
  have hS : (S.card : ℝ) ≤ (U.card : ℝ) * (K : ℝ) := by
    refine card_le_image_mul S periodProduct _ (fun u hu => Nat.cast_le.mpr ?_)
    calc
      _ ≤ (L.filter (fun l : ℕ => (l : ℤ) ∣ u)).card := product_fiber_card_le
        (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1) (hU u hu).1
      _ ≤ L.card := card_filter_le _ _
      _ ≤ K := by simp [L, Nat.card_Ico]
  have henergy := large_periodFourier_energy P hP Θ hΘ U δ (by dsimp [δ, R]; positivity)
    (fun u hu => (hU u hu).2.1) (fun u hu => (hU u hu).2.2)
  have hUcard : (U.card : ℝ) * R ≤ 4 * (K : ℝ) ^ 2 * (P : ℝ) := by
    apply le_of_mul_le_mul_right _ hR
    have h := mul_le_mul_of_nonneg_right henergy (by positivity : 0 ≤ 4 * (K : ℝ) ^ 2)
    have hscale : δ ^ 2 * (4 * (K : ℝ) ^ 2) = R ^ 2 := by
      dsimp [δ]
      field_simp
      ring
    rw [mul_assoc (U.card : ℝ), hscale] at h
    change _ ≤ (P : ℝ) * R * (4 * (K : ℝ) ^ 2) at h
    nlinarith only [h]
  calc
    _ ≤ ((U.card : ℝ) * (K : ℝ)) * R :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hVcard).trans hS) hR.le
    _ = ((U.card : ℝ) * R) * (K : ℝ) := by ring
    _ ≤ (4 * (K : ℝ) ^ 2 * (P : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_right hUcard hKr.le
    _ = _ := by ring

/-! ## Closing the period count -/

/-- Fine triples with bounded quotient and divisor multiplicities force a bound on the grid set. -/
theorem period_closing
    (P N J K₀ : ℕ) (D : ℤ) (A : Finset ℤ) (Θ : Finset ℕ) (w g₀ μ₀ Dv : ℝ)
    (hA : A ⊆ Finset.Icc 0 D) (hN : 1 ≤ N) (hJ : 1 ≤ J) (hK : 2 ≤ K₀)
    (hΘ : Θ ⊆ Finset.range P)
    (hw : 0 < w) (hJw : (J : ℝ) * w ≤ 1 / (4 * (K₀ : ℝ)))
    (hP : 2 * (K₀ : ℤ) * J * D < P)
    (hg : 0 < g₀)
    (hfine : ∀ k ∈ Θ, g₀ ≤ ((fineTriples A N ((k : ℝ) / P) w).card : ℝ))
    (hK₀ : 10 * ((tripleSet A N).card : ℝ) ≤ g₀ * K₀)
    (hmult : ∀ h : ℤ, h ≠ 0 →
      (((tripleSet A N).filter (fun t => tripleQuot t = h)).card : ℝ) ≤ μ₀)
    (hdiv : ∀ v : ℤ, v ≠ 0 → |v| ≤ (J : ℤ) * D →
      (((Finset.Icc 1 J).filter (fun j : ℕ => (j : ℤ) ∣ v)).card : ℝ) ≤ Dv)
    (hDv : 0 ≤ Dv) :
    (Θ.card : ℝ) * g₀ * J ≤ 8 * μ₀ * Dv * (K₀ : ℝ) ^ 3 * P := by
  have hμ : 0 ≤ μ₀ := (Nat.cast_nonneg _).trans (hmult 1 (by norm_num))
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hR : 0 < (Θ.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  obtain ⟨k, hk⟩ := hne
  have hPpos : 0 < P := (Nat.zero_le k).trans_lt (mem_range.mp (hΘ hk))
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  let T := tripleSet A N
  have hT : 0 < (T.card : ℝ) := hg.trans_le ((hfine k hk).trans (Nat.cast_le.mpr (card_filter_le _ _)))
  let R : ℝ := Θ.card
  let ρ : ℝ := g₀ / (2 * (T.card : ℝ))
  let c (t : (ℤ × ℤ) × ℕ) : ℝ := (closePoints P Θ w (tripleQuot t)).card
  let good := T.filter (fun t => ρ * R ≤ c t)
  let H := good.image tripleQuot
  let S := Icc 1 J ×ˢ H
  let V := S.image periodProduct
  have hmean : (T.card : ℝ) * ρ = g₀ / 2 := by
    dsimp [ρ]
    field_simp
  have hsum : g₀ * R ≤ ∑ t ∈ T, c t := by
    calc
      _ = ∑ _ ∈ Θ, g₀ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hfine
      _ = _ := sum_fineTriples_eq_sum_closePoints P N A Θ w
  have hgood : g₀ / 2 ≤ (good.card : ℝ) :=
    good_card T c R g₀ ρ hR (by dsimp [ρ]; positivity) hmean
      (fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)) hsum
  have hH (h : ℤ) (hh : h ∈ H) :
      h ≠ 0 ∧ |h| ≤ D ∧ ρ * R ≤ ((closePoints P Θ w h).card : ℝ) := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
    obtain ⟨htT, htGood⟩ := mem_filter.mp ht
    obtain ⟨ht0, htD⟩ := tripleQuot_bounds hA hN htT
    exact ⟨ht0, htD, htGood⟩
  have hHcard : g₀ / 2 ≤ (H.card : ℝ) * μ₀ := by
    refine hgood.trans (card_le_image_mul good tripleQuot μ₀ (fun h hh => ?_))
    refine le_trans (Nat.cast_le.mpr (card_le_card (fun t ht => ?_))) (hmult h (hH h hh).1)
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩
  have hV (v : ℤ) (hv : v ∈ V) :
      v ≠ 0 ∧ |v| ≤ (J : ℤ) * D ∧
        ρ * R ≤ ((closePoints P Θ (1 / (4 * (K₀ : ℝ))) v).card : ℝ) := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    obtain ⟨hj, hh⟩ := mem_product.mp hp
    obtain ⟨hh0, hhD, hhClose⟩ := hH p.2 hh
    have hj' := mem_Icc.mp hj
    have hjPos : (0 : ℤ) < p.1 := by omega
    have hjLe : (p.1 : ℤ) ≤ (J : ℤ) := by omega
    refine ⟨mul_ne_zero hjPos.ne' hh0, ?_, hhClose.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
    · rw [periodProduct, abs_mul, abs_of_pos hjPos]
      exact mul_le_mul hjLe hhD (abs_nonneg _) (Int.natCast_nonneg _)
    · exact closePoints_subset_multiple hw.le hj'.2 hJw _
  have hVcard : (J : ℝ) * (H.card : ℝ) ≤ (V.card : ℝ) * Dv := by
    have hS : S.card = J * H.card := by simp [S, card_product, Nat.card_Icc]
    rw [← Nat.cast_mul, ← hS]
    refine card_le_image_mul S periodProduct Dv (fun v hv => ?_)
    obtain ⟨hv0, hvD, _⟩ := hV v hv
    exact (Nat.cast_le.mpr (product_fiber_card_le (fun _ hp => (mem_product.mp hp).1) hv0)).trans
      (hdiv v hv0 hvD)
  have hKρ : 5 ≤ (K₀ : ℝ) * ρ := by
    dsimp [ρ]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * (T.card : ℝ))]
    linarith only [hK₀]
  have hsize : 2 * (K₀ : ℤ) * ((J : ℤ) * D) < (P : ℤ) := by
    simpa only [mul_assoc] using hP
  have hVupper : (V.card : ℝ) * R ≤ 4 * (K₀ : ℝ) ^ 3 * P :=
    period_products_card P K₀ hPpos hK _ hsize Θ hΘ hR V (fun v hv => ⟨(hV v hv).1, (hV v hv).2.1⟩)
      (fun v hv => exists_large_periodFourier P K₀ hK Θ v
        (two_card_lt_sum_fejer P K₀ (by omega) Θ v ρ hR hKρ (hV v hv).2.2))
  calc
    (Θ.card : ℝ) * g₀ * J = g₀ / 2 * (J : ℝ) * (2 * R) := by dsimp [R]; ring
    _ ≤ ((H.card : ℝ) * μ₀) * (J : ℝ) * (2 * R) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHcard hJr.le)
        (mul_nonneg (by norm_num) hR.le)
    _ = ((J : ℝ) * (H.card : ℝ)) * (2 * R * μ₀) := by ring
    _ ≤ ((V.card : ℝ) * Dv) * (2 * R * μ₀) :=
      mul_le_mul_of_nonneg_right hVcard (mul_nonneg (mul_nonneg (by norm_num) hR.le) hμ)
    _ = ((V.card : ℝ) * R) * (2 * μ₀ * Dv) := by ring
    _ ≤ (4 * (K₀ : ℝ) ^ 3 * (P : ℝ)) * (2 * μ₀ * Dv) :=
      mul_le_mul_of_nonneg_right hVupper (by positivity)
    _ = _ := by ring

end Goldbach
