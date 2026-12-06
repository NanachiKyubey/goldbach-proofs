import Goldbach.ProgressionSqrtAuxBlocks
import Goldbach.ProgressionAuxApprox

namespace Goldbach.ProgressionSqrt

open Finset Progression
open scoped Classical

lemma cutoff_facts {H : ℕ} (hH : 0 < H) :
    let R := Nat.nthRoot 4 H
    1 ≤ R ∧ R ^ 4 ≤ H ∧ H ≤ 16 * R ^ 4 := by
  let R := Nat.nthRoot 4 H
  have hR : 1 ≤ R := (Nat.le_nthRoot_iff (by decide)).mpr (by simpa using (show 1 ≤ H from hH))
  refine ⟨hR, Nat.pow_nthRoot_le (Or.inl (by decide)), ?_⟩
  calc
    H ≤ (R + 1) ^ 4 := (Nat.lt_pow_nthRoot_add_one (by decide) H).le
    _ ≤ (2 * R) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

lemma row_log_le {X n : ℕ} (hn : 0 < n) (h : n ≤ X) :
    Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
  Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast (show n ≤ 2 * X by omega))

lemma row_scale_le_log {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) (h : n ≤ X) :
    rowScale n ≤ 6 * Real.log (2 * (X : ℝ)) :=
  (rowScale_le n hn).trans (by linarith [row_log_le hn h, log_scale_ge_one hX])

/-- Translating the start of the row rotates its rational mean by the inverse phase. -/
private lemma rational_main_translate (d q a c l : ℕ) (hq : 0 < q) :
    e ((l : ℝ) * ((a : ℝ) / q)) * rationalMain d q a (c + d * l) = rationalMain d q a c := by
  let r : ℝ := (a : ℝ) / q
  let f (t : ℕ) := if (c + d * t).Coprime (d * q) then e ((t : ℝ) * r) else 0
  have hperiod (t : ℕ) : f (q + t) = f t := by
    have hphase : (((q + t : ℕ) : ℝ) * r) = (t : ℝ) * r + ((a : ℤ) : ℝ) := by
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      dsimp [r]
      push_cast
      field_simp
      ring
    dsimp only [f]
    rw [show c + d * (q + t) = c + d * t + (d * q) * 1 by ring]
    simp only [Nat.coprime_add_mul_left_left, hphase, Exc.e_add_int]
  have hshift : ∑ t ∈ range q, f (l + t) = ∑ t ∈ range q, f t := by
    have h := calc
      (∑ t ∈ range l, f t) + (∑ t ∈ range q, f (l + t)) = ∑ t ∈ range (l + q), f t :=
        (sum_range_add f l q).symm
      _ = (∑ t ∈ range q, f t) + (∑ t ∈ range l, f (q + t)) := by
        rw [add_comm l q, sum_range_add]
    simp only [hperiod] at h
    rw [add_comm (∑ t ∈ range q, f t)] at h
    exact add_left_cancel h
  unfold rationalMain
  change e ((l : ℝ) * r) * (((d : ℂ) / ((d * q).totient : ℂ)) * _) = _
  rw [mul_left_comm, mul_sum]
  congr 1
  rw [← hshift]
  refine sum_congr rfl fun t _ => ?_
  dsimp only [f]
  rw [show c + d * l + d * t = c + d * (l + t) by ring]
  split_ifs
  · rw [Nat.cast_add, add_mul, e_add]
  · rw [mul_zero]

private lemma translated_prefix {X d q a T l u : ℕ} (S : Finset ℕ) (hd : 0 < d) (hq : 0 < q)
    (hT : d * T ≤ X) (hS : S ⊆ Icc (X / 8) (3 * X - d * T)) (hlu : l + u ≤ T) :
    ∑ i ∈ S ×ˢ range d,
      ‖∑ t ∈ range u, (vM (point i.1 d i.2 (l + t)) * e (((l + t : ℕ) : ℝ) * (a / (q : ℝ))) -
        rationalMain d q a (i.1 + 1 + i.2))‖ ^ 2 ≤
      (q : ℝ) * ∑ s ∈ Icc (X / 8) (3 * X),
        letI : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
        ∑ z : ZMod (d * q), (residueError (d * q) (Ioc s (s + d * u)) (d * u) z) ^ 2 := by
  let S' := S.image (fun s => s + d * l)
  have hS' : S' ⊆ Icc (X / 8) (3 * X) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    have ⟨hlo,hhi⟩ := mem_Icc.mp (hS hs)
    have hdl := Nat.mul_le_mul_left d (show l ≤ T by omega)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  let r := (a : ℝ) / q
  have h (s b : ℕ) :
      ‖∑ t ∈ range u, (vM (point s d b (l + t)) * e (((l + t : ℕ) : ℝ) * r) -
        rationalMain d q a (s + 1 + b))‖ ^ 2 =
      ‖rowSum (fun t => vM (point (s + d * l) d b t)) u r -
        (u : ℂ) * rationalMain d q a (s + d * l + 1 + b)‖ ^ 2 := by
    have hmain := rational_main_translate d q a (s + 1 + b) l hq
    rw [show s + 1 + b + d * l = s + d * l + 1 + b by ring] at hmain
    have hterm (t : ℕ) : vM (point s d b (l + t)) * e (((l + t : ℕ) : ℝ) * r) -
        rationalMain d q a (s + 1 + b) = e ((l : ℝ) * r) *
          (vM (point (s + d * l) d b t) * e ((t : ℝ) * r) -
            rationalMain d q a (s + d * l + 1 + b)) := by
      rw [show point s d b (l + t) = point (s + d * l) d b t by unfold point; ring,
        Nat.cast_add, add_mul, e_add, ← hmain]
      ring
    simp_rw [hterm]
    rw [← mul_sum, norm_mul, norm_e, one_mul]
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, rowSum]
  refine le_trans (le_of_eq ?_) (rational_prefix_bound (a := a) (u := u) S' hd hq hS')
  rw [sum_product, sum_product]
  change _ = ∑ s ∈ S.image (fun s => s + d * l), ∑ b ∈ range d, _
  rw [sum_image (by intro x _ y _ hxy; change x + d * l = y + d * l at hxy; omega)]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => h s b

private lemma approximation_factors {T R q : ℕ} {β : ℝ} (hR : 1 ≤ R) (hq : 0 < q)
    (hqR : q ≤ R ^ 2) (hT : T ≤ 64 * R ^ 4) (hβ : |β| ≤ 1 / (((R : ℝ) ^ 2 + 1) * q)) :
    |β| ≤ 1 ∧ (q : ℝ) * (1 + (T : ℝ) * |β|) ≤ 65 * (R : ℝ) ^ 2 ∧
      (1 + 2 * Real.pi * (T : ℝ) * |β|) * q ≤ (1 + 128 * Real.pi) * (R : ℝ) ^ 2 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR' : (q : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hqR
  have hT' : (T : ℝ) ≤ 64 * (R : ℝ) ^ 4 := by exact_mod_cast hT
  have hm : |β| * ((R : ℝ) ^ 2 * q) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)).trans ((le_div_iff₀ (by positivity)).mp hβ)
    gcongr
    linarith
  have ht : (T : ℝ) * |β| * q ≤ 64 * (R : ℝ) ^ 2 := calc
    _ ≤ (64 * (R : ℝ) ^ 4) * (|β| * q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hT' (by positivity)
    _ = (64 * (R : ℝ) ^ 2) * (|β| * ((R : ℝ) ^ 2 * q)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_one _)
  have hβ' : |β| ≤ 1 := hβ.trans (div_le_one (by positivity) |>.mpr
    (one_le_mul_of_one_le_of_one_le (by nlinarith only [sq_nonneg (R : ℝ)]) hq'))
  refine ⟨hβ', ?_, ?_⟩
  · nlinarith only [hqR', ht]
  · have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith only [hqR', h]

/-- Squared discrepancy at a common frequency with the fourth-root model cutoff. The origin
interval leaves space for all translations used in the block estimate. -/
theorem row_approximation (hV : MovingWindowBound) (hModel : ModelRationalBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X d H : ℕ) (S : Finset ℕ),
      3 ≤ X → 0 < d → 0 < H → d * (4 * H) ≤ X → S ⊆ Icc (X / 8) (3 * X - d * (4 * H)) →
      ∀ α : ℝ, let R := Nat.nthRoot 4 H
        ∑ i ∈ S ×ˢ range d,
          ‖rowSum (fun t => vM (point i.1 d i.2 t)) (4 * H) α -
            rowSum (fun t => (rowModel R d (point i.1 d i.2 t) : ℂ)) (4 * H) α‖ ^ 2 ≤
          C * (X : ℝ) * d * H * (R : ℝ) ^ 2 * Real.log (2 * (X : ℝ)) ^ B := by
  obtain ⟨C, B, hC, hVar⟩ := residue_variance_of hV
  let A := 1 + 128 * Real.pi
  let K := 72 * A + 2304
  let D₀ := 520 * (1 + 2 * Real.pi) ^ 2 * C
  refine ⟨2 * (D₀ + 4 * K ^ 2), B + 6, by dsimp [D₀]; positivity, ?_⟩
  intro X d H S hX hd hH hshort hS α R
  let T := 4 * H
  let L := Real.log (2 * (X : ℝ))
  let I := S ×ˢ range d
  obtain ⟨hR, hR4, hH4⟩ := cutoff_facts hH
  change 1 ≤ R at hR
  change R ^ 4 ≤ H at hR4
  change H ≤ 16 * R ^ 4 at hH4
  have hT : T ≤ 64 * R ^ 4 := by dsimp [T]; omega
  have hHX : H ≤ X := (show H ≤ 4 * H by omega).trans
    ((Nat.le_mul_of_pos_left _ hd).trans hshort)
  have hRX : R ≤ X := (Nat.le_self_pow (by decide : 4 ≠ 0) R).trans (hR4.trans hHX)
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d (show 0 < 4 * H by omega)).trans hshort
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hR2H : R ^ 2 ≤ H := (Nat.pow_le_pow_right hR (by decide)).trans hR4
  obtain ⟨q, a, β, k, hq, hqR, ha, hβ, rfl⟩ := Exc.exists_approx α (pow_pos hR 2)
  simp_rw [rowSum_add_int]
  obtain ⟨hb, hfactor, hmodelFactor⟩ := approximation_factors hR hq hqR hT
    (by simpa only [Nat.cast_pow] using hβ)
  let r := (a : ℝ) / q
  let F := fun (i : ℕ × ℕ) t => vM (point i.1 d i.2 t)
  let G := fun (i : ℕ × ℕ) t => (rowModel R d (point i.1 d i.2 t) : ℂ)
  let main := fun i : ℕ × ℕ => rationalMain d q a (i.1 + 1 + i.2)
  let D := rowSum (fun _ => 1) T β
  let P := C * (X : ℝ) * d * L ^ B
  have hmod : d * q ≤ X := (Nat.mul_le_mul_left d (hqR.trans (hR2H.trans (by omega)))).trans hshort
  have hpre (l u : ℕ) (hlu : l + u ≤ T) :
      ∑ i ∈ I, ‖∑ t ∈ range u, (F i (l + t) * e (((l + t : ℕ) : ℝ) * r) - main i)‖ ^ 2 ≤
        ((q : ℝ) * P) * u := by
    let : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
    have hdu : d * u ≤ X := (Nat.mul_le_mul_left d (show u ≤ T by omega)).trans hshort
    refine (translated_prefix (a := a) S hd hq hshort hS hlu).trans ?_
    have h := mul_le_mul_of_nonneg_left (hVar X (d * q) (d * u) hX hmod hdu) (Nat.cast_nonneg q)
    refine h.trans_eq ?_
    dsimp [P, L]
    push_cast
    ring
  have htrue : ∑ i ∈ I, ‖rowSum (F i) T (r + β) - main i * D‖ ^ 2 ≤
      D₀ * (X : ℝ) * d * H * (R : ℝ) ^ 2 * L ^ B := by
    simp_rw [D, twist_main]
    refine (abel_rows_blocks I (fun i t => F i t * e ((t : ℝ) * r) - main i) T β
      ((q : ℝ) * P) hb (by dsimp [P]; positivity) hpre).trans ?_
    have hm := mul_le_mul_of_nonneg_right hfactor
      (show 0 ≤ 2 * (1 + 2 * Real.pi) ^ 2 * P * (T : ℝ) by dsimp [P]; positivity)
    convert hm using 1 <;> dsimp [T, P, D₀] <;> push_cast <;> ring
  have hmass : weightMass R d ≤ 12 * (R : ℝ) * L ^ 2 := by
    have hlog : 1 + Real.log (R : ℝ) ≤ 2 * L := by linarith [row_log_le hR hRX]
    refine (weight_mass_le R d).trans ?_
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ 1 + Real.log (R : ℝ) by linarith [Real.log_natCast_nonneg R]) hlog 2)
      (show 0 ≤ 3 * (R : ℝ) by positivity)
    linarith only [h]
  have hmodelTerm (i : ℕ × ℕ) :
      ‖rowSum (G i) T (r + β) - (if q ≤ R then main i else 0) * D‖ ≤
        72 * A * (R : ℝ) ^ 3 * L ^ 3 := by
    have hpoint (t : ℕ) : point i.1 d i.2 t = (i.1 + 1 + i.2) + d * t := by unfold point; omega
    refine (abel_main_scalar (G i) T r β (if q ≤ R then main i else 0) _
      (show 0 ≤ rowScale d * (q : ℝ) * weightMass R d from
        mul_nonneg (mul_nonneg (rowScale_nonneg d) (Nat.cast_nonneg q)) (weightMass_nonneg R d))
      (fun u _ => by
        simpa only [G, r, main, hpoint] using hModel.2 R d q a (i.1 + 1 + i.2) u hd hq ha)).trans ?_
    have hm := mul_le_mul (row_scale_le_log hX hd hdX) hmass (weightMass_nonneg R d) (by positivity)
    calc
      _ = ((1 + 2 * Real.pi * (T : ℝ) * |β|) * q) * (rowScale d * weightMass R d) := by ring
      _ ≤ (A * (R : ℝ) ^ 2) * ((6 * L) * (12 * (R : ℝ) * L ^ 2)) :=
        mul_le_mul hmodelFactor hm (mul_nonneg (rowScale_nonneg _) (weightMass_nonneg _ _))
          (by dsimp [A]; positivity)
      _ = _ := by ring
  have hmissing (i : ℕ × ℕ) :
      ‖(if q ≤ R then main i else 0) * D - main i * D‖ ≤ 2304 * (R : ℝ) ^ 3 * L ^ 2 := by
    by_cases hqR' : q ≤ R
    · simp only [if_pos hqR', sub_self, norm_zero]
      positivity
    · have hqX := hqR.trans (hR2H.trans hHX)
      have hform : rowScale d / (q.totient : ℝ) = (rowScale d * rowScale q) / (q : ℝ) := by
        unfold rowScale
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        field_simp
      have hT' : (T : ℝ) ≤ 64 * (R : ℝ) ^ 4 := by exact_mod_cast hT
      have hqcut : (R : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_not_ge hqR')
      have hr0 : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
      simp only [if_neg hqR', zero_mul, zero_sub, norm_neg, norm_mul]
      calc
        _ ≤ (rowScale d / (q.totient : ℝ)) * T :=
          mul_le_mul (hModel.1 d q a _ hd hq ha) (rowSum_one_bound T β) (norm_nonneg _)
            (div_nonneg (rowScale_nonneg _) (Nat.cast_nonneg _))
        _ = (rowScale d * rowScale q) * ((T : ℝ) / q) := by rw [hform]; ring
        _ ≤ ((6 * L) * (6 * L)) * (64 * (R : ℝ) ^ 3) := by
          refine mul_le_mul (mul_le_mul (row_scale_le_log hX hd hdX)
            (row_scale_le_log hX hq hqX) (rowScale_nonneg _) (by positivity)) ?_
            (by positivity) (by positivity)
          calc
            _ ≤ (64 * (R : ℝ) ^ 4) / (R : ℝ) := div_le_div₀ (by positivity) hT' hr0 hqcut
            _ = _ := by field_simp
        _ = _ := by ring
  have hG (i : ℕ × ℕ) : ‖rowSum (G i) T (r + β) - main i * D‖ ≤ K * (R : ℝ) ^ 3 * L ^ 3 := by
    have he := norm_add_le
      (rowSum (G i) T (r + β) - (if q ≤ R then main i else 0) * D)
      ((if q ≤ R then main i else 0) * D - main i * D)
    rw [sub_add_sub_cancel] at he
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by decide)
    have hm := mul_le_mul_of_nonneg_left hL23 (show 0 ≤ 2304 * (R : ℝ) ^ 3 by positivity)
    refine (he.trans (add_le_add (hmodelTerm i) ((hmissing i).trans hm))).trans_eq ?_
    dsimp [K]
    ring
  have hI : I.card ≤ 4 * X * d := by
    dsimp [I]
    rw [card_product, card_range]
    apply Nat.mul_le_mul_right
    have hs := card_le_card hS
    rw [Nat.card_Icc] at hs
    omega
  have hpowR : ((R : ℝ) ^ 3) ^ 2 ≤ (H : ℝ) * (R : ℝ) ^ 2 := by
    have hR4' : (R : ℝ) ^ 4 ≤ H := by exact_mod_cast hR4
    calc
      ((R : ℝ) ^ 3) ^ 2 = (R : ℝ) ^ 4 * (R : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR4' (by positivity)
  have hmodel : ∑ i ∈ I, ‖rowSum (G i) T (r + β) - main i * D‖ ^ 2 ≤
      4 * K ^ 2 * (X : ℝ) * d * H * (R : ℝ) ^ 2 * L ^ 6 := by
    calc
      _ ≤ ∑ _i ∈ I, (K * (R : ℝ) ^ 3 * L ^ 3) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hG i) 2
      _ ≤ ((4 * X * d : ℕ) : ℝ) * ((K * (R : ℝ) ^ 3 * L ^ 3) ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity)
      _ ≤ _ := by
        push_cast
        have hMul := mul_le_mul_of_nonneg_left hpowR
          (show 0 ≤ 4 * K ^ 2 * (X : ℝ) * d * L ^ 6 by positivity)
        convert hMul using 1 <;> first | rfl | ring
  change ∑ i ∈ I, ‖rowSum (F i) T (r + β) - rowSum (G i) T (r + β)‖ ^ 2 ≤ _
  have htri (i : ℕ × ℕ) : ‖rowSum (F i) T (r + β) - rowSum (G i) T (r + β)‖ ^ 2 ≤
      2 * (‖rowSum (F i) T (r + β) - main i * D‖ ^ 2 +
          ‖rowSum (G i) T (r + β) - main i * D‖ ^ 2) := by
    simpa only [sub_add_sub_cancel, norm_sub_rev (main i * D)] using
      Fourier.norm_add_sq_le_two (rowSum (F i) T (r + β) - main i * D) (main i * D - rowSum (G i) T (r + β))
  refine (sum_le_sum fun i _ => htri i).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have hL₁ : L ^ B ≤ L ^ (B + 6) := pow_le_pow_right₀ hL (by omega)
  have hL₂ : L ^ 6 ≤ L ^ (B + 6) := pow_le_pow_right₀ hL (by omega)
  refine (mul_le_mul_of_nonneg_left (add_le_add (htrue.trans (mul_le_mul_of_nonneg_left hL₁
    (by dsimp [D₀]; positivity))) (hmodel.trans (mul_le_mul_of_nonneg_left hL₂ (by positivity))))
    (by norm_num)).trans_eq ?_
  ring

end Goldbach.ProgressionSqrt
