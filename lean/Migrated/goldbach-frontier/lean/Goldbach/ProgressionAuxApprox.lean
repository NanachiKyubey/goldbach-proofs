import Goldbach.ProgressionAuxVariance
import Goldbach.ProgressionAuxWeights
import Goldbach.ExceptionalAuxArith

namespace Goldbach.Progression

open Finset
open scoped Classical

/-- The two rational-frequency identities used for the truncated divisor model. -/
def ModelRationalBound : Prop :=
  (∀ d q a c : ℕ, 0 < d → 0 < q → a.Coprime q →
    ‖rationalMain d q a c‖ ≤ rowScale d / (q.totient : ℝ)) ∧
  ∀ R d q a c u : ℕ, 0 < d → 0 < q → a.Coprime q →
    ‖rowSum (fun t => (rowModel R d (c + d * t) : ℂ)) u ((a : ℝ) / q) -
      (u : ℂ) * (if q ≤ R then rationalMain d q a c else 0)‖ ≤
      rowScale d * (q : ℝ) * weightMass R d

lemma rowSum_one_bound (T : ℕ) (α : ℝ) :
    ‖rowSum (fun _ => 1) T α‖ ≤ (T : ℝ) := by
  unfold rowSum
  exact (norm_sum_le _ _).trans_eq (by simp [norm_e])

lemma twist_main (f : ℕ → ℂ) (T : ℕ) (r β : ℝ) (c : ℂ) :
    rowSum f T (r + β) - c * rowSum (fun _ => 1) T β =
      rowSum (fun t => f t * e ((t : ℝ) * r) - c) T β := by
  unfold rowSum
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_add, e_add]
  ring

lemma abel_main_rows {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℂ) (T : ℕ) (r β : ℝ)
    (c : ι → ℂ) (B : ℝ)
    (h : ∀ u ≤ T, ∑ i ∈ I, ‖rowSum (f i) u r - (u : ℂ) * c i‖ ^ 2 ≤ B) :
    ∑ i ∈ I, ‖rowSum (f i) T (r + β) - c i * rowSum (fun _ => 1) T β‖ ^ 2 ≤
      (1 + 2 * Real.pi * T * |β|) ^ 2 * B := by
  simp_rw [twist_main]
  refine abel_rows I (fun i t => f i t * e ((t : ℝ) * r) - c i) T β B ?_
  intro u hu
  simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, rowSum] using h u hu

lemma abel_main_scalar (f : ℕ → ℂ) (T : ℕ) (r β : ℝ) (c : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ u ≤ T, ‖rowSum f u r - (u : ℂ) * c‖ ≤ B) :
    ‖rowSum f T (r + β) - c * rowSum (fun _ => 1) T β‖ ≤
      (1 + 2 * Real.pi * T * |β|) * B := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [mul_pow]
  have he := abel_main_rows ({()} : Finset Unit) (fun _ => f) T r β (fun _ => c) (B ^ 2)
    (by
      intro u hu
      simpa using pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
  simpa using he

lemma floor_cutoff_facts {H : ℕ} (hH : 0 < H) :
    let R := Nat.nthRoot 6 H
    1 ≤ R ∧ R ^ 6 ≤ H ∧ H ≤ 64 * R ^ 6 ∧ R ^ 4 ≤ H := by
  let R := Nat.nthRoot 6 H
  have hR : 1 ≤ R := (Nat.le_nthRoot_iff (by decide)).mpr (by simpa using (show 1 ≤ H from hH))
  have h₁ : R ^ 6 ≤ H := Nat.pow_nthRoot_le (Or.inl (by decide))
  have h₂ : H < (R + 1) ^ 6 := Nat.lt_pow_nthRoot_add_one (by decide) H
  have h₃ : (R + 1) ^ 6 ≤ 64 * R ^ 6 := by
    calc
      _ ≤ (2 * R) ^ 6 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have h₄ : R ^ 4 ≤ R ^ 6 := Nat.pow_le_pow_right hR (by decide)
  exact ⟨hR, h₁, h₂.le.trans h₃, h₄.trans h₁⟩

lemma cutoff_fourth_le_length {H R : ℕ} (hR : R ^ 6 ≤ H) :
    (R : ℝ) ^ 4 ≤ (H : ℝ) ^ (2 / 3 : ℝ) := by
  have h := Real.rpow_le_rpow (show 0 ≤ (R : ℝ) ^ 6 by positivity)
    (show (R : ℝ) ^ 6 ≤ H by exact_mod_cast hR) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)] at h
  norm_num at h
  exact h

private lemma log_le_scale {X n : ℕ} (hn : 0 < n) (h : n ≤ X) :
    Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
  Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast (show n ≤ 2 * X by omega))

private lemma scale_small_modulus {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) (h : n ≤ X) :
    rowScale n ≤ 6 * Real.log (2 * (X : ℝ)) :=
  (rowScale_le n hn).trans (by linarith [log_le_scale hn h, log_scale_ge_one hX])

private lemma abel_factors {T R q : ℕ} {β : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hQ : q ≤ R ^ 4)
    (hT : T ≤ 256 * R ^ 6) (hβ : |β| ≤ 1 / (((R ^ 4 : ℕ) : ℝ) * q)) :
    (1 + 2 * Real.pi * T * |β|) ^ 2 * (q : ℝ) ≤
        (1 + 512 * Real.pi) ^ 2 * (R : ℝ) ^ 4 ∧
      (1 + 2 * Real.pi * T * |β|) * (q : ℝ) ≤ (1 + 512 * Real.pi) * (R : ℝ) ^ 4 := by
  let A := (1 + 2 * Real.pi * (T : ℝ) * |β|)
  let C := (1 + 512 * Real.pi)
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (q : ℝ) ≤ (R : ℝ) ^ 4 := by exact_mod_cast hQ
  have hT' : (T : ℝ) ≤ 256 * (R : ℝ) ^ 6 := by exact_mod_cast hT
  have hβ' : |β| * ((R : ℝ) ^ 4 * (q : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (by exact_mod_cast hβ)
  have hz : |β| * (q : ℝ) ≤ 1 / (R : ℝ) ^ 4 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = |β| * ((R : ℝ) ^ 4 * (q : ℝ)) := by ring
      _ ≤ _ := hβ'
  have hsmall : (T : ℝ) * (|β| * (q : ℝ)) ≤ 256 * (R : ℝ) ^ 2 := by
    calc
      _ ≤ (256 * (R : ℝ) ^ 6) * (1 / (R : ℝ) ^ 4) :=
        mul_le_mul hT' hz (by positivity) (by positivity)
      _ = _ := by field_simp
  have hRpow : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ hR' (by decide)
  have hsq : Real.sqrt (q : ℝ) ≤ (R : ℝ) ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by simpa only [← pow_mul] using hQ'⟩
  have hsq' : Real.sqrt (q : ℝ) ≤ q := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have hC := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * Real.pi)
  have ha1 : A * (q : ℝ) ≤ C * (R : ℝ) ^ 4 := by
    have hg := mul_le_mul_of_nonneg_left hRpow (by positivity : 0 ≤ 512 * Real.pi)
    dsimp [A, C]
    linarith only [hQ', hC, hg]
  have ha2 : A * Real.sqrt (q : ℝ) ≤ C * (R : ℝ) ^ 2 := by
    have hl := mul_le_mul_of_nonneg_left hsq' (by positivity : 0 ≤ 2 * Real.pi * T * |β|)
    dsimp [A, C]
    linarith only [hsq, hl, hC]
  refine ⟨?_, ha1⟩
  have hpow := pow_le_pow_left₀ (show 0 ≤ A * Real.sqrt (q : ℝ) by dsimp [A]; positivity) ha2 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), mul_pow] at hpow
  simpa only [← pow_mul] using hpow

/-- The model rational estimates and moving-window variance give a bound for the
sum of squared row errors at a common frequency. -/
theorem row_approximation_of (hV : MovingWindowBound) (hModel : ModelRationalBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X d H : ℕ) (S : Finset ℕ),
      3 ≤ X → 0 < d → 0 < H → d * (4 * H) ≤ X → S ⊆ Icc (X / 8) (3 * X) →
        ∀ α : ℝ, let R := Nat.nthRoot 6 H
          ∑ i ∈ S ×ˢ range d,
            ‖rowSum (fun t => vM (point i.1 d i.2 t)) (4 * H) α -
              rowSum (fun t => (rowModel R d (point i.1 d i.2 t) : ℂ)) (4 * H) α‖ ^ 2 ≤
            C * (X : ℝ) * d * H * (R : ℝ) ^ 4 * Real.log (2 * (X : ℝ)) ^ B := by
  obtain ⟨C, B, hC, hVar⟩ := residue_variance_of hV
  let A := 1 + 512 * Real.pi
  let K := 72 * A + 9216
  refine ⟨8 * C * A ^ 2 + 8 * K ^ 2, B + 8, by dsimp [A, K]; positivity, ?_⟩
  intro X d H S hX hd hH hshort hS α R
  let T := 4 * H
  let L := Real.log (2 * (X : ℝ))
  let I := S ×ˢ range d
  obtain ⟨hR, hR6, hH6, hR4⟩ := floor_cutoff_facts hH
  change 1 ≤ R at hR
  change R ^ 6 ≤ H at hR6
  change H ≤ 64 * R ^ 6 at hH6
  change R ^ 4 ≤ H at hR4
  have hT : T ≤ 256 * R ^ 6 := by dsimp [T]; omega
  have hHX : H ≤ X := ((Nat.le_mul_of_pos_left (4 * H) hd).trans hshort).trans'
    (by omega : H ≤ 4 * H)
  have hRX : R ≤ X := (Nat.le_self_pow (by decide : 6 ≠ 0) R).trans (hR6.trans hHX)
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d (show 0 < 4 * H by omega)).trans hshort
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hQ : 0 < R ^ 4 := pow_pos hR _
  obtain ⟨q,a,β,k,hq,hqQ,ha,hβ,rfl⟩ := Exc.exists_approx α hQ
  simp_rw [rowSum_add_int]
  have hβ' : |β| ≤ 1 / (((R ^ 4 : ℕ) : ℝ) * q) := hβ.trans
    (one_div_le_one_div_of_le (by positivity) (by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)))
  rcases abel_factors hR hq hqQ hT hβ' with ⟨hfactor, hfactor'⟩
  let r := (a : ℝ) / q
  let F := fun (i : ℕ × ℕ) t => vM (point i.1 d i.2 t)
  let G := fun (i : ℕ × ℕ) t => (rowModel R d (point i.1 d i.2 t) : ℂ)
  let main := fun i : ℕ × ℕ => rationalMain d q a (i.1 + 1 + i.2)
  let D := rowSum (fun _ => 1) T β
  let D' := 1 + 2 * Real.pi * (T : ℝ) * |β|
  have hmod : d * q ≤ X := (Nat.mul_le_mul_left d (hqQ.trans (hR4.trans (by omega)))).trans hshort
  have hpre (u : ℕ) (hu : u ≤ T) :
      ∑ i ∈ I, ‖rowSum (F i) u r - (u : ℂ) * main i‖ ^ 2 ≤
        (q : ℝ) * (C * (X : ℝ) * d * T * L ^ B) := by
    let : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
    have hdu : d * u ≤ X := (Nat.mul_le_mul_left _ hu).trans hshort
    refine (rational_prefix_bound (a := a) (u := u) S hd hq hS).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    refine (hVar X (d * q) (d * u) hX hmod hdu).trans ?_
    rw [Nat.cast_mul]
    have hu' : (u : ℝ) ≤ T := Nat.cast_le.mpr hu
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (by positivity)) (by positivity)
  have htrue : ∑ i ∈ I, ‖rowSum (F i) T (r + β) - main i * D‖ ^ 2 ≤
      4 * C * A ^ 2 * (X : ℝ) * d * H * (R : ℝ) ^ 4 * L ^ B := by
    have h := abel_main_rows I F T r β main ((q : ℝ) * (C * X * d * T * L ^ B)) hpre
    change _ ≤ D' ^ 2 * (q * (C * X * d * T * L ^ B)) at h
    have hm := mul_le_mul_of_nonneg_right hfactor
      (show 0 ≤ C * (X : ℝ) * d * T * L ^ B by positivity)
    refine h.trans ?_
    convert hm using 1 <;> dsimp [D', A, T] <;> push_cast <;> ring
  have hGpre (i : ℕ × ℕ) (u : ℕ) :
      ‖rowSum (G i) u r - (u : ℂ) * (if q ≤ R then main i else 0)‖ ≤
        rowScale d * (q : ℝ) * weightMass R d := by
    have hpoint (t : ℕ) : point i.1 d i.2 t = (i.1 + 1 + i.2) + d * t := by unfold point; omega
    simpa only [G, r, main, hpoint] using hModel.2 R d q a (i.1 + 1 + i.2) u hd hq ha
  have hmass : weightMass R d ≤ 12 * (R : ℝ) * L ^ 2 := by
    have hlog : 1 + Real.log (R : ℝ) ≤ 2 * L := by
      linarith [log_le_scale (show 0 < R from hR) hRX]
    refine (weight_mass_le R d).trans ?_
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ 1 + Real.log (R : ℝ) by linarith [Real.log_natCast_nonneg R]) hlog 2)
      (show 0 ≤ 3 * (R : ℝ) by positivity)
    linarith
  have hModelTerm (i : ℕ × ℕ) :
      ‖rowSum (G i) T (r + β) - (if q ≤ R then main i else 0) * D‖ ≤
        (72 * A) * (R : ℝ) ^ 5 * L ^ 3 := by
    refine (abel_main_scalar (G i) T r β (if q ≤ R then main i else 0) _
      (mul_nonneg (mul_nonneg (rowScale_nonneg d) (Nat.cast_nonneg q))
        (weightMass_nonneg R d)) (fun u _ => hGpre i u)).trans ?_
    have hM := mul_le_mul (scale_small_modulus hX hd hdX) hmass
      (weightMass_nonneg R d) (by positivity)
    have hF' : D' * (q : ℝ) ≤ A * (R : ℝ) ^ 4 := hfactor'
    calc
      _ = D' * (q : ℝ) * (rowScale d * weightMass R d) := by dsimp [D']; ring
      _ ≤ (A * (R : ℝ) ^ 4) * ((6 * L) * (12 * (R : ℝ) * L ^ 2)) :=
        mul_le_mul hF' hM (mul_nonneg (rowScale_nonneg _) (weightMass_nonneg _ _))
          (by dsimp [A]; positivity)
      _ = _ := by ring
  have hmissing (i : ℕ × ℕ) :
      ‖(if q ≤ R then main i else 0) * D - main i * D‖ ≤ 9216 * (R : ℝ) ^ 5 * L ^ 2 := by
    by_cases hqR : q ≤ R
    · simp only [if_pos hqR, sub_self, norm_zero]
      positivity
    · have hqX := hqQ.trans (hR4.trans hHX)
      have hform : rowScale d / (q.totient : ℝ) =
          (rowScale d * rowScale q) / (q : ℝ) := by
        unfold rowScale
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        field_simp
      have hT' : (T : ℝ) ≤ 256 * (R : ℝ) ^ 6 := by exact_mod_cast hT
      have hqcut : (R : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_not_ge hqR)
      have hr0 : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
      have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
      simp only [if_neg hqR, zero_mul, zero_sub, norm_neg, norm_mul]
      calc
        _ ≤ (rowScale d / (q.totient : ℝ)) * T :=
          mul_le_mul (hModel.1 d q a _ hd hq ha) (rowSum_one_bound T β) (norm_nonneg _)
            (div_nonneg (rowScale_nonneg _) (Nat.cast_nonneg _))
        _ = (rowScale d * rowScale q) * ((T : ℝ) / q) := by rw [hform]; ring
        _ ≤ ((6 * L) * (6 * L)) * (256 * (R : ℝ) ^ 5) := by
          refine mul_le_mul (mul_le_mul (scale_small_modulus hX hd hdX)
            (scale_small_modulus hX hq hqX) (rowScale_nonneg _) (by positivity)) ?_
            (by positivity) (by positivity)
          calc
            _ ≤ (256 * (R : ℝ) ^ 6) / (R : ℝ) := div_le_div₀ (by positivity) hT' hr0 hqcut
            _ = _ := by field_simp
        _ = _ := by ring
  have hG (i : ℕ × ℕ) : ‖rowSum (G i) T (r + β) - main i * D‖ ≤ K * (R : ℝ) ^ 5 * L ^ 4 := by
    have he := norm_add_le
      (rowSum (G i) T (r + β) - (if q ≤ R then main i else 0) * D)
      ((if q ≤ R then main i else 0) * D - main i * D)
    rw [sub_add_sub_cancel] at he
    have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by decide)
    have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by decide)
    dsimp [K]
    exact (he.trans (add_le_add (hModelTerm i) (hmissing i))).trans (by
      calc
        _ ≤ 72 * A * (R : ℝ) ^ 5 * L ^ 4 + 9216 * (R : ℝ) ^ 5 * L ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_left hL3 (by dsimp [A]; positivity))
            (mul_le_mul_of_nonneg_left hL2 (by positivity))
        _ = _ := by ring)
  have hI : I.card ≤ 4 * X * d := by
    dsimp [I]
    rw [card_product, card_range]
    apply Nat.mul_le_mul_right
    have hs := card_le_card hS
    rw [Nat.card_Icc] at hs
    omega
  have hpowR : ((R : ℝ) ^ 5) ^ 2 ≤ (H : ℝ) * (R : ℝ) ^ 4 := by
    have hR6' : (R : ℝ) ^ 6 ≤ H := by exact_mod_cast hR6
    calc
      ((R : ℝ) ^ 5) ^ 2 = (R : ℝ) ^ 6 * (R : ℝ) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR6' (by positivity)
  have hmodel : ∑ i ∈ I, ‖rowSum (G i) T (r + β) - main i * D‖ ^ 2 ≤
      4 * K ^ 2 * (X : ℝ) * d * H * (R : ℝ) ^ 4 * L ^ 8 := by
    calc
      _ ≤ ∑ _i ∈ I, (K * (R : ℝ) ^ 5 * L ^ 4) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hG i) 2
      _ ≤ ((4 * X * d : ℕ) : ℝ) * ((K * (R : ℝ) ^ 5 * L ^ 4) ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity)
      _ ≤ _ := by
        push_cast
        have hMul := mul_le_mul_of_nonneg_left hpowR
          (show 0 ≤ 4 * K ^ 2 * (X : ℝ) * d * L ^ 8 by positivity)
        convert hMul using 1 <;> first | rfl | ring
  have htri (i : ℕ × ℕ) : ‖rowSum (F i) T (r + β) - rowSum (G i) T (r + β)‖ ^ 2 ≤
      2 * (‖rowSum (F i) T (r + β) - main i * D‖ ^ 2 +
          ‖rowSum (G i) T (r + β) - main i * D‖ ^ 2) := by
    convert Fourier.norm_add_sq_le_two (rowSum (F i) T (r + β) - main i * D)
      (main i * D - rowSum (G i) T (r + β)) using 1
    · rw [sub_add_sub_cancel]
    · rw [norm_sub_rev (main i * D) (rowSum (G i) T (r + β))]
  change ∑ i ∈ I, ‖rowSum (F i) T (r + β) - rowSum (G i) T (r + β)‖ ^ 2 ≤ _
  refine (sum_le_sum fun i _ => htri i).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have hL₁ : L ^ B ≤ L ^ (B + 8) := pow_le_pow_right₀ hL (by omega)
  have hL₂ : L ^ 8 ≤ L ^ (B + 8) := pow_le_pow_right₀ hL (by omega)
  refine (mul_le_mul_of_nonneg_left (add_le_add (htrue.trans (mul_le_mul_of_nonneg_left hL₁
    (by positivity))) (hmodel.trans (mul_le_mul_of_nonneg_left hL₂ (by positivity)))) (by norm_num)).trans_eq ?_
  ring

end Goldbach.Progression
