import Mathlib
import Conjectures.Cuts.Task15427979739773da697a0459
import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Goldbach.ContinuousParseval

open scoped Classical


/-!
Summing the uniform mirror-word congruence estimate over the large modulus classes.

The partition by subsets of the capped modes follows
GoldbachSignedPairs.large_classModulus_card_le in the accepted
Conjectures.Goldbach.BinaryShiftExceptionUnion module (Apache-2.0).
-/

namespace GoldbachMirrorMajorClasses

open Finset

/-- A modulus beyond the large-class threshold dominates the square of the suffix range. -/
theorem modulus_gt_suffix_square {b X ℓ q : ℕ} (hb : 2 ≤ b)
    (hscale : b ^ (20 * ℓ) ≤ X)
    (hq : (X : ℝ) ^ (81 / 400 : ℝ) < (q : ℝ)) :
    (b : ℝ) ^ (2 * ℓ) < (q : ℝ) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have hbNat0 : 0 < b := by omega
  have hsmallPos : 0 < b ^ (20 * ℓ) := by positivity
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hpow : ((b : ℝ) ^ (2 * ℓ)) ^ (10 : ℕ) ≤ (X : ℝ) := by
    rw [← pow_mul, show 2 * ℓ * 10 = 20 * ℓ by omega]
    exact_mod_cast hscale
  have hbase : 0 ≤ (b : ℝ) ^ (2 * ℓ) := by positivity
  have hmono := Real.rpow_le_rpow (pow_nonneg hbase _) hpow
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have hroot : (b : ℝ) ^ (2 * ℓ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
    simpa only [← Real.rpow_natCast_mul hbase, Nat.cast_ofNat,
      show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] using hmono
  exact (hroot.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))).trans_lt hq

/-- Above the threshold, the reciprocal-modulus term has uniform geometric decay. -/
theorem suffix_div_modulus_le {b X ℓ q : ℕ} (hb : 2 ≤ b)
    (hscale : b ^ (20 * ℓ) ≤ X)
    (hq : (X : ℝ) ^ (81 / 400 : ℝ) < (q : ℝ)) :
    (b : ℝ) ^ ℓ / (q : ℝ) ≤ (1 / 2 : ℝ) ^ ℓ := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have hp : 0 < (b : ℝ) ^ ℓ := by positivity
  have hqpow : ((b : ℝ) ^ ℓ) ^ (2 : ℕ) ≤ (q : ℝ) := by
    rw [← pow_mul, Nat.mul_comm ℓ 2]
    exact (modulus_gt_suffix_square hb hscale hq).le
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hqpow
  calc
    _ ≤ 1 / ((b : ℝ) ^ ℓ) := (div_le_div_iff₀ hq0 hp).mpr (by
      simpa only [pow_two, one_mul] using hqpow)
    _ = (1 / (b : ℝ)) ^ ℓ := by rw [one_div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) hbR) ℓ

/-- Group large-modulus masks by their actual subset of capped modes.

For the project's signed major arcs, take the key to be divisorClass applied
to the target of the mask and use classModulus_dvd for the divisibility premise.
-/
theorem exceptional_mass {ι κ : Type*} [DecidableEq κ] {b X ℓ N H : ℕ}
    {α C : ℝ} (hb : 2 ≤ b) (hscale : b ^ (20 * ℓ) ≤ X)
    (hα : 0 ≤ α) (hC : 0 ≤ C)
    (D : Finset ι) (word : ι → ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset κ) (r : κ → ℕ) (key : ι → Finset κ)
    (hN : S.card ≤ N) (hkey : ∀ i ∈ D, key i ⊆ S)
    (hdvd : ∀ i ∈ D, (key i).lcm r ∣ H * word i)
    (hCongruence : ∀ q : ℕ, (X : ℝ) ^ (81 / 400 : ℝ) < (q : ℝ) →
      (∑ i ∈ D.filter (fun i => q ∣ H * word i), w i) ≤
        α ^ ℓ + C * (H : ℝ) * (b : ℝ) ^ ℓ / (q : ℝ)) :
    (∑ i ∈ D.filter (fun i => (X : ℝ) ^ (81 / 400 : ℝ) < (((key i).lcm r : ℕ) : ℝ)), w i) ≤
      (2 : ℝ) ^ N * ((1 + C * (H : ℝ)) * (max α (1 / 2)) ^ ℓ) := by
  classical
  let Z := D.filter (fun i => (X : ℝ) ^ (81 / 400 : ℝ) < (((key i).lcm r : ℕ) : ℝ))
  let W := S.powerset
  let A := max α (1 / 2 : ℝ)
  let M := (1 + C * (H : ℝ)) * A ^ ℓ
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)
  have hCH : 0 ≤ C * (H : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
  have hM : 0 ≤ M := mul_nonneg (by linarith) (pow_nonneg hA _)
  have hmap : (Z : Set ι).MapsTo key W := by
    intro i hi
    exact mem_powerset.mpr (hkey i (mem_filter.mp hi).1)
  have hfiber (P : Finset κ) (_hP : P ∈ W) :
      (∑ i ∈ Z.filter (fun i => key i = P), w i) ≤ M := by
    let q := P.lcm r
    by_cases hq : (X : ℝ) ^ (81 / 400 : ℝ) < (q : ℝ)
    · have hsub : Z.filter (fun i => key i = P) ⊆ D.filter (fun i => q ∣ H * word i) := by
        intro i hi
        obtain ⟨hiZ, he⟩ := mem_filter.mp hi
        have hiD := (mem_filter.mp hiZ).1
        have hd := hdvd i hiD
        rw [he] at hd
        exact mem_filter.mpr ⟨hiD, hd⟩
      calc
        _ ≤ ∑ i ∈ D.filter (fun i => q ∣ H * word i), w i :=
          sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
        _ ≤ α ^ ℓ + C * (H : ℝ) * (b : ℝ) ^ ℓ / (q : ℝ) := hCongruence q hq
        _ = α ^ ℓ + (C * (H : ℝ)) * ((b : ℝ) ^ ℓ / (q : ℝ)) := by ring
        _ ≤ A ^ ℓ + (C * (H : ℝ)) * A ^ ℓ := by
          apply add_le_add (pow_le_pow_left₀ hα (le_max_left _ _) ℓ)
          apply mul_le_mul_of_nonneg_left _ hCH
          exact (suffix_div_modulus_le hb hscale hq).trans
            (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) ℓ)
        _ = M := by dsimp [M]; ring
    · have hEmpty : Z.filter (fun i => key i = P) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hiZ, he⟩ := mem_filter.mp hi
        have hiT := (mem_filter.mp hiZ).2
        rw [he] at hiT
        exact hq hiT
      rw [hEmpty, sum_empty]
      exact hM
  change (∑ i ∈ Z, w i) ≤ (2 : ℝ) ^ N * M
  calc
    _ = ∑ P ∈ W, ∑ i ∈ Z.filter (fun i => key i = P), w i :=
      (sum_fiberwise_of_maps_to hmap w).symm
    _ ≤ ∑ _P ∈ W, M := sum_le_sum hfiber
    _ = (2 : ℝ) ^ S.card * M := by simp [W, nsmul_eq_mul, card_powerset]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hN) hM

end GoldbachMirrorMajorClasses




-- The signed floor is adapted from the accepted BinaryShiftExceptionUnion proof.
-- Returning its small-class cutoff explicitly lets the digital residue bound apply.

open Finset Filter Complex GoldbachWeightedMajorResidual GoldbachWeightedException GoldbachSignedPairs
open scoped Classical

namespace MovingRecoveredMajor

-- The elementary cutoff construction comes from BinaryShiftExceptionUnion.
private theorem sparse_nominal_cutoff_bounds (X : ℕ) (hX : 2^200≤4*X) :
    let x := (((4*X:ℕ):ℝ))
    let y := x^(41/200:ℝ)
    x^(203/1000:ℝ)≤2*(⌊y⌋₊:ℝ) ∧ x^(1/5:ℝ)≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ)≤y := by
  intro x y
  have hXr : (2:ℝ)^200≤x := by
    change (2:ℝ)^200≤((4*X:ℕ):ℝ)
    exact_mod_cast hX
  have hx1 : 1≤x := (show (1:ℝ)≤(2:ℝ)^200 by norm_num).trans hXr
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤(2:ℝ)^200) hXr
    (by norm_num : (0:ℝ)≤1/200)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at ha
  norm_num at ha
  have hm : 2*x^(1/5:ℝ)≤y := calc
    _ ≤ x^(1/200:ℝ)*x^(1/5:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [←Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0≤y := Real.rpow_nonneg hx0.le _
  have h1 : 1≤x^(1/5:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  have hpow : x^(203/1000:ℝ)≤y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_,?_,Nat.floor_le hy0⟩
  · linarith only [hfloor,hm,h1]
  · linarith only [hfloor,hm,h1]

private noncomputable def sparseNominalCutoff : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (sparse_nominal_cutoff_bounds X hX).1
  principalLower X hX := (sparse_nominal_cutoff_bounds X hX).2.1
  upper X hX := (sparse_nominal_cutoff_bounds X hX).2.2

section

variable [GoldbachMajorCutoff]

private theorem moving_recovered_norm_sub_triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact norm_add_le _ _

set_option maxHeartbeats 3500000 in
private theorem recovered_signed_floor {θ η L : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖ ≤
        ((1-θ)/40)*(X:ℝ)*globalOrdinarySingularSeries m) :
    ∃ (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ)^(81/400 : ℝ) →
          c * (X : ℝ) ≤ (shortSignedCoefficient X m).re) := by
  let ε := (1-θ)/40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K,H,hK,hH,hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A,hA,hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H:=H) hK
  obtain ⟨T,hT,hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨s,hs,hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K:=K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  refine ⟨H,((1-θ)/8)*s,hH,mul_pos (by linarith only [hθ₁]) hs,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped,hSupport,hFull,hCompact,hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0:ℝ)<16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hMod
  obtain ⟨hm₁,hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4*X := by omega
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X from hX)
  have hLeft : (5/2:ℝ)*(X:ℝ) ≤ (m:ℝ) := by
    have h' : (5:ℝ)*(X:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m:ℝ) ≤ (7/2:ℝ)*(X:ℝ) := by
    have h' : (2:ℝ)*(m:ℝ) ≤ 7*(X:ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖ ≤
      ε*(X:ℝ)*S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A*(X:ℝ)*S*(X:ℝ)^(-(η/16)) ≤ ε*(X:ℝ)*S
    calc
      _ = (A*(X:ℝ)^(-(η/16)))*((X:ℝ)*S) := by ring
      _ ≤ ε*((X:ℝ)*S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m-compactFullCoefficient X m L T K H‖ ≤
      5*ε*(X:ℝ)*S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m-shortSmoothCoefficient X m‖+
        ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖+
        ‖cappedSmoothCoefficient X m L-supportedSmoothCoefficient X m L K H‖+
        ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖+
        ‖supportedFullCoefficient X m L K H-compactFullCoefficient X m L T K H‖ := by
          have h₁ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
            (compactFullCoefficient X m L T K H)
          have h₂ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
            (supportedFullCoefficient X m L K H)
          have h₃ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
            (supportedSmoothCoefficient X m L K H)
          have h₄ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
            (cappedSmoothCoefficient X m L)
          linarith only [h₁,h₂,h₃,h₄]
      _ ≤ _ := by linarith only [a₁,a₂,a₃,a₄,a₅,
        show (1-θ)/40*(X:ℝ)*S = ε*(X:ℝ)*S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re-5*ε*(X:ℝ)*S ≤ (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m-compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m-compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr,hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1-θ)/8)*(X:ℝ)*S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1-θ)/8)*(X:ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1-θ)/8)*(X:ℝ)*s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1-θ)/8)*(X:ℝ)*S = (1-θ)*((X:ℝ)/4)*S-5*ε*(X:ℝ)*S := by
        dsimp only [ε]; ring
      linarith only [hFloor,hRe,hr]

end

theorem actual_major_floor :
    ∃ (C : GoldbachMajorCutoff), letI : GoldbachMajorCutoff := C
      ∃ (L : ℝ) (H N : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
        (∀ᶠ X : ℕ in atTop, (cappedGlobalModes X L).card ≤ N) ∧
        (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ)^(81/400 : ℝ) →
            c * (X : ℝ) ≤ (majorCoefficient X m).re) := by
  obtain ⟨θ,hθ,hθ₁,hSharp⟩ := fixedModulusClassBound_via_public_square
  have hε : 0 < (1-θ)/40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  letI : GoldbachMajorCutoff := sparseNominalCutoff
  obtain ⟨L,hL,hLBound⟩ := exists_uniform_gap_cap hε
  obtain ⟨C,η,hη,hSep⟩ := exists_majorCutoff_separated L
  letI : GoldbachMajorCutoff := C
  have hCap := hLBound.mono (fun X h => h C)
  obtain ⟨H,c,hH,hc,hFloor⟩ := recovered_signed_floor hθ hθ₁ hSharp hη hL hSep hCap
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  refine ⟨C,L,H,N,c/2,hH,by positivity,hN,?_⟩
  filter_upwards [hFloor,signed_coefficient_error_le_eventually shortNearArcCorrection
    continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc] with X hf herr
  intro m hm he hMod
  have hs := hf m hm he hMod
  have hd := herr m
  change ‖majorCoefficient X m - shortSignedCoefficient X m‖ ≤ c * (X : ℝ) / 2 at hd
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (majorCoefficient X m - shortSignedCoefficient X m))).1
  simp only [Complex.sub_re] at hreal
  linarith only [hs,hd,hreal]

end MovingRecoveredMajor



open Finset MeasureTheory
open scoped ComplexConjugate
open GoldbachTripleMomentCharacter

noncomputable def digitalWeightedFourier {α : Type*} [Fintype α]
    (a : α → ℤ) (w : α → ℝ) (t : ℝ) : ℂ :=
  ∑ x : α, (w x:ℂ) * E ((a x:ℝ)*t)

theorem digitalWeightedEvenMoment {α : Type*} [Fintype α]
    (a : α → ℤ) (w : α → ℝ) (s : ℕ) :
    let amp := fun (u : Fin s → α) => ∏ i, w (u i)
    let fre := fun (u : Fin s → α) => ∑ i, a (u i)
    let T : Finset ((Fin s → α) × (Fin s → α)) := univ
    (∫ t in (0:ℝ)..1, ‖digitalWeightedFourier a w t‖^(2*s)) =
      ∑ z ∈ T with fre z.1=fre z.2, amp z.1*amp z.2 := by
  classical
  intro amp fre T
  have exp (t : ℝ) : (digitalWeightedFourier a w t)^s =
      ∑ u : Fin s → α, (amp u:ℂ)*E ((fre u:ℝ)*t) := by
    unfold digitalWeightedFourier
    calc
      _ = ∏ _i : Fin s, (∑ x : α, (w x:ℂ)*E ((a x:ℝ)*t)) := by simp
      _ = ∑ u : Fin s → α, ∏ i : Fin s, (w (u i):ℂ)*E ((a (u i):ℝ)*t) :=
        Fintype.prod_sum (fun (_ : Fin s) x => (w x:ℂ)*E ((a x:ℝ)*t))
      _ = _ := by
        apply sum_congr rfl
        intro u _
        rw [prod_mul_distrib]
        dsimp only [amp]
        push_cast
        congr 1
        unfold E
        rw [← Complex.exp_sum]
        congr 1
        dsimp [fre]
        push_cast
        simp only [Finset.sum_mul,Finset.mul_sum]
  let F (z : (Fin s → α) × (Fin s → α)) (t : ℝ) : ℂ :=
    ((amp z.1*amp z.2:ℝ):ℂ) * E (((fre z.1-fre z.2:ℤ):ℝ)*t)
  have expr (t : ℝ) : ((‖digitalWeightedFourier a w t‖^(2*s):ℝ):ℂ) =
      ∑ z ∈ T,F z t := by
    have hh : ((‖digitalWeightedFourier a w t‖^(2*s):ℝ):ℂ) =
      (digitalWeightedFourier a w t)^s*conj ((digitalWeightedFourier a w t)^s) := by
      rw [Complex.mul_conj',norm_pow,show 2*s=s*2 by omega,pow_mul]
      push_cast
      ring
    rw [hh,exp,map_sum,sum_mul]
    have top : T = (univ : Finset (Fin s → α)) ×ˢ (univ : Finset (Fin s → α)) := by simp [T]
    rw [top,sum_product]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [map_mul,Complex.conj_ofReal,eneg]
    dsimp [F]
    push_cast
    rw [show ((fre u:ℝ)-(fre v:ℝ))*t=(fre u:ℝ)*t + -((fre v:ℝ)*t) by ring,phase_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [expr]
  rw [intervalIntegral.integral_finsetSum (fun z _ =>
    (show Continuous (F z) by dsimp [F,E]; fun_prop).intervalIntegrable ..)]
  have ortho (z : (Fin s → α) × (Fin s → α)) :
      (∫ t in (0:ℝ)..1, F z t) =
        if fre z.1=fre z.2 then ((amp z.1*amp z.2:ℝ):ℂ) else 0 := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, fourier_mode]
    by_cases h : fre z.1 = fre z.2 <;> simp [sub_eq_zero, h]
  simp_rw [ortho,← sum_filter]
  push_cast
  rfl

theorem digitalWeightedMomentMonotone {α : Type*} [Fintype α]
    (a : α → ℤ) (u v : α → ℝ) (h0 : ∀ x, 0 ≤ u x) (hle : ∀ x, u x ≤ v x)
    (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖digitalWeightedFourier a u t‖^(2*s)) ≤
      ∫ t in (0:ℝ)..1, ‖digitalWeightedFourier a v t‖^(2*s) := by
  classical
  rw [digitalWeightedEvenMoment,digitalWeightedEvenMoment]
  apply sum_le_sum
  intro z _
  apply mul_le_mul
  · exact prod_le_prod₀ (fun i _ => h0 (z.1 i)) (fun i _ => hle (z.1 i))
  · exact prod_le_prod₀ (fun i _ => h0 (z.2 i)) (fun i _ => hle (z.2 i))
  · exact prod_nonneg (fun i _ => h0 (z.2 i))
  · exact prod_nonneg (fun i _ => (h0 (z.1 i)).trans (hle (z.1 i)))

open GoldbachPolynomialMinor205 (wave)
open scoped ComplexConjugate

private theorem mirrorMaskedMoment {ι : Type*} [Fintype ι] (G : Finset ι)
    (v : ι → ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i ∈ G, (w i : ℂ) * wave (-(v i : ℝ) * t)‖ ^ (2 * s)) ≤
      ∫ t in (0 : ℝ)..1, ‖digitalWeightedFourier (fun i => (v i : ℤ)) w t‖ ^ (2 * s) := by
  classical
  let u : ι → ℝ := fun i => if i ∈ G then w i else 0
  have h0 (i : ι) : 0 ≤ u i := by
    by_cases hi : i ∈ G <;> simp [u, hi, hw i]
  have hle (i : ι) : u i ≤ w i := by
    by_cases hi : i ∈ G <;> simp [u, hi, hw i]
  have he (t : ℝ) :
      (∑ i ∈ G, (w i : ℂ) * wave (-(v i : ℝ) * t)) =
        conj (digitalWeightedFourier (fun i => (v i : ℤ)) u t) := by
    have ht : (univ : Finset ι).filter (fun i => i ∈ G) = G := by
      ext i
      simp
    rw [← ht, Finset.sum_filter, digitalWeightedFourier, map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul, Complex.conj_ofReal, GoldbachTripleMomentCharacter.eneg,
      Int.cast_natCast]
    by_cases hi : i ∈ G
    · simp [hi, u, GoldbachPolynomialMinor205.wave, GoldbachTripleMomentCharacter.E]
    · simp [hi, u]
  simp_rw [he, Complex.norm_conj]
  exact digitalWeightedMomentMonotone (fun i => (v i : ℤ)) u w h0 hle s



namespace GoldbachSparseRecovery

/-- A normalized exceptional mass bound gives a relative cardinality bound
whenever the finite box has cardinality at most its ambient size. -/
theorem count_le_of_normalized_mass
    {r m : ℕ} {Q A δ : ℝ} (hrm : r ≤ m) (hmQ : (m : ℝ) ≤ Q)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmass : (r : ℝ) / (m : ℝ) ≤ A * Q ^ (-δ)) :
    (r : ℝ) ≤ A * (1 + (m : ℝ)) ^ (1 - δ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    have hr : r = 0 := Nat.eq_zero_of_le_zero hrm
    subst r
    simpa only [Nat.cast_zero] using mul_nonneg hA
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 0) (1 - δ))
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hpow := Real.rpow_le_rpow_of_nonpos hm0 hmQ (neg_nonpos.mpr hδ)
    have hcombine : (m : ℝ) ^ (-δ) * (m : ℝ) = (m : ℝ) ^ (1 - δ) := by
      calc
        _ = (m : ℝ) ^ (-δ) * (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hm0]; congr 1 <;> ring
    calc
      _ ≤ (A * Q ^ (-δ)) * (m : ℝ) := (div_le_iff₀ hm0).mp hmass
      _ ≤ (A * (m : ℝ) ^ (-δ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) hm0.le
      _ = A * (m : ℝ) ^ (1 - δ) := by rw [mul_assoc, hcombine]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hm0.le (by linarith) (sub_nonneg.mpr hδ1)) hA

end GoldbachSparseRecovery



namespace DigitalSparseSliceDyadic

private def boxScale (Z : ℕ) (i : Fin 3) : ℕ :=
  if i.val = 0 then Z / 3 else if i.val = 1 then 4 * Z / 9 else 16 * Z / 27

private def exponents (b k : ℕ) : Finset ℕ :=
  (range (b * k)).filter (fun r => b ^ (k / 2) ≤ 2 * 2 ^ r ∧ 2 ^ r ≤ b ^ k)

/-- Central windows on the dyadic blocks above the small-digit cutoff. -/
def scales (b k : ℕ) : Finset ℕ :=
  (exponents b k).biUnion (fun r => univ.image (boxScale (2 ^ r)))

theorem scales_card (b k : ℕ) : (scales b k).card ≤ 3 * (b * k) := by
  classical
  unfold scales
  calc
    _ ≤ ∑ r ∈ exponents b k, (univ.image (boxScale (2 ^ r))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ exponents b k, 3 := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.card_image_le.trans_eq (by simp)
    _ = 3 * (exponents b k).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 3 (by
      unfold exponents
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

private theorem lower_cutoff_ge (b k : ℕ) (hb : 2 ≤ b) (hk : 16 ≤ k) :
    256 ≤ b ^ (k / 2) := by
  calc
    256 = 2 ^ 8 := by norm_num
    _ ≤ b ^ 8 := Nat.pow_le_pow_left hb _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem boxScale_bounds (Z : ℕ) (hZ : 100 ≤ Z) (i : Fin 3) :
    Z ≤ 4 * boxScale Z i ∧ boxScale Z i ≤ Z := by
  fin_cases i <;> simp [boxScale] <;> omega

theorem scale_bounds {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) : b ^ (k / 2) ≤ 8 * X ∧ X ≤ b ^ k := by
  classical
  rcases Finset.mem_biUnion.mp hX with ⟨r, hr, hX⟩
  rcases Finset.mem_image.mp hX with ⟨i, _, hi⟩
  obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hr).2
  have hZ : 100 ≤ (2 : ℕ) ^ r := by
    have hsmall := lower_cutoff_ge b k hb hk
    omega
  obtain ⟨h₁, h₂⟩ := boxScale_bounds (2 ^ r) hZ i
  rw [hi] at h₁ h₂
  omega

theorem coverage {b k n : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hnlo : b ^ (k / 2) ≤ n) (hnhi : n < b ^ k) :
    ∃ X ∈ scales b k, n ∈ GoldbachCenterWindows.centralWindow X := by
  classical
  let r := Nat.log 2 n
  let Z : ℕ := 2 ^ r
  have hn0 : n ≠ 0 := by have := lower_cutoff_ge b k hb hk; omega
  have hZlo : Z ≤ n := Nat.pow_log_le_self 2 hn0
  have hZhi : n < 2 * Z := by
    simpa [Z, r, pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hcap : b ^ k ≤ 2 ^ (b * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (show b < 2 ^ b from Nat.lt_two_pow_self).le _
  have hrlt : r < b * k := by
    by_contra! h
    have hpow : (2 : ℕ) ^ (b * k) ≤ Z :=
      Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hr : r ∈ exponents b k := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hrlt, hnlo.trans hZhi.le, hZlo.trans hnhi.le⟩
  have hZ : 100 ≤ Z := by
    have hsmall := lower_cutoff_ge b k hb hk
    omega
  have takeBox (i : Fin 3) (hi : n ∈ GoldbachCenterWindows.centralWindow (boxScale Z i)) :
      ∃ X ∈ scales b k, n ∈ GoldbachCenterWindows.centralWindow X := by
    refine ⟨boxScale Z i, ?_, hi⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have inWindow (X : ℕ) (hlo : 5 * X ≤ 2 * n) (hhi : 2 * n ≤ 7 * X) :
      n ∈ GoldbachCenterWindows.centralWindow X := by
    unfold GoldbachCenterWindows.centralWindow
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hlo, hhi⟩
  by_cases hfirst : 2 * n ≤ 7 * (Z / 3)
  · exact takeBox 0 (by simpa [boxScale] using inWindow (Z / 3) (by omega) hfirst)
  · by_cases hsecond : 2 * n ≤ 7 * (4 * Z / 9)
    · exact takeBox 1 (by simpa [boxScale] using inWindow (4 * Z / 9) (by omega) hsecond)
    · exact takeBox 2 (by simpa [boxScale] using inWindow (16 * Z / 27) (by omega) (by omega))

/-- Every covered scale eventually exceeds any fixed threshold. -/
theorem scale_ge_of_large_k {b k X N : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hkN : 16 * N ≤ k) (hX : X ∈ scales b k) : N ≤ X := by
  have h₂ : (2 : ℕ) ^ (k / 2) ≤ b ^ (k / 2) := Nat.pow_le_pow_left hb _
  have h₃ : k / 2 < (2 : ℕ) ^ (k / 2) := Nat.lt_two_pow_self
  have h₄ := (scale_bounds hb hk hX).1
  omega

/-- The same suffix length is valid at every selected scale. -/
theorem suffix_power_le_scale {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) : b ^ (20 * (k / 100)) ≤ X := by
  have he : 3 + 20 * (k / 100) ≤ k / 2 := by omega
  have h8 : 8 ≤ b ^ 3 := by
    simpa using Nat.pow_le_pow_left hb 3
  have hpow : b ^ (3 + 20 * (k / 100)) ≤ b ^ (k / 2) :=
    Nat.pow_le_pow_right (by omega) he
  rw [pow_add] at hpow
  have hh := (Nat.mul_le_mul_right (b ^ (20 * (k / 100))) h8).trans
    (hpow.trans (scale_bounds hb hk hX).1)
  omega

theorem suffix_le_real_scale {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) : (b : ℝ) ^ (k / 100) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
  have hnp := suffix_power_le_scale hb hk hX
  rw [Nat.mul_comm 20, pow_mul] at hnp
  have hp : ((b : ℝ) ^ (k / 100)) ^ (20 : ℕ) ≤ (X : ℝ) := by
    exact_mod_cast hnp
  have hbase : 0 ≤ (b : ℝ) ^ (k / 100) := by positivity
  have hmono := Real.rpow_le_rpow (pow_nonneg hbase _) hp (by norm_num : 0 ≤ (1 / 20 : ℝ))
  simpa only [← Real.rpow_natCast_mul hbase, Nat.cast_ofNat, show (20 : ℝ) * (1 / 20) = 1 by norm_num,
    Real.rpow_one] using hmono

theorem negative_power_le_geometric {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) {γ : ℝ} (hγ : 0 ≤ γ) :
    (X : ℝ) ^ (-γ) ≤ ((2 : ℝ) ^ (-20 * γ)) ^ (k / 100) := by
  have hnat : (2 : ℕ) ^ (20 * (k / 100)) ≤ X :=
    (Nat.pow_le_pow_left hb _).trans (suffix_power_le_scale hb hk hX)
  have hreal : (2 : ℝ) ^ (20 * (k / 100) : ℕ) ≤ (X : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ ((2 : ℝ) ^ (20 * (k / 100) : ℕ)) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hreal (neg_nonpos.mpr hγ)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

private theorem sum_biUnion_le_nonneg {α ι : Type*} [DecidableEq α]
    (A : Finset ι) (F : ι → Finset α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ A.biUnion F, w x ≤ ∑ i ∈ A, ∑ x ∈ F i, w x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hs := Finset.sum_union_inter (s₁ := F i) (s₂ := A.biUnion F) (f := w)
    have hp : 0 ≤ ∑ x ∈ F i ∩ A.biUnion F, w x := Finset.sum_nonneg fun x _ => hw x
    linarith only [hs, hp, ih]

/-- A uniform per-window bound can be summed over all retained targets. -/
theorem covered_sum {α : Type*} [DecidableEq α] {b k : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (D : Finset α) (v : α → ℕ) (hD : ∀ i ∈ D, b ^ (k / 2) ≤ v i ∧ v i < b ^ k)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) {M : ℝ} (hM : 0 ≤ M)
    (hlocal : ∀ X ∈ scales b k,
      (∑ i ∈ D.filter (fun i => v i ∈ GoldbachCenterWindows.centralWindow X), w i) ≤ M) :
    (∑ i ∈ D, w i) ≤ ((3 * (b * k) : ℕ) : ℝ) * M := by
  classical
  let F (X : ℕ) := D.filter (fun i => v i ∈ GoldbachCenterWindows.centralWindow X)
  have hsub : D ⊆ (scales b k).biUnion F := by
    intro i hi
    obtain ⟨X, hX, hiX⟩ := coverage hb hk (hD i hi).1 (hD i hi).2
    exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_filter.mpr ⟨hi, hiX⟩⟩
  calc
    _ ≤ ∑ i ∈ (scales b k).biUnion F, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
    _ ≤ ∑ X ∈ scales b k, ∑ i ∈ F X, w i := sum_biUnion_le_nonneg _ F w hw
    _ ≤ ∑ _X ∈ scales b k, M := Finset.sum_le_sum hlocal
    _ = ((scales b k).card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast scales_card b k) hM

/-- Absorb the window count and the binomial mode denominator into a smaller exponential. -/
theorem polynomial_geometric_decay {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ k : ℕ, 200 ≤ k →
      ((k : ℝ) + 1) ^ 2 * a ^ (k / 100) ≤ A * Real.exp (-η * (k : ℝ)) := by
  let η := -(Real.log a) / 400
  have hlog : Real.log a < 0 := Real.log_neg ha ha₁
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨8 / η ^ 2, η, by positivity, hη, ?_⟩
  intro k hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hm : (k : ℝ) ≤ 200 * ((k / 100 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 200 * (k / 100) by omega)
  have hgeom : a ^ (k / 100) ≤ Real.exp (-(2 * η) * (k : ℝ)) := by
    calc
      _ = Real.exp (((k / 100 : ℕ) : ℝ) * Real.log a) := by
        rw [Real.exp_nat_mul, Real.exp_log ha]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hp := mul_le_mul_of_nonpos_left hm hlog.le
        dsimp [η]
        nlinarith only [hp]
  have he : (η * (k : ℝ)) ^ 2 / (2 : ℝ) ≤ Real.exp (η * (k : ℝ)) := by
    simpa [show (2 : ℕ).factorial = 2 by decide] using
      Real.pow_div_factorial_le_exp (η * (k : ℝ)) (by positivity) 2
  have hpoly : ((k : ℝ) + 1) ^ 2 ≤ (8 / η ^ 2) * Real.exp (η * (k : ℝ)) := by
    calc
      _ ≤ (2 * (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = (8 / η ^ 2) * ((η * (k : ℝ)) ^ 2 / (2 : ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc
    _ ≤ ((8 / η ^ 2) * Real.exp (η * (k : ℝ))) * Real.exp (-(2 * η) * (k : ℝ)) :=
      mul_le_mul hpoly hgeom (by positivity) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add,
        show η * (k : ℝ) + -(2 * η) * (k : ℝ) = -η * (k : ℝ) by ring]

end DigitalSparseSliceDyadic

open Finset Filter MeasureTheory
open GoldbachSmoothWindow GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave scale representations)
open GoldbachMovingWindows (primeLog primeLog_energy)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Topology

namespace DigitalSlicesMinor

noncomputable section

variable [GoldbachMajorCutoff]

abbrev minorRegion (X : ℕ) : Set ℝ :=
  (GoldbachNarrowMajor.arcs (4 * X) (cutoff X))ᶜ

theorem minorRegion_measurable (X : ℕ) : MeasurableSet (minorRegion X) :=
  (GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)).compl

omit [GoldbachMajorCutoff] in
theorem primeSeries_continuous (X : ℕ) : Continuous (primeSeries X) := by
  unfold primeSeries series wave
  fun_prop

theorem primeSeries_l2 (X : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  have hParseval := Conjectures.Goldbach.ContinuousParseval (4 * X) (primeWeight X)
  change (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) =
    ∑ k ∈ range (4 * X + 1), (primeWeight X k) ^ 2 at hParseval
  rw [hParseval]
  refine (sum_le_sum (g := fun k => (primeLog k) ^ 2) fun k _ => ?_).trans
    (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  rw [primeWeight, mul_pow]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

/-- The weighted full coefficient vanishes in the absence of a Goldbach pair.
This small wrapper follows the coefficient cancellation proof in BinaryShiftExceptionUnion. -/
theorem coefficients_cancel {X m : ℕ} (hm : representations m = 0) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hpairs (i j : ℕ) (he : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    have hn : ¬ (i.Prime ∧ j.Prime) := by
      intro h
      have hf : i ∈ (range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime) := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), h.1, ?_⟩
        rw [show m - i = j by omega]
        exact h.2
      exact (Nat.ne_of_gt (card_pos.mpr ⟨i, hf⟩)) hm
    by_cases hi : i.Prime
    · have hj : ¬ j.Prime := fun h => hn ⟨hi, h⟩
      simp [primeWeight, primeLog, hj]
    · simp [primeWeight, primeLog, hi]
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  have hcont : Continuous (integrand X m) := by
    unfold integrand primeSeries series wave
    fun_prop
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X))
    (hcont.intervalIntegrable 0 1)).trans hz

theorem variation_uniform :
    ∃ V : ℝ, 0 < V ∧ ∀ X : ℕ, 0 < X →
      GoldbachNarrowMajor.abelVariation X (2 * X - 1)
        (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ V := by
  obtain ⟨M, hM, hderiv⟩ := weight_derivative_bound 1
  refine ⟨1 + 2 * M, by linarith, ?_⟩
  intro X hX
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (weight_smooth (n := 1)).differentiable (by norm_num) t)
      (fun t _ => hb t) (Set.mem_univ x) (Set.mem_univ y)
  let w (j : ℕ) := scaledWeight (X : ℝ) (j : ℝ)
  have hdiff (j : ℕ) : |w (j + 1) - w j| ≤ M / (X : ℝ) := by
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast
      rw [← sub_div]
      ring
    change |weight (((j + 1 : ℕ) : ℝ) / (X : ℝ)) - weight ((j : ℝ) / (X : ℝ))| ≤ _
    simpa only [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] using
      hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
  let J := Ioc X (2 * X - 1 - 1)
  have hsub : J ⊆ range (2 * X) := by
    intro j hj
    have hj' := (mem_Ioc.mp hj).2
    exact mem_range.mpr (by omega)
  have hbound : ‖(w (2 * X - 1) : ℂ)‖ ≤ 1 := by
    obtain ⟨hl, hu⟩ := weight_range (((2 * X - 1 : ℕ) : ℝ) / (X : ℝ))
    change 0 ≤ w (2 * X - 1) at hl
    change w (2 * X - 1) ≤ 1 at hu
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl] using hu
  have hterm (j : ℕ) : ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ = |w (j + 1) - w j| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  change ‖(w (2 * X - 1) : ℂ)‖ + ∑ j ∈ J, ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ ≤ _
  refine add_le_add hbound ?_
  simp_rw [hterm]
  calc
    _ ≤ ∑ j ∈ range (2 * X), |w (j + 1) - w j| :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ _j ∈ range (2 * X), M / (X : ℝ) := sum_le_sum (fun j _ => hdiff j)
    _ = 2 * M := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp

omit [GoldbachMajorCutoff] in
set_option maxHeartbeats 1500000 in
theorem scale_le {n P : ℕ} (hn : 1 ≤ (n : ℝ))
    (hP : (n : ℝ) ^ (1/5 : ℝ) ≤ (P : ℝ)) :
    scale n P ≤ 2 * (n : ℝ) ^ (9/10 : ℝ) := by
  have hn0 := zero_lt_one.trans_le hn
  have hS : (n : ℝ) ^ (1/10 : ℝ) ≤ Real.sqrt P := by
    calc
      _ = Real.sqrt ((n : ℝ) ^ (1/5 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
        norm_num
      _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hP
  have hdiv : (n : ℝ) / (n : ℝ) ^ (1/10 : ℝ) = (n : ℝ) ^ (9/10 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1/10 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
  unfold scale
  calc
    _ ≤ (n : ℝ) / (n : ℝ) ^ (1/10 : ℝ) + (n : ℝ) ^ (4/5 : ℝ) :=
      by exact add_le_add (div_le_div_of_nonneg_left hn0.le
        (Real.rpow_pos_of_pos hn0 _) hS) le_rfl
    _ = (n : ℝ) ^ (9/10 : ℝ) + (n : ℝ) ^ (4/5 : ℝ) := by rw [hdiv]
    _ ≤ 2 * (n : ℝ) ^ (9/10 : ℝ) := by
      rw [two_mul]
      have hp : (n : ℝ) ^ (4/5 : ℝ) ≤ (n : ℝ) ^ (9/10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      exact add_le_add le_rfl hp

theorem minor_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ minorRegion X → ‖primeSeries X t‖ ≤ C * (X : ℝ) ^ (19/20 : ℝ) := by
  obtain ⟨V, hV, hvar⟩ := variation_uniform
  obtain ⟨N, hN⟩ := eventually_atTop.mp GoldbachNarrowMajor.weighted_minor_prefix
  obtain ⟨A, hA, hlog⟩ := GoldbachTwistedMellin.quartic_log_scale
    (e := 1/20) (by norm_num)
  refine ⟨V * 200000 * A * (4 : ℝ) ^ (19/20 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N (2^200 : ℕ))] with X hX t ht hminor
  let n := 4 * X
  let P := cutoff X
  have hn : 2 ^ 200 ≤ n := ((le_max_right N _).trans hX).trans (by dsimp [n]; omega)
  have hnN : N ≤ n := ((le_max_left N _).trans hX).trans (by dsimp [n]; omega)
  have hX2 : 2 ≤ X := (by norm_num : 2 ≤ (2:ℕ)^200).trans ((le_max_right N _).trans hX)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨hP, hlower, _, hPn, _⟩ := chosen_cutoff_bounds (X := X) hn
  have hPn' : P ≤ n := by change 2 * P ≤ n at hPn; omega
  have hpoint := hN n hnN P hP hPn' t ht hminor X (2 * X - 1)
    (by omega) (by dsimp [n]; omega) (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
  rw [primeSeries_eq_block (show 0 < X by omega)]
  refine hpoint.trans ?_
  have hL : (Real.log (n : ℝ)) ^ 4 ≤ A * (n : ℝ) ^ (1/20 : ℝ) := by
    exact (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (GoldbachTwistedMellin.log_le_scale hn1) 4).trans (hlog n hn1)
  have hn_cast : (n : ℝ) = 4 * (X : ℝ) := by simp [n]
  calc
    _ ≤ V * (100000 * (A * (n : ℝ) ^ (1/20 : ℝ)) *
      (2 * (n : ℝ) ^ (9/10 : ℝ))) := by
        have hscale0 : 0 ≤ scale n P := by unfold scale; positivity
        exact mul_le_mul (hvar X (by omega))
          (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) (scale_le hn1 hlower)
            hscale0 (by positivity)) (by positivity) hV.le
    _ = V * 200000 * A * (n : ℝ) ^ (19/20 : ℝ) := by
      calc
        _ = V * 200000 * A * ((n : ℝ) ^ (1/20 : ℝ) * (n : ℝ) ^ (9/10 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    _ = _ := by rw [hn_cast, Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]; ring

/-- A threshold split pays for a sparse target using an ordinary high moment. -/
theorem interval_moment_split {A : Set ℝ} {P F : ℝ → ℂ}
    (hA : MeasurableSet A) (hP : Continuous P) (hF : Continuous F)
    {U W : ℝ} (_hU : 0 ≤ U) (hW : 0 < W) (d : ℕ)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A → ‖P t‖ ≤ U) :
    (∫ t in (0 : ℝ)..1, A.indicator (fun x => ‖P x‖ ^ 2 * ‖F x‖) t) ≤
      W * (∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2) +
        (U ^ 2 / W ^ d) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ (d+1)) := by
  let p : ℝ → ℝ := fun t => W * ‖P t‖ ^ 2
  let f : ℝ → ℝ := fun t => (U ^ 2 / W ^ d) * ‖F t‖ ^ (d+1)
  have hp : Continuous p := continuous_const.mul (hP.norm.pow 2)
  have hf : Continuous f := continuous_const.mul (hF.norm.pow (d+1))
  have hleft : IntervalIntegrable (A.indicator (fun x => ‖P x‖ ^ 2 * ‖F x‖))
      volume 0 1 := by
    have hx := ((hP.norm.pow 2).mul hF.norm).intervalIntegrable (μ := volume) 0 1
    exact ⟨hx.1.indicator hA, hx.2.indicator hA⟩
  have heq : (∫ t in (0 : ℝ)..1, (p + f) t) =
      W * (∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2) +
        (U ^ 2 / W ^ d) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ (d+1)) := by
    change (∫ t in (0 : ℝ)..1, p t + f t) = _
    rw [intervalIntegral.integral_add (hp.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1)]
    simp only [p, f, intervalIntegral.integral_const_mul]
  rw [← heq]
  apply intervalIntegral.integral_mono_on zero_le_one hleft ((hp.add hf).intervalIntegrable 0 1)
  intro t ht
  have hp0 : 0 ≤ p t := by dsimp [p]; positivity
  have hf0 : 0 ≤ f t := by dsimp [f]; positivity
  change A.indicator (fun x => ‖P x‖ ^ 2 * ‖F x‖) t ≤ p t + f t
  by_cases htA : t ∈ A
  · rw [Set.indicator_of_mem htA]
    by_cases hsmall : ‖F t‖ ≤ W
    · refine le_add_of_le_of_nonneg ?_ hf0
      dsimp [p]
      rw [mul_comm W]
      exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
    · have hWpow := pow_pos hW d
      have hFscale : ‖F t‖ ≤ ‖F t‖ ^ (d+1) / W ^ d := by
        apply (le_div_iff₀ hWpow).mpr
        rw [pow_succ, mul_comm ‖F t‖]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hW.le (le_of_lt (lt_of_not_ge hsmall)) d) (norm_nonneg _)
      refine le_add_of_nonneg_of_le hp0 ?_
      calc
        _ ≤ U ^ 2 * (‖F t‖ ^ (d+1) / W ^ d) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hsup t ht htA) 2)
            hFscale (norm_nonneg _) (sq_nonneg _)
        _ = f t := by dsimp [f]; ring
  · rw [Set.indicator_of_notMem htA]
    exact add_nonneg hp0 hf0

/-- Because the major real part is positive and the full Goldbach
coefficient vanishes, no independent phase choices are needed. -/
theorem weighted_sum_minor_bound {ι : Type*} (X : ℕ) (T : Finset ι) (n : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ m ∈ T, 0 ≤ w m) (c : ℝ)
    (hrep : ∀ m ∈ T, representations (n m) = 0)
    (hfloor : ∀ m ∈ T, c * (X : ℝ) ≤ (majorCoefficient X (n m)).re) :
    let F := fun t : ℝ => ∑ m ∈ T, (w m : ℂ) * wave (-((n m : ℕ) : ℝ) * t)
    (c * (X : ℝ)) * (∑ m ∈ T, w m) ≤
      ∫ t in (0 : ℝ)..1, (minorRegion X).indicator
        (fun x => ‖primeSeries X x‖ ^ 2 * ‖F x‖) t := by
  intro F
  let A := minorRegion X
  let G : ℝ → ℂ := A.indicator (fun t => (primeSeries X t)^2 * F t)
  let H : ℝ → ℝ := A.indicator (fun t => ‖primeSeries X t‖ ^ 2 * ‖F t‖)
  let K : ℂ := ∑ m ∈ T, (w m : ℂ) * minorCoefficient X (n m)
  have hA : MeasurableSet A := minorRegion_measurable X
  have hP := primeSeries_continuous X
  have hF : Continuous F := by dsimp [F]; unfold wave; fun_prop
  have hreal :
      -K.re = ∑ m ∈ T, w m * (-(minorCoefficient X (n m)).re) := by
    simp only [K, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← sum_neg_distrib]
    apply sum_congr rfl
    intro m hm
    ring
  have hterm (m : ι) (hm : m ∈ T) : c * (X : ℝ) ≤ -(minorCoefficient X (n m)).re := by
    have he := congrArg Complex.re (coefficients_cancel (X := X) (hrep m hm))
    simp only [Complex.add_re, Complex.zero_re] at he
    linarith only [he, hfloor m hm]
  have hleft : (c * (X : ℝ)) * (∑ m ∈ T, w m) ≤ -K.re := by
    rw [hreal, mul_sum]
    exact sum_le_sum (fun m hm => by
      rw [mul_comm (c * (X : ℝ))]
      exact mul_le_mul_of_nonneg_left (hterm m hm) (hw m hm))
  have hIntTerm (m : ι) : IntervalIntegrable (A.indicator (integrand X (n m)))
      volume 0 1 := by
    have hc : Continuous (integrand X (n m)) := by unfold integrand primeSeries series wave; fun_prop
    have hi := hc.intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩
  have hK : K = ∫ t in (0 : ℝ)..1, G t := by
    calc
      _ = ∑ m ∈ T, (∫ t in (0 : ℝ)..1,
          (w m : ℂ) * (A.indicator (integrand X (n m))) t) := by
        simp only [K, minorCoefficient, A, minorRegion, intervalIntegral.integral_const_mul]
      _ = ∫ t in (0 : ℝ)..1, ∑ m ∈ T,
          (w m : ℂ) * (A.indicator (integrand X (n m))) t := by
        rw [intervalIntegral.integral_finsetSum (fun m _ => (hIntTerm m).const_mul (w m : ℂ))]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        by_cases ht : t ∈ A
        · simp only [G, Set.indicator_of_mem ht, integrand, F, mul_sum]
          apply sum_congr rfl
          intro m hm
          ring
        · simp [G, ht]
  have hHInt : IntervalIntegrable H volume 0 1 := by
    have hi := ((hP.norm.pow 2).mul hF.norm).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩
  have hNorm : ‖∫ t in (0 : ℝ)..1, G t‖ ≤ ∫ t in (0 : ℝ)..1, H t :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t _ => by
        by_cases ht : t ∈ A <;> simp [G, H, ht, norm_pow]) hHInt
  calc
    _ ≤ -K.re := hleft
    _ ≤ ‖K‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ _ := by rw [hK]; exact hNorm

set_option maxHeartbeats 1500000 in
theorem weighted_sum_moment_bound {ι : Type*} (X : ℕ) (T : Finset ι) (n : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ m ∈ T, 0 ≤ w m) (c : ℝ)
    (hrep : ∀ m ∈ T, representations (n m) = 0)
    (hfloor : ∀ m ∈ T, c * (X : ℝ) ≤ (majorCoefficient X (n m)).re)
    {U W : ℝ} (hU : 0 ≤ U) (hW : 0 < W) (d : ℕ)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ minorRegion X → ‖primeSeries X t‖ ≤ U) :
    let F := fun t : ℝ => ∑ m ∈ T, (w m : ℂ) * wave (-((n m : ℕ) : ℝ) * t)
    (c * (X : ℝ)) * (∑ m ∈ T, w m) ≤
      W * (Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) +
        (U ^ 2 / W ^ d) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ (d+1)) := by
  intro F
  have hF : Continuous F := by dsimp [F]; unfold wave; fun_prop
  refine (weighted_sum_minor_bound X T n w hw c hrep hfloor).trans ?_
  refine (interval_moment_split (minorRegion_measurable X) (primeSeries_continuous X) hF
    hU hW d hsup).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (primeSeries_l2 X) hW.le) le_rfl

set_option maxHeartbeats 1500000 in
/-- A high moment estimated at the ambient digital scale gives a relative
power saving in the exact bad weight at every smaller central prime scale. -/
theorem minor_bad_mass {ι : Type*} {s : ℕ} (hs : 0 < s) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (Q : ℝ) (T : Finset ι) (n : ι → ℕ) (w : ι → ℝ), (X : ℝ) ≤ Q →
      (∀ i ∈ T, 0 ≤ w i) → (∀ i ∈ T, representations (n i) = 0) →
      (∀ i ∈ T, c * (X : ℝ) ≤ (majorCoefficient X (n i)).re) →
      (∫ t in (0 : ℝ)..1,
        ‖∑ i ∈ T, (w i : ℂ) * wave (-((n i : ℕ) : ℝ) * t)‖ ^ (2*s)) ≤
        Q ^ (-39/40 : ℝ) →
      (∑ i ∈ T, w i) ≤ D * (X : ℝ) ^ (-(1 / (160 * (s : ℝ)))) := by
  obtain ⟨A, hA, hSup⟩ := minor_sup
  let loss : ℝ := 1 / (160 * (s : ℝ))
  let d := 2 * s - 1
  let K : ℝ := 4 * Real.log 4 * (4 : ℝ)^loss / loss
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hloss : 0 < loss := by dsimp [loss]; positivity
  have hlossle : loss ≤ (1/160 : ℝ) := by
    dsimp [loss]
    apply (div_le_iff₀ (by positivity : 0 < 160 * (s : ℝ))).mpr
    linarith only [hs1]
  have hd : (d : ℝ) ≤ 2 * (s : ℝ) := by
    exact_mod_cast (show d ≤ 2 * s by dsimp [d]; omega)
  have hd' : d + 1 = 2 * s := by dsimp [d]; omega
  have hDscale : 2 * loss * (d : ℝ) ≤ 1/40 := by
    calc
      _ ≤ 2 * loss * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by dsimp [loss]; field_simp <;> ring
  have hexpo : (19/10 : ℝ) - (-(2*loss)*(d : ℝ)) + (-39/40) ≤ 1 - loss := by
    nlinarith only [hlossle, hDscale]
  have hK : 0 < K := by
    have hlog4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    dsimp [K]
    positivity
  refine ⟨(K + A^2)/c, by positivity, ?_⟩
  filter_upwards [hSup, eventually_ge_atTop (1 : ℕ)] with X hSup hX Q T n w hQ hw hrep hfloor hmoment
  let x : ℝ := X
  let U := A * x^(19/20 : ℝ)
  let W := x^(-(2*loss))
  let F := fun t : ℝ => ∑ i ∈ T, (w i : ℂ) * wave (-((n i : ℕ) : ℝ) * t)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hW : 0 < W := Real.rpow_pos_of_pos hx0 _
  have hn : ((4 * X : ℕ) : ℝ) = 4 * x := by simp [x]
  have hbound := weighted_sum_moment_bound X T n w hw c hrep hfloor hU hW d hSup
  change (c*x) * (∑ i ∈ T, w i) ≤
    W * (Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) +
      U^2 / W^d * (∫ t in (0 : ℝ)..1, ‖F t‖^(d+1)) at hbound
  have hm : (∫ t in (0 : ℝ)..1, ‖F t‖^(d+1)) ≤ x^(-39/40 : ℝ) := by
    rw [hd']
    exact hmoment.trans (Real.rpow_le_rpow_of_nonpos hx0 hQ (by norm_num))
  have hlog : Real.log (4 * x) ≤ (4*x)^loss / loss :=
    Real.log_le_rpow_div (by positivity) hloss
  have hsmall : W * (Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) ≤
      K*x*x^(-loss) := by
    rw [hn]
    calc
      _ ≤ W * (Real.log 4 * (4*x) * ((4*x)^loss / loss)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hW.le
      _ = K*x*(x^(-(2*loss))*x^loss) := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hx0.le]
        dsimp [K,W]
        ring
      _ = _ := by rw [← Real.rpow_add hx0, show -(2*loss)+loss = -loss by ring]
  have hU2 : U^2 = A^2*x^(19/10 : ℝ) := by
    dsimp [U]
    rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hWd : W^d = x^(-(2*loss)*(d : ℝ)) := by
    dsimp [W]
    rw [← Real.rpow_mul_natCast hx0.le]
  have hlarge : U^2 / W^d * (∫ t in (0 : ℝ)..1, ‖F t‖^(d+1)) ≤
      A^2 * (x*x^(-loss)) := by
    calc
      _ ≤ U^2 / W^d * x^(-39/40 : ℝ) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = A^2 * ((x^(19/10 : ℝ) / x^(-(2*loss)*(d : ℝ))) * x^(-39/40 : ℝ)) := by
        rw [hU2, hWd, mul_div_assoc, mul_assoc]
      _ = A^2 * x^((19/10 : ℝ) - (-(2*loss)*(d : ℝ)) + (-39/40)) := by
        rw [← Real.rpow_sub hx0, ← Real.rpow_add hx0]
      _ ≤ A^2 * x^(1-loss) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexpo) (sq_nonneg _)
      _ = _ := by rw [show 1-loss = 1+(-loss) by ring, Real.rpow_add hx0, Real.rpow_one]
  change (∑ i ∈ T, w i) ≤ ((K+A^2)/c)*x^(-loss)
  refine le_of_mul_le_mul_left ?_ (mul_pos hc hx0)
  calc
    _ ≤ K*x*x^(-loss) + A^2*(x*x^(-loss)) := hbound.trans (add_le_add hsmall hlarge)
    _ = (c*x) * (((K+A^2)/c)*x^(-loss)) := by field_simp [hc.ne'] <;> ring

end
end DigitalSlicesMinor

theorem digitalSuffixCutoff {H b k X : ℕ} (hX : 0 < (X : ℝ))
    (hScale : (b : ℝ) ^ (k / 100) ≤ (X : ℝ) ^ (1 / 20 : ℝ))
    (hH : (H : ℝ) * (X : ℝ) ^ (-(61 / 400) : ℝ) ≤ 1) :
    (((H * b ^ (k / 100) : ℕ) : ℝ)) ≤ (X : ℝ) ^ (81 / 400 : ℝ) := by
  push_cast
  calc
    _ ≤ (H : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = ((H : ℝ) * (X : ℝ) ^ (-(61 / 400) : ℝ)) * (X : ℝ) ^ (81 / 400 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hX]
      norm_num
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hX.le (81 / 400 : ℝ))



open Finset Filter MeasureTheory GoldbachSignedPairs GoldbachWeightedException
open GoldbachPolynomialMinor205 (wave representations)
open scoped Classical

namespace GoldbachWeightedBoxRecovery

def bad (n : ℕ) : Prop :=
  Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n

private theorem representations_eq_zero {n : ℕ} (h : bad n) : representations n = 0 := by
  unfold representations
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hr,hp,hq⟩ := mem_filter.mp hp
  have hp' : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hr)
  exact h.2 ⟨p,n-p,hp,hq,by omega⟩

private theorem sum_underlying {R : Type*} [AddCommMonoid R] (U G : Finset ℕ)
    (hG : G ⊆ U) (f : ℕ → R) :
    (∑ i ∈ (univ : Finset ↥U).filter (fun i => i.val ∈ G), f i.val) = ∑ i ∈ G, f i := by
  classical
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i _ j _ h
    exact Subtype.ext h
  · intro i hi
    exact ⟨⟨i,hG hi⟩,by simp [hi],rfl⟩
  · intro i _
    rfl

set_option maxHeartbeats 700000 in
private theorem masked_moment (U G : Finset ℕ) (hG : G ⊆ U) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ n ∈ G, (w n:ℂ)*wave (-(n:ℝ)*t)‖^(2*s)) ≤
      ∫ t in (0:ℝ)..1,
        ‖digitalWeightedFourier (fun n : ↥U => (n.val:ℤ)) (fun n => w n.val) t‖^(2*s) := by
  classical
  let J : Finset ↥U := Finset.univ.filter (fun i => i.val ∈ G)
  calc
    _ = (∫ t in (0:ℝ)..1, ‖∑ i ∈ J, (w i.val:ℂ)*wave (-(i.val:ℝ)*t)‖^(2*s)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact congrArg (fun z : ℂ => ‖z‖^(2*s))
        (sum_underlying U G hG (fun n : ℕ => (w n:ℂ)*wave (-(n:ℝ)*t))).symm
    _ ≤ _ := mirrorMaskedMoment (ι := ↥U) J (fun n => n.val)
      (fun n => w n.val) (fun n => hw n.val) s



set_option maxHeartbeats 3500000 in
/-- A normalized high moment and geometric low and residue mass bounds imply a power saving. -/
theorem weighted_box_bad_mass_power_large_modulus {b s : ℕ} (hb : 2 ≤ b) (hs : 0 < s)
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ (U : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ U, n < b^k) → (∀ n, 0 ≤ w n) →
      (∑ n ∈ U.filter (fun n => n < b^(k/2)), w n) ≤ α^(k-k/2) →
      (∀ H q : ℕ, 0 < H → H * b^(k/100) < q →
        (∑ n ∈ U.filter (fun n => q ∣ H*n), w n) ≤ α^(k/100)) →
      (∫ t in (0:ℝ)..1,
        ‖digitalWeightedFourier (fun n : ↥U => (n.val:ℤ)) (fun n => w n.val) t‖^(2*s)) ≤
          ((b:ℝ)^k)^(-39/40:ℝ) →
      (∑ n ∈ U.filter bad, w n) ≤ A*(b:ℝ)^(-η*(k:ℝ)) := by
  classical
  obtain ⟨cut,L,H,N,c,hH,hc,hNevent,hFloorEvent⟩ := MovingRecoveredMajor.actual_major_floor
  letI : GoldbachMajorCutoff := cut
  obtain ⟨D,hD,hMinorEvent⟩ := DigitalSlicesMinor.minor_bad_mass (ι := ℕ) hs hc
  have hHCut :
      ∀ᶠ X : ℕ in atTop, (H:ℝ)*(X:ℝ)^(-(61/400):ℝ) ≤ 1 :=
    GoldbachSignedPairs.eventually_const_mul_neg_power_le (by norm_num) (by norm_num) (H:ℝ)
  obtain ⟨X₀,hEvents⟩ := eventually_atTop.mp (hHCut.and (hNevent.and (hFloorEvent.and hMinorEvent)))
  let J : ℝ := 0
  have hJ : 0 ≤ J := by norm_num [J]
  let γ := 1 / (160 * (s:ℝ))
  let ρ := (2:ℝ)^(-20*γ)
  let p := max α (1/2:ℝ)
  let a := max p ρ
  let E := (2:ℝ)^N*(1+J*(H:ℝ))
  let M := E+D
  let P := 1+3*(b:ℝ)*M
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := by
    dsimp [ρ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hp0 : 0 ≤ p := hα.trans (le_max_left _ _)
  have hp₁ : p < 1 := max_lt hα₁ (by norm_num)
  have ha : 0 < a := (show (0:ℝ) < 1/2 by norm_num).trans_le
    ((le_max_right α (1/2:ℝ)).trans (le_max_left _ _))
  have ha₁ : a < 1 := max_lt hp₁ hρ₁
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hM : 0 ≤ M := add_nonneg hE hD.le
  have hP : 0 < P := by dsimp [P]; positivity
  have hlog : 0 < Real.log (b:ℝ) := Real.log_pos hb1
  obtain ⟨A₀,ζ,hA₀,hζ,hDecay⟩ := DigitalSparseSliceDyadic.polynomial_geometric_decay ha ha₁
  refine ⟨P*A₀,ζ/Real.log (b:ℝ),mul_pos hP hA₀,div_pos hζ hlog,200+16*X₀,?_⟩
  intro k hk U w hU hw hLow0 hRes hMoment
  let ℓ := k/100
  let S := U.filter bad
  let high := S.filter (fun n => b^(k/2) ≤ n)
  let low := S.filter (fun n => ¬ b^(k/2) ≤ n)
  have hk16 : 16 ≤ k := by omega
  have hLow : (∑ n ∈ low, w n) ≤ a^ℓ := by
    have hsub : low ⊆ U.filter (fun n => n < b^(k/2)) := by
      intro n hn
      obtain ⟨hS,hsmall⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp hS).1,lt_of_not_ge hsmall⟩
    calc
      _ ≤ ∑ n ∈ U.filter (fun n => n < b^(k/2)), w n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n)
      _ ≤ α^(k-k/2) := hLow0
      _ ≤ α^ℓ := pow_le_pow_of_le_one hα hα₁.le (show ℓ ≤ k-k/2 by dsimp [ℓ]; omega)
      _ ≤ a^ℓ := pow_le_pow_left₀ hα ((le_max_left α (1/2:ℝ)).trans (le_max_left _ _)) _
  have hHigh (n : ℕ) (hn : n ∈ high) : b^(k/2) ≤ n ∧ n < b^k := by
    obtain ⟨hS,hlo⟩ := mem_filter.mp hn
    exact ⟨hlo,hU n (mem_filter.mp hS).1⟩
  have hLocal (X : ℕ) (hX : X ∈ DigitalSparseSliceDyadic.scales b k) :
      (∑ n ∈ high.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow X), w n)
        ≤ M*a^ℓ := by
    let F := high.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow X)
    let modes := cappedGlobalModes X L
    let key := fun n : ℕ => divisorClass modes globalLevel H n
    let large (n : ℕ) : Prop := (X:ℝ)^(81/400:ℝ) < (((key n).lcm globalLevel : ℕ):ℝ)
    let G := F.filter (fun n => ¬ large n)
    obtain ⟨hHC,hN,hFloor,hMinor⟩ :=
      hEvents X (DigitalSparseSliceDyadic.scale_ge_of_large_k hb hk16 (by omega) hX)
    have hscale : b^(20*ℓ) ≤ X := DigitalSparseSliceDyadic.suffix_power_le_scale hb hk16 hX
    have hpow0 : (0:ℕ) < b^(20*ℓ) := pow_pos (by omega) _
    have hX0 : (0:ℝ) < X := by exact_mod_cast hpow0.trans_le hscale
    have hFU : F ⊆ U := by
      intro n hn
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have hCong (q : ℕ) (hq : (X:ℝ)^(81/400:ℝ) < q) :
        (∑ n ∈ F.filter (fun n => q ∣ H*n), w n) ≤
          α^ℓ + J*(H:ℝ)*(b:ℝ)^ℓ/(q:ℝ) := by
      have hQlarge : H * b^ℓ < q := by
        have hcut := digitalSuffixCutoff (H := H) hX0
          (DigitalSparseSliceDyadic.suffix_le_real_scale hb hk16 hX) hHC
        exact_mod_cast hcut.trans_lt hq
      have hsub : F.filter (fun n => q ∣ H*n) ⊆ U.filter (fun n => q ∣ H*n) := by
        intro n hn
        obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hFU hn,hdiv⟩
      have hm := (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n)).trans
        (hRes H q hH hQlarge)
      simpa only [J, zero_mul, zero_div, add_zero] using hm
    have hLarge : (∑ n ∈ F.filter large, w n) ≤ E*p^ℓ := by
      have h := GoldbachMirrorMajorClasses.exceptional_mass (H := H) hb hscale hα hJ F id w hw
        modes globalLevel key hN (fun n _ => Finset.filter_subset _ _)
        (fun n _ => classModulus_dvd modes globalLevel H n) hCong
      simpa only [large,E,p,mul_assoc,id_eq] using h
    have hData (n : ℕ) (hn : n ∈ G) :
        bad n ∧ n ∈ GoldbachCenterWindows.centralWindow X ∧ ¬ large n := by
      obtain ⟨hF,hg⟩ := mem_filter.mp hn
      obtain ⟨hHigh,hcN⟩ := mem_filter.mp hF
      have hS := (mem_filter.mp hHigh).1
      exact ⟨(mem_filter.mp hS).2,hcN,hg⟩
    have hMoment' := (masked_moment U G (fun n hn => hFU (mem_filter.mp hn).1) w hw s).trans hMoment
    have hXb : (X:ℝ) ≤ (b:ℝ)^k := by
      exact_mod_cast (DigitalSparseSliceDyadic.scale_bounds hb hk16 hX).2
    have hGood := hMinor ((b:ℝ)^k) G id w hXb (fun n _ => hw n)
      (fun n hn => representations_eq_zero (hData n hn).1)
      (fun n hn => hFloor n (hData n hn).2.1 (hData n hn).1.1
        (le_of_not_gt (hData n hn).2.2)) hMoment'
    have hGeometric := DigitalSparseSliceDyadic.negative_power_le_geometric hb hk16 hX hγ.le
    change (∑ n ∈ F, w n) ≤ M*a^ℓ
    rw [← Finset.sum_filter_add_sum_filter_not F large w]
    calc
      _ ≤ E*p^ℓ + D*ρ^ℓ :=
        by exact add_le_add hLarge (hGood.trans (mul_le_mul_of_nonneg_left hGeometric hD.le))
      _ ≤ E*a^ℓ + D*a^ℓ := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 (le_max_left _ _) _) hE)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (le_max_right _ _) _) hD.le)
      _ = _ := by dsimp [M]; ring
  have hUpper := DigitalSparseSliceDyadic.covered_sum hb hk16 high id hHigh w hw
    (mul_nonneg hM (pow_nonneg ha.le _)) hLocal
  have hPcoef : 1+(3*(b:ℝ)*(k:ℝ))*M ≤ P*((k:ℝ)+1)^2 := by
    have h₁ : (1:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [show (0:ℝ) ≤ k by positivity, sq_nonneg (k:ℝ)]
    have h₂ : (k:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [show (0:ℝ) ≤ k by positivity, sq_nonneg (k:ℝ)]
    calc
      _ = 1+(3*(b:ℝ)*M)*(k:ℝ) := by ring
      _ ≤ ((k:ℝ)+1)^2+(3*(b:ℝ)*M)*((k:ℝ)+1)^2 :=
        by exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = _ := by dsimp [P]; ring
  have hExp : Real.exp (-ζ*(k:ℝ)) = (b:ℝ)^(-(ζ/Real.log (b:ℝ))*(k:ℝ)) := by
    rw [Real.rpow_def_of_pos hb0]
    congr 1
    field_simp [hlog.ne'] <;> ring
  calc
    _ = (∑ n ∈ high, w n)+(∑ n ∈ low, w n) :=
      (Finset.sum_filter_add_sum_filter_not S (fun n => b^(k/2) ≤ n) w).symm
    _ ≤ ((3*(b*k):ℕ):ℝ)*(M*a^ℓ)+a^ℓ := add_le_add hUpper hLow
    _ = (1+(3*(b:ℝ)*(k:ℝ))*M)*a^ℓ := by push_cast; ring
    _ ≤ P*((k:ℝ)+1)^2*a^ℓ := mul_le_mul_of_nonneg_right hPcoef (pow_nonneg ha.le _)
    _ = P*(((k:ℝ)+1)^2*a^ℓ) := by ring
    _ ≤ P*(A₀*Real.exp (-ζ*(k:ℝ))) :=
      mul_le_mul_of_nonneg_left (hDecay k (by omega)) hP.le
    _ = _ := by rw [hExp,mul_assoc]

end GoldbachWeightedBoxRecovery


open Finset
open scoped BigOperators

namespace GoldbachForbiddenNeighborBlocks

/-- Two interior digits between fixed endpoints, with unequal consecutive digits. -/
def interiorPairs (D : Finset ℕ) (a c : ℕ) : Finset (ℕ × ℕ) :=
  (D.product D).filter fun uv => uv.1 ≠ a ∧ uv.2 ≠ uv.1 ∧ uv.2 ≠ c

private theorem card_le_card_erase_add_one (S : Finset ℕ) (d : ℕ) :
    S.card ≤ (S.erase d).card + 1 := by
  by_cases hd : d ∈ S
  · exact (Finset.card_erase_add_one hd).symm.le
  · rw [Finset.erase_eq_of_notMem hd]
    omega

/-- With three possible digits, every fixed pair of endpoints has at least two completions. -/
theorem interiorPairs_card_ge_two {D : Finset ℕ} (hD : 3 ≤ D.card) (a c : ℕ) :
    2 ≤ (interiorPairs D a c).card := by
  have hleft := card_le_card_erase_add_one D a
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.one_lt_card.mp (show 1 < (D.erase a).card by omega)
  have next (w : ℕ) : ∃ d ∈ D, d ≠ w ∧ d ≠ c := by
    have hw := card_le_card_erase_add_one D w
    have hc := card_le_card_erase_add_one (D.erase w) c
    obtain ⟨d, hd⟩ : ((D.erase w).erase c).Nonempty :=
      Finset.card_pos.mp (show 0 < ((D.erase w).erase c).card by omega)
    obtain ⟨hdc, hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨hdw, hdD⟩ := Finset.mem_erase.mp hd
    exact ⟨d, hdD, hdw, hdc⟩
  obtain ⟨u', hu', huu', hu'c⟩ := next u
  obtain ⟨v', hv', hvv', hv'c⟩ := next v
  have hU := Finset.mem_erase.mp hu
  have hV := Finset.mem_erase.mp hv
  have huPair : (u, u') ∈ interiorPairs D a c :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU.2, hu'⟩, hU.1, huu', hu'c⟩
  have hvPair : (v, v') ∈ interiorPairs D a c :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hV.2, hv'⟩, hV.1, hvv', hv'c⟩
  have hpair : (u, u') ≠ (v, v') := fun h => huv (congrArg Prod.fst h)
  exact (Finset.one_lt_card.mpr ⟨(u, u'), huPair, (v, v'), hvPair, hpair⟩)

/-- Read the pair of free digits as a single two-digit block. -/
def blockDigits (b : ℕ) (D : Finset ℕ) (a c : ℕ) : Finset ℕ :=
  (interiorPairs D a c).image fun uv => uv.1 + b * uv.2

private theorem pairCode_injOn {b : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range b)
    (a c : ℕ) :
    Set.InjOn (fun uv : ℕ × ℕ => uv.1 + b * uv.2) (interiorPairs D a c : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  have hx0 : x.1 < b := Finset.mem_range.mp
    (hD (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)
  have hy0 : y.1 < b := Finset.mem_range.mp
    (hD (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1)
  have hltX : x.1 + b * x.2 < b * (x.2 + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hltY : y.1 + b * y.2 < b * (y.2 + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have heq : x.1 + b * x.2 = y.1 + b * y.2 := hxy
  have hhigh : x.2 = y.2 := by
    by_contra hdiff
    rcases lt_or_gt_of_ne hdiff with hl | hl
    · have hmul : b * (x.2 + 1) ≤ b * y.2 :=
        Nat.mul_le_mul_left b (by omega)
      omega
    · have hmul : b * (y.2 + 1) ≤ b * x.2 :=
        Nat.mul_le_mul_left b (by omega)
      omega
  refine Prod.ext ?_ hhigh
  rw [hhigh] at heq
  omega

theorem blockDigits_card_ge_two {b : ℕ} {D : Finset ℕ} (hSub : D ⊆ Finset.range b)
    (hD : 3 ≤ D.card) (a c : ℕ) : 2 ≤ (blockDigits b D a c).card := by
  rw [blockDigits, Finset.card_image_of_injOn (pairCode_injOn hSub a c)]
  exact interiorPairs_card_ge_two hD a c

theorem blockDigits_subset {b : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range b) (a c : ℕ) :
    blockDigits b D a c ⊆ Finset.range (b ^ 2) := by
  intro d hd
  obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp huv).1
  have hub := Finset.mem_range.mp (hD hu)
  have hvb := Finset.mem_range.mp (hD hv)
  have hfirst : uv.1 + b * uv.2 < b * (uv.2 + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hlast : b * (uv.2 + 1) ≤ b * b := Nat.mul_le_mul_left b (by omega)
  exact Finset.mem_range.mpr (hfirst.trans_le (by simpa only [pow_two] using hlast))

/-- An unequal adjacent pair at the top of a padded word rules out two leading zeros. -/
theorem lower_of_adjacent_ne {b k n : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hAdjacent : ∀ i : ℕ, i + 1 < k →
      Nat.mod (n / b ^ i) b ≠ Nat.mod (n / b ^ (i + 1)) b) :
    b ^ (k - 2) ≤ n := by
  by_contra! hsmall
  have hindex : k - 2 + 1 < k := by omega
  have hpow : b ^ (k - 2) ≤ b ^ (k - 2 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hlo : n / b ^ (k - 2) = 0 := Nat.div_eq_of_lt hsmall
  have hhi : n / b ^ (k - 2 + 1) = 0 := Nat.div_eq_of_lt (hsmall.trans_le hpow)
  exact hAdjacent (k - 2) hindex (by simp only [hlo, hhi])

theorem half_lower_of_adjacent_ne {b k n : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k)
    (hAdjacent : ∀ i : ℕ, i + 1 < k →
      Nat.mod (n / b ^ i) b ≠ Nat.mod (n / b ^ (i + 1)) b) :
    b ^ (k / 2) ≤ n :=
  (Nat.pow_le_pow_right (by omega) (show k / 2 ≤ k - 2 by omega)).trans
    (lower_of_adjacent_ne hb (by omega) hAdjacent)

private def consCode (entry : Σ _ : ℕ, List ℕ) : List ℕ :=
  entry.1 :: entry.2

private theorem consCode_injective : Function.Injective consCode := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  change a :: u = b :: v at h
  obtain ⟨hab, huv⟩ := List.cons.inj h
  subst b
  subst v
  rfl

/-- Lower digits are recorded from high to low, starting immediately below the supplied digit. -/
def suffixWords (D : Finset ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | length + 1, next =>
      ((D.erase next).sigma fun d => suffixWords D length d).image consCode

/-- The same constraint as the suffix construction, viewed as a predicate on lists. -/
def backwardAllowed (D : Finset ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | next, d :: rest => d ∈ D ∧ d ≠ next ∧ backwardAllowed D d rest

theorem mem_suffixWords (D : Finset ℕ) (length next : ℕ) (word : List ℕ) :
    word ∈ suffixWords D length next ↔
      word.length = length ∧ backwardAllowed D next word := by
  induction length generalizing next word with
  | zero =>
    cases word <;> simp [suffixWords, backwardAllowed]
  | succ length ih =>
    cases word with
    | nil =>
      simp [suffixWords, consCode, backwardAllowed]
    | cons d rest =>
      simp only [suffixWords, Finset.mem_image, List.length_cons, Nat.succ.injEq,
        backwardAllowed]
      constructor
      · rintro ⟨⟨x,xs⟩, hmem, heq⟩
        change x :: xs = d :: rest at heq
        obtain ⟨hd,hrest⟩ := List.cons.inj heq
        subst x
        subst xs
        obtain ⟨herase,hsuffix⟩ := Finset.mem_sigma.mp hmem
        obtain ⟨hne,hdD⟩ := Finset.mem_erase.mp herase
        obtain ⟨hl,hallowed⟩ := (ih d rest).mp hsuffix
        exact ⟨hl,hdD,hne,hallowed⟩
      · rintro ⟨hl,hdD,hne,hallowed⟩
        exact ⟨⟨d,rest⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_erase.mpr ⟨hne,hdD⟩, (ih d rest).mpr ⟨hl,hallowed⟩⟩, rfl⟩

theorem suffixWords_card {D : Finset ℕ} (length next : ℕ) (hnext : next ∈ D) :
    (suffixWords D length next).card = (D.card - 1) ^ length := by
  induction length generalizing next with
  | zero => simp [suffixWords]
  | succ length ih =>
    rw [suffixWords, Finset.card_image_of_injective _ consCode_injective, Finset.card_sigma]
    have hSize : (D.erase next).card = D.card - 1 := by
      have h := Finset.card_erase_add_one hnext
      omega
    calc
      _ = ∑ _d ∈ D.erase next, (D.card - 1) ^ length :=
        Finset.sum_congr rfl (fun d hd => ih d (Finset.mem_erase.mp hd).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hSize, pow_succ, Nat.mul_comm]; rfl

/-- An unconstrained top digit followed by a backward suffix. -/
def allWords (D : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | length + 1 => (D.sigma fun d => suffixWords D length d).image consCode

theorem allWords_card_succ (D : Finset ℕ) (length : ℕ) :
    (allWords D (length + 1)).card = D.card * (D.card - 1) ^ length := by
  rw [allWords, Finset.card_image_of_injective _ consCode_injective, Finset.card_sigma]
  calc
    _ = ∑ _d ∈ D, (D.card - 1) ^ length :=
      Finset.sum_congr rfl (fun d hd => suffixWords_card length d hd)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

end GoldbachForbiddenNeighborBlocks

open Finset
open scoped BigOperators

namespace GoldbachForbiddenNeighborBlocks

private def triples (D : Finset ℕ) (a n : ℕ) :
    Finset (Σ _ : ℕ, (ℕ × ℕ) × List ℕ) :=
  D.sigma fun c => (interiorPairs D a c).product (suffixWords D n c)

private def unpackTriple (x : Σ _ : ℕ, (ℕ × ℕ) × List ℕ) : List ℕ :=
  x.2.1.1 :: x.2.1.2 :: x.1 :: x.2.2

private theorem unpackTriple_injective : Function.Injective unpackTriple := by
  rintro ⟨c,⟨⟨u,v⟩,tail⟩⟩ ⟨c',⟨⟨u',v'⟩,tail'⟩⟩ h
  change u :: v :: c :: tail = u' :: v' :: c' :: tail' at h
  simp only [List.cons.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  rfl

private theorem suffixWords_three (D : Finset ℕ) (n a : ℕ) :
    suffixWords D (n+3) a = (triples D a n).image unpackTriple := by
  ext word
  constructor
  · intro h
    obtain ⟨hlen,hok⟩ := (mem_suffixWords D (n+3) a word).mp h
    rcases word with _ | ⟨u, _ | ⟨v, _ | ⟨c,tail⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have htail : tail.length = n := by simp only [List.length_cons] at hlen; omega
      simp only [backwardAllowed] at hok
      obtain ⟨hu,hua,hv,hvu,hc,hcv,hrest⟩ := hok
      refine mem_image.mpr ⟨⟨c,(u,v),tail⟩,?_,rfl⟩
      apply mem_sigma.mpr
      refine ⟨hc,mem_product.mpr ⟨?_,(mem_suffixWords D n c tail).mpr ⟨htail,hrest⟩⟩⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hua,hvu,hcv.symm⟩
  · intro h
    obtain ⟨⟨c,⟨⟨u,v⟩,tail⟩⟩,hmem,rfl⟩ := mem_image.mp h
    obtain ⟨hc,ht⟩ := mem_sigma.mp hmem
    obtain ⟨hpair,htail⟩ := mem_product.mp ht
    obtain ⟨huv,hua,hvu,hvc⟩ := mem_filter.mp hpair
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hlen,hrest⟩ := (mem_suffixWords D n c tail).mp htail
    exact (mem_suffixWords D (n+3) a _).mpr
      ⟨by simp [unpackTriple,hlen,Nat.add_assoc],hu,hua,hv,hvu,hc,hvc.symm,hrest⟩

/-- After three steps the third digit is the next fixed separator. -/
theorem sum_suffixWords_three {M : Type*} [AddCommMonoid M]
    (D : Finset ℕ) (n a : ℕ) (f : List ℕ → M) :
    (∑ W ∈ suffixWords D (n+3) a, f W) =
      ∑ c ∈ D, ∑ uv ∈ interiorPairs D a c, ∑ tail ∈ suffixWords D n c,
        f (uv.1 :: uv.2 :: c :: tail) := by
  rw [suffixWords_three,Finset.sum_image (fun x _ y _ h => unpackTriple_injective h)]
  rw [triples,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ x ∈ (interiorPairs D a c) ×ˢ (suffixWords D n c), f (unpackTriple ⟨c,x⟩)) = _
  rw [Finset.sum_product] <;> rfl

/-- Evaluate a low-to-high digit word. -/
def listCode (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: W => a+b*listCode b W

noncomputable def suffixFourier (e : ℝ → ℂ) (b : ℕ) (D : Finset ℕ)
    (n a : ℕ) (t : ℝ) : ℂ :=
  ∑ W ∈ suffixWords D n a, e ((listCode b W:ℝ)*t)

theorem suffixFourier_three (e : ℝ → ℂ) (he : ∀ x y : ℝ, e (x+y) = e x*e y)
    (b : ℕ) (D : Finset ℕ) (n a : ℕ) (t : ℝ) :
    suffixFourier e b D (n+3) a t =
      ∑ c ∈ D, (e ((c:ℝ)*(b:ℝ)^2*t) *
        (∑ uv ∈ interiorPairs D a c, e (((uv.1:ℝ)+(b:ℝ)*(uv.2:ℝ))*t))) *
        suffixFourier e b D n c ((b:ℝ)^3*t) := by
  rw [suffixFourier,sum_suffixWords_three]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro uv _
  rw [suffixFourier,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tail _
  have hz : (listCode b (uv.1::uv.2::c::tail):ℝ)*t =
      ((c:ℝ)*(b:ℝ)^2*t + ((uv.1:ℝ)+(b:ℝ)*(uv.2:ℝ))*t) +
      (listCode b tail:ℝ)*((b:ℝ)^3*t) := by
    simp only [listCode,Nat.cast_add,Nat.cast_mul]
    ring
  rw [hz,he,he]

theorem pairFourier_blockDigits (e : ℝ → ℂ) {b : ℕ} {D : Finset ℕ}
    (hD : D ⊆ range b) (a c : ℕ) (t : ℝ) :
    (∑ uv ∈ interiorPairs D a c, e (((uv.1:ℝ)+(b:ℝ)*(uv.2:ℝ))*t)) =
      ∑ d ∈ blockDigits b D a c, e ((d:ℝ)*t) := by
  rw [blockDigits,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro uv _
    push_cast
    rfl
  · exact pairCode_injOn hD a c

private theorem sum_suffixWords_three_card (D : Finset ℕ) (n a : ℕ) :
    (∑ c ∈ D, (interiorPairs D a c).card*(suffixWords D n c).card) =
      (suffixWords D (n+3) a).card := by
  have h := sum_suffixWords_three D n a (fun _ => (1:ℕ))
  simpa [Finset.sum_const,nsmul_eq_mul] using h.symm

/-- The same pointwise product bound works for all choices of fixed separators. -/
noncomputable def neighborEnvelope (B : ℝ) (g : ℝ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ range r, g (B^i*t)

private theorem neighborEnvelope_succ (B : ℝ) (g : ℝ → ℝ) (r : ℕ) (t : ℝ) :
    neighborEnvelope B g (r+1) t = g t*neighborEnvelope B g r (B*t) := by
  unfold neighborEnvelope
  rw [prod_range_succ',pow_zero,one_mul,mul_comm (g t)]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_succ,mul_assoc]

theorem norm_suffixFourier_le_envelope
    (e : ℝ → ℂ) (he : ∀ x y : ℝ, e (x+y) = e x*e y) (he₁ : ∀ t, ‖e t‖ = 1)
    (b : ℕ) (D : Finset ℕ) (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hp : ∀ a ∈ D, ∀ c ∈ D, ∀ t : ℝ,
      ‖∑ uv ∈ interiorPairs D a c, e (((uv.1:ℝ)+(b:ℝ)*(uv.2:ℝ))*t)‖ ≤
        ((interiorPairs D a c).card:ℝ)*g t) :
    ∀ (r d a : ℕ) (t : ℝ), a ∈ D →
      ‖suffixFourier e b D (r*3+d) a t‖ ≤
        ((suffixWords D (r*3+d) a).card:ℝ)*neighborEnvelope ((b:ℝ)^3) g r t := by
  intro r
  induction r with
  | zero =>
    intro d a t _
    simp only [zero_mul,zero_add,neighborEnvelope,range_zero,prod_empty,mul_one,suffixFourier]
    exact (norm_sum_le _ _).trans (by simp [he₁])
  | succ r ih =>
    intro d a t ha
    have hn : (r+1)*3+d = (r*3+d)+3 := by omega
    rw [hn,suffixFourier_three e he,neighborEnvelope_succ]
    let n := r*3+d
    let B := (b:ℝ)^3
    let R := neighborEnvelope B g r (B*t)
    let K (c : ℕ) : ℂ :=
      ∑ uv ∈ interiorPairs D a c, e (((uv.1:ℝ)+(b:ℝ)*(uv.2:ℝ))*t)
    let f (c : ℕ) : ℂ := e ((c:ℝ)*(b:ℝ)^2*t) * K c * suffixFourier e b D n c (B*t)
    change ‖∑ c ∈ D, f c‖ ≤ ((suffixWords D (n+3) a).card:ℝ)*(g t*R)
    have hcSum : (∑ c ∈ D, ((interiorPairs D a c).card:ℝ)*((suffixWords D n c).card:ℝ)) =
        ((suffixWords D (n+3) a).card:ℝ) := by
      exact_mod_cast sum_suffixWords_three_card D n a
    calc
      _ ≤ ∑ c ∈ D, ‖f c‖ := norm_sum_le _ _
      _ ≤ ∑ c ∈ D, ((interiorPairs D a c).card:ℝ)*((suffixWords D n c).card:ℝ)*(g t*R) := by
        apply sum_le_sum
        intro c hc
        simp only [f,norm_mul,he₁,one_mul]
        calc
          _ ≤ (((interiorPairs D a c).card:ℝ)*g t) * (((suffixWords D n c).card:ℝ)*R) :=
            mul_le_mul (hp a ha c hc t) (ih d c (B*t) hc) (norm_nonneg _)
              (mul_nonneg (by positivity) (hg t))
          _ = _ := by ring
      _ = _ := by rw [← Finset.sum_mul,hcSum]

private theorem sum_allWords_succ {M : Type*} [AddCommMonoid M]
    (D : Finset ℕ) (n : ℕ) (f : List ℕ → M) :
    (∑ W ∈ allWords D (n+1), f W) =
      ∑ a ∈ D, ∑ W ∈ suffixWords D n a, f (a::W) := by
  rw [allWords,Finset.sum_image (fun x _ y _ h => consCode_injective h),Finset.sum_sigma]
  rfl

noncomputable def allFourier (e : ℝ → ℂ) (b : ℕ) (D : Finset ℕ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ W ∈ allWords D n, e ((listCode b W:ℝ)*t)

theorem allFourier_succ (e : ℝ → ℂ) (he : ∀ x y : ℝ, e (x+y) = e x*e y)
    (b : ℕ) (D : Finset ℕ) (n : ℕ) (t : ℝ) :
    allFourier e b D (n+1) t =
      ∑ a ∈ D, e ((a:ℝ)*t) * suffixFourier e b D n a ((b:ℝ)*t) := by
  rw [allFourier,sum_allWords_succ]
  apply sum_congr rfl
  intro a _
  rw [suffixFourier,Finset.mul_sum]
  apply sum_congr rfl
  intro W _
  have h : (listCode b (a::W):ℝ)*t = (a:ℝ)*t + (listCode b W:ℝ)*((b:ℝ)*t) := by
    simp only [listCode,Nat.cast_add,Nat.cast_mul]
    ring
  rw [h,he]

/-- The first digit is an anchor and contributes a unit-modulus factor. -/
theorem norm_allFourier_le_envelope
    (e : ℝ → ℂ) (he : ∀ x y : ℝ, e (x+y) = e x*e y) (he₁ : ∀ t, ‖e t‖ = 1)
    (b : ℕ) (D : Finset ℕ) (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hp : ∀ a ∈ D, ∀ c ∈ D, ∀ t : ℝ,
      ‖∑ uv ∈ interiorPairs D a c, e (((uv.1:ℝ)+(b:ℝ)*(uv.2:ℝ))*t)‖ ≤
        ((interiorPairs D a c).card:ℝ)*g t)
    (r d : ℕ) (t : ℝ) :
    ‖allFourier e b D (r*3+d+1) t‖ ≤
      ((allWords D (r*3+d+1)).card:ℝ)*neighborEnvelope ((b:ℝ)^3) g r ((b:ℝ)*t) := by
  rw [allFourier_succ e he]
  let n := r*3+d
  let R := neighborEnvelope ((b:ℝ)^3) g r ((b:ℝ)*t)
  have hCard : (∑ a ∈ D, ((suffixWords D n a).card:ℝ)) = ((allWords D (n+1)).card:ℝ) := by
    simpa [Finset.sum_const,nsmul_eq_mul] using
      (sum_allWords_succ D n (fun _ => (1:ℝ))).symm
  calc
    _ ≤ ∑ a ∈ D, ‖e ((a:ℝ)*t) * suffixFourier e b D n a ((b:ℝ)*t)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ D, ((suffixWords D n a).card:ℝ)*R := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul,he₁,one_mul]
      exact norm_suffixFourier_le_envelope e he he₁ b D g hg hp r d a ((b:ℝ)*t) ha
    _ = _ := by rw [← Finset.sum_mul,hCard]

end GoldbachForbiddenNeighborBlocks

open Finset

namespace GoldbachForbiddenNeighborBlocks

theorem listCode_append (b : ℕ) (lo hi : List ℕ) :
    listCode b (lo ++ hi) = listCode b lo + b^lo.length * listCode b hi := by
  induction lo with
  | nil => simp [listCode]
  | cons a lo ih =>
    simp only [List.cons_append,listCode,List.length_cons,ih,pow_succ]
    ring

theorem listCode_lt_pow {b : ℕ} (hb : 0 < b) (W : List ℕ)
    (hW : ∀ a ∈ W, a < b) :
    listCode b W < b^W.length := by
  induction W with
  | nil => simp [listCode]
  | cons a W ih =>
    have ha := hW a (List.mem_cons_self)
    have htail := ih (fun c hc => hW c (List.mem_cons_of_mem _ hc))
    simp only [listCode,List.length_cons,pow_succ']
    calc
      _ < b + b*listCode b W := Nat.add_lt_add_right ha _
      _ = b*(listCode b W+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ htail

private theorem listCode_cons_mod {b a : ℕ} (ha : a < b) (W : List ℕ) :
    Nat.mod (listCode b (a::W)) b = a := by
  change HMod.hMod (a+b*listCode b W) b = a
  simp [Nat.add_mod,Nat.mod_eq_of_lt ha]

private theorem listCode_cons_div {b a : ℕ} (hb : 0 < b) (ha : a < b) (W : List ℕ) :
    listCode b (a::W) / b = listCode b W := by
  simp [listCode,Nat.add_mul_div_left,hb,Nat.div_eq_of_lt ha]

/-- The quotient determines the entire upper word independently of the low completion. -/
theorem listCode_append_div {b : ℕ} (hb : 0 < b) (lo hi : List ℕ)
    (hlo : ∀ a ∈ lo, a < b) :
    listCode b (lo++hi) / b^lo.length = listCode b hi := by
  rw [listCode_append]
  have hpow : 0 < b^lo.length := pow_pos hb _
  simp [Nat.add_mul_div_left,hpow,Nat.div_eq_of_lt (listCode_lt_pow hb lo hlo)]

theorem listCode_getElem {b : ℕ} (hb : 0 < b) (W : List ℕ)
    (hW : ∀ a ∈ W, a < b) (i : ℕ) (hi : i < W.length) :
    Nat.mod (listCode b W / b^i) b = W[i] := by
  induction W generalizing i with
  | nil => simp at hi
  | cons a W ih =>
    have ha := hW a List.mem_cons_self
    have htail (c : ℕ) (hc : c ∈ W) : c < b := hW c (List.mem_cons_of_mem _ hc)
    cases i with
    | zero =>
      simpa only [pow_zero,Nat.div_one,List.getElem_cons_zero] using listCode_cons_mod ha W
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,listCode_cons_div hb ha]
      have hi' : i < W.length := by simp only [List.length_cons] at hi; omega
      simpa only [List.getElem_cons_succ] using ih htail i hi'

theorem listCode_injective_fixed_length {b : ℕ} (hb : 0 < b) {lo hi : List ℕ}
    (hLen : lo.length = hi.length) (hlo : ∀ a ∈ lo, a < b) (hhi : ∀ a ∈ hi, a < b)
    (h : listCode b lo = listCode b hi) : lo = hi := by
  induction lo generalizing hi with
  | nil =>
    cases hi with
    | nil => rfl
    | cons c hi => simp at hLen
  | cons a lo ih =>
    cases hi with
    | nil => simp at hLen
    | cons c hi =>
      have ha := hlo a List.mem_cons_self
      have hc := hhi c List.mem_cons_self
      have hd := congrArg (fun n => Nat.mod n b) h
      rw [listCode_cons_mod ha,listCode_cons_mod hc] at hd
      have hq := congrArg (fun n => n/b) h
      rw [listCode_cons_div hb ha,listCode_cons_div hb hc] at hq
      have he : lo = hi := ih (by simpa using hLen)
        (fun t ht => hlo t (List.mem_cons_of_mem _ ht))
        (fun t ht => hhi t (List.mem_cons_of_mem _ ht)) hq
      rw [hd,he]

private theorem backwardAllowed_iff_chain (D : Finset ℕ) (W : List ℕ) (c : ℕ) :
    backwardAllowed D c W ↔
      (∀ d ∈ W, d∈D) ∧ (c::W).IsChain (fun x y : ℕ => x ≠ y) := by
  induction W generalizing c with
  | nil => simp [backwardAllowed,List.isChain_singleton]
  | cons a W ih =>
    constructor
    · rintro ⟨ha,hac,hW⟩
      obtain ⟨hDigits,hChain⟩ := (ih a).mp hW
      refine ⟨?_,List.isChain_cons_cons.mpr ⟨hac.symm,hChain⟩⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ha
      · exact hDigits d hd
    · rintro ⟨hDigits,hChain⟩
      have he := List.isChain_cons_cons.mp hChain
      refine ⟨hDigits a List.mem_cons_self,he.1.symm,(ih a).mpr ⟨?_,he.2⟩⟩
      intro d hd
      exact hDigits d (List.mem_cons_of_mem _ hd)

theorem mem_allWords_iff_chain (D : Finset ℕ) (k : ℕ) (W : List ℕ) :
    W ∈ allWords D k ↔ W.length = k ∧ (∀ d ∈ W,d∈D) ∧
      W.IsChain (fun x y : ℕ => x ≠ y) := by
  cases k with
  | zero =>
    cases W <;> simp [allWords,List.isChain_nil]
  | succ k =>
    constructor
    · intro hW
      change W ∈ (D.sigma fun d => suffixWords D k d).image consCode at hW
      obtain ⟨⟨a,tail⟩,h,rfl⟩ := mem_image.mp hW
      obtain ⟨ha,h⟩ := mem_sigma.mp h
      obtain ⟨hl,h⟩ := (mem_suffixWords D k a tail).mp h
      obtain ⟨hd,hChain⟩ := (backwardAllowed_iff_chain D tail a).mp h
      refine ⟨by simp [consCode,hl],?_,hChain⟩
      intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | hm
      · exact ha
      · exact hd a' hm
    · rintro ⟨hLen,hDigits,hChain⟩
      cases W with
      | nil => simp at hLen
      | cons a tail =>
        have ha := hDigits a List.mem_cons_self
        have hTail : tail.length = k := by simpa using hLen
        have hAllowed := (backwardAllowed_iff_chain D tail a).mpr ⟨
          fun d hd => hDigits d (List.mem_cons_of_mem _ hd),hChain⟩
        exact mem_image.mpr
          ⟨⟨a,tail⟩,mem_sigma.mpr ⟨ha,(mem_suffixWords D k a tail).mpr ⟨hTail,hAllowed⟩⟩,rfl⟩

/-- The low word is read backward from the first fixed upper digit. -/
def lowCompletions (D : Finset ℕ) (ℓ c : ℕ) : Finset (List ℕ) :=
  (suffixWords D ℓ c).image List.reverse

theorem lowCompletions_card {D : Finset ℕ} (ℓ c : ℕ) (hc : c ∈ D) :
    (lowCompletions D ℓ c).card = (D.card-1)^ℓ := by
  rw [lowCompletions,Finset.card_image_of_injective _ List.reverse_injective]
  exact suffixWords_card ℓ c hc

theorem mem_lowCompletions (D : Finset ℕ) (ℓ c : ℕ) (W : List ℕ) :
    W ∈ lowCompletions D ℓ c ↔ W.length = ℓ ∧ (∀ d ∈ W,d∈D) ∧
      (W++[c]).IsChain (fun x y : ℕ => x ≠ y) := by
  have hImg : W ∈ lowCompletions D ℓ c ↔ W.reverse ∈ suffixWords D ℓ c := by
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      simpa using hv
    · intro h
      exact mem_image.mpr ⟨W.reverse,h,List.reverse_reverse _⟩
  have hReverse :
      (c::W.reverse).IsChain (fun x y : ℕ => x ≠ y) ↔
        (W++[c]).IsChain (fun x y : ℕ => x ≠ y) := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,ne_comm] using
      (List.isChain_reverse (R := fun x y : ℕ => x ≠ y) (l := W++[c]))
  rw [hImg,mem_suffixWords,backwardAllowed_iff_chain,List.length_reverse,hReverse]
  simp


end GoldbachForbiddenNeighborBlocks

open Finset MeasureTheory
open scoped BigOperators

namespace DigitalMirrorChord

noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_one : phase 1 = 1 := by
  simp [phase, Complex.ofReal_mul]

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_periodic : Function.Periodic phase 1 := by
  intro x
  rw [phase_add, phase_one, mul_one]

def chord (x : ℝ) : ℝ := ‖phase x - 1‖

theorem chord_continuous : Continuous chord := by
  unfold chord phase
  fun_prop

theorem chord_periodic : Function.Periodic chord 1 := by
  intro x
  unfold chord
  rw [phase_periodic x]

theorem chord_nonneg (x : ℝ) : 0 ≤ chord x := norm_nonneg _

@[simp] theorem chord_zero : chord 0 = 0 := by simp [chord]

theorem chord_le_two (x : ℝ) : chord x ≤ 2 := by
  unfold chord
  calc
    _ ≤ ‖phase x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num

theorem chord_sub_eq (x y : ℝ) : chord (x - y) = ‖phase x - phase y‖ := by
  unfold chord
  calc
    _ = ‖(phase (x - y) - 1) * phase y‖ := by rw [norm_mul, norm_phase, mul_one]
    _ = _ := by rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]

theorem chord_sub (x y : ℝ) : chord (x-y) ≤ chord x + chord y := by
  rw [chord_sub_eq]
  unfold chord
  calc
    _ = ‖(phase x - 1) + (1 - phase y)‖ := by congr 1; ring
    _ ≤ ‖phase x - 1‖ + ‖1 - phase y‖ := norm_add_le _ _
    _ = _ := by rw [norm_sub_rev 1 (phase y)]

theorem chord_add (x y : ℝ) : chord (x+y) ≤ chord x + chord y := by
  unfold chord
  rw [phase_add]
  calc
    _ = ‖(phase x - 1) * phase y + (phase y - 1)‖ := by congr 1; ring
    _ ≤ ‖(phase x - 1) * phase y‖ + ‖phase y - 1‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_phase, mul_one]

theorem chord_nat_mul (b : ℕ) (x : ℝ) : chord ((b : ℝ)*x) ≤ (b : ℝ)*chord x := by
  induction b with
  | zero => simp only [Nat.cast_zero, zero_mul, chord_zero, le_refl]
  | succ b ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact (chord_add ((b : ℝ)*x) x).trans (add_le_add ih le_rfl)

theorem chord_grid_pos {b j : ℕ} (hj : 0 < j) (hjb : j < b) :
    0 < chord ((j : ℝ) / (b : ℝ)) := by
  have hphase : phase ((j : ℝ) / (b : ℝ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (b : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  apply lt_of_le_of_ne (chord_nonneg _)
  intro hz
  have hone : phase ((j : ℝ) / (b : ℝ)) = 1 := by
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp hz.symm
  rw [hphase] at hone
  have hdvd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega : b ≠ 0)).mp hone
  exact (not_le_of_gt hjb) (Nat.le_of_dvd hj hdvd)

theorem int_mul_integral (g : ℝ → ℝ) (hg : Continuous g)
    (hperiod : Function.Periodic g 1) (m : ℕ) (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, g ((m : ℝ) * t)) = ∫ t in (0 : ℝ)..1, g t := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := hperiod.intervalIntegral_add_zsmul_eq (m : ℤ) (0 : ℝ)
    (fun a b => hg.intervalIntegrable a b)
  have hscaled : (∫ t in (0 : ℝ)..(m : ℝ), g t) =
      (m : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] using h
  rw [intervalIntegral.integral_comp_mul_left g hmR, mul_zero, mul_one, hscaled,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hmR, one_mul]

def digitAverage (D : Finset ℕ) (t : ℝ) : ℂ :=
  (∑ d ∈ D, phase ((d : ℝ)*t)) / (D.card : ℂ)

theorem digit_average_decay (D : Finset ℕ) {d0 d1 : ℕ}
    (h0 : d0 ∈ D) (h1 : d1 ∈ D) (hne : d0 ≠ d1) (t : ℝ) :
    ‖digitAverage D t‖ ≤ Real.exp (-(chord (((d1 : ℝ)-(d0 : ℝ))*t)^2 / (4*(D.card : ℝ)))) := by
  let P : ℕ → ℂ := fun d => phase ((d : ℝ)*t)
  let R := (D.erase d0).erase d1
  let h : ℝ := chord (((d1 : ℝ)-(d0 : ℝ))*t)
  let v : ℝ := ‖P d1 + P d0‖
  have h1' : d1 ∈ D.erase d0 := mem_erase.mpr ⟨hne.symm, h1⟩
  have hcard : R.card+2=D.card := by
    have ha := card_erase_add_one h0
    have hb := card_erase_add_one h1'
    dsimp only [R]
    omega
  have hcard' : (R.card : ℝ) + 2 = (D.card : ℝ) := by exact_mod_cast hcard
  have hD : 0 < (D.card : ℝ) := by exact_mod_cast (card_pos.mpr ⟨d0,h0⟩)
  have hchord : chord (((d1 : ℝ)-(d0 : ℝ))*t) = ‖P d1-P d0‖ := by
    rw [sub_mul, chord_sub_eq]
  have hpar := parallelogram_law_with_norm ℂ (P d1) (P d0)
  have hsq : v^2+h^2=4 := by
    simpa only [v,h,hchord,P,norm_phase,one_pow,one_add_one_eq_two,show (2:ℝ)*2=4 by norm_num] using hpar
  have hv : v ≤ 2-h^2/4 := by nlinarith only [hsq,sq_nonneg (2-v)]
  have hsumeq : (∑ d ∈ D, P d) = (P d1 + P d0) + ∑ d ∈ R, P d := by
    rw [← sum_erase_add D P h0, ← sum_erase_add (D.erase d0) P h1']
    dsimp only [R]
    abel
  have hR : ‖∑ d ∈ R, P d‖ ≤ (R.card : ℝ) := by
    calc
      _ ≤ ∑ d ∈ R, ‖P d‖ := norm_sum_le _ _
      _ = _ := by simp [P]
  have hs : ‖∑ d ∈ D, P d‖ ≤ (D.card : ℝ) - h^2/4 := by
    rw [hsumeq]
    exact (norm_add_le _ _).trans (by dsimp only [v] at hv; linarith only [hv,hR,hcard'])
  have hnormCard : ‖(D.card : ℂ)‖ = (D.card : ℝ) := by simp
  unfold digitAverage
  change ‖(∑ d ∈ D, P d) / (D.card : ℂ)‖ ≤ Real.exp (-(h^2/(4*(D.card : ℝ))))
  rw [norm_div, hnormCard]
  calc
    _ ≤ ((D.card : ℝ) - h^2/4)/(D.card : ℝ) := div_le_div_of_nonneg_right hs hD.le
    _ = 1-(h^2/(4*(D.card : ℝ))) := by field_simp [hD.ne']
    _ ≤ _ := by
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(h^2/(4*(D.card : ℝ))))

theorem grid_partition (b : ℕ) (hb : 0 < b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..(1/(b : ℝ)), ∑ j ∈ range b, g (t + (j : ℝ)/b)) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hint (j : ℕ) : IntervalIntegrable (fun t : ℝ => g (t+(j : ℝ)/b))
      volume 0 (1/(b : ℝ)) :=
    (hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  have hsingle (j : ℕ) :
      (∫ t in (0 : ℝ)..(1/(b : ℝ)), g (t+(j : ℝ)/b)) =
        ∫ t in (j : ℝ)/b..(((j+1 : ℕ) : ℝ)/b), g t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    congr 1
    push_cast
    rw [add_div, add_comm]
  simp_rw [hsingle]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hg.intervalIntegrable _ _)]
  simp [hb0]

/-- Integrating the next radial factor reduces to a single complete base grid. -/
theorem grid_integral_step (b : ℕ) (hb : 0 < b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfper : Function.Periodic f 1)
    (hf0 : ∀ t, 0 ≤ f t) {a : ℝ}
    (hgrid : ∀ t, ∑ j ∈ range b, g (t+(j : ℝ)/b) ≤ (b : ℝ)*a) :
    (∫ t in (0 : ℝ)..1, g t * f ((b : ℝ)*t)) ≤
      a * ∫ t in (0 : ℝ)..1, f t := by
  let H : ℝ → ℝ := fun t => g t * f ((b : ℝ)*t)
  have hH : Continuous H := hg.mul (hf.comp (continuous_const.mul continuous_id))
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast hb
  have hnon : (0 : ℝ) ≤ 1/b := one_div_nonneg.mpr hbpos.le
  have hscale : (b : ℝ)*(1/b)=1 := by field_simp [hbpos.ne']
  have hfscale : Continuous (fun t => f ((b : ℝ)*t)) :=
    hf.comp (continuous_const.mul continuous_id)
  have hpoint (t : ℝ) :
      (∑ j ∈ range b, H (t+(j : ℝ)/b)) ≤ (b : ℝ)*a*f ((b : ℝ)*t) := by
    have hper (j : ℕ) : f ((b : ℝ)*(t+(j : ℝ)/b)) = f ((b : ℝ)*t) := by
      have he : (b : ℝ)*(t+(j : ℝ)/b) = (b : ℝ)*t + (j : ℝ)*1 := by
        field_simp [hbpos.ne']
      rw [he]
      exact hfper.nat_mul j ((b : ℝ)*t)
    simp only [H, hper, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hgrid t) (hf0 _)
  calc
    _ = ∫ t in (0 : ℝ)..(1/(b : ℝ)), ∑ j ∈ range b, H (t+(j : ℝ)/b) :=
      (grid_partition b hb hH).symm
    _ ≤ ∫ t in (0 : ℝ)..(1/(b : ℝ)), (b : ℝ)*a*f ((b : ℝ)*t) := by
      have hleft : Continuous (fun t : ℝ => ∑ j ∈ range b, H (t+(j : ℝ)/b)) :=
        continuous_finsetSum _ (fun _ _ => hH.comp (continuous_id.add continuous_const))
      apply intervalIntegral.integral_mono_on hnon (hleft.intervalIntegrable _ _)
        ((continuous_const.mul hfscale).intervalIntegrable _ _)
      intro t _
      exact hpoint t
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left f hbpos.ne', mul_zero,hscale,smul_eq_mul]
      field_simp [hbpos.ne']

theorem chord_neg (t : ℝ) : chord (-t) = chord t := by
  rw [← zero_sub t, chord_sub_eq, phase_zero, norm_sub_rev, chord]

theorem exists_grid_chord_gap {b : ℕ} (hb : 2 ≤ b) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ t : ℝ, ∀ i < b, ∀ j < b, i ≠ j →
      gap ≤ chord ((t+(i : ℝ)/b) - (t+(j : ℝ)/b)) := by
  let I := Ico 1 b
  let f (j : ℕ) := chord ((j : ℝ)/b)
  have hI : I.Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  let gap := I.inf' hI f
  have hpos : 0 < gap := by
    refine (Finset.lt_inf'_iff (f := f) hI).mpr ?_
    intro j hj
    have hj' := mem_Ico.mp hj
    exact chord_grid_pos (by omega) hj'.2
  refine ⟨gap, hpos, ?_⟩
  intro t i hi j hj hne
  have hordered (p q : ℕ) (hpq : q < p) (hp : p < b) :
      gap ≤ chord ((t+(p : ℝ)/b) - (t+(q : ℝ)/b)) := by
    have hmem : p-q ∈ I := mem_Ico.mpr ⟨by omega,by omega⟩
    have h := Finset.inf'_le f hmem
    change gap ≤ f (p-q) at h
    have he : ((p-q : ℕ) : ℝ)/b = (t+(p : ℝ)/b) - (t+(q : ℝ)/b) := by
      rw [Nat.cast_sub hpq.le]
      ring
    simpa only [f,he] using h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : (t+(i : ℝ)/b) - (t+(j : ℝ)/b) =
        -((t+(j : ℝ)/b) - (t+(i : ℝ)/b)) := by ring
    rw [hs,chord_neg]
    exact hordered j i hlt hj
  · exact hordered i j hgt hi

theorem exists_grid_exp_gap {b : ℕ} (hb : 2 ≤ b) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ a : ℝ, 0 < a → ∀ t : ℝ,
      (∑ j ∈ range b, Real.exp (-a*chord (t+(j : ℝ)/b)^2)) ≤
        1+((b : ℝ)-1)*Real.exp (-a*(gap/2)^2) := by
  classical
  obtain ⟨gap,hgap,hsep⟩ := exists_grid_chord_gap hb
  refine ⟨gap,hgap,?_⟩
  intro a ha t
  let z := Real.exp (-a*(gap/2)^2)
  let c (j : ℕ) := chord (t+(j : ℝ)/b)
  let g (j : ℕ) := Real.exp (-a*c j^2)
  have hZOne : z ≤ 1 := Real.exp_le_one_iff.mpr
    (show -a*(gap/2)^2 ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
  have hOne (j : ℕ) : g j ≤ 1 := Real.exp_le_one_iff.mpr
    (show -a*c j^2 ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
  have hFar (j : ℕ) (hj : gap/2 ≤ c j) : g j ≤ z := by
    apply Real.exp_le_exp.mpr
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ gap/2) hj 2
    have hh := mul_le_mul_of_nonneg_left hp ha.le
    linarith only [hh]
  change (∑ j ∈ range b, g j) ≤ 1+((b : ℝ)-1)*z
  by_cases hNear : ∃ i ∈ range b, c i < gap/2
  · obtain ⟨i,hi,hci⟩ := hNear
    let R := (range b).erase i
    have hcard : (R.card : ℝ)+1 = (b : ℝ) := by
      have hh : R.card+1=b := by simpa only [R,card_range] using card_erase_add_one hi
      exact_mod_cast hh
    have hf (j : ℕ) (hj : j ∈ R) : g j ≤ z := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have hs := hsep t j (mem_range.mp hj') i (mem_range.mp hi) hne
      have ht := chord_sub (t+(j : ℝ)/b) (t+(i : ℝ)/b)
      have hp : gap ≤ c j + c i := hs.trans ht
      exact hFar j (by linarith only [hp,hci])
    rw [← sum_erase_add (range b) g hi]
    change (∑ j ∈ R, g j)+g i ≤ _
    calc
      _ ≤ (∑ _j ∈ R, z)+1 := add_le_add (sum_le_sum hf) (hOne i)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul]
        have he : (R.card : ℝ) = (b : ℝ)-1 := by linarith
        rw [he]
        ring
  · push Not at hNear
    calc
      _ ≤ ∑ _j ∈ range b, z := sum_le_sum (fun j hj => hFar j (hNear j hj))
      _ = (b : ℝ)*z := by simp [nsmul_eq_mul]
      _ ≤ _ := by linarith only [hZOne]

end

end DigitalMirrorChord


open Finset MeasureTheory
open scoped BigOperators

namespace DigitalMirrorChord

noncomputable section

def radialProduct (b : ℕ) (g : ℝ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ range r, g ((b : ℝ)^i*t)

theorem radialProduct_succ_last (b : ℕ) (g : ℝ → ℝ) (r : ℕ) (t : ℝ) :
    radialProduct b g (r+1) t = radialProduct b g r t*g ((b : ℝ)^r*t) := by
  unfold radialProduct
  rw [prod_range_succ]

theorem radialProduct_succ_first (b : ℕ) (g : ℝ → ℝ) (r : ℕ) (t : ℝ) :
    radialProduct b g (r+1) t = g t*radialProduct b g r ((b : ℝ)*t) := by
  unfold radialProduct
  rw [prod_range_succ',pow_zero,one_mul,mul_comm (g t)]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_succ,mul_assoc]

theorem radialProduct_continuous (b r : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (radialProduct b g r) := by
  unfold radialProduct
  exact continuous_finsetProd _ (fun _ _ => hg.comp (continuous_const.mul continuous_id))

theorem radialProduct_periodic (b r : ℕ) {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    Function.Periodic (radialProduct b g r) 1 := by
  intro t
  unfold radialProduct
  apply prod_congr rfl
  intro i _
  simpa only [mul_add,mul_one,Nat.cast_pow] using hg.nat_mul (b^i) ((b : ℝ)^i*t)

theorem radialProduct_unit (b r : ℕ) {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (t : ℝ) : 0 ≤ radialProduct b g r t ∧ radialProduct b g r t ≤ 1 := by
  induction r with
  | zero => simp [radialProduct]
  | succ r ih =>
    rw [radialProduct_succ_last]
    refine ⟨mul_nonneg ih.1 (hg _).1,?_⟩
    exact (mul_le_of_le_one_right ih.1 (hg _).2).trans ih.2

theorem radialProduct_integral_le {b : ℕ} (hb : 0 < b) (r : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g 1)
    (hunit : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {α : ℝ} (hα : 0 ≤ α)
    (hgrid : ∀ t, ∑ j ∈ range b, g (t+(j : ℝ)/b) ≤ (b : ℝ)*α) :
    (∫ t in (0 : ℝ)..1, radialProduct b g r t) ≤ α^r := by
  induction r with
  | zero => simp [radialProduct]
  | succ r ih =>
    simp only [radialProduct_succ_first]
    calc
      _ ≤ α * ∫ t in (0 : ℝ)..1, radialProduct b g r t :=
        grid_integral_step b hb (radialProduct_continuous b r hg) hg
          (radialProduct_periodic b r hper) (fun t => (radialProduct_unit b r hunit t).1) hgrid
      _ ≤ α*α^r := mul_le_mul_of_nonneg_left ih hα
      _ = α^(r+1) := by rw [pow_succ,mul_comm]

def chordEnvelope (a t : ℝ) : ℝ := Real.exp (-a*chord t^2)

theorem chordEnvelope_continuous (a : ℝ) : Continuous (chordEnvelope a) := by
  unfold chordEnvelope
  exact Real.continuous_exp.comp (continuous_const.mul (chord_continuous.pow 2))

theorem chordEnvelope_periodic (a : ℝ) : Function.Periodic (chordEnvelope a) 1 := by
  intro t
  simp only [chordEnvelope,chord_periodic t]

theorem chordEnvelope_unit {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    0 ≤ chordEnvelope a t ∧ chordEnvelope a t ≤ 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))⟩


end

end DigitalMirrorChord

open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace GoldbachDigitalMovingAlphabet

open DigitalMirrorChord

private def dilation (b : ℕ) : ℕ := (b - 1).factorial

private noncomputable def envelopeRate (b : ℕ) : ℝ :=
  1 / (4 * (b : ℝ) * (dilation b : ℝ)^2)

private theorem dilation_pos (b : ℕ) : 0 < dilation b := Nat.factorial_pos _

private theorem envelopeRate_pos {b : ℕ} (hb : 2 ≤ b) : 0 < envelopeRate b := by
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hL0 : 0 < (dilation b : ℝ) := by exact_mod_cast dilation_pos b
  dsimp only [envelopeRate]
  positivity

/-- All allowed coordinate alphabets share a single chord envelope after a fixed integer dilation. -/
private theorem digit_envelope {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hSub : D ⊆ range b) (hD : 2 ≤ D.card) (t : ℝ) :
    ‖digitAverage D t‖ ≤ chordEnvelope (envelopeRate b) ((dilation b : ℝ) * t) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have hpair : ∃ d0 ∈ D, ∃ d1 ∈ D, d0 < d1 := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x,hx,y,hy,h⟩
    · exact ⟨y,hy,x,hx,h⟩
  obtain ⟨d0,hd0,d1,hd1,h01⟩ := hpair
  let d := d1-d0
  let L := dilation b
  have hdpos : 0 < d := Nat.sub_pos_of_lt h01
  have hdle : d ≤ b - 1 := by
    have hd1b := mem_range.mp (hSub hd1)
    dsimp only [d]
    omega
  obtain ⟨m,hm⟩ := Nat.dvd_factorial hdpos hdle
  change L = d*m at hm
  have hmL : m ≤ L := by
    have h := Nat.mul_le_mul_right m (show 1 ≤ d by omega)
    simpa only [one_mul,← hm] using h
  have hLR : 0 < (L : ℝ) := by exact_mod_cast dilation_pos b
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hDR : 0 < (D.card : ℝ) := by exact_mod_cast (show 0 < D.card by omega)
  have hDb : (D.card : ℝ) ≤ b := by
    exact_mod_cast (card_le_card hSub).trans_eq (card_range b)
  have hArg : (L : ℝ)*t = (m : ℝ)*((d : ℝ)*t) := by
    rw [hm,Nat.cast_mul]
    ring
  have hChord : chord ((L : ℝ)*t) ≤ (L : ℝ)*chord ((d : ℝ)*t) := by
    rw [hArg]
    refine (chord_nat_mul m _).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmL) (chord_nonneg _)
  have hSq : chord ((L : ℝ)*t)^2 ≤ (L : ℝ)^2*chord ((d : ℝ)*t)^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (chord_nonneg _) hChord 2
  have hRatio :
      chord ((L : ℝ)*t)^2 / (4*(b : ℝ)*(L : ℝ)^2) ≤
        chord ((d : ℝ)*t)^2 / (4*(D.card : ℝ)) := by
    calc
      _ ≤ ((L : ℝ)^2*chord ((d : ℝ)*t)^2) / (4*(b : ℝ)*(L : ℝ)^2) :=
        div_le_div_of_nonneg_right hSq (by positivity)
      _ = chord ((d : ℝ)*t)^2 / (4*(b : ℝ)) := by
        field_simp [hLR.ne',hbR.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hDb (by norm_num))
  have hdec := digit_average_decay D hd0 hd1 h01.ne t
  have hCast : (d : ℝ) = (d1 : ℝ) - (d0 : ℝ) := Nat.cast_sub h01.le
  rw [← hCast] at hdec
  refine hdec.trans (Real.exp_le_exp.mpr ?_)
  change -(chord ((d : ℝ)*t)^2 / (4*(D.card : ℝ))) ≤
    -(1/(4*(b : ℝ)*(L : ℝ)^2))*chord ((L : ℝ)*t)^2
  rw [neg_mul,one_div,mul_comm (_⁻¹),← div_eq_mul_inv]
  exact neg_le_neg hRatio

/-- A high even moment at the full base-box scale, uniformly over coordinate alphabets. -/
theorem highMoment {b : ℕ} (hb : 2 ≤ b) :
    ∃ s : ℕ, 0 < s ∧ ∀ (k : ℕ) (D : ℕ → Finset ℕ),
      (∀ i < k, D i ⊆ range b ∧ 2 ≤ (D i).card) →
      (∫ t in (0 : ℝ)..1,
        ‖∏ i ∈ range k, digitAverage (D i) ((b : ℝ)^i*t)‖^(2*s))
          ≤ ((b : ℝ)^k)^(-39/40 : ℝ) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  let c := envelopeRate b
  let L := dilation b
  have hc : 0 < c := envelopeRate_pos hb
  have hL : 0 < L := dilation_pos b
  obtain ⟨gap,hgap,hGrid⟩ := exists_grid_exp_gap hb
  let z := Real.exp (-(2*c)*(gap/2)^2)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith only [hc]) (by positivity)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1
  have hq : 0 < ((b : ℝ)^(1/40 : ℝ)-1)/((b : ℝ)-1) :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow hb1 (by norm_num))) (sub_pos.mpr hb1)
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hq))
  let s := max 1 s₀
  have hs : 0 < s := by dsimp only [s]; omega
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hS := (hs₀ s (le_max_right _ _)).le
  let a := (2*(s : ℝ))*c
  let β := (b : ℝ)^(-39/40 : ℝ)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hβ : 0 ≤ β := Real.rpow_nonneg hb0.le _
  have hβGrid :
      1+((b : ℝ)-1)*Real.exp (-a*(gap/2)^2) ≤ (b : ℝ)*β := by
    have ze : Real.exp (-a*(gap/2)^2) = z^s := by
      dsimp only [a,z]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [ze]
    have be : (b : ℝ)*β = (b : ℝ)^(1/40 : ℝ) := by
      dsimp only [β]
      calc
        _ = (b : ℝ)^(1 : ℝ)*(b : ℝ)^(-39/40 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hb0]; norm_num
    rw [be]
    have h := (le_div_iff₀ (sub_pos.mpr hb1)).mp hS
    linarith only [h]
  refine ⟨s,hs,?_⟩
  intro k D hD
  let F (t : ℝ) := ∏ i ∈ range k, digitAverage (D i) ((b : ℝ)^i*t)
  let g := chordEnvelope a
  have hgc : Continuous g := chordEnvelope_continuous _
  have hgp : Function.Periodic g 1 := chordEnvelope_periodic _
  have hgood : (∫ t in (0 : ℝ)..1, radialProduct b g k t) ≤ β^k := by
    refine radialProduct_integral_le (show 0 < b by omega) k hgc hgp
      (chordEnvelope_unit ha.le) hβ ?_
    intro t
    exact (hGrid a ha t).trans hβGrid
  have hF : Continuous F := by
    dsimp only [F,digitAverage,phase]
    fun_prop
  have hR : Continuous (fun t : ℝ => radialProduct b g k ((L : ℝ)*t)) :=
    (radialProduct_continuous b k hgc).comp (continuous_const.mul continuous_id)
  have hpoint (t : ℝ) : ‖F t‖^(2*s) ≤ radialProduct b g k ((L : ℝ)*t) := by
    change ‖∏ i ∈ range k, digitAverage (D i) ((b : ℝ)^i*t)‖^(2*s) ≤
      radialProduct b g k ((L : ℝ)*t)
    rw [norm_prod,← Finset.prod_pow,radialProduct]
    refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) ?_
    intro i hi
    have hDi := hD i (mem_range.mp hi)
    have hiEnv := digit_envelope hb hDi.1 hDi.2 ((b : ℝ)^i*t)
    refine (pow_le_pow_left₀ (norm_nonneg _) hiEnv (2*s)).trans_eq ?_
    dsimp only [g,chordEnvelope]
    rw [← Real.exp_nat_mul]
    have prearg : (dilation b : ℝ) * ((b : ℝ)^i*t) = (b : ℝ)^i*((L : ℝ)*t) := by
      dsimp only [L]
      ring
    rw [prearg]
    push_cast
    congr 1
    dsimp only [a,c]
    ring
  change (∫ t in (0 : ℝ)..1, ‖F t‖^(2*s)) ≤ _
  refine (intervalIntegral.integral_mono_on (by norm_num)
    ((hF.norm.pow _).intervalIntegrable _ _) (hR.intervalIntegrable _ _) (fun t _ => hpoint t)).trans ?_
  rw [int_mul_integral (radialProduct b g k) (radialProduct_continuous b k hgc)
    (radialProduct_periodic b k hgp) L hL]
  refine hgood.trans_eq ?_
  dsimp only [β]
  rw [← Real.rpow_mul_natCast hb0.le,← Real.rpow_natCast_mul hb0.le,mul_comm (-39/40 : ℝ)]

end GoldbachDigitalMovingAlphabet

open Finset Filter MeasureTheory GoldbachForbiddenNeighborBlocks
open scoped BigOperators Topology

namespace GoldbachDigitalMovingAlphabet

open DigitalMirrorChord

/-- A stationary chord envelope has moments arbitrarily close to the inverse base scale. -/
theorem commonEnvelopeMoment {B : ℕ} (hB : 2 ≤ B) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ r m : ℕ, 0 < m →
      (∫ t in (0:ℝ)..1,
        (radialProduct B (chordEnvelope c) r ((m:ℝ)*t))^(2*s))
        ≤ ((B:ℝ)^r)^(-1+ε) := by
  have hB1 : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0:ℝ) < B := zero_lt_one.trans hB1
  obtain ⟨gap,hgap,hGrid⟩ := exists_grid_exp_gap hB
  let z := Real.exp (-(2*c)*(gap/2)^2)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith only [hc]) (by positivity)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1
  have hq : 0 < ((B:ℝ)^ε-1)/((B:ℝ)-1) :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow hB1 hε)) (sub_pos.mpr hB1)
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hq))
  let s := max 1 s₀
  have hs : 0 < s := by dsimp [s]; omega
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hSmall := (hs₀ s (le_max_right _ _)).le
  let a := (2*(s:ℝ))*c
  let β := (B:ℝ)^(-1+ε)
  have ha : 0 < a := by dsimp [a]; positivity
  have hβ : 0 ≤ β := Real.rpow_nonneg hB0.le _
  have hGrid' : 1+((B:ℝ)-1)*Real.exp (-a*(gap/2)^2) ≤ (B:ℝ)*β := by
    have hExp : Real.exp (-a*(gap/2)^2) = z^s := by
      dsimp only [a,z]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hPow : (B:ℝ)*β = (B:ℝ)^ε := by
      dsimp only [β]
      calc
        _ = (B:ℝ)^(1:ℝ)*(B:ℝ)^(-1+ε) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hB0]; congr 1 <;> ring
    rw [hExp,hPow]
    have h := (le_div_iff₀ (sub_pos.mpr hB1)).mp hSmall
    linarith only [h]
  refine ⟨s,hs,?_⟩
  intro r m hm
  let g := chordEnvelope a
  have hgC : Continuous g := chordEnvelope_continuous _
  have hgP : Function.Periodic g 1 := chordEnvelope_periodic _
  have hp (t : ℝ) :
      (radialProduct B (chordEnvelope c) r ((m:ℝ)*t))^(2*s) =
        radialProduct B g r ((m:ℝ)*t) := by
    unfold radialProduct
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [g,chordEnvelope]
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    dsimp only [a]
    ring
  simp_rw [hp]
  rw [int_mul_integral (radialProduct B g r) (radialProduct_continuous B r hgC)
    (radialProduct_periodic B r hgP) m hm]
  have hBound : (∫ t in (0:ℝ)..1, radialProduct B g r t) ≤ β^r := by
    refine radialProduct_integral_le (show 0 < B by omega) r hgC hgP
      (chordEnvelope_unit ha.le) hβ ?_
    intro t
    exact (hGrid a ha t).trans hGrid'
  refine hBound.trans_eq ?_
  dsimp only [β]
  rw [← Real.rpow_mul_natCast hB0.le,← Real.rpow_natCast_mul hB0.le,mul_comm (-1+ε)]

/-- The stronger block exponent compensates for at most three unused positions. -/
theorem neighborWordMoment {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : D ⊆ range b) (hD₃ : 3 ≤ D.card) :
    ∃ s : ℕ, 0 < s ∧ ∀ k : ℕ, 237 ≤ k →
      (∫ t in (0:ℝ)..1,
        ‖allFourier phase b D k t / ((allWords D k).card:ℂ)‖^(2*s))
        ≤ ((b:ℝ)^k)^(-39/40:ℝ) := by
  let B := b^3
  have hB : 2 ≤ B := hb.trans (by
    dsimp [B]
    simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ 3 by decide))
  let c := envelopeRate B
  let L := dilation B
  let g (t : ℝ) := chordEnvelope c ((L:ℝ)*t)
  have hc : 0 < c := envelopeRate_pos hB
  have hL : 0 < L := dilation_pos B
  have hg : ∀ t, 0 ≤ g t := fun t => (Real.exp_pos _).le
  have hPhase (t : ℝ) : ‖phase t‖ = 1 := by
    unfold phase
    exact Complex.norm_exp_ofReal_mul_I _
  have hPair (a : ℕ) (_ha : a ∈ D) (d : ℕ) (_hd : d ∈ D) (t : ℝ) :
      ‖∑ uv ∈ interiorPairs D a d, phase (((uv.1:ℝ)+(b:ℝ)*(uv.2:ℝ))*t)‖ ≤
        ((interiorPairs D a d).card:ℝ)*g t := by
    let S := blockDigits b D a d
    have hS₂ : 2 ≤ S.card := blockDigits_card_ge_two hD hD₃ a d
    have hSpos : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    have hSB : S ⊆ range B := (blockDigits_subset hD a d).trans (range_mono
      (Nat.pow_le_pow_right (show 0 < b by omega) (show 2 ≤ 3 by decide)))
    have hCard : S.card = (interiorPairs D a d).card := by
      dsimp only [S,blockDigits]
      exact Finset.card_image_of_injOn (pairCode_injOn hD a d)
    have h := digit_envelope hB hSB hS₂ t
    change ‖digitAverage S t‖ ≤ g t at h
    rw [digitAverage,norm_div,Complex.norm_natCast] at h
    rw [pairFourier_blockDigits phase hD a d t,← hCard,mul_comm]
    exact (div_le_iff₀ hSpos).mp h
  obtain ⟨s,hs,hMoment⟩ := commonEnvelopeMoment hB hc (by norm_num : (0:ℝ)<1/80)
  refine ⟨s,hs,?_⟩
  intro k hk
  let r := (k-1)/3
  let d := Nat.mod (k-1) 3
  have hDiv : 3*((k-1)/3)+Nat.mod (k-1) 3 = k-1 := Nat.div_add_mod (k-1) 3
  have hSize : r*3+d+1 = k := by
    dsimp only [r,d]
    rw [Nat.mul_comm ((k-1)/3) 3,hDiv]
    omega
  have hWidth : k ≤ 3*r+3 := by dsimp [r]; omega
  have hCard0 : 0 < (allWords D k).card := by
    rw [← hSize,allWords_card_succ]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hCardR : (0:ℝ) < (allWords D k).card := by exact_mod_cast hCard0
  let m := L*b
  have hm : 0 < m := Nat.mul_pos hL (by omega)
  have hEnvelope (t : ℝ) :
      neighborEnvelope ((b:ℝ)^3) g r ((b:ℝ)*t) =
        radialProduct B (chordEnvelope c) r ((m:ℝ)*t) := by
    unfold neighborEnvelope radialProduct
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [g,B,m]
    push_cast
    congr 1
    ring
  have hNorm (t : ℝ) :
      ‖allFourier phase b D k t / ((allWords D k).card:ℂ)‖ ≤
        radialProduct B (chordEnvelope c) r ((m:ℝ)*t) := by
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hCardR).2
    have h := norm_allFourier_le_envelope phase DigitalMirrorChord.phase_add hPhase b D g hg hPair r d t
    rw [hSize,hEnvelope,mul_comm] at h
    exact h
  let F (t : ℝ) := allFourier phase b D k t / ((allWords D k).card:ℂ)
  let R (t : ℝ) := radialProduct B (chordEnvelope c) r ((m:ℝ)*t)
  have hF : Continuous F := by
    dsimp [F,allFourier,phase]
    fun_prop
  have hR : Continuous R :=
    (radialProduct_continuous B r (chordEnvelope_continuous c)).comp
      (continuous_const.mul continuous_id)
  have hBound (t : ℝ) : ‖F t‖^(2*s) ≤ (R t)^(2*s) :=
    pow_le_pow_left₀ (norm_nonneg _) (hNorm t) _
  refine ((intervalIntegral.integral_mono_on (by norm_num)
    ((hF.norm.pow _).intervalIntegrable _ _) ((hR.pow _).intervalIntegrable _ _)
    (fun t _ => hBound t)).trans (hMoment r m hm)).trans ?_
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hWidthR : (k:ℝ) ≤ ((3*r:ℕ):ℝ)+3 := by exact_mod_cast hWidth
  have hkR : (237:ℝ) ≤ k := by exact_mod_cast hk
  have hExp : ((3*r:ℕ):ℝ)*(-1+1/80) ≤ (k:ℝ)*(-39/40) := by
    linarith only [hWidthR,hkR]
  calc
    _ = (b:ℝ)^(((3*r:ℕ):ℝ)*(-1+1/80)) := by
      dsimp only [B]
      push_cast
      rw [← pow_mul,← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ b)]
      simp only [Nat.cast_mul,Nat.cast_ofNat]
    _ ≤ (b:ℝ)^((k:ℝ)*(-39/40)) := Real.rpow_le_rpow_of_exponent_le hbR hExp
    _ = _ := by rw [Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ b)]

end GoldbachDigitalMovingAlphabet

open scoped BigOperators
namespace GoldbachForbiddenNeighborLocal

/-- A suffix of width less than the modulus divided by the scale contributes
at most one element to a divisibility condition. -/
theorem card_dvd_mul_of_same_upper_word
    (words : Finset ℕ) (width upper scale q : ℕ)
    (hwidth : 0 < width) (hscale : 0 < scale)
    (hq : scale * width < q)
    (hwords : ∀ n ∈ words, n / width = upper) :
    (words.filter fun n => q ∣ scale * n).card ≤ 1 := by
  have order_case (x y : ℕ) (hx : x ∈ words) (hy : y ∈ words)
      (hdx : q ∣ scale * x) (hdy : q ∣ scale * y) (hxy : x ≤ y) :
      x = y := by
    have hx_decomp := Nat.mod_add_div x width
    have hy_decomp := Nat.mod_add_div y width
    rw [hwords x hx] at hx_decomp
    rw [hwords y hy] at hy_decomp
    have hy_mod := Nat.mod_lt y hwidth
    have hdiff : y - x < width := by omega
    have hdvd : q ∣ scale * (y - x) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_sub hdy hdx
    have hscaled : scale * (y - x) < q :=
      lt_trans (Nat.mul_lt_mul_of_pos_left hdiff hscale) hq
    have hzero : scale * (y - x) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hscaled
    have hdiff_zero : y - x = 0 :=
      (Nat.mul_eq_zero.mp hzero).resolve_left (Nat.ne_of_gt hscale)
    omega
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hwx, hdx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hwy, hdy⟩ := Finset.mem_filter.mp hy
  rcases le_total x y with hxy | hyx
  · exact order_case x y hwx hwy hdx hdy hxy
  · exact (order_case y x hwy hwx hdy hdx hyx).symm

end GoldbachForbiddenNeighborLocal



namespace GoldbachForbiddenNeighborLocal

/-- A predicate that takes at most one point from each fiber has relative
density at most the reciprocal of the smallest fiber cardinality. -/
theorem card_filter_mul_le_of_fibers {α β : Type*} [DecidableEq β]
    (words : Finset α) (upper : α → β) (P : α → Prop) [DecidablePred P] (m : ℕ)
    (hfiber : ∀ y ∈ words.image upper, m ≤ (words.filter fun a => upper a = y).card)
    (hinj : Set.InjOn upper (words.filter P : Set α)) :
    (words.filter P).card * m ≤ words.card := by
  let tags := (words.filter P).image upper
  have hc : tags.card = (words.filter P).card := Finset.card_image_of_injOn hinj
  have hin (y : β) (hy : y ∈ tags) : y ∈ words.image upper := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
  rw [← hc]
  calc
    _ = ∑ _y ∈ tags, m := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ y ∈ tags, (words.filter fun a => upper a = y).card :=
      Finset.sum_le_sum fun y hy => hfiber y (hin y hy)
    _ = (words.filter fun a => upper a ∈ tags).card :=
      Finset.sum_card_fiberwise_eq_card_filter words tags upper
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset _ _)

theorem card_dvd_mul_le_of_fibers
    (words : Finset ℕ) (width scale q m : ℕ) (hwidth : 0 < width)
    (hscale : 0 < scale) (hq : scale * width < q)
    (hfiber : ∀ y ∈ words.image (fun n => n / width),
      m ≤ (words.filter fun n => n / width = y).card) :
    (words.filter fun n => q ∣ scale * n).card * m ≤ words.card := by
  apply card_filter_mul_le_of_fibers words (fun n => n / width) _ m hfiber
  intro x hx y hy hxy
  let fiber := words.filter (fun n => n / width = x / width)
  have hle := card_dvd_mul_of_same_upper_word fiber width (x / width) scale q hwidth hscale hq
    (fun n hn => (Finset.mem_filter.mp hn).2)
  obtain ⟨hxword, hxdvd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyword, hydvd⟩ := Finset.mem_filter.mp hy
  exact Finset.card_le_one_iff.mp hle
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxword, rfl⟩, hxdvd⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyword, hxy.symm⟩, hydvd⟩)

end GoldbachForbiddenNeighborLocal

open Finset
open scoped BigOperators

namespace GoldbachForbiddenNeighborBlocks

/-- The numerical words obtained from the constrained fixed-length digit lists. -/
def neighborBox (b k : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (allWords D k).image (listCode b)

private theorem listCode_ofFn_digits {b : ℕ} (hb : 0 < b) (k n : ℕ)
    (hn : n < b^k) :
    listCode b (List.ofFn (fun i : Fin k => (n / b^i.val) % b)) = n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hn
    simp [listCode, hn0]
  | succ k ih =>
    rw [List.ofFn_succ]
    have htail :
        (List.ofFn (fun i : Fin k => (n / b^(i.val+1)) % b)) =
          List.ofFn (fun i : Fin k => ((n / b) / b^i.val) % b) := by
      congr 1
      funext i
      rw [Nat.div_div_eq_div_mul, pow_succ']
    change listCode b (((n / b^0) % b) ::
      List.ofFn (fun i : Fin k => (n / b^(i.val+1)) % b)) = n
    have hq : n / b < b^k :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hn)
    rw [htail, listCode, pow_zero, Nat.div_one, ih (n / b) hq]
    exact Nat.mod_add_div n b

theorem mem_neighborBox {b k n : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : D ⊆ range b) :
    n ∈ neighborBox b k D ↔ n < b^k ∧
      (∀ i < k, (n / b^i) % b ∈ D) ∧
      ∀ i : ℕ, i+1 < k → (n / b^i) % b ≠ (n / b^(i+1)) % b := by
  have hb0 : 0 < b := by omega
  constructor
  · intro hn
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hn
    obtain ⟨hLen,hDigits,hChain⟩ := (mem_allWords_iff_chain D k W).mp hW
    have hBase (d : ℕ) (hd : d ∈ W) : d < b := mem_range.mp (hD (hDigits d hd))
    refine ⟨by simpa only [hLen] using listCode_lt_pow hb0 W hBase, ?_, ?_⟩
    · intro i hi
      have hiW : i < W.length := by omega
      change Nat.mod (listCode b W / b^i) b ∈ D
      rw [listCode_getElem hb0 W hBase i hiW]
      exact hDigits _ (List.getElem_mem hiW)
    · intro i hi
      have hiW : i+1 < W.length := by omega
      change Nat.mod (listCode b W / b^i) b ≠ Nat.mod (listCode b W / b^(i+1)) b
      rw [listCode_getElem hb0 W hBase i (by omega),
          listCode_getElem hb0 W hBase (i+1) hiW]
      exact List.isChain_iff_getElem.mp hChain i hiW
  · rintro ⟨hn,hDigits,hAdjacent⟩
    let W := List.ofFn (fun i : Fin k => (n / b^i.val) % b)
    refine mem_image.mpr ⟨W, (mem_allWords_iff_chain D k W).mpr ⟨?_,?_,?_⟩,
      listCode_ofFn_digits hb0 k n hn⟩
    · simp [W]
    · intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact hDigits i i.isLt
    · exact List.isChain_ofFn.mpr hAdjacent

theorem listCode_injOn_allWords {b k : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : D ⊆ range b) : Set.InjOn (listCode b) (allWords D k : Set (List ℕ)) := by
  intro U hU V hV he
  obtain ⟨hUlen,hUd,_⟩ := (mem_allWords_iff_chain D k U).mp hU
  obtain ⟨hVlen,hVd,_⟩ := (mem_allWords_iff_chain D k V).mp hV
  exact listCode_injective_fixed_length (by omega) (hUlen.trans hVlen.symm)
    (fun d hd => mem_range.mp (hD (hUd d hd)))
    (fun d hd => mem_range.mp (hD (hVd d hd))) he

theorem neighborBox_card_eq_words {b k : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : D ⊆ range b) :
    (neighborBox b k D).card = (allWords D k).card := by
  exact card_image_of_injOn (listCode_injOn_allWords hb hD)

theorem neighborBox_card_pos {b k : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : D ⊆ range b) (hD₃ : 3 ≤ D.card) : 0 < (neighborBox b k D).card := by
  rw [neighborBox_card_eq_words hb hD]
  cases k with
  | zero => simp [allWords]
  | succ l =>
    rw [allWords_card_succ]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

/-- Two leading zero digits violate the constraint, so this low-value region is empty. -/
theorem neighborBox_low_mass {b k : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k)
    {D : Finset ℕ} (hD : D ⊆ range b) (w : ℕ → ℝ) :
    (∑ n ∈ (neighborBox b k D).filter (fun n => n < b^(k/2)), w n)
      ≤ (1/2 : ℝ)^(k-k/2) := by
  have hempty : (neighborBox b k D).filter (fun n => n < b^(k/2)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hnBox,hnSmall⟩ := mem_filter.mp hn
    exact (not_lt_of_ge (half_lower_of_adjacent_ne hb hk
      ((mem_neighborBox hb hD).mp hnBox).2.2)) hnSmall
  rw [hempty, sum_empty]
  positivity

/-- Every realized upper word has all permitted backward low completions. -/
private theorem neighborBox_quotient_fiber_count {b k ℓ : ℕ} (hb : 2 ≤ b) (hℓ : ℓ < k)
    {D : Finset ℕ} (hD : D ⊆ range b)
    (y : ℕ) (hy : y ∈ (neighborBox b k D).image (fun n => n / b^ℓ)) :
    (D.card-1)^ℓ ≤ ((neighborBox b k D).filter (fun n => n / b^ℓ = y)).card := by
  classical
  have hb0 : 0 < b := by omega
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  obtain ⟨W,hW,rfl⟩ := mem_image.mp hn
  obtain ⟨hLen,hDigits,hChain⟩ := (mem_allWords_iff_chain D k W).mp hW
  have hUpperLen : (W.drop ℓ).length = k-ℓ := by simp [hLen]
  have hNonempty : W.drop ℓ ≠ [] := by
    intro h
    rw [h, List.length_nil] at hUpperLen
    omega
  obtain ⟨c,tail,hUpper⟩ := List.exists_cons_of_ne_nil hNonempty
  have hSplit : W.take ℓ ++ (c::tail) = W := by
    rw [← hUpper, List.take_append_drop]
  have hLowLen : (W.take ℓ).length = ℓ := by
    simp only [List.length_take, hLen, Nat.min_eq_left hℓ.le]
  have hHighLen : (c::tail).length = k-ℓ := hUpper ▸ hUpperLen
  have hHighDigits (d : ℕ) (hd : d ∈ c::tail) : d ∈ D :=
    hDigits d (by rw [← hSplit]; exact List.mem_append_right _ hd)
  have hHighChain : (c::tail).IsChain (fun x y : ℕ => x ≠ y) := by
    have h : (W.take ℓ ++ (c::tail)).IsChain (fun x y : ℕ => x ≠ y) := by
      rw [hSplit]
      exact hChain
    exact h.right_of_append
  have hc : c ∈ D := hHighDigits c List.mem_cons_self
  have hCode : listCode b W / b^ℓ = listCode b (c::tail) := by
    have h := listCode_append_div hb0 (W.take ℓ) (c::tail)
      (fun d hd => mem_range.mp (hD (hDigits d (List.take_subset _ _ hd))))
    rwa [hSplit,hLowLen] at h
  let T := lowCompletions D ℓ c
  let encode (L : List ℕ) := listCode b (L ++ (c::tail))
  have hEncode : Set.InjOn encode (T : Set (List ℕ)) := by
    intro L hL M hM he
    obtain ⟨hLlen,hLd,_⟩ := (mem_lowCompletions D ℓ c L).mp hL
    obtain ⟨hMlen,hMd,_⟩ := (mem_lowCompletions D ℓ c M).mp hM
    change listCode b (L ++ (c::tail)) = listCode b (M ++ (c::tail)) at he
    simp only [listCode_append,hLlen,hMlen] at he
    exact listCode_injective_fixed_length hb0 (hLlen.trans hMlen.symm)
      (fun d hd => mem_range.mp (hD (hLd d hd)))
      (fun d hd => mem_range.mp (hD (hMd d hd))) (Nat.add_right_cancel he)
  have hInclude :
      T.image encode ⊆ (neighborBox b k D).filter (fun n => n / b^ℓ = listCode b W / b^ℓ) := by
    intro n hn
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hn
    obtain ⟨hLlen,hLd,hLc⟩ := (mem_lowCompletions D ℓ c L).mp hL
    have hJoint : (L ++ (c::tail)).IsChain (fun x y : ℕ => x ≠ y) := by
      have hBound := (List.isChain_append.mp hLc).2.2
      apply hLc.left_of_append.append hHighChain
      intro a ha z hz
      have hcz : c = z := by simpa using hz
      have hz' : z = c := hcz.symm
      subst z
      exact hBound a ha c (by simp)
    have hNew : L ++ (c::tail) ∈ allWords D k := by
      apply (mem_allWords_iff_chain D k _).mpr
      refine ⟨by simp only [List.length_append,hLlen,hHighLen,Nat.add_sub_of_le hℓ.le], ?_, hJoint⟩
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hLd d hd
      · exact hHighDigits d hd
    have hNewCode := listCode_append_div hb0 L (c::tail)
      (fun d hd => mem_range.mp (hD (hLd d hd)))
    rw [hLlen] at hNewCode
    exact mem_filter.mpr ⟨mem_image.mpr ⟨L ++ (c::tail),hNew,rfl⟩, hNewCode.trans hCode.symm⟩
  calc
    (D.card-1)^ℓ = T.card := (lowCompletions_card ℓ c hc).symm
    _ = (T.image encode).card := (card_image_of_injOn hEncode).symm
    _ ≤ _ := card_le_card hInclude

/-- Every realized upper word has exponentially many backward low completions. -/
theorem neighborBox_quotient_fiber {b k ℓ : ℕ} (hb : 2 ≤ b) (hℓ : ℓ < k)
    {D : Finset ℕ} (hD : D ⊆ range b) (hD₃ : 3 ≤ D.card)
    (y : ℕ) (hy : y ∈ (neighborBox b k D).image (fun n => n / b^ℓ)) :
    2^ℓ ≤ ((neighborBox b k D).filter (fun n => n / b^ℓ = y)).card := by
  have h : 2 ≤ D.card-1 := by omega
  exact (Nat.pow_le_pow_left h _).trans (neighborBox_quotient_fiber_count hb hℓ hD y hy)



/-- A large modulus chooses at most one low completion per fixed upper word. -/
theorem neighborBox_large_modulus_mass {b k ℓ H q : ℕ} (hb : 2 ≤ b) (hℓ : ℓ < k)
    (hH : 0 < H) (hq : H*b^ℓ < q) {D : Finset ℕ}
    (hD : D ⊆ range b) (hD₃ : 3 ≤ D.card) :
    (∑ n ∈ (neighborBox b k D).filter (fun n => q ∣ H*n),
      ((neighborBox b k D).card:ℝ)⁻¹) ≤ (1/2 : ℝ)^ℓ := by
  let S := neighborBox b k D
  let R := S.filter (fun n => q ∣ H*n)
  have hNat : R.card * 2^ℓ ≤ S.card :=
    GoldbachForbiddenNeighborLocal.card_dvd_mul_le_of_fibers S (b^ℓ) H q (2^ℓ)
      (pow_pos (by omega) _) hH hq (neighborBox_quotient_fiber hb hℓ hD hD₃)
  have hReal : (R.card:ℝ) * (2:ℝ)^ℓ ≤ (S.card:ℝ) := by exact_mod_cast hNat
  have hS : (0:ℝ) < (S.card:ℝ) := by
    exact_mod_cast neighborBox_card_pos (k := k) hb hD hD₃
  have h2 : 0 < (2:ℝ)^ℓ := by positivity
  change (∑ n ∈ R, (S.card:ℝ)⁻¹) ≤ _
  calc
    _ = (R.card:ℝ)/(S.card:ℝ) := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ 1/(2:ℝ)^ℓ := (div_le_div_iff₀ hS h2).mpr (by simpa using hReal)
    _ = _ := by rw [div_pow,one_pow]

end GoldbachForbiddenNeighborBlocks

open Finset MeasureTheory
open GoldbachTripleMomentCharacter

namespace GoldbachForbiddenNeighborBlocks

private theorem neighbor_weighted_fourier {b k : ℕ} (hb : 2 ≤ b)
    {D : Finset ℕ} (hD : D ⊆ range b) (t : ℝ) :
    digitalWeightedFourier (fun n : ↥(neighborBox b k D) => (n.val : ℤ))
      (fun _ => ((neighborBox b k D).card : ℝ)⁻¹) t =
      allFourier DigitalMirrorChord.phase b D k t / ((allWords D k).card : ℂ) := by
  let w : ℝ := ((neighborBox b k D).card : ℝ)⁻¹
  calc
    _ = ∑ n ∈ neighborBox b k D, (w : ℂ) * E ((n : ℝ) * t) := by
      unfold digitalWeightedFourier
      simp only [Int.cast_natCast]
      simpa only [w, Finset.attach_eq_univ] using
        (Finset.sum_attach (neighborBox b k D) (fun n : ℕ => (w : ℂ) * E ((n : ℝ) * t)))
    _ = ∑ W ∈ allWords D k, (w : ℂ) * E ((listCode b W : ℝ) * t) := by
      change (∑ n ∈ (allWords D k).image (listCode b), (w : ℂ) * E ((n : ℝ) * t)) = _
      rw [Finset.sum_image]
      exact listCode_injOn_allWords hb hD
    _ = _ := by
      simp only [w, neighborBox_card_eq_words hb hD, allFourier, div_eq_mul_inv,
        Finset.sum_mul, Complex.ofReal_inv, GoldbachTripleMomentCharacter.E,
        DigitalMirrorChord.phase]
      apply Finset.sum_congr rfl
      intro W _
      push_cast
      exact mul_comm _ _

set_option maxHeartbeats 1200000 in
private theorem neighbor_box_bad_count {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : D ⊆ range b) (hD₂ : 2 ≤ D.card) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ,
      ((((neighborBox b k D).filter GoldbachWeightedBoxRecovery.bad).card) : ℝ) ≤
        C * (1 + ((neighborBox b k D).card : ℝ)) ^ (1 - δ) := by
  classical
  by_cases hTwo : D.card = 2
  · refine ⟨1/2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    intro k
    let S := neighborBox b k D
    have hSmall : S.card ≤ 2 := by
      change (neighborBox b k D).card ≤ 2
      rw [neighborBox_card_eq_words hb hD]
      cases k with
      | zero => simp [allWords]
      | succ k => rw [allWords_card_succ, hTwo]; norm_num
    have hF : (S.filter GoldbachWeightedBoxRecovery.bad).card ≤ S.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hOne : (1 : ℝ) ≤ (1 + (S.card : ℝ)) ^ (1 - (1/2 : ℝ)) :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
    change (((S.filter GoldbachWeightedBoxRecovery.bad).card) : ℝ) ≤
      2 * (1 + (S.card : ℝ)) ^ (1 - (1/2 : ℝ))
    calc
      _ ≤ (2 : ℝ) := by exact_mod_cast hF.trans hSmall
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hOne (by norm_num : (0 : ℝ) ≤ 2)
  · have hD₃ : 3 ≤ D.card := by omega
    obtain ⟨s,hs,hMoment⟩ := GoldbachDigitalMovingAlphabet.neighborWordMoment hb hD hD₃
    obtain ⟨A,η,hA,hη,K,hPower⟩ :=
      GoldbachWeightedBoxRecovery.weighted_box_bad_mass_power_large_modulus
        (α := (1/2 : ℝ)) hb hs (by norm_num) (by norm_num)
    let K' := max K 237
    let δ : ℝ := min η (1/2)
    let C : ℝ := max A ((b : ℝ) ^ K')
    have hδ : 0 < δ := lt_min hη (by norm_num)
    have hδ1 : δ < 1 := (min_le_right η (1/2 : ℝ)).trans_lt (by norm_num)
    have hC : 0 < C := hA.trans_le (le_max_left _ _)
    refine ⟨δ,C,hδ,hδ1,hC,?_⟩
    intro k
    let S := neighborBox b k D
    let F := S.filter GoldbachWeightedBoxRecovery.bad
    change (F.card : ℝ) ≤ C * (1+(S.card : ℝ)) ^ (1-δ)
    have hFT : F.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hVal (n : ℕ) (hn : n ∈ S) : n < b^k := ((mem_neighborBox hb hD).mp hn).1
    have hCap : S.card ≤ b^k := by
      calc
        _ ≤ (Finset.range (b^k)).card := Finset.card_le_card (fun n hn =>
          Finset.mem_range.mpr (hVal n hn))
        _ = _ := Finset.card_range _
    have hP : (0 : ℝ) ≤ (1+(S.card : ℝ)) ^ (1-δ) := by positivity
    by_cases hk : K' ≤ k
    · have hk237 : 237 ≤ k := (le_max_right K 237).trans hk
      let w : ℕ → ℝ := fun _ => (S.card : ℝ)⁻¹
      have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
      have hLow := neighborBox_low_mass hb (show 3 ≤ k by omega) hD w
      have hRes (H q : ℕ) (hH : 0 < H) (hq : H*b^(k/100) < q) :
          (∑ n ∈ S.filter (fun n => q ∣ H*n), w n) ≤ (1/2 : ℝ)^(k/100) :=
        neighborBox_large_modulus_mass hb (show k/100 < k by omega) hH hq hD hD₃
      have hM :
          (∫ t in (0:ℝ)..1,
            ‖digitalWeightedFourier (fun n : ↥S => (n.val : ℤ)) (fun n => w n.val) t‖^(2*s)) ≤
            ((b:ℝ)^k)^(-39/40:ℝ) := by
        dsimp only [S,w]
        simp_rw [neighbor_weighted_fourier hb hD]
        exact hMoment k hk237
      have hMass := hPower k ((le_max_left K 237).trans hk) S w hVal hw hLow hRes hM
      have hFrac : (F.card : ℝ)/(S.card : ℝ) ≤ A*(b:ℝ)^(-η*(k:ℝ)) := by
        simpa only [F,w,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv] using hMass
      have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      have hQ : (1:ℝ) ≤ (b:ℝ)^k := by
        exact_mod_cast Nat.one_le_pow k b (by omega)
      have hPow : (b:ℝ)^(-η*(k:ℝ)) ≤ ((b:ℝ)^k)^(-δ) := by
        have hEq : (b:ℝ)^(-η*(k:ℝ)) = ((b:ℝ)^k)^(-η) := by
          rw [mul_comm,Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ b)]
        rw [hEq]
        exact Real.rpow_le_rpow_of_exponent_le hQ (neg_le_neg (min_le_left _ _))
      have hBound := GoldbachSparseRecovery.count_le_of_normalized_mass hFT
        (show (S.card:ℝ) ≤ (b:ℝ)^k by exact_mod_cast hCap) hA.le hδ.le hδ1.le
        (hFrac.trans (mul_le_mul_of_nonneg_left hPow hA.le))
      exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
    · have hk' : k ≤ K' := by omega
      have hSmall : (F.card:ℝ) ≤ (b:ℝ)^K' := by
        exact_mod_cast hFT.trans (hCap.trans (Nat.pow_le_pow_right (by omega) hk'))
      have hOne : (1:ℝ) ≤ (1+(S.card:ℝ))^(1-δ) :=
        Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (sub_nonneg.mpr hδ1.le)
      calc
        _ ≤ (b:ℝ)^K' := hSmall
        _ ≤ C := le_max_right _ _
        _ = C*1 := by rw [mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hOne hC.le

end GoldbachForbiddenNeighborBlocks

open Finset GoldbachForbiddenNeighborBlocks

private theorem oddQuarter_step {b : ℕ} (hodd : Odd b) (k : ℕ) :
    b^(k+2)/4 = (b^2/4)*b^k + b^k/4 := by
  obtain ⟨a, ha⟩ := hodd
  have hsq : b^2 = 4*(a*a+a)+1 := by rw [ha]; ring
  have hsquare : b^2 = 4*(b^2/4)+1 := by
    omega
  calc
    b^(k+2)/4 = (4*((b^2/4)*b^k)+b^k)/4 := by
      apply congrArg (fun n : ℕ => n/4)
      calc
        b^(k+2) = b^k*b^2 := pow_add b k 2
        _ = b^k*(4*(b^2/4)+1) := congrArg (fun n : ℕ => b^k*n) hsquare
        _ = _ := by ring
    _ = _ := by omega

/-- Find an allowed smaller pair when the leading digits tie the cutoff. -/
private theorem oddQuarter_exists_pair {b : ℕ} (hb : 2 ≤ b) (hodd : Odd b)
    {D : Finset ℕ} (hD : D ⊆ range b) :
    ∀ k : ℕ, 2 ≤ k → ∀ W : List ℕ, W ∈ allWords D k → listCode b W < b^k/4 →
      ∃ c a : ℕ, c ∈ D ∧ a ∈ D ∧ c ≠ a ∧ listCode b [c,a] < b^2/4 := by
  have hb0 : 0 < b := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk W hW hw
    obtain ⟨hWlen, hWd, hWChain⟩ := (mem_allWords_iff_chain D k W).mp hW
    let ℓ := k-2
    let L := W.take ℓ
    let H := W.drop ℓ
    have hℓ : ℓ < k := by omega
    have hK : k = ℓ+2 := by omega
    have hLlen : L.length = ℓ := by
      simp only [L, List.length_take, hWlen, Nat.min_eq_left hℓ.le]
    have hHlen : H.length = 2 := by
      simp only [H, List.length_drop, hWlen]
      omega
    obtain ⟨c,a,hH⟩ := List.length_eq_two.mp hHlen
    have hsplit : W = L ++ [c,a] := by
      rw [← hH]
      exact (List.take_append_drop ℓ W).symm
    have hchain : (L ++ [c,a]).IsChain (fun u v : ℕ => u ≠ v) := hsplit ▸ hWChain
    have hca : c ≠ a := (List.isChain_cons_cons.mp hchain.right_of_append).1
    have hc : c ∈ D := hWd c (by rw [hsplit]; simp)
    have ha : a ∈ D := hWd a (by rw [hsplit]; simp)
    have hLd (d : ℕ) (hd : d ∈ L) : d ∈ D := hWd d (List.take_subset _ _ hd)
    let A := b^2/4
    let y := listCode b [c,a]
    have hstep : b^k/4 = A*b^ℓ + b^ℓ/4 := by
      exact (congrArg (fun j : ℕ => b^j/4) hK).trans (oddQuarter_step hodd ℓ)
    have hNum : listCode b L + b^ℓ*y < A*b^ℓ+b^ℓ/4 := by
      rw [hsplit, listCode_append, hLlen, hstep] at hw
      exact hw
    by_cases hy : y < A
    · exact ⟨c,a,hc,ha,hca,hy⟩
    have hEq : y = A := by
      have hge : A ≤ y := le_of_not_gt hy
      by_contra hne
      have hmul := Nat.mul_le_mul_left (b^ℓ) (show A+1 ≤ y by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (b^ℓ) A] at hmul
      have hlo : b^ℓ/4 < b^ℓ := Nat.div_lt_self (pow_pos hb0 _) (by decide)
      omega
    have hTail : listCode b L < b^ℓ/4 := by
      rw [hEq, Nat.mul_comm (b^ℓ) A] at hNum
      omega
    by_cases ht : 2 ≤ ℓ
    · exact ih ℓ hℓ ht L
        ((mem_allWords_iff_chain D ℓ L).mpr ⟨hLlen,hLd,hchain.left_of_append⟩) hTail
    have h1 : ℓ = 1 := by
      by_contra hne
      have h0 : ℓ = 0 := by omega
      rw [h0, pow_zero] at hTail
      omega
    obtain ⟨d, hL⟩ := List.length_eq_one_iff.mp (hLlen.trans h1)
    have hd : d ∈ D := hLd d (by rw [hL]; simp)
    have hp : A/b = a := by
      rw [← hEq]
      simp [y,listCode,Nat.add_mul_div_left,hb0,Nat.div_eq_of_lt (mem_range.mp (hD hc))]
    have hAdiv : A/b = b/4 := by
      calc
        A/b = b^2/(4*b) := Nat.div_div_eq_div_mul ..
        _ = (b^2/b)/4 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
        _ = b/4 := by rw [pow_two, Nat.mul_div_cancel _ hb0]
    have hda : d < a := by
      rw [h1, pow_one, hL] at hTail
      simpa only [listCode, mul_zero, add_zero, ← hAdiv, hp] using hTail
    have hbelow : listCode b [a,d] < b*(d+1) := by
      simp only [listCode, mul_zero, add_zero, Nat.mul_succ]
      have ha' := mem_range.mp (hD ha)
      omega
    have hlead : b*a ≤ A := by
      rw [← hEq]
      simp only [y,listCode,mul_zero,add_zero]
      omega
    exact ⟨a,d,ha,hd,(ne_of_lt hda).symm,
      hbelow.trans_le ((Nat.mul_le_mul_left _ (by omega : d+1 ≤ a)).trans hlead)⟩

private theorem lowerQuarter_card_ratio {b k : ℕ} (hb : 2 ≤ b) (hodd : Odd b)
    (hk : 2 ≤ k) {D : Finset ℕ} (hD : D ⊆ range b) (hD₃ : 3 ≤ D.card)
    (hnonempty : ((neighborBox b k D).filter (fun n => n < b^k/4)).Nonempty) :
    (neighborBox b k D).card ≤
      (D.card * (D.card - 1)) * ((neighborBox b k D).filter (fun n => n < b^k/4)).card := by
  classical
  let ℓ := k - 2
  let S := neighborBox b k D
  let T := S.filter (fun n => n < b^k/4)
  obtain ⟨n, hn⟩ := hnonempty
  obtain ⟨hnS, hnT⟩ := mem_filter.mp hn
  obtain ⟨W,hW,hWn⟩ := mem_image.mp hnS
  obtain ⟨c,a,hc,ha,hca,hylt⟩ := oddQuarter_exists_pair hb hodd hD k hk W hW
    (hWn.symm ▸ hnT)
  let y := listCode b [c,a]
  have hℓ : ℓ < k := by omega
  have hsplit : k = ℓ+2 := by omega
  have hb0 : 0 < b := by omega
  have hpos : 0 < b^ℓ := pow_pos hb0 _
  have hcover : (b^2/4)*b^ℓ ≤ b^k/4 := by
    have hstep := (congrArg (fun j : ℕ => b^j/4) hsplit).trans (oddQuarter_step hodd ℓ)
    rw [hstep]
    exact Nat.le_add_right _ _
  have hy : y ∈ S.image (fun m => m/b^ℓ) := by
    have hnonempty : (lowCompletions D ℓ c).Nonempty := by
      apply card_pos.mp
      rw [lowCompletions_card ℓ c hc]
      exact pow_pos (by omega) _
    obtain ⟨L,hL⟩ := hnonempty
    obtain ⟨hLlen,hLd,hLc⟩ := (mem_lowCompletions D ℓ c L).mp hL
    have hpair : [c,a].IsChain (fun u v : ℕ => u ≠ v) :=
      List.isChain_cons_cons.mpr ⟨hca, by simp⟩
    have hJoint : (L ++ [c,a]).IsChain (fun u v : ℕ => u ≠ v) := by
      have hBound := (List.isChain_append.mp hLc).2.2
      apply hLc.left_of_append.append hpair
      intro u hu z hz
      have hcz : c = z := by simpa using hz
      subst z
      exact hBound u hu c (by simp)
    have hNew : L ++ [c,a] ∈ allWords D k := by
      apply (mem_allWords_iff_chain D k _).mpr
      refine ⟨by simp [hLlen, ← hsplit], ?_, hJoint⟩
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hLd d hd
      · simp at hd
        rcases hd with rfl | rfl
        · exact hc
        · exact ha
    have hCode := listCode_append_div hb0 L [c,a]
      (fun d hd => mem_range.mp (hD (hLd d hd)))
    rw [hLlen] at hCode
    exact mem_image.mpr ⟨listCode b (L++[c,a]), mem_image.mpr ⟨_,hNew,rfl⟩, hCode⟩
  have hsub : (S.filter (fun m => m/b^ℓ = y)) ⊆ T := by
    intro m hm
    obtain ⟨hmS,hmDiv⟩ := mem_filter.mp hm
    have hmTop : m/b^ℓ < b^2/4 := hmDiv ▸ hylt
    exact mem_filter.mpr ⟨hmS, ((Nat.div_lt_iff_lt_mul hpos).mp hmTop).trans_le hcover⟩
  have hlow : (D.card-1)^ℓ ≤ T.card :=
    (neighborBox_quotient_fiber_count hb hℓ hD y hy).trans (card_le_card hsub)
  change S.card ≤ (D.card*(D.card-1))*T.card
  calc
    S.card = (D.card*(D.card-1))*((D.card-1)^ℓ) := by
      change (neighborBox b k D).card = _
      rw [show k = (ℓ+1)+1 by omega, neighborBox_card_eq_words hb hD, allWords_card_succ, pow_succ]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlow

set_option maxHeartbeats 700000 in
theorem Conjectures.Cuts.Taskda86c6975c3b1771d17229bb : (
∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ¬Even x1 → ∀ x4 ⊆ Finset.range x1, (3 : ℕ) ≤ x4.card → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), ↑{x10 ∈ {x10 ∈ Finset.range (x1 ^ x9 / (4 : ℕ)) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x4) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x8 * ((1 : ℝ) + ↑{x10 ∈ Finset.range (x1 ^ x9 / (4 : ℕ)) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x4) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x7)
) := by
  classical
  intro b hb hnotEven D hD hD₃
  obtain ⟨δ, C, hδ, hδ₁, hC, hcount⟩ := neighbor_box_bad_count hb hD (by omega)
  let Q : ℕ := D.card * (D.card-1)
  let K : ℝ := max (b:ℝ) (C*(Q:ℝ)^(1-δ))
  have hbR : (0:ℝ) < b := by positivity
  have hK : 0 < K := hbR.trans_le (le_max_left ..)
  have hExp : (0:ℝ) ≤ 1-δ := sub_nonneg.mpr hδ₁.le
  have hQ : 1 ≤ Q := Nat.mul_pos (by omega) (by omega)
  refine ⟨δ, K, hδ, hδ₁, hK, ?_⟩
  intro k
  let A := (range (b^k/4)).filter (fun n => (∀ i < k, (n/b^i)%b ∈ D) ∧
    ∀ i < k, i+1 < k → (n/b^i)%b ≠ (n/b^(i+1))%b)
  let G := fun n => Even n ∧ ¬ ∃ p ∈ range (n+1), p.Prime ∧ (n-p).Prime
  change ((A.filter G).card : ℝ) ≤ K*(1+(A.card:ℝ))^(1-δ)
  let S := neighborBox b k D
  let T := S.filter (fun n => n < b^k/4)
  have hA : A = T := by
    ext n
    constructor
    · intro hn
      obtain ⟨hrange, hdigits, hnext⟩ := mem_filter.mp hn
      have hlt := mem_range.mp hrange
      have hlt' : n < b^k := hlt.trans_le (Nat.div_le_self ..)
      apply mem_filter.mpr
      refine ⟨(mem_neighborBox hb hD).mpr ⟨hlt', hdigits, ?_⟩, hlt⟩
      exact fun i hi => hnext i (by omega) hi
    · intro hn
      obtain ⟨hnS, hlt⟩ := mem_filter.mp hn
      obtain ⟨_, hdigits, hnext⟩ := (mem_neighborBox hb hD).mp hnS
      exact mem_filter.mpr ⟨mem_range.mpr hlt, hdigits, fun i _ hi => hnext i hi⟩
  rw [hA]
  have hOne : (1:ℝ) ≤ (1+(T.card:ℝ))^(1-δ) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hExp
  by_cases hk : 2 ≤ k
  · by_cases hn : T.Nonempty
    · have hratio : S.card ≤ Q*T.card := lowerQuarter_card_ratio hb (Nat.not_even_iff_odd.mp hnotEven) hk hD hD₃ hn
      have hbase : 1+(S.card:ℝ) ≤ (Q:ℝ)*(1+(T.card:ℝ)) := by
        rw [mul_add, mul_one]
        exact add_le_add (by exact_mod_cast hQ) (by exact_mod_cast hratio)
      have hPow := Real.rpow_le_rpow (by positivity) hbase hExp
      rw [Real.mul_rpow (by positivity) (by positivity)] at hPow
      have hSub : T.filter G ⊆ S.filter GoldbachWeightedBoxRecovery.bad := by
        intro n hn
        obtain ⟨hnT, hnEven, hnNo⟩ := mem_filter.mp hn
        have hnS : n ∈ S := (mem_filter.mp hnT).1
        apply mem_filter.mpr
        refine ⟨hnS, hnEven, ?_⟩
        rintro ⟨p,q,hp,hq,heq⟩
        exact hnNo ⟨p, mem_range.mpr (by omega), hp, by rwa [show n-p=q by omega]⟩
      calc
        ((T.filter G).card:ℝ) ≤ ((S.filter GoldbachWeightedBoxRecovery.bad).card:ℝ) := by
          exact_mod_cast card_le_card hSub
        _ ≤ C*(1+(S.card:ℝ))^(1-δ) := hcount k
        _ ≤ (C*(Q:ℝ)^(1-δ))*(1+(T.card:ℝ))^(1-δ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hPow hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    · have hEmpty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp only [hEmpty, filter_empty, card_empty, Nat.cast_zero]
      exact mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _)
  · have hs : T ⊆ range (b^k/4) := by
      intro n hn
      exact mem_range.mpr (mem_filter.mp hn).2
    have hbSize : b^k ≤ b := by
      calc
        b^k ≤ b^1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = b := pow_one b
    have hsize : (T.filter G).card ≤ b := calc
      _ ≤ T.card := card_le_card (filter_subset ..)
      _ ≤ b^k/4 := (card_le_card hs).trans_eq (card_range _)
      _ ≤ b^k := Nat.div_le_self ..
      _ ≤ b := hbSize
    calc
      ((T.filter G).card:ℝ) ≤ b := by exact_mod_cast hsize
      _ ≤ K := le_max_left ..
      _ = K*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hOne hK.le
