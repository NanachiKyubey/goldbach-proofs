import Mathlib
import Conjectures.Cuts.Task15427979739773da697a0459
import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Goldbach.ContinuousParseval

/-! A chord-distance bound transfers full palindrome moments to a base-digit
product. Compare the folded moments studied by Tuxanidy and Panario,
https://arxiv.org/abs/2307.16637. The same envelope controls the exceptional
major-arc divisor classes through finite character averages. -/

open scoped Classical


/-!
Fixed-width mirrored digit words and their folded coordinates.

The radix and fold-fibre lemmas are adapted from the accepted
`Conjectures.Cuts.Task507099fd4dd83106740a48d6`, goldbach-proofs PR #4738,
commit 3f1d3db5d7cede7c8caf669ce6ef015d2e636658 (Apache-2.0).
-/

open Finset Filter MeasureTheory GoldbachTripleMomentCharacter
open scoped Classical ComplexConjugate

-- The inherited analytic inputs use the verified binary-shift proof.
theorem digitalDilationIntegral (b : ℕ) (hb : 0 < b) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, f t * g ((b:ℝ)*t)) =
      (b:ℝ)⁻¹ * ∫ u in (0:ℝ)..1,
        (∑ i ∈ range b, f ((u+i)/(b:ℝ))) * g u := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  let F (t : ℝ) := f t*g ((b:ℝ)*t)
  let cell (i : ℕ) := (i:ℝ)/(b:ℝ)
  let J (i : ℕ) (u : ℝ) := f ((u+i)/(b:ℝ))*g u
  have hF : Continuous F := hf.mul (hg.comp (by fun_prop))
  have hJ (i : ℕ) : Continuous (J i) := (hf.comp (by fun_prop)).mul hg
  have cells : (∫ t in (0:ℝ)..1, F t) =
      ∑ i ∈ range b, ∫ t in cell i..cell (i+1), F t := by
    symm
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := cell) (n := b) (μ := volume) (fun k _ => hF.intervalIntegrable _ _)
    simpa [cell,bp.ne'] using h
  have one (i : ℕ) : (∫ t in cell i..cell (i+1), F t) =
      (b:ℝ)⁻¹*(∫ u in (0:ℝ)..1, J i u) := by
    have eval (t : ℝ) : F t = J i ((b:ℝ)*t-i) := by
      have arg : (((b:ℝ)*t-i)+i)/(b:ℝ) = t := by field_simp; ring
      have per : g ((b:ℝ)*t-i) = g ((b:ℝ)*t) := by
        have e := hp.nat_mul i ((b:ℝ)*t-i)
        simpa using e.symm
      dsimp [F,J]
      rw [arg,per]
    simp_rw [eval]
    rw [intervalIntegral.integral_comp_mul_sub (J i) bp.ne']
    have left : (b:ℝ)*cell i-i=0 := by dsimp [cell]; field_simp <;> ring
    have right : (b:ℝ)*cell (i+1)-i=1 := by dsimp [cell]; push_cast; field_simp; ring
    rw [left,right,smul_eq_mul]
  have interchange (S : Finset ℕ) :
      (∑ i ∈ S, ∫ u in (0:ℝ)..1, J i u) =
        ∫ u in (0:ℝ)..1, ∑ i ∈ S,J i u := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      simp only [sum_insert hi,ih]
      symm
      exact intervalIntegral.integral_add (hJ i |>.intervalIntegrable _ _)
        (by
          have c : Continuous (fun x => ∑ j ∈ S, J j x) :=
            continuous_finsetSum _ (fun j _ => hJ j)
          exact c.intervalIntegrable _ _)
  change (∫ t in (0:ℝ)..1,F t) = _
  rw [cells]
  simp_rw [one,← mul_sum,interchange]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  exact (sum_mul _ _ _).symm

noncomputable def digitalProductKernel (b : ℕ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, t => g t * digitalProductKernel b g k ((b:ℝ)*t)

theorem digitalProductKernel_continuous (b : ℕ) {g : ℝ → ℝ} (h : Continuous g) :
    ∀ k : ℕ, Continuous (digitalProductKernel b g k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k hk => exact h.mul (hk.comp (by fun_prop))

theorem digitalProductKernel_periodic (b : ℕ) {g : ℝ → ℝ} (h : Function.Periodic g 1) :
    ∀ k : ℕ, Function.Periodic (digitalProductKernel b g k) 1 := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k hk =>
    intro t
    simp only [digitalProductKernel,h t,mul_add,mul_one]
    exact congrArg (g t*·) (by simpa using hk.nat_mul b ((b:ℝ)*t))

theorem digitalProductKernel_nonneg (b : ℕ) {g : ℝ → ℝ} (h : ∀ t, 0 ≤ g t) :
    ∀ k t, 0 ≤ digitalProductKernel b g k t := by
  intro k
  induction k with
  | zero => intro t; simp [digitalProductKernel]
  | succ k hk => intro t; exact mul_nonneg (h t) (hk _)

theorem digitalProductKernel_integral_bound (b : ℕ) (hb : 0 < b)
    {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) (hn : ∀ t, 0 ≤ g t)
    (c : ℝ) (hc : 0 ≤ c)
    (hgrid : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i ∈ range b,g ((t+i)/(b:ℝ))) ≤ (b:ℝ)*c) :
    ∀ k, (∫ t in (0:ℝ)..1,digitalProductKernel b g k t) ≤ c^k := by
  have bh : (0:ℝ) < b := Nat.cast_pos.mpr hb
  intro k
  induction k with
  | zero => simp [digitalProductKernel]
  | succ k hk =>
    let G := digitalProductKernel b g k
    have contG : Continuous G := digitalProductKernel_continuous b hg k
    have contGrid : Continuous (fun u => ∑ i ∈ range b,g ((u+i)/(b:ℝ))) :=
      continuous_finsetSum _ (fun i _ => hg.comp (by fun_prop))
    change (∫ t in (0:ℝ)..1, g t*G ((b:ℝ)*t)) ≤ c^(k+1)
    rw [digitalDilationIntegral b hb g G hg contG (digitalProductKernel_periodic b hp k)]
    have hbnd :
        (∫ u in (0:ℝ)..1,(∑ i ∈ range b,g ((u+i)/(b:ℝ)))*G u) ≤
        ∫ u in (0:ℝ)..1,((b:ℝ)*c)*G u := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((contGrid.mul contG).intervalIntegrable _ _)
        ((continuous_const.mul contG).intervalIntegrable _ _)
      intro u hu
      exact mul_le_mul_of_nonneg_right (hgrid u hu) (digitalProductKernel_nonneg b hn k u)
    calc
      _ ≤ (b:ℝ)⁻¹*(∫ u in (0:ℝ)..1,((b:ℝ)*c)*G u) :=
        mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr bh.le)
      _ = c*(∫ u in (0:ℝ)..1,G u) := by
        rw [intervalIntegral.integral_const_mul,← mul_assoc,← mul_assoc, inv_mul_cancel₀ bh.ne',one_mul]
      _ ≤ c*c^k := mul_le_mul_of_nonneg_left hk hc
      _ = _ := by rw [pow_succ,mul_comm]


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
        congr 1
        · simp [amp]
        · unfold E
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
    simp only [F]
    rw [intervalIntegral.integral_const_mul,fourier_mode]
    simp [sub_eq_zero]
  simp_rw [ortho,← sum_filter]
  push_cast <;> rfl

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


namespace GoldbachSignedPairs

open Finset Filter Complex GoldbachWeightedMajorResidual GoldbachWeightedException
open scoped Classical

variable [GoldbachMajorCutoff]

-- Adapted from the signed major-arc floor in BinaryShiftExceptionUnion.
private theorem digital_norm_sub_triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact norm_add_le _ _

set_option maxHeartbeats 3500000 in
theorem digital_signed_floor_by_small_class {θ η L : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖ ≤
        ((1-θ)/40)*(X:ℝ)*globalOrdinarySingularSeries m) :
    ∃ (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ) ≤ (X:ℝ)^(81/400:ℝ) →
        c*(X:ℝ) ≤ (shortSignedCoefficient X m).re) := by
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
          have h₁ := digital_norm_sub_triangle (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
            (compactFullCoefficient X m L T K H)
          have h₂ := digital_norm_sub_triangle (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
            (supportedFullCoefficient X m L K H)
          have h₃ := digital_norm_sub_triangle (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
            (supportedSmoothCoefficient X m L K H)
          have h₄ := digital_norm_sub_triangle (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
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


omit [GoldbachMajorCutoff] in
private theorem digital_nominal_cutoff_bounds (X : ℕ) (hX : 2^200≤4*X) :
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

omit [GoldbachMajorCutoff] in
private noncomputable def digitalNominalCutoff : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (digital_nominal_cutoff_bounds X hX).1
  principalLower X hX := (digital_nominal_cutoff_bounds X hX).2.1
  upper X hX := (digital_nominal_cutoff_bounds X hX).2.2

omit [GoldbachMajorCutoff] in
theorem digital_actual_major_floor_explicit :
    ∃ (C : GoldbachMajorCutoff) (L : ℝ) (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (@classModulus _ (@cappedGlobalModes C X L) globalLevel H m:ℝ) ≤ (X:ℝ)^(81/400:ℝ) →
        c*(X:ℝ) ≤ (@GoldbachWeightedException.majorCoefficient C X m).re) := by
  obtain ⟨θ,ht,ht1,hClass⟩ := fixedModulusClassBound_via_public_square
  have he : 0 < (1-θ)/40 := div_pos (sub_pos.mpr ht1) (by norm_num)
  letI : GoldbachMajorCutoff := digitalNominalCutoff
  obtain ⟨L,hL,hCap⟩ := exists_uniform_gap_cap he
  obtain ⟨C,η,hη,hSep⟩ := exists_majorCutoff_separated L
  letI : GoldbachMajorCutoff := C
  obtain ⟨H,c,hH,hc,hCore⟩ := digital_signed_floor_by_small_class
    ht ht1 hClass hη hL hSep (hCap.mono (fun X h => h C))
  refine ⟨C,L,H,c/2,hH,half_pos hc,?_⟩
  filter_upwards [hCore,signed_coefficient_error_le_eventually shortNearArcCorrection
      continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc] with X hcore herror
  intro m hm hev hmod
  have hfloor := hcore m hm hev hmod
  have hfloor' : c*(X:ℝ) ≤ (signedModelCoefficient shortNearArcCorrection X m).re := by
    with_unfolding_all exact hfloor
  have hh := (Complex.abs_re_le_norm
    (GoldbachWeightedException.majorCoefficient X m -
      signedModelCoefficient shortNearArcCorrection X m)).trans (herror m)
  have hl := (abs_le.mp hh).1
  simp only [Complex.sub_re] at hl
  linarith only [hfloor',hl]

end GoldbachSignedPairs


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
    _ ≤ (n : ℝ) / (n : ℝ) ^ (1/10 : ℝ) + (n : ℝ) ^ (4/5 : ℝ) := by
      have hterm := div_le_div_of_nonneg_left hn0.le (Real.rpow_pos_of_pos hn0 _) hS
      linarith only [hterm]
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





namespace GoldbachMirrorWord

namespace Radix

/-- Encode a fixed-width vector with the least significant digit first. -/
def encode (d L : ℕ) (f : Fin L → ℕ) : ℕ :=
  ∑ i, f i * d ^ i.val

private theorem encode_succ (d L : ℕ) (f : Fin (L + 1) → ℕ) :
    encode d (L + 1) f = f 0 + encode d L (fun i => f i.succ) * d := by
  simp only [encode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, pow_succ, ← Nat.mul_assoc, Finset.sum_mul]

theorem encode_lt (d L : ℕ) (f : Fin L → ℕ) (_hd : 2 ≤ d)
    (hf : ∀ i, f i < d) : encode d L f < d ^ L := by
  induction L with
  | zero => simp [encode]
  | succ L ih =>
    rw [encode_succ]
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
    calc
      _ < d + encode d L (fun i => f i.succ) * d := Nat.add_lt_add_right (hf 0) _
      _ = (encode d L (fun i => f i.succ) + 1) * d := by ring
      _ ≤ d ^ L * d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt htail)
      _ = _ := (pow_succ d L).symm

theorem digit_encode (d L : ℕ) (f : Fin L → ℕ) (hd : 2 ≤ d)
    (hf : ∀ i, f i < d) (i : Fin L) : encode d L f / d ^ i.val % d = f i := by
  have hd0 : 0 < d := by omega
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    have hdiv : encode d (L + 1) f / d = encode d L (fun j => f j.succ) := by
      rw [encode_succ, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (hf 0), zero_add]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [encode_succ, Nat.mod_eq_of_lt (hf 0)]
    · change encode d (L + 1) f / d ^ (j.val + 1) % d = f j.succ
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih (fun j => f j.succ) (fun j => hf j.succ) j

theorem encode_digits (d L n : ℕ) (hd : 2 ≤ d) (hn : n < d ^ L) :
    encode d L (fun i => n / d ^ i.val % d) = n := by
  have hd0 : 0 < d := by omega
  induction L generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp only [pow_zero] at hn; omega
    simp [encode, hn0]
  | succ L ih =>
    have hdiv : n / d < d ^ L := (Nat.div_lt_iff_lt_mul hd0).2 (by simpa [pow_succ] using hn)
    have htail : (fun i : Fin L => n / d ^ i.succ.val % d) =
        (fun i : Fin L => (n / d) / d ^ i.val % d) := by
      funext i
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [encode_succ, htail, ih (n / d) hdiv]
    simpa [Nat.mul_comm] using Nat.mod_add_div n d

end Radix

namespace Fold

open Finset

def half (L : ℕ) : ℕ := (L+1)/2

theorem half_index_lt {L : ℕ} (j : Fin (half L)) : j.val < L := by
  have hj := j.isLt
  unfold half at hj
  omega

/-- The nearer end of the two positions related by reversal. -/
def fold {L : ℕ} (i : Fin L) : Fin (half L) :=
  ⟨min i.val (L-1-i.val), by
    have hi := i.isLt
    unfold half
    omega⟩

def lowerIndex {L : ℕ} (j : Fin (half L)) : Fin L :=
  ⟨j.val, half_index_lt j⟩

def mirror {L : ℕ} (i : Fin L) : Fin L :=
  ⟨L-1-i.val, by
    have hi := i.isLt
    omega⟩

def weight (d L : ℕ) (j : Fin (half L)) : ℕ :=
  if 2*j.val+1 = L then d^j.val else d^j.val+d^(L-1-j.val)

theorem fold_lowerIndex {L : ℕ} (j : Fin (half L)) : fold (lowerIndex j) = j := by
  apply Fin.ext
  change min j.val (L-1-j.val) = j.val
  have hj := j.isLt
  unfold half at hj
  exact min_eq_left (by omega)

theorem fold_mirror {L : ℕ} (i : Fin L) : fold (mirror i) = fold i := by
  apply Fin.ext
  change min (L-1-i.val) (L-1-(L-1-i.val)) = min i.val (L-1-i.val)
  have hi := i.isLt
  rw [show L-1-(L-1-i.val) = i.val by omega, min_comm]

/-- The center has one position and every other folded index has two. -/
theorem fiber_eq {L : ℕ} (j : Fin (half L)) :
    (univ.filter (fun i : Fin L => fold i = j)) = {lowerIndex j, mirror (lowerIndex j)} := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hi
    have hf := congrArg Fin.val hi
    change min i.val (L-1-i.val) = j.val at hf
    have hiL := i.isLt
    rcases le_total i.val (L-1-i.val) with h | h
    · left
      apply Fin.ext
      change i.val = j.val
      rwa [min_eq_left h] at hf
    · right
      apply Fin.ext
      change i.val = L-1-j.val
      rw [min_eq_right h] at hf
      omega
  · rintro (rfl | rfl)
    · exact fold_lowerIndex j
    · exact (fold_mirror _).trans (fold_lowerIndex j)

theorem lower_eq_mirror_iff {L : ℕ} (j : Fin (half L)) :
    lowerIndex j = mirror (lowerIndex j) ↔ 2*j.val+1 = L := by
  have hj := half_index_lt j
  constructor
  · intro he
    have hv := congrArg Fin.val he
    change j.val = L-1-j.val at hv
    omega
  · intro he
    apply Fin.ext
    change j.val = L-1-j.val
    omega

theorem sum_fold (d L : ℕ) (f : Fin (half L) → ℕ) :
    (∑ i : Fin L, f (fold i)*d^i.val) = ∑ j : Fin (half L), f j*weight d L j := by
  rw [← Finset.sum_fiberwise univ fold (fun i : Fin L => f (fold i)*d^i.val)]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ i ∈ univ.filter (fun i : Fin L => fold i = j), f j*d^i.val := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by
      rw [← mul_sum, fiber_eq, weight]
      by_cases hj : 2*j.val+1 = L
      · rw [ite_eq_left hj, ← (lower_eq_mirror_iff j).mpr hj]
        simp [lowerIndex]
      · have hne : lowerIndex j ≠ mirror (lowerIndex j) :=
          fun h => hj ((lower_eq_mirror_iff j).mp h)
        rw [ite_eq_right hj, sum_insert (by simpa only [mem_singleton] using hne), sum_singleton]
        rfl

end Fold

open Finset
open scoped BigOperators

/-- A choice of one allowed digit at each folded position. -/
abbrev Mask (A : Finset ℕ) (k : ℕ) := Fin (Fold.half k) → ↥A

/-- The full digit vector obtained by reflecting a folded mask. -/
def digitVector {A : Finset ℕ} {k : ℕ} (u : Mask A k) (i : Fin k) : ℕ :=
  (u (Fold.fold i)).val

/-- The integer represented by a fixed-width palindrome, including any leading zeroes. -/
def value (b k : ℕ) {A : Finset ℕ} (u : Mask A k) : ℕ :=
  ∑ j : Fin (Fold.half k), (u j).val * Fold.weight b k j

/-- The palindrome box in the original integer representation. -/
noncomputable def box (b k : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (b ^ k)).filter (fun n => ∀ i < k,
    n / b ^ i % b ∈ A ∧ n / b ^ i % b = n / b ^ (k - 1 - i) % b)

theorem mem_box_iff {b k n : ℕ} {A : Finset ℕ} :
    n ∈ box b k A ↔ n < b ^ k ∧ ∀ i < k,
      n / b ^ i % b ∈ A ∧ n / b ^ i % b = n / b ^ (k - 1 - i) % b := by
  classical
  simp only [box, Finset.mem_filter, Finset.mem_range]

theorem encode_digitVector (b k : ℕ) {A : Finset ℕ} (u : Mask A k) :
    Radix.encode b k (digitVector u) = value b k u :=
  Fold.sum_fold b k (fun j => (u j).val)

private theorem digitVector_lt {b k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range b)
    (u : Mask A k) (i : Fin k) : digitVector u i < b :=
  Finset.mem_range.mp (hA (u (Fold.fold i)).property)

theorem value_lt {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b) (hA : A ⊆ Finset.range b)
    (u : Mask A k) : value b k u < b ^ k := by
  rw [← encode_digitVector b k u]
  exact Radix.encode_lt b k _ hb (digitVector_lt hA u)

theorem digit_value {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b) (hA : A ⊆ Finset.range b)
    (u : Mask A k) (i : Fin k) : value b k u / b ^ i.val % b = (u (Fold.fold i)).val := by
  rw [← encode_digitVector b k u]
  exact Radix.digit_encode b k _ hb (digitVector_lt hA u) i

theorem digit_value_lower {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hA : A ⊆ Finset.range b) (u : Mask A k) (j : Fin (Fold.half k)) :
    value b k u / b ^ j.val % b = (u j).val := by
  have h := digit_value hb hA u (Fold.lowerIndex j)
  rw [Fold.fold_lowerIndex] at h
  exact h

theorem value_mem_box {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b) (hA : A ⊆ Finset.range b)
    (u : Mask A k) : value b k u ∈ box b k A := by
  refine mem_box_iff.mpr ⟨value_lt hb hA u, ?_⟩
  intro i hi
  let p : Fin k := ⟨i, hi⟩
  have hLow := digit_value hb hA u p
  have hHigh := digit_value hb hA u (Fold.mirror p)
  constructor
  · change value b k u / b ^ p.val % b ∈ A
    rw [hLow]
    exact (u (Fold.fold p)).property
  · change value b k u / b ^ p.val % b = value b k u / b ^ (Fold.mirror p).val % b
    rw [hLow, hHigh, Fold.fold_mirror]

/-- Read the lower coordinates of a palindrome as allowed digits. -/
def decode {b k n : ℕ} {A : Finset ℕ} (hn : n ∈ box b k A) : Mask A k :=
  fun j => ⟨n / b ^ j.val % b, ((mem_box_iff.mp hn).2 j.val (Fold.half_index_lt j)).1⟩

theorem decode_value {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hA : A ⊆ Finset.range b) (u : Mask A k) :
    decode (value_mem_box hb hA u) = u := by
  funext j
  apply Subtype.ext
  exact digit_value_lower hb hA u j

theorem value_decode {b k n : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hn : n ∈ box b k A) : value b k (decode hn) = n := by
  obtain ⟨hnlt, hdigits⟩ := mem_box_iff.mp hn
  have hVec : digitVector (decode hn) = fun i : Fin k => n / b ^ i.val % b := by
    funext i
    change n / b ^ min i.val (k - 1 - i.val) % b = n / b ^ i.val % b
    by_cases hlow : i.val ≤ k - 1 - i.val
    · rw [min_eq_left hlow]
    · rw [min_eq_right (by omega : k - 1 - i.val ≤ i.val)]
      exact (hdigits i.val i.isLt).2.symm
  rw [← encode_digitVector b k (decode hn), hVec]
  exact Radix.encode_digits b k n hb hnlt

theorem value_injective {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hA : A ⊆ Finset.range b) : Function.Injective (value b k : Mask A k → ℕ) := by
  intro u v he
  funext j
  apply Subtype.ext
  rw [← digit_value_lower hb hA u j, ← digit_value_lower hb hA v j, he]

theorem image_value_univ {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hA : A ⊆ Finset.range b) :
    (Finset.univ : Finset (Mask A k)).image (value b k) = box b k A := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hn
    exact value_mem_box hb hA u
  · intro hn
    exact Finset.mem_image.mpr ⟨decode hn, Finset.mem_univ _, value_decode hb hn⟩

theorem mask_card (A : Finset ℕ) (k : ℕ) :
    (Finset.univ : Finset (Mask A k)).card = A.card ^ Fold.half k := by
  simp [Mask]

theorem box_card {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b) (hA : A ⊆ Finset.range b) :
    (box b k A).card = A.card ^ Fold.half k := by
  rw [← image_value_univ hb hA, Finset.card_image_of_injective _ (value_injective hb hA)]
  exact mask_card A k

theorem filtered_card {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b) (hA : A ⊆ Finset.range b)
    (P : ℕ → Prop) [DecidablePred P] :
    ((box b k A).filter P).card =
      ((Finset.univ : Finset (Mask A k)).filter (fun u => P (value b k u))).card := by
  classical
  let W := (Finset.univ : Finset (Mask A k)).filter (fun u => P (value b k u))
  have himage : W.image (value b k) = (box b k A).filter P := by
    ext n
    constructor
    · intro hn
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_filter.mpr ⟨value_mem_box hb hA u, (Finset.mem_filter.mp hu).2⟩
    · intro hn
      obtain ⟨hnBox, hnP⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_image.mpr ⟨decode hnBox, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        value_decode hb hnBox⟩
      rwa [value_decode hb hnBox]
  change _ = W.card
  rw [← himage, Finset.card_image_of_injective _ (value_injective hb hA)]

/-- Below the middle place the only possible fixed-width palindrome is zero. -/
theorem value_eq_zero_of_low {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hA : A ⊆ Finset.range b) (u : Mask A k) (hu : value b k u < b ^ (k / 2)) :
    value b k u = 0 := by
  let n := value b k u
  have hnMem : n ∈ box b k A := value_mem_box hb hA u
  obtain ⟨hnRange, hdigits⟩ := mem_box_iff.mp hnMem
  have hUpper (j : ℕ) (hj : k / 2 ≤ j) : n / b ^ j % b = 0 := by
    have hjPow : b ^ (k / 2) ≤ b ^ j := Nat.pow_le_pow_right (by omega) hj
    have hnLt : n < b ^ j := hu.trans_le hjPow
    rw [Nat.div_eq_of_lt hnLt, Nat.zero_mod]
  have hZero (i : Fin k) : n / b ^ i.val % b = 0 := by
    by_cases hi : k / 2 ≤ i.val
    · exact hUpper i.val hi
    · exact ((hdigits i.val i.isLt).2).trans (hUpper (k - 1 - i.val) (by omega))
  have hn := Radix.encode_digits b k n hb hnRange
  have hEncoded : Radix.encode b k (fun i => n / b ^ i.val % b) = 0 := by
    simp only [Radix.encode, hZero, zero_mul, Finset.sum_const_zero]
  exact hn.symm.trans hEncoded

theorem low_mask_card_le_one {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hA : A ⊆ Finset.range b) :
    ((Finset.univ : Finset (Mask A k)).filter (fun u => value b k u < b ^ (k / 2))).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro u hu v hv
  apply value_injective hb hA
  rw [value_eq_zero_of_low hb hA u (Finset.mem_filter.mp hu).2,
    value_eq_zero_of_low hb hA v (Finset.mem_filter.mp hv).2]

theorem low_uniform_mass {b k : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hA : A ⊆ Finset.range b) :
    (∑ _u ∈ (Finset.univ : Finset (Mask A k)).filter (fun u => value b k u < b ^ (k / 2)),
        (1 : ℝ) / (A.card : ℝ) ^ Fold.half k) ≤
      (1 : ℝ) / (A.card : ℝ) ^ Fold.half k := by
  classical
  have hcard := low_mask_card_le_one (k := k) hb hA
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans_eq (one_mul _)

end GoldbachMirrorWord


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

theorem chord_sq (x : ℝ) : chord x ^ 2 = 2 * (1 - Real.cos (2 * Real.pi * x)) := by
  have hunit : (phase x).re * (phase x).re + (phase x).im * (phase x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_phase, one_pow]
  have hreal : (phase x).re = Real.cos (2 * Real.pi * x) :=
    Complex.exp_ofReal_mul_I_re _
  rw [← hreal, chord, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith only [hunit]

theorem chord_le_abs (x : ℝ) : chord x ≤ 2*Real.pi * |x| := by
  unfold chord phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem chord_lipschitz (x y : ℝ) : |chord x - chord y| ≤ 2*Real.pi * |x-y| := by
  calc
    _ ≤ ‖(phase x - 1) - (phase y - 1)‖ :=
      abs_norm_sub_norm_le (phase x - 1) (phase y - 1)
    _ = chord (x-y) := by rw [chord_sub_eq]; congr 1; ring
    _ ≤ _ := chord_le_abs _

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

/-- Both end positions contribute to each mirror weight. -/
def mirrorWeight (b : ℝ) (k i : ℕ) : ℝ := b^i + b^(k-1-i)

theorem adjacent_mirror_weight (b : ℝ) {k i : ℕ} (hi : i + 1 < k) :
    b * mirrorWeight b k (i+1) - mirrorWeight b k i = (b^2 - 1)*b^i := by
  have h : k-1-i = (k-1-(i+1))+1 := by omega
  unfold mirrorWeight
  rw [h]
  simp only [pow_succ]
  ring

theorem adjacent_chord_sq (b : ℕ) (x y : ℝ) :
    chord ((b : ℝ)*y-x)^2 ≤ ((b : ℝ)+1) * ((b : ℝ)*chord y^2 + chord x^2) := by
  have ht : chord ((b : ℝ)*y-x) ≤ (b : ℝ)*chord y + chord x :=
    (chord_sub ((b : ℝ)*y) x).trans (add_le_add (chord_nat_mul b y) le_rfl)
  calc
    _ ≤ ((b : ℝ)*chord y + chord x)^2 := pow_le_pow_left₀ (chord_nonneg _) ht 2
    _ ≤ _ := by
      have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg (chord y - chord x))
      nlinarith only [hsq]

theorem adjacent_chord_energy (b r : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ range r, chord ((b : ℝ) * a (i+1) - a i)^2) ≤
      ((b : ℝ)+1)^2 * ∑ i ∈ range (r+1), chord (a i)^2 := by
  let v : ℕ → ℝ := fun i => chord (a i)^2
  let V := ∑ i ∈ range (r+1), v i
  have hunshift : (∑ i ∈ range r, v i) ≤ V :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ r)) (fun _ _ _ => sq_nonneg _)
  have hshift : (∑ i ∈ range r, v (i+1)) ≤ V := by
    dsimp only [V]
    rw [sum_range_succ']
    linarith only [sq_nonneg (chord (a 0))]
  calc
    _ ≤ ∑ i ∈ range r, ((b : ℝ)+1) * ((b : ℝ)*v (i+1) + v i) :=
      sum_le_sum (fun i _ => adjacent_chord_sq b (a i) (a (i+1)))
    _ = ((b : ℝ)+1) * ((b : ℝ)*(∑ i ∈ range r, v (i+1)) + ∑ i ∈ range r, v i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ((b : ℝ)+1) * ((b : ℝ)*V + V) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg b)) hunshift)
        (by positivity)
    _ = _ := by dsimp only [V,v]; ring

theorem mirror_chord_energy (b k : ℕ) (t : ℝ) :
    (∑ i ∈ range (k-1), chord (((b : ℝ)^2-1) * t * (b : ℝ)^i)^2) ≤
      ((b : ℝ)+1)^2 * ∑ i ∈ range k, chord (t*mirrorWeight (b : ℝ) k i)^2 := by
  by_cases hk : k=0
  · simp [hk]
  have he : k-1+1=k := by omega
  have h := adjacent_chord_energy b (k-1) (fun i => t*mirrorWeight (b : ℝ) k i)
  rw [he] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i hi
  have hib : i+1<k := by have := mem_range.mp hi; omega
  have harg : ((b : ℝ)^2-1)*t*(b : ℝ)^i =
      (b : ℝ)*(t*mirrorWeight (b : ℝ) k (i+1))-t*mirrorWeight (b : ℝ) k i := by
    calc
      _ = t*(((b : ℝ)^2-1)*(b : ℝ)^i) := by ring
      _ = t*((b : ℝ)*mirrorWeight (b : ℝ) k (i+1)-mirrorWeight (b : ℝ) k i) :=
        congrArg (fun z : ℝ => t*z) (adjacent_mirror_weight (b : ℝ) hib).symm
      _ = _ := by ring
  rw [harg]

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

/-- A complete rational grid overestimates the integral by at most one cell of
the Lipschitz bound. This formulation keeps the integer rotation inside g. -/
theorem grid_average_le_integral_add_lip (q : ℕ) (hq : 0 < q)
    {g : ℝ → ℝ} (hg : Continuous g) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |g x-g y| ≤ L*|x-y|) :
    (∑ j ∈ range q, g ((j : ℝ)/(q : ℝ))) / (q : ℝ) ≤
      (∫ x in (0 : ℝ)..1, g x) + L/(q : ℝ) := by
  let a : ℕ → ℝ := fun j => (j : ℝ)/(q : ℝ)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlen (j : ℕ) : a (j+1) - a j = 1/(q : ℝ) := by
    dsimp [a]
    push_cast
    rw [← sub_div]
    congr 1
    ring
  have hstep (j : ℕ) :
      g (a j)/(q : ℝ) ≤ (∫ t in a j..a (j+1), g t) + L/(q : ℝ)^2 := by
    have hab : a j ≤ a (j+1) := by
      exact sub_nonneg.mp ((hlen j).symm ▸ (one_div_nonneg.mpr hq0.le))
    have h : (∫ t in a j..a (j+1), g (a j)) ≤
        ∫ t in a j..a (j+1), g t + L/(q : ℝ) := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((hg.add continuous_const).intervalIntegrable _ _)
      intro t ht
      have hd₁ : |a j-t| = t-a j := by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
        ring
      have hd₂ : |a j-t| ≤ 1/(q : ℝ) := by
        rw [hd₁, ← hlen j]
        exact sub_le_sub_right ht.2 _
      have hh := (le_abs_self (g (a j)-g t)).trans
        ((hLip (a j) t).trans (mul_le_mul_of_nonneg_left hd₂ hL))
      change g (a j) ≤ g t + L/(q : ℝ)
      rw [mul_one_div] at hh
      linarith only [hh]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, hlen j] at h
    simp only [smul_eq_mul] at h
    convert h using 1 <;> field_simp [hq0.ne']
  have hint : (∑ j ∈ range q, ∫ t in a j..a (j+1), g t) =
      ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hg.intervalIntegrable _ _)]
    simp [a,hq0.ne']
  calc
    _ = ∑ j ∈ range q, g (a j)/(q : ℝ) := by simp [a, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ j ∈ range q, ((∫ t in a j..a (j+1), g t)+L/(q : ℝ)^2) :=
      sum_le_sum (fun j _ => hstep j)
    _ = _ := by
      rw [sum_add_distrib,hint,sum_const,card_range,nsmul_eq_mul]
      field_simp [hq0.ne']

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

/-- A telescoping product costs the sum of the frequency scales. -/
theorem radialProduct_lip_sum (b r : ℕ) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {L : ℝ}
    (hLip : ∀ x y, |g x-g y| ≤ L*|x-y|) (x y : ℝ) :
    |radialProduct b g r x-radialProduct b g r y| ≤
      (L*∑ i ∈ range r, (b : ℝ)^i)*|x-y| := by
  induction r with
  | zero => simp [radialProduct]
  | succ r ih =>
    let X := radialProduct b g r x
    let Y := radialProduct b g r y
    let U := g ((b : ℝ)^r*x)
    let V := g ((b : ℝ)^r*y)
    have hUt := hg ((b : ℝ)^r*x)
    have hYt := radialProduct_unit b r hg y
    have hscaled : |U-V| ≤ (L*(b : ℝ)^r)*|x-y| := by
      have h := hLip ((b : ℝ)^r*x) ((b : ℝ)^r*y)
      have he : |(b : ℝ)^r*x-(b : ℝ)^r*y| = (b : ℝ)^r*|x-y| := by
        rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)^r)]
      rw [he] at h
      simpa only [mul_assoc] using h
    rw [radialProduct_succ_last,radialProduct_succ_last,sum_range_succ]
    change |X*U-Y*V| ≤ (L*((∑ i ∈ range r, (b : ℝ)^i)+(b : ℝ)^r))*|x-y|
    have hleft : |X-Y| *U ≤ (L*∑ i ∈ range r, (b : ℝ)^i)*|x-y| :=
      (mul_le_of_le_one_right (abs_nonneg _) hUt.2).trans ih
    have hright : Y*|U-V| ≤ (L*(b : ℝ)^r)*|x-y| :=
      (mul_le_of_le_one_left (abs_nonneg _) hYt.2).trans hscaled
    calc
      _ = |(X-Y)*U+Y*(U-V)| := by congr 1; ring
      _ ≤ |(X-Y)*U|+|Y*(U-V)| := abs_add_le _ _
      _ = |X-Y| *U+Y*|U-V| := by
        have hU0 : 0 ≤ U := hUt.1
        have hY0 : 0 ≤ Y := hYt.1
        simp only [abs_mul,abs_of_nonneg hU0,abs_of_nonneg hY0]
      _ ≤ (L*∑ i ∈ range r, (b : ℝ)^i)*|x-y|+(L*(b : ℝ)^r)*|x-y| :=
        by linarith only [hleft,hright]
      _ = _ := by ring

theorem base_power_sum_le {b : ℕ} (hb : 2 ≤ b) (r : ℕ) :
    (∑ i ∈ range r, (b : ℝ)^i) ≤ (b : ℝ)^r := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ ≤ (b : ℝ)^r+(b : ℝ)^r := add_le_add ih le_rfl
      _ = (b : ℝ)^r*2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb2 (by positivity)

theorem radialProduct_lip {b : ℕ} (hb : 2 ≤ b) (r : ℕ) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |g x-g y| ≤ L*|x-y|) (x y : ℝ) :
    |radialProduct b g r x-radialProduct b g r y| ≤
      (L*(b : ℝ)^r)*|x-y| :=
  (radialProduct_lip_sum b r hg hLip x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (base_power_sum_le hb r) hL)
      (abs_nonneg _))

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

theorem radialProduct_rotated_grid {b q m : ℕ}
    (hb : 2 ≤ b) (hq : 0 < q) (hm : 0 < m) (r : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g 1)
    (hunit : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hgrid : ∀ t, ∑ j ∈ range b, g (t+(j : ℝ)/b) ≤ (b : ℝ)*α)
    (hLip : ∀ x y, |g x-g y| ≤ L*|x-y|) :
    (∑ j ∈ range q, radialProduct b g r ((m : ℝ)*((j : ℝ)/q)))/(q : ℝ) ≤
      α^r+(L*(b : ℝ)^r*(m : ℝ))/(q : ℝ) := by
  let F : ℝ → ℝ := fun t => radialProduct b g r ((m : ℝ)*t)
  have hFC : Continuous F :=
    (radialProduct_continuous b r hg).comp (continuous_const.mul continuous_id)
  have hFL (x y : ℝ) :
      |F x-F y| ≤ (L*(b : ℝ)^r*(m : ℝ))*|x-y| := by
    have h := radialProduct_lip hb r hunit hL hLip ((m : ℝ)*x) ((m : ℝ)*y)
    have he : |(m : ℝ)*x-(m : ℝ)*y| = (m : ℝ)*|x-y| := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
    rw [he] at h
    simpa only [mul_assoc] using h
  have hqg := grid_average_le_integral_add_lip q hq hFC (by positivity) hFL
  have hFI : (∫ t in (0 : ℝ)..1, F t) = ∫ t in (0 : ℝ)..1, radialProduct b g r t :=
    int_mul_integral _ (radialProduct_continuous b r hg) (radialProduct_periodic b r hper) m hm
  rw [hFI] at hqg
  exact hqg.trans (add_le_add (radialProduct_integral_le (by omega : 0 < b) r hg hper hunit hα hgrid) le_rfl)

theorem exp_lip_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x-Real.exp y| ≤ |x-y| := by
  have hdiff (t : ℝ) (_ht : t ∈ Set.Iic (0 : ℝ)) :
      DifferentiableAt ℝ Real.exp t := Real.differentiable_exp.differentiableAt
  have hbound (t : ℝ) (ht : t ∈ Set.Iic (0 : ℝ)) : ‖deriv Real.exp t‖ ≤ 1 := by
    rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr ht
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le hdiff hbound
      (show y ∈ Set.Iic (0 : ℝ) from hy) (show x ∈ Set.Iic (0 : ℝ) from hx)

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

theorem chord_sq_lip (x y : ℝ) : |chord x^2-chord y^2| ≤ 8*Real.pi*|x-y| := by
  have hsum0 : 0 ≤ chord x+chord y := add_nonneg (chord_nonneg _) (chord_nonneg _)
  have hsum4 : chord x+chord y ≤ 4 := by linarith only [chord_le_two x,chord_le_two y]
  calc
    _ = |(chord x-chord y)*(chord x+chord y)| := by congr 1; ring
    _ = |chord x-chord y| *(chord x+chord y) := by rw [abs_mul,abs_of_nonneg hsum0]
    _ ≤ (2*Real.pi*|x-y|)*4 :=
      mul_le_mul (chord_lipschitz x y) hsum4 hsum0 (by positivity)
    _ = _ := by ring

theorem chordEnvelope_lip {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    |chordEnvelope a x-chordEnvelope a y| ≤ (8*Real.pi*a)*|x-y| := by
  have hneg (t : ℝ) : -a*chord t^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)
  calc
    _ ≤ |-a*chord x^2 - -a*chord y^2| := exp_lip_nonpos (hneg x) (hneg y)
    _ = a*|chord x^2-chord y^2| := by
      rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg ha]
    _ ≤ a*(8*Real.pi*|x-y|) := mul_le_mul_of_nonneg_left (chord_sq_lip x y) ha
    _ = _ := by ring

/-- The short radial product averaged on a denominator grid, after a fixed
integer rotation. A power saving follows by choosing r proportional to log q
while keeping b to the r below q to the one half. -/
theorem chordEnvelope_short_grid {b : ℕ} (hb : 2 ≤ b) {a : ℝ} (ha : 0 < a) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ {q m : ℕ}, 0 < q → 0 < m → ∀ r : ℕ,
      (∑ j ∈ range q, radialProduct b (chordEnvelope a) r ((m : ℝ)*((j : ℝ)/q)))/(q : ℝ) ≤
        α^r+((8*Real.pi*a)*(b : ℝ)^r*(m : ℝ))/(q : ℝ) := by
  obtain ⟨gap,hgap,hgrid⟩ := exists_grid_exp_gap hb
  let z := Real.exp (-a*(gap/2)^2)
  let α := (1+((b : ℝ)-1)*z)/(b : ℝ)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 := zero_lt_one.trans hb1
  have hzpos : 0 < z := Real.exp_pos _
  have hzlt : z < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sq_pos_of_pos (by positivity : 0 < gap/2))
  have hαpos : 0 < α := div_pos (by positivity) hb0
  have hαlt : α < 1 := by
    dsimp only [α]
    apply (div_lt_iff₀ hb0).mpr
    have hh := mul_lt_mul_of_pos_left hzlt (sub_pos.mpr hb1)
    linarith only [hh]
  have hbα : (b : ℝ)*α = 1+((b : ℝ)-1)*z := by
    dsimp only [α]
    field_simp [hb0.ne']
  refine ⟨α,hαpos,hαlt,?_⟩
  intro q m hq hm r
  apply radialProduct_rotated_grid hb hq hm r (chordEnvelope_continuous a)
    (chordEnvelope_periodic a) (chordEnvelope_unit ha.le) hαpos.le
      (by positivity) ?_ (chordEnvelope_lip ha.le)
  intro t
  rw [hbα]
  exact hgrid a ha t

/-- Orthogonality on a complete residue grid. Adapted from the internal
complete_phase_sum in Conjectures.Goldbach.FiniteMajorFixedModelBounds. -/
theorem complete_phase_sum (q n : ℕ) (hq : 0 < q) :
    ∑ j ∈ range q, phase ((n : ℝ)*(j : ℝ)/q) =
      if q ∣ n then (q : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * n / q)
  have hz : z = 1 ↔ q ∣ n := Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hq.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow (j : ℕ) : phase ((n : ℝ)*(j : ℝ)/q) = z^j := by
    rw [← Complex.exp_nat_mul]
    unfold phase
    push_cast
    congr 1
    field_simp
  simp_rw [hpow]
  by_cases h : q ∣ n
  · simp [h,hz.mpr h]
  · simp only [h,ite_false]
    have hzm : z^q=1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ)*(2*Real.pi*Complex.I*n/q) = n*(2*Real.pi*Complex.I) := by
        field_simp
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I n
    have hs := geom_sum_mul z q
    rw [hzm,sub_self] at hs
    exact (mul_eq_zero.mp hs).resolve_right
      (sub_ne_zero.mpr (fun hz1 => h (hz.mp hz1)))

theorem divisor_weight_le_phase_average {ι : Type*} (T : Finset ι) (n : ι → ℕ)
    (w : ι → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i) {q : ℕ} (hq : 0 < q) :
    (∑ i ∈ T.filter (fun i => q ∣ n i), w i) ≤
      (∑ j ∈ range q, ‖∑ i ∈ T, (w i : ℂ)*phase ((n i : ℝ)*(j : ℝ)/q)‖)/(q : ℝ) := by
  let S := T.filter (fun i => q ∣ n i)
  let F (j : ℕ) : ℂ := ∑ i ∈ T, (w i : ℂ)*phase ((n i : ℝ)*(j : ℝ)/q)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs0 : 0 ≤ ∑ i ∈ S, w i := sum_nonneg (fun i hi => hw i (mem_filter.mp hi).1)
  have hsum : (∑ j ∈ range q, F j) = (((q : ℝ)*(∑ i ∈ S, w i : ℝ) : ℝ) : ℂ) := by
    calc
      _ = ∑ i ∈ T, (w i : ℂ)*(∑ j ∈ range q, phase ((n i : ℝ)*(j : ℝ)/q)) := by
        unfold F
        rw [sum_comm]
        simp_rw [Finset.mul_sum]
      _ = ∑ i ∈ T, if q ∣ n i then (q : ℂ)*(w i : ℂ) else 0 := by
        apply sum_congr rfl
        intro i _
        rw [complete_phase_sum q (n i) hq]
        by_cases h : q ∣ n i <;> simp [h,mul_comm]
      _ = _ := by
        rw [← sum_filter,← Finset.mul_sum]
        push_cast; rfl
  have hn := norm_sum_le (range q) F
  rw [hsum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hq0.le hs0)] at hn
  change (∑ i ∈ S, w i) ≤ (∑ j ∈ range q, ‖F j‖)/(q : ℝ)
  apply (le_div_iff₀ hq0).mpr
  simpa only [mul_comm] using hn

end

end DigitalMirrorChord

open Finset MeasureTheory GoldbachTripleMomentCharacter

namespace GoldbachDigitalMirror

noncomputable def digitAverage (D : Finset ℕ) (t : ℝ) : ℂ :=
  (∑ d : ↥D, E ((d.val:ℝ)*t))/(D.card:ℂ)

theorem digitProductFourier {J : Type*} [Fintype J] [dec : DecidableEq J] (D : Finset ℕ) (w : J → ℕ) (t : ℝ) :
    digitalWeightedFourier
      (fun x : J → ↥D => (∑ i, (x i).val * w i : ℕ))
      (fun _ => ((D.card:ℝ)^Fintype.card J)⁻¹) t
      = ∏ i : J, digitAverage D ((w i:ℝ)*t)  := by
  let a (u : J → ↥D) : ℕ := ∑ i, (u i).val * w i
  have e (u : J → ↥D) : E ((a u:ℝ)*t) =
      ∏ i : J, E (((u i).val:ℝ)*((w i:ℝ)*t)) := by
    unfold E
    rw [← Complex.exp_sum]
    congr 1
    dsimp [a]
    push_cast
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  unfold digitalWeightedFourier digitAverage
  simp only [Int.cast_natCast,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp_rw [show ∀ u : J → ↥D,
      E (((∑ i, (u i).val*w i : ℕ):ℝ)*t) =
      ∏ i : J, E (((u i).val:ℝ)*((w i:ℝ)*t)) from e]
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  let f (i : J) (d : ↥D) := E ((d.val:ℝ)*((w i:ℝ)*t))
  have hf := Fintype.prod_sum f
  rw [← Finset.mul_sum]
  change ((D.card:ℂ)^Fintype.card J)⁻¹ * (∑ x : J → ↥D, ∏ i, f i (x i)) =
    (∏ i, ∑ d : ↥D, f i d) * ((D.card:ℂ)⁻¹)^Fintype.card J
  rw [← hf,inv_pow,mul_comm]

end GoldbachDigitalMirror
open Finset MeasureTheory GoldbachMirrorWord DigitalMirrorChord

namespace GoldbachDigitalMirror

private theorem fold_chord_energy (b k : ℕ) (t : ℝ) :
    (∑ i : Fin k, chord (t*mirrorWeight (b:ℝ) k i.val)^2) ≤
      4*∑ j : Fin (Fold.half k), chord (t*(Fold.weight b k j:ℝ))^2 := by
  classical
  let g (i : Fin k) := chord (t*mirrorWeight (b:ℝ) k i.val)^2
  let w (j : Fin (Fold.half k)) := chord (t*(Fold.weight b k j:ℝ))^2
  change (∑ i, g i) ≤ 4*∑ j, w j
  rw [← sum_fiberwise univ Fold.fold g,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [Fold.fiber_eq]
  let j₀ := Fold.lowerIndex j
  let j₁ := Fold.mirror j₀
  change (∑ i ∈ ({j₀,j₁}:Finset (Fin k)), g i) ≤ 4*w j
  have j₀val : j₀.val = j.val := rfl
  have j₁val : j₁.val = k-1-j.val := rfl
  have jk := Fold.half_index_lt j
  have j₁lt : j₁.val < k := j₁.isLt
  have g_equal : g j₁ = g j₀ := by
    dsimp [g,mirrorWeight]
    rw [j₁val,j₀val,show k-1-(k-1-j.val) = j.val by omega,add_comm ((b:ℝ)^(k-1-j.val))]
  by_cases hcenter : 2*j.val+1=k
  · have he : j₀=j₁ := (Fold.lower_eq_mirror_iff j).mpr hcenter
    rw [← he]
    have eqFin : ({j₀,j₀}:Finset (Fin k)) = {j₀} := by
      ext i
      simp
    rw [eqFin,Finset.sum_singleton]
    have gv : g j₀ = chord (2*(t*(b:ℝ)^(j.val)))^2 := by
      dsimp only [g,mirrorWeight]
      rw [j₀val,show k-1-j.val = j.val by omega]
      congr 2
      ring
    have wv : w j = chord (t*(b:ℝ)^j.val)^2 := by
      dsimp [w,Fold.weight]
      rw [if_pos hcenter]
      push_cast
      rfl
    rw [gv,wv]
    have h := chord_nat_mul 2 (t*(b:ℝ)^j.val)
    norm_num at h
    calc
      _ ≤ (2*chord (t*(b:ℝ)^j.val))^2 :=
        pow_le_pow_left₀ (chord_nonneg _) h _
      _ = _ := by ring
  · have hn : j₀ ≠ j₁ := fun he => hcenter ((Fold.lower_eq_mirror_iff j).mp he)
    rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,g_equal]
    have gv : g j₀ = w j := by
      dsimp [g,w,mirrorWeight,Fold.weight]
      rw [if_neg hcenter,j₀val]
      push_cast
      rfl
    rw [gv]
    nlinarith only [sq_nonneg (chord (t*(Fold.weight b k j:ℝ)))]

private theorem fold_chord_energy_range (b k : ℕ) (t : ℝ) :
    (∑ i ∈ range (k-1), chord (((b:ℝ)^2-1)*t*(b:ℝ)^i)^2) ≤
      (4*((b:ℝ)+1)^2)*∑ j : Fin (Fold.half k), chord (t*(Fold.weight b k j:ℝ))^2 := by
  have hFold := fold_chord_energy b k t
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => chord (t*mirrorWeight (b:ℝ) k i)^2)] at hFold
  exact (mirror_chord_energy b k t).trans
    ((mul_le_mul_of_nonneg_left hFold (sq_nonneg ((b:ℝ)+1))).trans_eq (by ring))

set_option maxHeartbeats 800000 in
private theorem digitFoldProductDecay {b k : ℕ} (_bpos : 2 ≤ b) (D : Finset ℕ)
    {d0 d1 : ℕ} (hd0 : d0 ∈ D) (hd1 : d1 ∈ D) (hlt : d0 < d1) (t : ℝ) :
    ‖∏ i : Fin (Fold.half k), DigitalMirrorChord.digitAverage D ((Fold.weight b k i:ℝ)*t)‖ ≤
      Real.exp (-(1/(16*(D.card:ℝ)*((b:ℝ)+1)^2))*
        ∑ i ∈ range (k-1),
          chord (((b:ℝ)^2-1)*(((d1-d0:ℕ):ℝ)*t)*(b:ℝ)^i)^2) := by
  let u : ℝ := ((d1-d0:ℕ):ℝ)*t
  let f (j : Fin (Fold.half k)) := chord (u*(Fold.weight b k j:ℝ))^2
  have dpos : 0 < (D.card:ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨d0,hd0⟩)
  have b0 : 0 ≤ (b:ℝ) := by positivity
  have bp : 0 < (b:ℝ)+1 := by linarith only [b0]
  have hdiv : 0 < 4*(D.card:ℝ) := by positivity
  have hinv : 0 < 1/(16*(D.card:ℝ)*((b:ℝ)+1)^2) := by positivity
  have term (i : Fin (Fold.half k)) :
      ‖DigitalMirrorChord.digitAverage D ((Fold.weight b k i:ℝ)*t)‖ ≤
        Real.exp (-(f i / (4*(D.card:ℝ)))) := by
    have hArg : ((d1:ℝ)-(d0:ℝ))*((Fold.weight b k i:ℝ)*t) =
        u*(Fold.weight b k i:ℝ) := by
      dsimp [u]
      rw [Nat.cast_sub hlt.le]
      ring
    simpa only [f,hArg] using
      (digit_average_decay D hd0 hd1 hlt.ne ((Fold.weight b k i:ℝ)*t))
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => term i)).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have fsum : (∑ i : Fin (Fold.half k), -(f i/(4*(D.card:ℝ)))) =
      -(1/(4*(D.card:ℝ)))*(∑ i : Fin (Fold.half k), f i) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [fsum]
  have hn := mul_le_mul_of_nonneg_left (fold_chord_energy_range b k u) hinv.le
  change _ ≤ (1/(16*(D.card:ℝ)*((b:ℝ)+1)^2))*((4*((b:ℝ)+1)^2)*(∑ j, f j)) at hn
  rw [← mul_assoc (1/(16*(D.card:ℝ)*((b:ℝ)+1)^2)) (4*((b:ℝ)+1)^2)] at hn
  have hfactor :
      (1/(16*(D.card:ℝ)*((b:ℝ)+1)^2))*(4*((b:ℝ)+1)^2) = 1/(4*(D.card:ℝ)) := by
    field_simp [dpos.ne',bp.ne'] <;> ring
  rw [hfactor] at hn
  linarith only [hn]

end GoldbachDigitalMirror
open Finset Filter MeasureTheory GoldbachMirrorWord DigitalMirrorChord
open scoped Topology

namespace GoldbachDigitalMirror

private theorem digitAverage_eq (D : Finset ℕ) (x : ℝ) :
    GoldbachDigitalMirror.digitAverage D x = DigitalMirrorChord.digitAverage D x := by
  unfold GoldbachDigitalMirror.digitAverage DigitalMirrorChord.digitAverage
  congr 1
  exact Finset.sum_coe_sort D (fun d => DigitalMirrorChord.phase ((d:ℝ)*x))

private theorem radial_product_eq_kernel (b n : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    digitalProductKernel b g n t = ∏ i ∈ range n, g ((b:ℝ)^i*t) := by
  induction n generalizing t with
  | zero => simp [digitalProductKernel]
  | succ n ih =>
    rw [prod_range_succ',digitalProductKernel,ih,pow_zero,one_mul,mul_comm]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [pow_succ,mul_assoc]

private theorem radialGridContract {b : ℕ} (hb : 2 ≤ b) (a : ℝ) (ha : 0 < a)
    (β : ℝ) (hβ : 0 ≤ β) (gap : ℝ)
    (hGrid : ∀ x : ℝ,
      (∑ j ∈ range b, Real.exp (-a*chord (x+(j:ℝ)/b)^2)) ≤
        1+((b:ℝ)-1)*Real.exp (-a*(gap/2)^2))
    (hβGrid : 1+((b:ℝ)-1)*Real.exp (-a*(gap/2)^2) ≤ (b:ℝ)*β)
    (n : ℕ) (L : ℕ) (hL : 0 < L) :
    (∫ t in (0:ℝ)..1,
      Real.exp (-a*∑ i ∈ range n, chord ((L:ℝ)*t*(b:ℝ)^i)^2)) ≤ β^n := by
  let g (x : ℝ) := Real.exp (-a*chord x^2)
  have hc : Continuous g := continuous_const.mul (chord_continuous.pow 2) |>.rexp
  have hp : Function.Periodic g 1 := fun x => by dsimp [g]; rw [chord_periodic x]
  have hnon (x : ℝ) : 0 ≤ g x := (Real.exp_pos _).le
  have hGrid' (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
        (∑ j ∈ range b, g ((x+(j:ℝ))/b)) ≤ (b:ℝ)*β := by
    have eq : (∑ j ∈ range b, g ((x+(j:ℝ))/b)) =
      ∑ j ∈ range b, g (x/b+(j:ℝ)/b) := by
        apply sum_congr rfl
        intro j _
        rw [add_div]
    rw [eq]
    exact (hGrid (x/b)).trans hβGrid
  have h := digitalProductKernel_integral_bound b (by omega) hc hp hnon β hβ hGrid' n
  have hk := digitalProductKernel_continuous b hc n
  have hpk := digitalProductKernel_periodic b hp n
  have eq (t : ℝ) :
      Real.exp (-a*∑ i ∈ range n,chord ((L:ℝ)*t*(b:ℝ)^i)^2) =
        digitalProductKernel b g n ((L:ℝ)*t) := by
    rw [radial_product_eq_kernel,Finset.mul_sum,Real.exp_sum]
    apply prod_congr rfl
    intro i _
    simp only [g,mul_comm ((L:ℝ)*t) ((b:ℝ)^i)]
  simp_rw [eq]
  rw [int_mul_integral (digitalProductKernel b g n) hk hpk L hL]
  exact h

private theorem mirrorHighMoment {b : ℕ} (hb : 2 ≤ b) (D : Finset ℕ)
    {d0 d1 : ℕ} (hd0 : d0 ∈ D) (hd1 : d1 ∈ D) (hlt : d0 < d1) :
    ∃ s : ℕ, 0 < s ∧ ∀ k : ℕ, 80 ≤ k →
      (∫ t in (0:ℝ)..1, ‖digitalWeightedFourier
        (fun u : Mask D k => (value b k u:ℤ))
        (fun _ => ((D.card:ℝ)^(Fold.half k))⁻¹) t‖^(2*s))
        ≤ ((b:ℝ)^k)^(-39/40:ℝ) := by
  have b1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have b0 : (0:ℝ) < b := zero_lt_one.trans b1
  have D0 : 0 < (D.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨d0,hd0⟩)
  let c := 1/(16*(D.card:ℝ)*((b:ℝ)+1)^2)
  have c0 : 0 < c := by dsimp [c]; positivity
  let L := (b^2-1)*(d1-d0)
  have L0 : 0 < L := by
    have b2 : 1 < b^2 := by nlinarith
    exact Nat.mul_pos (Nat.sub_pos_of_lt b2) (Nat.sub_pos_of_lt hlt)
  have LR : (L:ℝ) = ((b:ℝ)^2-1)*((d1-d0:ℕ):ℝ) := by
    dsimp [L]
    push_cast [show 1 ≤ b^2 by nlinarith]
    rfl
  obtain ⟨gap,hgap,hGrid⟩ := exists_grid_exp_gap hb
  let z := Real.exp (-(2*c)*(gap/2)^2)
  have z0 : 0 < z := Real.exp_pos _
  have z1 : z < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith only [c0]) (by positivity)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one z0.le z1
  have hq : 0 < ((b:ℝ)^(1/80:ℝ)-1)/((b:ℝ)-1) :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow b1 (by norm_num))) (sub_pos.mpr b1)
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (lim.eventually (Iio_mem_nhds hq))
  let s := max 1 s₀
  have hs : 0 < s := by dsimp [s]; omega
  have hS := (hs₀ s (le_max_right _ _)).le
  let a : ℝ := (2*(s:ℝ))*c
  have a0 : 0 < a := by have : 0 < (s:ℝ) := Nat.cast_pos.mpr hs; dsimp [a]; positivity
  let β := (b:ℝ)^(-79/80:ℝ)
  have hβ : 0 ≤ β := Real.rpow_nonneg b0.le _
  have hβGrid : 1+((b:ℝ)-1)*Real.exp (-a*(gap/2)^2) ≤ (b:ℝ)*β := by
    have ze : Real.exp (-a*(gap/2)^2) = z^s := by
      dsimp [a,z]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [ze]
    have be : (b:ℝ)*β = (b:ℝ)^(1/80:ℝ) := by
      dsimp [β]
      calc
        _ = (b:ℝ)^(1:ℝ)*(b:ℝ)^(-79/80:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add b0]; norm_num
    rw [be]
    have rhs := (le_div_iff₀ (sub_pos.mpr b1)).mp hS
    linarith only [rhs]
  refine ⟨s,hs,?_⟩
  intro k hk
  let F (t : ℝ) := digitalWeightedFourier
        (fun u : Mask D k => (value b k u:ℤ))
        (fun _ => ((D.card:ℝ)^(Fold.half k))⁻¹) t
  have Fcont : Continuous F := by
    dsimp [F,digitalWeightedFourier,GoldbachTripleMomentCharacter.E]
    fun_prop
  have P (t : ℝ) :
      ‖F t‖^(2*s) ≤ Real.exp (-a*∑ i ∈ range (k-1),chord ((L:ℝ)*t*(b:ℝ)^i)^2) := by
    have Ft : F t = ∏ i : Fin (Fold.half k),
        DigitalMirrorChord.digitAverage D ((Fold.weight b k i:ℝ)*t) := by
      simpa only [F,Mask,value,Fintype.card_fin,digitAverage_eq] using
        (digitProductFourier (dec := instDecidableEqFin (Fold.half k)) D (Fold.weight b k) t)
    rw [Ft]
    have d := digitFoldProductDecay (k := k) hb D hd0 hd1 hlt t
    have d2 := pow_le_pow_left₀ (norm_nonneg _) d (2*s)
    refine d2.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [a,c,LR,Nat.cast_mul,Nat.cast_ofNat]
    ring_nf
  have Rcont : Continuous (fun t : ℝ =>
    Real.exp (-a*∑ i ∈ range (k-1),chord ((L:ℝ)*t*(b:ℝ)^i)^2)) := by
    apply Continuous.rexp
    apply continuous_const.mul
    refine continuous_finsetSum (range (k-1)) (fun i _ => ?_)
    have h : Continuous (fun t : ℝ => (L:ℝ)*t*(b:ℝ)^i) := by fun_prop
    exact (chord_continuous.comp h).pow 2
  refine (intervalIntegral.integral_mono_on (by norm_num)
    ((Fcont.norm.pow _).intervalIntegrable _ _) (Rcont.intervalIntegrable _ _)
    (fun t _ => P t)).trans ?_
  refine (radialGridContract hb a a0 β hβ gap (hGrid a a0) hβGrid (k-1) L L0).trans ?_
  dsimp [β]
  rw [← Real.rpow_mul_natCast b0.le,← Real.rpow_natCast_mul b0.le]
  apply Real.rpow_le_rpow_of_exponent_le b1.le
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  have hkr : (80:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hkr]

end GoldbachDigitalMirror
open Finset Filter MeasureTheory GoldbachMirrorWord DigitalMirrorChord

namespace GoldbachDigitalMirror

private theorem mirrorUniformResidueBound {b : ℕ} (hb : 2 ≤ b) (D : Finset ℕ)
    {d0 d1 : ℕ} (hd0 : d0 ∈ D) (hd1 : d1 ∈ D) (hlt : d0 < d1) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (k q H ℓ : ℕ), 0 < q → 0 < H → ℓ ≤ k-1 →
        (∑ u ∈ (univ : Finset (Mask D k)).filter (fun u => q ∣ H*value b k u),
          ((D.card:ℝ)^(Fold.half k))⁻¹)
          ≤ α^ℓ+(C*(H:ℝ)*(b:ℝ)^ℓ)/(q:ℝ) := by
  classical
  let c := 1/(16*(D.card:ℝ)*((b:ℝ)+1)^2)
  let L := (b^2-1)*(d1-d0)
  have dp : 0 < (D.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨d0,hd0⟩)
  have cp : 0 < c := by dsimp [c]; positivity
  have bSq : 1 < b^2 := by nlinarith
  have L0 : 0 < L := Nat.mul_pos (Nat.sub_pos_of_lt bSq) (Nat.sub_pos_of_lt hlt)
  have LR : (L:ℝ) = ((b:ℝ)^2-1)*((d1-d0:ℕ):ℝ) := by
    dsimp [L]
    rw [Nat.cast_mul,Nat.cast_sub bSq.le,Nat.cast_pow,Nat.cast_one]
  obtain ⟨α,hα0,hα1,hgrid⟩ := chordEnvelope_short_grid hb cp
  refine ⟨α,8*Real.pi*c*(L:ℝ),hα0,hα1,by positivity,?_⟩
  intro k q H ℓ hq hH hℓ
  let m : ℕ := L*H
  let T : Finset (Mask D k) := univ
  let n (u : Mask D k) : ℕ := H*value b k u
  let w : ℝ := ((D.card:ℝ)^(Fold.half k))⁻¹
  have w0 : 0 ≤ w := by dsimp [w]; positivity
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have ortho := divisor_weight_le_phase_average T n (fun _ => w) (fun _ _ => w0) hq
  have P (j : ℕ) :
      ‖∑ u ∈ T, (w:ℂ)*phase ((n u:ℝ)*(j:ℝ)/q)‖ ≤
        radialProduct b (chordEnvelope c) ℓ ((m:ℝ)*((j:ℝ)/q)) := by
    let t := (H:ℝ)*((j:ℝ)/q)
    have e :
      (∑ u ∈ T, (w:ℂ)*phase ((n u:ℝ)*(j:ℝ)/q)) =
        digitalWeightedFourier (fun u : Mask D k => (value b k u:ℤ)) (fun _ => w) t := by
      change _ = ∑ u : Mask D k, (w:ℂ)*GoldbachTripleMomentCharacter.E
        (((value b k u:ℤ):ℝ)*t)
      apply sum_congr rfl
      intro u _
      simp only [Int.cast_natCast]
      congr 2
      dsimp [n,t]
      push_cast
      ring
    rw [e]
    have fe : digitalWeightedFourier (fun u : Mask D k => (value b k u:ℤ)) (fun _ => w) t =
        ∏ i : Fin (Fold.half k), DigitalMirrorChord.digitAverage D ((Fold.weight b k i:ℝ)*t) := by
      simpa only [value,Mask,w,Fintype.card_fin,digitAverage_eq] using
        (digitProductFourier (dec := instDecidableEqFin (Fold.half k)) D (Fold.weight b k) t)
    rw [fe]
    refine (digitFoldProductDecay hb D hd0 hd1 hlt t).trans ?_
    simp only [radialProduct,chordEnvelope,← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    have he : (∑ i ∈ range ℓ, chord ((b:ℝ)^i*((m:ℝ)*((j:ℝ)/q)))^2) =
      ∑ i ∈ range ℓ, chord (((b:ℝ)^2-1)*(((d1-d0:ℕ):ℝ)*t)*(b:ℝ)^i)^2 := by
      apply sum_congr rfl
      intro i _
      congr 2
      dsimp [m,t]
      rw [Nat.cast_mul,LR]
      ring
    rw [he]
    have hsub := sum_le_sum_of_subset_of_nonneg (range_mono hℓ)
      (fun i _ _ => sq_nonneg
        (chord (((b:ℝ)^2-1)*(((d1-d0:ℕ):ℝ)*t)*(b:ℝ)^i)))
    exact mul_le_mul_of_nonpos_left hsub (neg_nonpos.mpr cp.le)
  have plt := sum_le_sum (s := range q) (fun j _ => P j)
  calc
    _ ≤ _ := ortho
    _ ≤ _ := div_le_div_of_nonneg_right plt q0.le
    _ ≤ α^ℓ+((8*Real.pi*c)*(b:ℝ)^ℓ*(m:ℝ))/(q:ℝ) :=
      hgrid hq (Nat.mul_pos L0 hH) ℓ
    _ = _ := by dsimp [m]; push_cast; ring

end GoldbachDigitalMirror
open Finset MeasureTheory GoldbachMirrorWord
open scoped Classical

namespace GoldbachDigitalMirror

private def mirrorBad (n : ℕ) : Prop :=
  Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)

private theorem mirrorCountFromMass {b : ℕ} (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ range b) (hD2 : 2 ≤ D.card) (A η : ℝ) (hA : 0 < A) (hη : 0 < η) (K : ℕ)
    (hMass : ∀ k : ℕ, K ≤ k →
      (∑ u ∈ (univ : Finset (Mask D k)).filter (fun u => mirrorBad (value b k u)),
        ((D.card:ℝ)^(Fold.half k))⁻¹) ≤ A*(b:ℝ)^(-η*(k:ℝ))) :
    ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ k : ℕ,
      ((((box b k D).filter mirrorBad).card:ℕ):ℝ) ≤ C*(1+((box b k D).card:ℝ))^(1-δ) := by
  classical
  let B : ℝ := b
  have B1 : 1 < B := by dsimp [B]; exact_mod_cast (show 1 < b by omega)
  have B0 := zero_lt_one.trans B1
  let δ := min η (1/2)
  have δ0 : 0 < δ := lt_min hη (by norm_num)
  have δ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ : δ ≤ η := min_le_left _ _
  let C := A+(B^K)^δ
  have H0 : 0 < (B^K)^δ := Real.rpow_pos_of_pos (pow_pos B0 _) _
  have C0 : 0 < C := add_pos hA H0
  refine ⟨δ,C,δ0,δ1,C0,?_⟩
  intro k
  let S := box b k D
  let E := S.filter mirrorBad
  let x : ℝ := S.card
  have hx : x = (D.card:ℝ)^(Fold.half k) := by
    dsimp [x,S]
    exact_mod_cast (box_card (k := k) hb hD)
  have x0 : 0 < x := by
    rw [hx]
    exact pow_pos (by exact_mod_cast (show 0 < D.card by omega)) _
  have X : x ≤ B^k := by
    have bc : S.card ≤ b^k := (card_le_card (fun n hn => mem_range.mpr (mem_box_iff.mp hn).1)).trans_eq (card_range _)
    dsimp [x,B]
    exact_mod_cast bc
  have Ebound : (E.card:ℝ) ≤ x := by
    dsimp [x,E]
    exact_mod_cast (card_filter_le S mirrorBad)
  have split : x = x^δ*x^(1-δ) := by rw [← Real.rpow_add x0]; simp
  have fac0 : 0 ≤ x^(1-δ) := Real.rpow_nonneg x0.le _
  have Cbound : (E.card:ℝ) ≤ C*x^(1-δ) := by
    by_cases ht : K ≤ k
    · let T := (univ : Finset (Mask D k)).filter (fun u => mirrorBad (value b k u))
      have nx : (∑ _u ∈ T, x⁻¹) = (E.card:ℝ)*x⁻¹ := by
        have e := filtered_card (k := k) hb hD mirrorBad
        change E.card = T.card at e
        simp [nsmul_eq_mul,e]
      have h := hMass k ht
      change (∑ _u ∈ T, ((D.card:ℝ)^(Fold.half k))⁻¹) ≤ A*B^(-η*(k:ℝ)) at h
      rw [← hx,nx,← div_eq_mul_inv] at h
      have hpart := (div_le_iff₀ x0).mp h
      have hp : x^δ ≤ B^(δ*(k:ℝ)) := by
        have hp' := Real.rpow_le_rpow x0.le X δ0.le
        rw [← Real.rpow_natCast,← Real.rpow_mul B0.le,mul_comm (k:ℝ)] at hp'
        exact hp'
      have hm : B^(-η*(k:ℝ))*B^(δ*(k:ℝ)) ≤ 1 := by
        rw [← Real.rpow_add B0,← Real.rpow_zero B]
        apply Real.rpow_le_rpow_of_exponent_le B1.le
        have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ) (Nat.cast_nonneg k : (0:ℝ)≤k)
        linarith only [h]
      have fact : A*B^(-η*(k:ℝ))*x^δ ≤ A := by
        calc
          _ ≤ A*B^(-η*(k:ℝ))*B^(δ*(k:ℝ)) := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = A*(B^(-η*(k:ℝ))*B^(δ*(k:ℝ))) := by ring
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hm hA.le
      calc
        _ ≤ A*B^(-η*(k:ℝ))*x := hpart
        _ = (A*B^(-η*(k:ℝ))*x^δ)*x^(1-δ) := by nth_rw 1 [split]; ring
        _ ≤ A*x^(1-δ) := mul_le_mul_of_nonneg_right fact fac0
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right H0.le) fac0
    · have h' : k ≤ K := (lt_of_not_ge ht).le
      have hxK : x ≤ B^K := X.trans (pow_le_pow_right₀ B1.le h')
      have hxKD : x^δ ≤ (B^K)^δ := Real.rpow_le_rpow x0.le hxK δ0.le
      calc
        _ ≤ x := Ebound
        _ = x^δ*x^(1-δ) := split
        _ ≤ (B^K)^δ*x^(1-δ) := mul_le_mul_of_nonneg_right hxKD fac0
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) fac0
  change (E.card:ℝ) ≤ C*(1+x)^(1-δ)
  exact Cbound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow x0.le (by linarith) (sub_nonneg.mpr δ1.le)) C0.le)

end GoldbachDigitalMirror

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

open Finset MeasureTheory GoldbachTripleMomentCharacter
open scoped ComplexConjugate

namespace GoldbachDigitalMirror

private theorem mirrorWeightedFourier_neg {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (w : ι → ℝ) (t : ℝ) :
    digitalWeightedFourier (fun x => -n x) w t = conj (digitalWeightedFourier n w t) := by
  unfold digitalWeightedFourier
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_mul,Complex.conj_ofReal,eneg]
  simp only [Int.cast_neg,neg_mul]

private theorem mirrorMaskedMoment {ι : Type*} [Fintype ι]
    (T : Finset ι) (n : ι → ℕ) (w : ι → ℝ) (hw : ∀ u, 0 ≤ w u)
    (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ u ∈ T, (w u:ℂ)*
      GoldbachPolynomialMinor205.wave (-(n u:ℝ)*t)‖^(2*s)) ≤
      ∫ t in (0:ℝ)..1, ‖digitalWeightedFourier (fun u => (n u:ℤ)) w t‖^(2*s) := by
  classical
  let u (i : ι) := if i ∈ T then w i else 0
  have hu (i : ι) : 0 ≤ u i := by dsimp [u]; split_ifs <;> first | exact hw i | exact le_rfl
  have huv (i : ι) : u i ≤ w i := by dsimp [u]; split_ifs <;> first | exact hw i | exact le_rfl
  let freq : ι → ℤ := fun i => (n i:ℤ)
  have eq (t : ℝ) :
      (∑ i ∈ T, (w i:ℂ)*GoldbachPolynomialMinor205.wave (-(n i:ℝ)*t)) =
        digitalWeightedFourier (fun i => -freq i) u t := by
    symm
    simp only [digitalWeightedFourier,u,freq,Int.cast_neg,Int.cast_natCast]
    simp_rw [apply_ite (fun x : ℝ => (x:ℂ)),Complex.ofReal_zero,ite_mul,zero_mul]
    change (∑ i : ι, if i ∈ T then (w i:ℂ)*E (-(n i:ℝ)*t) else 0) =
      ∑ i ∈ T, (w i:ℂ)*E (-(n i:ℝ)*t)
    rw [← sum_filter]
    have e : (univ : Finset ι).filter (fun i => i ∈ T) = T := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
    rw [e]
  have up := digitalWeightedMomentMonotone (fun i => -freq i) u w hu huv s
  refine le_trans ?_ (up.trans ?_)
  · apply le_of_eq
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg (fun z : ℂ => ‖z‖^(2*s)) (eq t)
  · simp_rw [mirrorWeightedFourier_neg,Complex.norm_conj]
    exact le_rfl

private theorem mirrorRepZero {n : ℕ}
    (h : ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)) :
    GoldbachPolynomialMinor205.representations n = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hr,hp,hq⟩ := mem_filter.mp hp
  exact h ⟨p,n-p,hp,hq,by have := mem_range.mp hr; omega⟩

end GoldbachDigitalMirror
open Finset Filter MeasureTheory GoldbachMirrorWord GoldbachSignedPairs
open GoldbachWeightedException
open scoped Classical

namespace GoldbachDigitalMirror

set_option maxHeartbeats 2000000 in
private theorem mirrorBadMassPower {b : ℕ} (hb : 2 ≤ b) (D : Finset ℕ)
    (hSub : D ⊆ range b) (hD : 2 ≤ D.card) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (∑ u ∈ (univ : Finset (Mask D k)).filter (fun u => mirrorBad (value b k u)),
        ((D.card:ℝ)^(Fold.half k))⁻¹) ≤ A*(b:ℝ)^(-η*(k:ℝ)) := by
  classical
  have hex : ∃ d0 ∈ D, ∃ d1 ∈ D, d0 < d1 := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < D.card by omega)
    rcases lt_or_gt_of_ne hxy with h|h
    · exact ⟨x,hx,y,hy,h⟩
    · exact ⟨y,hy,x,hx,h⟩
  obtain ⟨d0,hd0,d1,hd1,hlt⟩ := hex
  obtain ⟨α,C,hα0,hα1,hC,hRes⟩ := mirrorUniformResidueBound hb D hd0 hd1 hlt
  obtain ⟨s,hs,hMoment⟩ := mirrorHighMoment hb D hd0 hd1 hlt
  obtain ⟨cut,L,H,c,hH,hc,hFloor⟩ := digital_actual_major_floor_explicit
  letI : GoldbachMajorCutoff := cut
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  obtain ⟨J,hJ,hMinor⟩ := DigitalSlicesMinor.minor_bad_mass (ι := ℕ) hs hc
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (hFloor.and (hN.and hMinor))
  let γ : ℝ := 1/(160*(s:ℝ))
  have γpos : 0 < γ := by dsimp [γ]; positivity
  let qRate := max α (1/2)
  let a := max qRate ((2:ℝ)^(-20*γ))
  have q0 : 0 < qRate := hα0.trans_le (le_max_left _ _)
  have a0 : 0 < a := q0.trans_le (le_max_left _ _)
  have a1 : a < 1 := max_lt (max_lt hα1 (by norm_num))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [γpos]))
  obtain ⟨A,ε,hA,hε,hDecay⟩ := DigitalSparseSliceDyadic.polynomial_geometric_decay a0 a1
  have bgt : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have blog : 0 < Real.log (b:ℝ) := Real.log_pos bgt
  let η := ε/Real.log (b:ℝ)
  let Q := (2:ℝ)^N*(1+C*(H:ℝ))
  let M := Q+J
  let P := 1+3*(b:ℝ)*M
  have QR : 0 < Q := by dsimp [Q]; positivity
  have M0 : 0 < M := add_pos QR hJ
  have P0 : 0 < P := by dsimp [P]; positivity
  refine ⟨P*A,η,mul_pos P0 hA,div_pos hε blog,max 200 (16*(max 1 X₀)),?_⟩
  intro k hk
  have k200 : 200 ≤ k := (le_max_left _ _).trans hk
  have k16 : 16 ≤ k := by omega
  let w (_u : Mask D k) := ((D.card:ℝ)^(Fold.half k))⁻¹
  let U : Finset (Mask D k) := univ
  let v := value b k (A := D)
  let E := U.filter (fun u => mirrorBad (v u))
  let R := E.filter (fun u => b^(k/2) ≤ v u)
  let ℓ := k/100
  have hw (u : Mask D k) : 0 ≤ w u := by dsimp [w]; positivity
  have hℓ : ℓ ≤ k-1 := by dsimp [ℓ]; omega
  have hD2 : (2:ℝ) ≤ D.card := by exact_mod_cast hD
  have qRate_a : qRate ≤ a := le_max_left _ _
  have pow_le_a : qRate^ℓ ≤ a^ℓ := pow_le_pow_left₀ q0.le qRate_a _
  have hlMass : ((D.card:ℝ)^(Fold.half k))⁻¹ ≤ a^ℓ := by
    have il : (D.card:ℝ)⁻¹ ≤ 1/2 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hD2
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) il _).trans
      ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
          (show ℓ ≤ Fold.half k by dsimp [ℓ,Fold.half]; omega)).trans
        ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
          (show 1/2 ≤ qRate from le_max_right _ _) _).trans pow_le_a))
  have hLow : (∑ u ∈ E.filter (fun u => ¬ b^(k/2) ≤ v u), w u) ≤ a^ℓ := by
    have subU : E.filter (fun u => ¬ b^(k/2) ≤ v u) ⊆ U.filter (fun u => v u < b^(k/2)) := by
      intro u h
      exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp h).2⟩
    refine (sum_le_sum_of_subset_of_nonneg subU (fun u _ _ => hw u)).trans ?_
    refine (show (∑ u ∈ U.filter (fun u => v u < b^(k/2)), w u) ≤
       ((D.card:ℝ)^(Fold.half k))⁻¹ from by
      simpa only [w,v,U,one_div] using (low_uniform_mass (k:=k) hb hSub)).trans hlMass
  have window (X : ℕ) (hX : X ∈ DigitalSparseSliceDyadic.scales b k) :
      (∑ u ∈ R.filter (fun u => v u ∈ GoldbachCenterWindows.centralWindow X), w u)
        ≤ M*a^ℓ := by
    have hLarge := DigitalSparseSliceDyadic.scale_ge_of_large_k hb k16
      ((le_max_right _ _).trans hk) hX
    have hX1 : 1 ≤ X := (le_max_left _ _).trans hLarge
    have hXpos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hX1)
    obtain ⟨hFloorX,hNX,hMinorX⟩ := hX₀ X ((le_max_right _ _).trans hLarge)
    let F := cappedGlobalModes X L
    let T : ℝ := (X:ℝ)^(81/400:ℝ)
    let Good := fun u : Mask D k => (classModulus F globalLevel H (v u):ℝ) ≤ T
    let Win := R.filter (fun u => v u ∈ GoldbachCenterWindows.centralWindow X)
    have big : (∑ u ∈ Win.filter (fun u => ¬ Good u), w u) ≤ Q*a^ℓ := by
      let key (u : Mask D k) := divisorClass F globalLevel H (v u)
      have boundClass := GoldbachMirrorMajorClasses.exceptional_mass (H := H)
        hb (DigitalSparseSliceDyadic.suffix_power_le_scale hb k16 hX)
        hα0.le hC.le U v w hw F globalLevel key hNX
        (fun u _ => filter_subset _ _)
        (fun u _ => classModulus_dvd F globalLevel H (v u))
        (fun q hq => hRes k q H ℓ
          (by exact_mod_cast (Real.rpow_pos_of_pos hXpos _).trans hq) hH hℓ)
      have subU : Win.filter (fun u => ¬ Good u) ⊆
          U.filter (fun u => T < (((key u).lcm globalLevel : ℕ):ℝ)) := by
        intro u hu
        exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hu).2⟩
      calc
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg subU (fun u _ _ => hw u)
        _ ≤ (2:ℝ)^N*((1+C*(H:ℝ))*qRate^ℓ) := boundClass
        _ = Q*qRate^ℓ := by dsimp [Q]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left pow_le_a QR.le
    have good : (∑ u ∈ Win.filter Good, w u) ≤ J*a^ℓ := by
      let G := Win.filter Good
      let V := G.image v
      let weight (_n : ℕ) := ((D.card:ℝ)^(Fold.half k))⁻¹
      have inject : Set.InjOn v (G : Set (Mask D k)) := (value_injective hb hSub).injOn
      have get (n : ℕ) (hn : n ∈ V) :
          mirrorBad n ∧ n ∈ GoldbachCenterWindows.centralWindow X ∧
            (classModulus F globalLevel H n:ℝ) ≤ T := by
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
        obtain ⟨hwnd,hg⟩ := mem_filter.mp hu
        obtain ⟨hR,hwnd⟩ := mem_filter.mp hwnd
        obtain ⟨hE,_⟩ := mem_filter.mp hR
        exact ⟨(mem_filter.mp hE).2,hwnd,hg⟩
      have hUpper : (X:ℝ) ≤ (b:ℝ)^k := by
        exact_mod_cast (DigitalSparseSliceDyadic.scale_bounds hb k16 hX).2
      have mm := (mirrorMaskedMoment G v w hw s).trans
        (hMoment k (by omega : 80 ≤ k))
      have hh : (∫ t in (0:ℝ)..1, ‖∑ n ∈ V, (weight n:ℂ) *
        GoldbachPolynomialMinor205.wave (-(n:ℝ)*t)‖^(2*s)) ≤ ((b:ℝ)^k)^(-39/40:ℝ) := by
        refine (le_of_eq (intervalIntegral.integral_congr (fun t _ => ?_))).trans mm
        congr 2
        exact sum_image inject
      have step := hMinorX ((b:ℝ)^k) V id weight hUpper (fun _ _ => by positivity)
        (fun n hn => mirrorRepZero (get n hn).1.2)
        (fun n hn => hFloorX n (get n hn).2.1 (get n hn).1.1 (get n hn).2.2) hh
      have convert : (∑ n ∈ V, weight n) = ∑ u ∈ G, w u := sum_image inject
      rw [convert] at step
      refine step.trans (mul_le_mul_of_nonneg_left ?_ hJ.le)
      exact (DigitalSparseSliceDyadic.negative_power_le_geometric hb k16 hX γpos.le).trans
        (pow_le_pow_left₀ (by positivity) (show (2:ℝ)^(-20*γ) ≤ a from le_max_right _ _) _)
    rw [← sum_filter_add_sum_filter_not Win Good w]
    exact (add_le_add good big).trans_eq (by dsimp [M]; ring)
  have hRetain :
      (∑ u ∈ R, w u) ≤ ((3*(b*k):ℕ):ℝ)*(M*a^ℓ) := by
    refine DigitalSparseSliceDyadic.covered_sum hb k16 R v ?_ w hw (by positivity) window
    intro u hu
    exact ⟨(mem_filter.mp hu).2,value_lt hb hSub u⟩
  have Ebound : (∑ u ∈ E, w u) ≤ a^ℓ+((3*(b*k):ℕ):ℝ)*(M*a^ℓ) := by
    rw [← sum_filter_add_sum_filter_not E (fun u => b^(k/2) ≤ v u) w]
    exact (add_le_add hRetain hLow).trans_eq (add_comm _ _)
  have kr0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have kSq : (k:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith only [sq_nonneg (k:ℝ),kr0]
  have oneSq : (1:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith only [sq_nonneg (k:ℝ),kr0]
  have rPow : Real.exp (-ε*(k:ℝ)) = (b:ℝ)^(-η*(k:ℝ)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans bgt)]
    congr 1
    dsimp [η]
    field_simp <;> ring
  change (∑ u ∈ E, w u) ≤ _
  calc
    _ ≤ _ := Ebound
    _ = (1+3*(b:ℝ)*M*(k:ℝ))*a^ℓ := by push_cast; ring
    _ ≤ P*(((k:ℝ)+1)^2*a^ℓ) := by
      rw [← mul_assoc P]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [P]
      rw [add_mul,one_mul]
      exact add_le_add oneSq (mul_le_mul_of_nonneg_left kSq (by positivity))
    _ ≤ P*(A*Real.exp (-ε*(k:ℝ))) :=
      mul_le_mul_of_nonneg_left (hDecay k k200) P0.le
    _ = _ := by rw [rPow,mul_assoc]

end GoldbachDigitalMirror
open Finset GoldbachMirrorWord
open scoped Classical

open GoldbachDigitalMirror

theorem Conjectures.Goldbach.DigitalMirrorExceptions : (by
  classical
  exact ∀ b : ℕ, 2≤b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2≤D.card → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ k : ℕ, let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, Nat.mod (n/b^i) b ∈ D ∧ Nat.mod (n/b^i) b=Nat.mod (n/b^(k-1-i)) b); (((S).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(1+(S.card:ℝ))^(1-δ)) := by
  classical
  intro b hb D hD hD2
  obtain ⟨A,η,hA,hη,K,hMass⟩ := mirrorBadMassPower hb D hD hD2
  obtain ⟨δ,C,hδ0,hδ1,hC,huniform⟩ := mirrorCountFromMass hb D hD hD2 A η hA hη K hMass
  refine ⟨δ,C,hδ0,hδ1,hC,?_⟩
  intro k S
  have heq : S = box b k D := by
    ext n
    simp only [S,mem_box_iff,Finset.mem_filter,Finset.mem_range] <;> rfl
  have fbox :
      S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)) =
      (box b k D).filter mirrorBad := by
    ext n
    simp only [mem_filter,heq,mirrorBad]
  rw [fbox,heq]
  exact huniform k
