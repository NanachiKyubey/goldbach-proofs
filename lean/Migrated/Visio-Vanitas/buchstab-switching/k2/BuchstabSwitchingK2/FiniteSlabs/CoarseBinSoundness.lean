import BuchstabSwitchingK2.FiniteSlabs.CoarseElemSoundness
import BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import BuchstabSwitchingK2.FiniteSlabs.MellinSpectral
import BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Prime-Bin, Kernel-Moment & `gAlpha1Hi` Soundness (`CoarseBinSoundness.lean`)

Proves from first principles under `CitedPremises.UpstreamGRHPremise`:
- `chebyshev_theta_le_two_mul_of_ge_2980`,
- `computeCoarseBinWithExp_sound`,
- `computeKernelMomentsSci_sound`,
- `computeGAlpha1Hi_sound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open BuchstabSwitchingK2.TailPureGRH BuchstabSwitchingK2.SmoothExplicitFormula

/-! ## 4. Elementary `θ(x) ≤ 2 * x` for `x ≥ 2980` from `abs_cesaroPsi1_sub_half_sq_sharp_of_grh` -/

/-- For all `x ≥ 2980`, `Chebyshev.theta x ≤ 2 * x` directly from
    `MertensAndEulerFromCesaro.abs_cesaroPsi1_sub_half_sq_sharp_of_grh` + `cesaroPsi1_diff_bounds`! -/
theorem chebyshev_theta_le_two_mul_of_ge_2980
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : 2980 ≤ x) :
    Chebyshev.theta x ≤ 2 * x := by
  have hx_pos : 0 < x := by linarith
  have h2x_pos : 0 < 2 * x := by linarith
  have htheta_le_psi : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have hdiff := (cesaroPsi1_diff_bounds (x := x) (h := x) hx_pos.le le_rfl).2
  have h2x_eq : x + x = 2 * x := by ring
  rw [h2x_eq] at hdiff
  have hb1 := (abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hx_pos)).1
  have hb2 := (abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH h2x_pos)).2
  have hsqrt_x : 54 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
  have hsqrt_2x : Real.sqrt (2 * x) ≤ (3 / 2 : ℝ) * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)
  have hrpow_x : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_pos.le (by norm_num)]; norm_num
  have hrpow_2x : (2 * x) ^ (3 / 2 : ℝ) = (2 * x) * Real.sqrt (2 * x) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h2x_pos.le (by norm_num)]; norm_num
  rw [hrpow_x] at hb1
  rw [hrpow_2x] at hb2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  have herr1 : (3 / 10 : ℝ) * (x * Real.sqrt x) + 25 * x + 24 * Real.sqrt x ≤ (1 / 10 : ℝ) * x ^ 2 := by
    nlinarith [Real.sqrt_nonneg x]
  have herr2 : (3 / 10 : ℝ) * ((2 * x) * Real.sqrt (2 * x)) + 25 * (2 * x) + 24 * Real.sqrt (2 * x) ≤
      (4 / 10 : ℝ) * x ^ 2 := by
    have h2x_r : (2 * x) * Real.sqrt (2 * x) ≤ 3 * (x * Real.sqrt x) := by nlinarith
    nlinarith [Real.sqrt_nonneg x]
  have hpsi_mul : x * Chebyshev.psi x ≤ 2 * x ^ 2 := by nlinarith
  have hpsi_le : Chebyshev.psi x ≤ 2 * x := by
    nlinarith
  exact htheta_le_psi.trans hpsi_le


private lemma ceilDiv_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ceilDiv a b := by
  have h1 := le_ceilDiv_real a hb
  have h2 : (0 : ℝ) ≤ (ceilDiv a b : ℝ) :=
    (div_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb.le)).trans h1
  exact_mod_cast h2

theorem computeCoarseBinWithExp_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {loInt hiInt : ℕ} (hlo_lt : loInt < hiInt) (hhi_le : hiInt ≤ 60000)
    {expHiSci exp34Sci : SciHi}
    (hExpHi : 8 < hiInt → SciHi.MemUpper (Real.exp (hiInt : ℝ)) expHiSci)
    (hExp34 : 47 ≤ hiInt → SciHi.MemUpper (Real.exp ((3 * hiInt : ℕ) / (4 : ℝ))) exp34Sci) :
    let bx := computeCoarseBinWithExp primes loInt hiInt expHiSci exp34Sci
    let P := binPrimes loInt hiInt
    let Pbig := P.filter (fun p => 2980 < p)
    let g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    SciHi.MemUpper (P.card : ℝ) bx.countSci ∧
    (∑ p ∈ Pbig, g p ≤ (bx.restHi : ℝ) / (SCALE : ℝ)) ∧
    ((8 < hiInt → ∑ p ∈ P, g p ≤ (bx.massHi : ℝ) / (SCALE : ℝ)) ∧
     ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ (bx.massHi : ℝ) / (SCALE : ℝ)) ∧
    (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (bx.squareMassHi : ℝ) / (SCALE : ℝ)) ∧
    ((bx.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P, (1 - g p)) ∧
    (∏ p ∈ P, (1 - g p) ≤ (bx.survivalHi : ℝ) / (SCALE : ℝ)) := by
  intro bx P Pbig g
  have hS := SCALE_real_pos
  have hfl8_eq : Nat.floor (Real.exp ((8 : ℕ) : ℝ)) = 2980 := floorExpLe8_eq 8 le_rfl
  have hhi_ne0 : (hiInt == 0) = false := by simp [show hiInt ≠ 0 by omega]
  have hbx_def : bx = computeCoarseBinWithExp primes loInt hiInt expHiSci exp34Sci := rfl
  -- Partition `P = Psmall ∪ Pbig` where `Psmall = (smallPrimesInBin primes loInt hiInt).toFinset`
  obtain ⟨hsm_nd, hsm_mem⟩ := smallPrimesInBin_spec hprimes loInt hiInt
  set small := smallPrimesInBin primes loInt hiInt
  set Psmall : Finset ℕ := small.toFinset
  have hPsmall_eq : Psmall = P.filter (fun p => p ≤ 2980) := by
    ext p
    simp only [Psmall, List.mem_toFinset, hsm_mem, P, binPrimes, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hp3⟩
      have hle_hi : Nat.floor (Real.exp ((min hiInt 8 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (hiInt : ℝ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast min_le_left hiInt 8))
      have hle_8 : Nat.floor (Real.exp ((min hiInt 8 : ℕ) : ℝ)) ≤ 2980 := by
        rw [← hfl8_eq]
        exact Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast min_le_right hiInt 8))
      exact ⟨⟨⟨h1, h2.trans hle_hi⟩, hp, hp3⟩, h2.trans hle_8⟩
    · rintro ⟨⟨⟨h1, h2⟩, hp, hp3⟩, hp2980⟩
      refine ⟨⟨h1, ?_⟩, hp, hp3⟩
      by_cases h8 : hiInt ≤ 8
      · rwa [Nat.min_eq_left h8]
      · rw [Nat.min_eq_right (by omega), floorExpLe8_eq 8 le_rfl]; exact hp2980
  have hP_union : P = Psmall ∪ Pbig := by
    ext p
    simp only [Finset.mem_union, hPsmall_eq, Pbig, Finset.mem_filter]
    constructor
    · intro hp; by_cases h : p ≤ 2980 <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hP_disj : Disjoint Psmall Pbig := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [hPsmall_eq, Finset.mem_filter] at h1
    simp only [Pbig, Finset.mem_filter] at h2
    omega
  have hPsmall_card : Psmall.card = small.length := List.toFinset_card_of_nodup hsm_nd
  have hPsmall_primes : ∀ p ∈ small, p.Prime ∧ 3 ≤ p := fun p hp => by
    have := (hsm_mem p).mp hp
    simp only [binPrimes, Finset.mem_filter] at this
    exact this.2
  -- Helper: foldl sum over `small` with outward `ceilDiv`
  have hfold_sum : ∀ (xs : List ℕ) (f : ℕ → ℤ) (acc : ℤ),
      xs.foldl (fun a p => a + f p) acc = acc + (xs.map f).sum := by
    intro xs f
    induction xs with
    | nil => intro acc; simp
    | cons a tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  have hlist_toFinset_sum : ∀ (f : ℕ → ℝ),
      ∑ p ∈ Psmall, f p = (small.map f).sum := fun f => by
    simpa [Psmall] using (List.sum_toFinset f hsm_nd)
  have hlist_le_ceil : ∀ (xs : List ℕ) (fR : ℕ → ℝ) (fZ : ℕ → ℤ),
      (∀ p ∈ xs, fR p ≤ (fZ p : ℝ) / (SCALE : ℝ)) →
      (xs.map fR).sum ≤ ((xs.map fZ).sum : ℝ) / (SCALE : ℝ) := by
    intro xs fR fZ
    induction xs with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
      exact add_le_add (hall a (by simp)) (ih fun q hq => hall q (List.mem_cons_of_mem _ hq))
  have hsm_g_le : ∑ p ∈ Psmall, g p ≤
      ((small.foldl (fun acc p => acc + ceilDiv SCALE ((p - 1 : ℕ) : ℤ)) 0 : ℤ) : ℝ) / (SCALE : ℝ) := by
    rw [hfold_sum, zero_add, hlist_toFinset_sum]
    refine hlist_le_ceil small g (fun p => ceilDiv SCALE ((p - 1 : ℕ) : ℤ)) fun p hp => ?_
    have hp3 : 3 ≤ p := (hPsmall_primes p hp).2
    have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    have hcd := le_ceilDiv_real SCALE hp1_pos
    have hq : (SCALE : ℝ) / (((p - 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) = g p := by
      dsimp [g]; rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [hS.ne']
    exact hq.symm.le.trans (div_le_div_of_nonneg_right hcd hS.le)
  -- Helper: foldl survival product `(survLo0, survHi0)` on `small`
  have hsurv0_mem :
      let p0 := small.foldl (fun (acc : ℤ × ℤ) p =>
        let p1 : ℤ := ((p - 1 : ℕ) : ℤ)
        let p2 : ℤ := ((p - 2 : ℕ) : ℤ)
        ((acc.1 * p2) / p1, ceilDiv (acc.2 * p2) p1)) (SCALE, SCALE)
      0 ≤ p0.1 ∧
      (p0.1 : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ Psmall, (1 - g p) ∧
      ∏ p ∈ Psmall, (1 - g p) ≤ (p0.2 : ℝ) / (SCALE : ℝ) := by
    have hgen : ∀ (xs : List ℕ) (hnd' : xs.Nodup) (hp' : ∀ p ∈ xs, p.Prime ∧ 3 ≤ p)
        (aLo aHi : ℤ) (x : ℝ) (haLo0 : 0 ≤ aLo)
        (hlo : (aLo : ℝ) / (SCALE : ℝ) ≤ x) (hhi : x ≤ (aHi : ℝ) / (SCALE : ℝ)),
        let res := xs.foldl (fun (acc : ℤ × ℤ) p =>
          let p1 : ℤ := ((p - 1 : ℕ) : ℤ)
          let p2 : ℤ := ((p - 2 : ℕ) : ℤ)
          ((acc.1 * p2) / p1, ceilDiv (acc.2 * p2) p1)) (aLo, aHi)
        0 ≤ res.1 ∧
        (res.1 : ℝ) / (SCALE : ℝ) ≤ x * ∏ p ∈ xs.toFinset, (1 - g p) ∧
        x * ∏ p ∈ xs.toFinset, (1 - g p) ≤ (res.2 : ℝ) / (SCALE : ℝ) := by
      intro xs
      induction xs with
      | nil => intro _ _ aLo aHi x haLo0 hlo hhi; simpa using And.intro haLo0 (And.intro hlo hhi)
      | cons p tl ih =>
        intro hnd' hp' aLo aHi x haLo0 hlo hhi
        rw [List.nodup_cons] at hnd'
        have hp3 : 3 ≤ p := (hp' p (by simp)).2
        have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
        have hp2_nn : (0 : ℤ) ≤ ((p - 2 : ℕ) : ℤ) := by omega
        have hfac_eq : 1 - g p = (((p - 2 : ℕ) : ℤ) : ℝ) / (((p - 1 : ℕ) : ℤ) : ℝ) := by
          dsimp [g]
          rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
          have hnz : (p : ℝ) - 1 ≠ 0 := by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
            linarith
          field_simp [hnz]; ring
        have hfac_nn : 0 ≤ 1 - g p := by rw [hfac_eq]; positivity
        have hnext_lo0 : 0 ≤ (aLo * ((p - 2 : ℕ) : ℤ)) / ((p - 1 : ℕ) : ℤ) :=
          Int.ediv_nonneg (mul_nonneg haLo0 hp2_nn) hp1_pos.le
        have hnext_lo : (((aLo * ((p - 2 : ℕ) : ℤ)) / ((p - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) ≤ x * (1 - g p) := by
          have h1 := div_le_div_of_nonneg_right (ediv_real_le (aLo * ((p - 2 : ℕ) : ℤ)) hp1_pos) hS.le
          have h2 : ((aLo * ((p - 2 : ℕ) : ℤ) : ℤ) : ℝ) / (((p - 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) =
              ((aLo : ℝ) / (SCALE : ℝ)) * (1 - g p) := by rw [hfac_eq]; push_cast; ring
          exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right hlo hfac_nn))
        have hnext_hi : x * (1 - g p) ≤ ((ceilDiv (aHi * ((p - 2 : ℕ) : ℤ)) ((p - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
          have h1 := div_le_div_of_nonneg_right (le_ceilDiv_real (aHi * ((p - 2 : ℕ) : ℤ)) hp1_pos) hS.le
          have h2 : ((aHi * ((p - 2 : ℕ) : ℤ) : ℤ) : ℝ) / (((p - 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) =
              ((aHi : ℝ) / (SCALE : ℝ)) * (1 - g p) := by rw [hfac_eq]; push_cast; ring
          exact (mul_le_mul_of_nonneg_right hhi hfac_nn).trans (h2.symm.le.trans h1)
        have hrec := ih hnd'.2 (fun q hq => hp' q (List.mem_cons_of_mem _ hq))
          ((aLo * ((p - 2 : ℕ) : ℤ)) / ((p - 1 : ℕ) : ℤ))
          (ceilDiv (aHi * ((p - 2 : ℕ) : ℤ)) ((p - 1 : ℕ) : ℤ))
          (x * (1 - g p)) hnext_lo0 hnext_lo hnext_hi
        have hprod_eq : ∏ q ∈ (p :: tl).toFinset, (1 - g q) = (1 - g p) * ∏ q ∈ tl.toFinset, (1 - g q) := by
          rw [List.toFinset_cons, Finset.prod_insert (by simp [hnd'.1])]
        rw [List.foldl_cons, hprod_eq, ← mul_assoc]
        exact hrec
    simpa [Psmall, div_self hS.ne'] using hgen small hsm_nd hPsmall_primes SCALE SCALE 1 SCALE_nonneg (by rw [div_self hS.ne']) (by rw [div_self hS.ne'])
  -- Split on `hiInt ≤ 8` vs `8 < hiInt`
  by_cases hhi8 : Nat.ble hiInt 8 = true
  · have hhi_le8 : hiInt ≤ 8 := Nat.ble_eq.mp hhi8
    have hPbig_empty : Pbig = ∅ := by
      ext p; simp only [Pbig, P, binPrimes, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
      intro hI hp
      have hle8 : Nat.floor (Real.exp (hiInt : ℝ)) ≤ 2980 := by
        rw [← hfl8_eq]
        exact Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hhi_le8))
      omega
    have hP_eq_sm : P = Psmall := by rw [hP_union, hPbig_empty, Finset.union_empty]
    have hinv_le : ∑ p ∈ Psmall, (1 : ℝ) / (p : ℝ) ≤
        ((small.foldl (fun acc (p : ℕ) => acc + ceilDiv SCALE (p : ℤ)) 0 : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hfold_sum, zero_add, hlist_toFinset_sum]
      refine hlist_le_ceil small (fun p => (1 : ℝ) / (p : ℝ)) (fun p => ceilDiv SCALE (p : ℤ)) fun p hp => ?_
      have hp3 : 3 ≤ p := (hPsmall_primes p hp).2
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hcd := le_ceilDiv_real SCALE hp_pos
      have hq : (SCALE : ℝ) / ((p : ℤ) : ℝ) / (SCALE : ℝ) = (1 : ℝ) / (p : ℝ) := by push_cast; field_simp [hS.ne']
      exact hq.symm.le.trans (div_le_div_of_nonneg_right hcd hS.le)
    have hsq_le : ∑ p ∈ Psmall, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ((small.foldl (fun acc p => acc + ceilDiv SCALE ((p * (p - 1) : ℕ) : ℤ)) 0 : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hfold_sum, zero_add, hlist_toFinset_sum]
      refine hlist_le_ceil small (fun p => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        (fun p => ceilDiv SCALE ((p * (p - 1) : ℕ) : ℤ)) fun p hp => ?_
      have hp3 : 3 ≤ p := (hPsmall_primes p hp).2
      have hp_pos : (0 : ℤ) < ((p * (p - 1) : ℕ) : ℤ) := by
        have : 0 < p * (p - 1) := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      have hcd := le_ceilDiv_real SCALE hp_pos
      have hq : (SCALE : ℝ) / (((p * (p - 1) : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) =
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        field_simp [hS.ne']
      exact hq.symm.le.trans (div_le_div_of_nonneg_right hcd hS.le)
    dsimp only [bx]; unfold computeCoarseBinWithExp
    simp only [hhi_ne0, Bool.false_eq_true, ↓reduceIte, hhi8, bltInt_eq, lt_self_iff_false, decide_false]
    refine ⟨?_, ?_, ⟨fun h => by omega, ?_⟩, ?_, ?_, ?_⟩
    · rw [hP_eq_sm, hPsmall_card]; exact SciHi.ofNat_mem _
    · simp [hPbig_empty]
    · rw [hP_eq_sm]; exact hinv_le
    · rw [hP_eq_sm]; exact hsq_le
    · rw [hP_eq_sm]; exact hsurv0_mem.2.1
    · rw [hP_eq_sm]; exact hsurv0_mem.2.2
  · -- Case `8 < hiInt`
    have hhi_gt8 : 8 < hiInt := by have : ¬ (hiInt ≤ 8) := fun h => hhi8 (Nat.ble_eq.mpr h); omega
    set st : ℕ := if Nat.ble 8 loInt = true then loInt else 8
    have hst_ge8 : 8 ≤ st := by
      dsimp [st]; split_ifs with h
      · exact Nat.ble_eq.mp h
      · exact le_rfl
    have hst_lt_hi : st < hiInt := by
      dsimp [st]; split_ifs with h <;> omega
    have hst_pos : 0 < st := by omega
    have hPbig_eq : Pbig = (Finset.Ioc (Nat.floor (Real.exp (st : ℝ))) (Nat.floor (Real.exp (hiInt : ℝ)))).filter Nat.Prime := by
      ext p
      simp only [Pbig, P, binPrimes, Finset.mem_filter, Finset.mem_Ioc]
      dsimp [st]
      split_ifs with h8
      · have hlo8 : 8 ≤ loInt := Nat.ble_eq.mp h8
        have hfl8 : 2980 ≤ Nat.floor (Real.exp (loInt : ℝ)) := by
          rw [← hfl8_eq]
          exact Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hlo8))
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hp, _⟩, _⟩; exact ⟨⟨h1, h2⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨h1, h2⟩, hp, by omega⟩, by omega⟩
      · rw [hfl8_eq]
        have hlo_lt8 : loInt < 8 := by have : ¬ (8 ≤ loInt) := fun h => h8 (Nat.ble_eq.mpr h); omega
        have hfl_lt : Nat.floor (Real.exp (loInt : ℝ)) ≤ 2980 := by
          rw [← hfl8_eq]
          exact Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hlo_lt8.le))
        constructor
        · rintro ⟨⟨⟨_, h2⟩, hp, _⟩, hgt⟩; exact ⟨⟨hgt, h2⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨by omega, h2⟩, hp, by omega⟩, h1⟩
    set w : ℝ := Real.exp (st : ℝ)
    set z₁ : ℝ := Real.exp (hiInt : ℝ)
    have hw_ge151 : 151 ≤ w := exp_ge_thresholds.1.trans (Real.exp_le_exp.mpr (by exact_mod_cast hst_ge8))
    have hw_le_z1 : w ≤ z₁ := Real.exp_le_exp.mpr (by exact_mod_cast hst_lt_hi.le)
    have hlog_ratio : Real.log (Real.log z₁ / Real.log w) = Real.log ((hiInt : ℝ) / (st : ℝ)) := by
      dsimp [w, z₁]; rw [Real.log_exp, Real.log_exp]
    have hctr := logRatI_mem_of_le hst_pos hst_lt_hi.le (by omega)
    set ezHi := (expNegI st 1).hi
    have hez_mem := expNegI_mem (num := st) (den := 1) (by decide)
    have hez_lt : ezHi < SCALE := expNegI_hi_lt_scale_of_ge_8 st hst_ge8
    have hSmez_pos : (0 : ℤ) < SCALE - ezHi := by omega
    set corr := ceilDiv (ezHi * SCALE) (SCALE - ezHi)
    have hez_nn : 0 ≤ ezHi := by
      have h1 : (0 : ℝ) < Real.exp (-((st : ℝ) / (1 : ℝ))) := Real.exp_pos _
      have h2 : (0 : ℝ) < (ezHi : ℝ) / (SCALE : ℝ) := lt_of_lt_of_le h1 hez_mem.2
      have h3 : (0 : ℝ) < (ezHi : ℝ) := (div_pos_iff_of_pos_right hS).mp h2
      exact_mod_cast h3.le
    have hcorr_nn : 0 ≤ corr := ceilDiv_nonneg (mul_nonneg hez_nn SCALE_nonneg) hSmez_pos
    have hcorr_ge_inv : 1 / (w - 1) ≤ (corr : ℝ) / (SCALE : ℝ) := by
      have hw_inv : 1 / (w - 1) = Real.exp (-(st : ℝ)) / (1 - Real.exp (-(st : ℝ))) := by
        dsimp [w]; rw [Real.exp_neg]
        have hexp_pos : 0 < Real.exp (st : ℝ) := Real.exp_pos _
        have hm1 : Real.exp (st : ℝ) - 1 ≠ 0 := by linarith [hw_ge151]
        field_simp [hexp_pos.ne', hm1]
      rw [hw_inv]
      have hez_le : Real.exp (-(st : ℝ)) ≤ (ezHi : ℝ) / (SCALE : ℝ) := by simpa [div_one] using hez_mem.2
      have hsub_pos : (0 : ℝ) < 1 - (ezHi : ℝ) / (SCALE : ℝ) := by
        rw [sub_pos, div_lt_one hS]; exact_mod_cast hez_lt
      have hdiv1 : Real.exp (-(st : ℝ)) / (1 - Real.exp (-(st : ℝ))) ≤
          ((ezHi : ℝ) / (SCALE : ℝ)) / (1 - (ezHi : ℝ) / (SCALE : ℝ)) :=
        div_le_div₀ (le_trans (Real.exp_pos _).le hez_le) hez_le hsub_pos (by linarith)
      have hdiv_eq : ((ezHi : ℝ) / (SCALE : ℝ)) / (1 - (ezHi : ℝ) / (SCALE : ℝ)) =
          (((ezHi * SCALE : ℤ) : ℝ) / ((SCALE - ezHi : ℤ) : ℝ)) / (SCALE : ℝ) := by
        push_cast
        have hnz : (SCALE : ℝ) - (ezHi : ℝ) ≠ 0 := by exact_mod_cast hSmez_pos.ne'
        field_simp [hS.ne', hnz]
      rw [hdiv_eq] at hdiv1
      exact hdiv1.trans (div_le_div_of_nonneg_right (le_ceilDiv_real (ezHi * SCALE) hSmez_pos) hS.le)
    -- Bound `∑_{p ∈ Ico ⌈w⌉ ⌈z₁⌉} g p` using `MertensAndEulerFromCesaro`
    have hRH : CitedPremises.RiemannZetaZerosOnLine := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
    have hIco_bounds :
        (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, g p) ≤
          Real.log ((hiInt : ℝ) / (st : ℝ)) + (harmonicErrInt10 st : ℝ) / (SCALE : ℝ) ∧
        (47 ≤ st →
          Real.log ((hiInt : ℝ) / (st : ℝ)) - (harmonicErrInt10 st : ℝ) / (SCALE : ℝ) ≤
            ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, g p) := by
      have hg_le_pred2 : ∀ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime,
          g p ≤ 1 / ((p : ℝ) - 2) := fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hp
        have hp_ge : w ≤ (p : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast hp.1.1)
        dsimp [g]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      unfold harmonicErrInt10
      by_cases h100 : Nat.ble 100 st = true
      · simp only [h100, ↓reduceIte]
        have hst100 : 100 ≤ st := Nat.ble_eq.mp h100
        have hw20 : (10 : ℝ) ^ (20 : ℕ) ≤ w :=
          exp_ge_thresholds.2.2.2.1.trans (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 47 ≤ st)))
        have habs := abs_sum_prime_inv_pred1_Ico_sub_le hRH hw20 hw_le_z1
        rw [hlog_ratio] at habs
        have herr : 451 / (w ^ (1 / 4 : ℝ) * Real.log w) ≤ (1 : ℝ) / (SCALE : ℝ) := by
          have hw_rpow : Real.exp 25 ≤ w ^ (1 / 4 : ℝ) := by
            dsimp [w]; rw [← Real.exp_mul]
            have hstR : (100 : ℝ) ≤ (st : ℝ) := by exact_mod_cast hst100
            exact Real.exp_le_exp.mpr (by linarith)
          have hlw : (100 : ℝ) ≤ Real.log w := by dsimp [w]; rw [Real.log_exp]; exact_mod_cast hst100
          have hden_ge : 100 * Real.exp 25 ≤ w ^ (1 / 4 : ℝ) * Real.log w := by
            have := mul_le_mul hw_rpow hlw (by positivity) (Real.rpow_nonneg (Real.exp_pos _).le _)
            linarith
          rw [div_le_div_iff₀ (by positivity) hS, one_mul]
          exact exp_ge_thresholds.2.2.2.2.trans hden_ge
        have habs' := abs_le.mp (habs.trans herr)
        exact ⟨by push_cast; linarith [habs'.2], fun _ => by push_cast; linarith [habs'.1]⟩
      · simp only [h100, Bool.false_eq_true, ↓reduceIte]
        by_cases h47 : Nat.ble 47 st = true
        · simp only [h47, ↓reduceIte]
          have hst47 : 47 ≤ st := Nat.ble_eq.mp h47
          have hw20 : (10 : ℝ) ^ (20 : ℕ) ≤ w :=
            exp_ge_thresholds.2.2.2.1.trans (Real.exp_le_exp.mpr (by exact_mod_cast hst47))
          have habs := abs_sum_prime_inv_pred1_Ico_sub_le hRH hw20 hw_le_z1
          rw [hlog_ratio] at habs
          have he4 := (expNegI_mem (num := st) (den := 4) (by decide)).2
          have herr : 451 / (w ^ (1 / 4 : ℝ) * Real.log w) ≤
              ((ceilDiv (451 * (expNegI st 4).hi) (st : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
            have hlw : Real.log w = (st : ℝ) := by dsimp [w]; rw [Real.log_exp]
            have hrpow : (w ^ (1 / 4 : ℝ))⁻¹ = Real.exp (-((st : ℝ) / 4)) := by
              dsimp [w]; rw [← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
            rw [hlw, div_eq_mul_inv, mul_inv, hrpow]
            have h1 : 451 * (Real.exp (-((st : ℝ) / 4)) * (st : ℝ)⁻¹) ≤
                ((451 * (expNegI st 4).hi : ℤ) : ℝ) / ((st : ℤ) : ℝ) / (SCALE : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left he4 (by norm_num : (0 : ℝ) ≤ 451)
              have hdiv := div_le_div_of_nonneg_right hmul (by exact_mod_cast hst_pos.le : (0 : ℝ) ≤ (st : ℝ))
              have hrew1 : 451 * (Real.exp (-((st : ℝ) / 4)) * (st : ℝ)⁻¹) = 451 * Real.exp (-((st : ℝ) / 4)) / (st : ℝ) := by ring
              have hrew2 : 451 * (((expNegI st 4).hi : ℝ) / (SCALE : ℝ)) / (st : ℝ) =
                  ((451 * (expNegI st 4).hi : ℤ) : ℝ) / ((st : ℤ) : ℝ) / (SCALE : ℝ) := by push_cast; ring
              linarith
            exact h1.trans (div_le_div_of_nonneg_right (le_ceilDiv_real _ (by exact_mod_cast hst_pos)) hS.le)
          have habs' := abs_le.mp (habs.trans herr)
          exact ⟨by linarith [habs'.2], fun _ => by linarith [habs'.1]⟩
        · simp only [h47, Bool.false_eq_true, ↓reduceIte]
          have hst_lt47 : st < 47 := by have : ¬ (47 ≤ st) := fun h => h47 (Nat.ble_eq.mpr h); omega
          refine ⟨?_, fun h => by omega⟩
          refine (Finset.sum_le_sum hg_le_pred2).trans ?_
          by_cases h24 : Nat.ble 24 st = true
          · simp only [h24, ↓reduceIte]
            have hw10 : (10 : ℝ) ^ (10 : ℕ) ≤ w :=
              exp_ge_thresholds.2.2.1.trans (Real.exp_le_exp.mpr (by exact_mod_cast Nat.ble_eq.mp h24))
            have h := sum_prime_inv_pred2_Ico_le_from_ten_pow_10 hRH hw10 hw_le_z1
            rw [hlog_ratio] at h
            exact h.trans (by unfold SCALE; norm_num)
          · simp only [h24, Bool.false_eq_true, ↓reduceIte]
            by_cases h13 : Nat.ble 13 st = true
            · simp only [h13, ↓reduceIte]
              have hw202 : (202500 : ℝ) ≤ w :=
                exp_ge_thresholds.2.1.trans (Real.exp_le_exp.mpr (by exact_mod_cast Nat.ble_eq.mp h13))
              have h := sum_prime_inv_pred2_Ico_le_from_202500 hRH hw202 hw_le_z1
              rw [hlog_ratio] at h
              exact h.trans (by unfold SCALE; norm_num)
            · simp only [h13, Bool.false_eq_true, ↓reduceIte]
              have h := sum_prime_inv_pred2_Ico_le_from_151 hRH hw_ge151 hw_le_z1
              rw [hlog_ratio] at h
              exact h.trans (by unfold SCALE; norm_num)
    -- Transfer `Ico` bounds to `Pbig = (Ioc ⌊w⌋ ⌊z₁⌋).filter Prime` via `sum_Ioc_sub_Ico_bound`
    have hg_nn_ge2 : ∀ p, 2 ≤ p → 0 ≤ g p := fun p hp => by
      dsimp [g]
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      exact div_nonneg zero_le_one (by linarith)
    have hg_anti : ∀ p : ℕ, w ≤ (p : ℝ) → g p ≤ 1 / (w - 1) := fun p hp => by
      dsimp [g]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    set gPos : ℕ → ℝ := fun p => if p ≤ 1 then 0 else g p
    have hgPos_nn : ∀ p, 0 ≤ gPos p := fun p => by
      dsimp [gPos]; split_ifs with h
      · exact le_rfl
      · exact hg_nn_ge2 p (by omega)
    have hgPos_anti : ∀ p : ℕ, w ≤ (p : ℝ) → gPos p ≤ 1 / (w - 1) := fun p hp => by
      dsimp [gPos]; split_ifs with h
      · exact div_nonneg zero_le_one (by linarith)
      · exact hg_anti p hp
    have hIoc_cmp_raw := sum_Ioc_sub_Ico_bound (by linarith : (2 : ℝ) ≤ w) hw_le_z1 hgPos_nn hgPos_anti
    have hIoc_eq_g : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∑ p ∈ s, gPos p = ∑ p ∈ s, g p := fun s hs =>
      Finset.sum_congr rfl fun p hp => by
        have h2 : 2 ≤ p := (hs p hp).two_le
        dsimp [gPos]; simp [show ¬ p ≤ 1 by omega]
    have hIoc_cmp :
        (∑ p ∈ (Finset.Ioc (Nat.floor w) (Nat.floor z₁)).filter Nat.Prime, g p) ≤
          (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, g p) + 1 / (w - 1) ∧
        (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, g p) ≤
          (∑ p ∈ (Finset.Ioc (Nat.floor w) (Nat.floor z₁)).filter Nat.Prime, g p) + 1 / (w - 1) := by
      rw [hIoc_eq_g _ (fun p hp => (Finset.mem_filter.mp hp).2),
          hIoc_eq_g _ (fun p hp => (Finset.mem_filter.mp hp).2)] at hIoc_cmp_raw
      exact hIoc_cmp_raw
    set restHi := (logRatI hiInt st).hi + harmonicErrInt10 st + corr
    set restLo := if Nat.ble 47 st = true then
        if bltInt ((logRatI hiInt st).lo - harmonicErrInt10 st - corr) 0 = true then 0
        else (logRatI hiInt st).lo - harmonicErrInt10 st - corr
      else 0
    have hPbig_le_restHi : ∑ p ∈ Pbig, g p ≤ (restHi : ℝ) / (SCALE : ℝ) := by
      rw [hPbig_eq]
      dsimp [restHi]; push_cast; rw [add_div, add_div]
      linarith [hIoc_cmp.1, hIco_bounds.1, hctr.2, hcorr_ge_inv]
    have hrestLo_le_Pbig : (restLo : ℝ) / (SCALE : ℝ) ≤ ∑ p ∈ Pbig, g p := by
      dsimp [restLo]
      split_ifs with h47 hneg
      · simp only [Int.cast_zero, zero_div]; exact Finset.sum_nonneg fun p hp => hg_nn_ge2 p (by rw [hPbig_eq, Finset.mem_filter] at hp; exact hp.2.two_le)
      · rw [hPbig_eq]; push_cast; rw [sub_div, sub_div]
        linarith [hIoc_cmp.2, hIco_bounds.2 (Nat.ble_eq.mp h47), hctr.1, hcorr_ge_inv]
      · simp only [Int.cast_zero, zero_div]; exact Finset.sum_nonneg fun p hp => hg_nn_ge2 p (by rw [hPbig_eq, Finset.mem_filter] at hp; exact hp.2.two_le)
    -- Total `massHi = restHi + smHi` bounds `∑_{p ∈ P} g p` (and hence `∑ 1/p`)
    set smHi := small.foldl (fun acc p => acc + ceilDiv SCALE ((p - 1 : ℕ) : ℤ)) 0
    have hmass_le : ∑ p ∈ P, g p ≤ ((restHi + smHi : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_union, Finset.sum_union hP_disj]
      push_cast; rw [add_div]
      linarith [hsm_g_le, hPbig_le_restHi]
    have hinv_le_g : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P, g p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      dsimp [g]
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    -- `squareMassHi = ceilDiv (massHiFull * (expNegI loInt 1).hi) SCALE`
    have hsq_le : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ((ceilDiv ((restHi + smHi) * (expNegI loInt 1).hi) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hterm_le : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
          (∑ p ∈ P, g p) * Real.exp (-(loInt : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [P, binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp_gt : Real.exp (loInt : ℝ) < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.2
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h1 : (1 : ℝ) / (p : ℝ) ≤ Real.exp (-(loInt : ℝ)) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) hp_gt.le
        have h2 : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) = g p * ((1 : ℝ) / (p : ℝ)) := by dsimp [g]; rw [one_div_mul_one_div, mul_comm]
        rw [h2]; exact mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hp1_pos.le)
      have he_lo := (expNegI_mem (num := loInt) (den := 1) (by decide)).2
      simp only [Nat.cast_one, div_one] at he_lo
      have hmul := mul_le_mul hmass_le he_lo (Real.exp_pos _).le (le_trans (Finset.sum_nonneg fun p hp => hg_nn_ge2 p (Finset.mem_filter.mp hp).2.1.two_le) hmass_le)
      have hcd := le_ceilDiv_real ((restHi + smHi) * (expNegI loInt 1).hi) SCALE_pos
      have hrew : (((restHi + smHi : ℤ) : ℝ) / (SCALE : ℝ)) * (((expNegI loInt 1).hi : ℝ) / (SCALE : ℝ)) =
          (((restHi + smHi) * (expNegI loInt 1).hi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact hterm_le.trans (hmul.trans (hrew.le.trans (div_le_div_of_nonneg_right hcd hS.le)))
    -- `countSci`: `P.card = small.length + Pbig.card`
    have hcnt_le : SciHi.MemUpper (P.card : ℝ)
        ((SciHi.ofNat small.length).add
          ((if Nat.ble 47 hiInt = true then expHiSci.add ((SciHi.ofNat 40).mul exp34Sci)
            else (SciHi.ofNat 2).mul expHiSci).divPosLo ((st : ℤ) * SCALE))) := by
      have hcard_eq : (P.card : ℝ) = (small.length : ℝ) + (Pbig.card : ℝ) := by
        rw [hP_union, Finset.card_union_of_disjoint hP_disj, hPsmall_card, Nat.cast_add]
      rw [hcard_eq]
      refine SciHi.add_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) (SciHi.ofNat_mem small.length) ?_
      have hPbig_theta : (Pbig.card : ℝ) ≤ Chebyshev.theta z₁ / (st : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hst_pos)]
        have hsum_ge : (Pbig.card : ℝ) * (st : ℝ) ≤ ∑ p ∈ Pbig, Real.log (p : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hPbig_eq, Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp_gt : w < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
          have := Real.log_le_log (Real.exp_pos _) hp_gt.le
          simpa [w, Real.log_exp] using this
        have hsub_theta : ∑ p ∈ Pbig, Real.log (p : ℝ) ≤ Chebyshev.theta z₁ := by
          unfold Chebyshev.theta
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => Real.log_nonneg (by
            have : (1 : ℕ) ≤ p := (Finset.mem_filter.mp hp).2.one_lt.le
            exact_mod_cast this))
          intro p hp
          rw [hPbig_eq, Finset.mem_filter, Finset.mem_Ioc] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := hp.2.one_lt; omega, hp.1.2⟩, hp.2⟩
        exact hsum_ge.trans hsub_theta
      have htheta_nn : 0 ≤ Chebyshev.theta z₁ := by
        unfold Chebyshev.theta
        exact Finset.sum_nonneg fun p hp => Real.log_nonneg (by
          have : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_lt.le; exact_mod_cast this)
      have hnum_mem : SciHi.MemUpper (Chebyshev.theta z₁)
          (if Nat.ble 47 hiInt = true then expHiSci.add ((SciHi.ofNat 40).mul exp34Sci)
           else (SciHi.ofNat 2).mul expHiSci) := by
        split_ifs with h47
        · have hhi47 : 47 ≤ hiInt := Nat.ble_eq.mp h47
          have hz20 : (10 : ℝ) ^ (20 : ℕ) ≤ z₁ :=
            exp_ge_thresholds.2.2.2.1.trans (Real.exp_le_exp.mpr (by exact_mod_cast hhi47))
          have hth := (abs_le.mp (abs_chebyshev_theta_sub_le_of_grh hGRH hz20)).2
          have hrpow : z₁ ^ (3 / 4 : ℝ) = Real.exp ((3 * hiInt : ℕ) / (4 : ℝ)) := by
            dsimp [z₁]; rw [← Real.exp_mul]; congr 1; push_cast; ring
          have hth_le : Chebyshev.theta z₁ ≤ z₁ + 40 * Real.exp ((3 * hiInt : ℕ) / (4 : ℝ)) := by
            rw [← hrpow]; linarith
          have hup := SciHi.add_mem (Real.exp_pos _).le (by positivity) (hExpHi hhi_gt8)
            (SciHi.mul_mem (by norm_num) (Real.exp_pos _).le (SciHi.ofNat_mem 40) (hExp34 hhi47))
          exact ⟨hup.1, le_trans hth_le hup.2⟩
        · have hz2980 : 2980 ≤ z₁ := by
            have h1 : (2980 : ℝ) ≤ Real.exp 8 := by
              have hfl := Nat.floor_le (Real.exp_pos ((8 : ℕ) : ℝ)).le
              rw [hfl8_eq] at hfl; simpa using hfl
            exact h1.trans (Real.exp_le_exp.mpr (by exact_mod_cast hhi_gt8.le))
          have hth_le := chebyshev_theta_le_two_mul_of_ge_2980 hGRH hz2980
          have hup := SciHi.mul_mem (by norm_num) (Real.exp_pos _).le (SciHi.ofNat_mem 2) (hExpHi hhi_gt8)
          exact ⟨hup.1, le_trans hth_le hup.2⟩
      have hdiv := SciHi.divPosLo_mem htheta_nn (bLo12 := (st : ℤ) * SCALE)
        (mul_pos (by exact_mod_cast hst_pos) SCALE_pos)
        (by push_cast; rw [mul_div_cancel_right₀ _ hS.ne']) hnum_mem
      exact ⟨hdiv.1, le_trans hPbig_theta hdiv.2⟩
    -- Survival bounds on `P = Psmall ∪ Pbig`
    have hprod_split : ∏ p ∈ P, (1 - g p) = (∏ p ∈ Psmall, (1 - g p)) * (∏ p ∈ Pbig, (1 - g p)) := by
      rw [hP_union, Finset.prod_union hP_disj]
    have hPbig_prod_bounds :
        Real.exp (-(((restHi : ℝ) / (SCALE : ℝ)) / (1 - (corr : ℝ) / (SCALE : ℝ)))) ≤ ∏ p ∈ Pbig, (1 - g p) ∧
        ∏ p ∈ Pbig, (1 - g p) ≤ Real.exp (-((restLo : ℝ) / (SCALE : ℝ))) := by
      have hcorr_lt1 : (corr : ℝ) / (SCALE : ℝ) < 1 := by
        -- `ezHi < SCALE / 2` for `st ≥ 8` ⇒ `corr < SCALE`
        have hcorr_le_half : corr < SCALE := by
          have hle8 := expNegI_hi_le_1e8_of_ge_8 st hst_ge8
          have hmul_le : ezHi * SCALE ≤ (SCALE - 1) * (SCALE - ezHi) := by
            have hS_val : SCALE = 10000000000 := rfl
            nlinarith
          have hcd_le : corr ≤ SCALE - 1 :=
            ceilDiv_le_of_le_mul (mul_nonneg hez_nn SCALE_nonneg) hSmez_pos hmul_le
          omega
        exact (div_lt_one hS).mpr (by exact_mod_cast hcorr_le_half)
      have h1mc_pos : 0 < 1 - (corr : ℝ) / (SCALE : ℝ) := by linarith
      have hterm_gp : ∀ p ∈ Pbig, 0 ≤ g p ∧ g p ≤ (corr : ℝ) / (SCALE : ℝ) := fun p hp => by
        rw [hPbig_eq, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp_gt : w < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
        exact ⟨hg_nn_ge2 p hp.2.two_le, (hg_anti p hp_gt.le).trans hcorr_ge_inv⟩
      constructor
      · have hlog_ge : ∀ p ∈ Pbig, -(g p / (1 - (corr : ℝ) / (SCALE : ℝ))) ≤ Real.log (1 - g p) := fun p hp => by
          obtain ⟨hgp0, hgp_le⟩ := hterm_gp p hp
          have h1mg_pos : 0 < 1 - g p := by linarith
          have hlog_inv := Real.log_le_sub_one_of_pos (div_pos one_pos h1mg_pos)
          rw [Real.log_div one_ne_zero h1mg_pos.ne', Real.log_one, zero_sub] at hlog_inv
          have h1 : g p / (1 - g p) ≤ g p / (1 - (corr : ℝ) / (SCALE : ℝ)) :=
            div_le_div_of_nonneg_left hgp0 h1mc_pos (by linarith)
          have h2 : 1 / (1 - g p) - 1 = g p / (1 - g p) := by field_simp [h1mg_pos.ne']; ring
          linarith
        have hsum_log : -(((restHi : ℝ) / (SCALE : ℝ)) / (1 - (corr : ℝ) / (SCALE : ℝ))) ≤
            ∑ p ∈ Pbig, Real.log (1 - g p) := by
          have h1 := Finset.sum_le_sum hlog_ge
          rw [Finset.sum_neg_distrib, ← Finset.sum_div] at h1
          have h2 := div_le_div_of_nonneg_right hPbig_le_restHi h1mc_pos.le
          linarith
        have hexp_eq : ∏ p ∈ Pbig, (1 - g p) = Real.exp (∑ p ∈ Pbig, Real.log (1 - g p)) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun p hp => ?_
          have h1mg : 0 < 1 - g p := by linarith [(hterm_gp p hp).2]
          exact (Real.exp_log h1mg).symm
        rw [hexp_eq]
        exact Real.exp_le_exp.mpr hsum_log
      · have hprod_le : ∏ p ∈ Pbig, (1 - g p) ≤ Real.exp (-(∑ p ∈ Pbig, g p)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
          have hpr : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 - g p) → ∏ p ∈ s, (1 - g p) ≤ ∏ p ∈ s, Real.exp (-g p) := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ih =>
              intro hnn
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (by linarith [Real.add_one_le_exp (-g a)])
                (ih fun q hq => hnn q (Finset.mem_insert_of_mem hq))
                (Finset.prod_nonneg fun q hq => hnn q (Finset.mem_insert_of_mem hq))
                (Real.exp_pos _).le
          exact hpr Pbig (fun p hp => by linarith [(hterm_gp p hp).2])
        exact hprod_le.trans (Real.exp_le_exp.mpr (by linarith))
    -- Combine `(survLo0, survHi0)` with `expNegI` for `Pbig`!
    dsimp only [bx]; unfold computeCoarseBinWithExp
    simp only [hhi_ne0, Bool.false_eq_true, ↓reduceIte, hhi8]
    refine ⟨hcnt_le, hPbig_le_restHi, ⟨fun _ => hmass_le, hinv_le_g.trans hmass_le⟩, hsq_le, ?_, ?_⟩
    · rw [hprod_split]
      set s0 := (small.foldl (fun (acc : ℤ × ℤ) p =>
        let p1 : ℤ := ((p - 1 : ℕ) : ℤ)
        let p2 : ℤ := ((p - 2 : ℕ) : ℤ)
        ((acc.1 * p2) / p1, ceilDiv (acc.2 * p2) p1)) (SCALE, SCALE)).1
      have hcorr_ltS : corr < SCALE := by
        have hle8 := expNegI_hi_le_1e8_of_ge_8 st hst_ge8
        have hmul_le : ezHi * SCALE ≤ (SCALE - 1) * (SCALE - ezHi) := by
          have hS_val : SCALE = 10000000000 := rfl; nlinarith
        have hcd_le : corr ≤ SCALE - 1 :=
          ceilDiv_le_of_le_mul (mul_nonneg hez_nn SCALE_nonneg) hSmez_pos hmul_le
        omega
      change (((if bltInt 0 restHi = true then (s0 * (expNegI restHi.toNat (SCALE - corr).toNat).lo) / SCALE else s0 : ℤ) : ℝ) / (SCALE : ℝ)) ≤ _
      by_cases hrpos : 0 < restHi
      · simp only [bltInt_eq, decide_eq_true_eq, hrpos, ↓reduceIte]
        have hSc_pos : 0 < (SCALE - corr).toNat := by omega
        have hex := (expNegI_mem (num := restHi.toNat) (den := (SCALE - corr).toNat) hSc_pos).1
        have harg : ((restHi.toNat : ℝ) / ((SCALE - corr).toNat : ℝ)) =
            ((restHi : ℝ) / (SCALE : ℝ)) / (1 - (corr : ℝ) / (SCALE : ℝ)) := by
          have h1 : (restHi.toNat : ℝ) = (restHi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hrpos.le
          have h2 : ((SCALE - corr).toNat : ℝ) = (SCALE : ℝ) - (corr : ℝ) := by
            have hnn : 0 ≤ SCALE - corr := by omega
            have := Int.toNat_of_nonneg hnn; exact_mod_cast this
          rw [h1, h2]
          have hnz : (SCALE : ℝ) - (corr : ℝ) ≠ 0 := by
            have : (0 : ℤ) < SCALE - corr := by omega
            exact_mod_cast this.ne'
          field_simp [hS.ne', hnz]
        rw [harg] at hex
        have hex_le : ((expNegI restHi.toNat (SCALE - corr).toNat).lo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ Pbig, (1 - g p) :=
          hex.trans hPbig_prod_bounds.1
        have hed := div_le_div_of_nonneg_right (ediv_real_le (s0 * (expNegI restHi.toNat (SCALE - corr).toNat).lo) SCALE_pos) hS.le
        have hrew : ((s0 * (expNegI restHi.toNat (SCALE - corr).toNat).lo : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
            ((s0 : ℝ) / (SCALE : ℝ)) * (((expNegI restHi.toNat (SCALE - corr).toNat).lo : ℝ) / (SCALE : ℝ)) := by push_cast; ring
        have hs0_nn : 0 ≤ (s0 : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hsurv0_mem.1) hS.le
        have hPbig_nn : 0 ≤ ∏ p ∈ Pbig, (1 - g p) := (Real.exp_pos _).le.trans hPbig_prod_bounds.1
        have hm1 : ((s0 : ℝ) / (SCALE : ℝ)) * (((expNegI restHi.toNat (SCALE - corr).toNat).lo : ℝ) / (SCALE : ℝ)) ≤
            ((s0 : ℝ) / (SCALE : ℝ)) * ∏ p ∈ Pbig, (1 - g p) := mul_le_mul_of_nonneg_left hex_le hs0_nn
        have hm2 : ((s0 : ℝ) / (SCALE : ℝ)) * ∏ p ∈ Pbig, (1 - g p) ≤
            (∏ p ∈ Psmall, (1 - g p)) * ∏ p ∈ Pbig, (1 - g p) := mul_le_mul_of_nonneg_right hsurv0_mem.2.1 hPbig_nn
        exact hed.trans (hrew.le.trans (hm1.trans hm2))
      · simp only [bltInt_eq, decide_eq_true_eq, hrpos, ↓reduceIte]
        have hr_le0 : restHi ≤ 0 := by omega
        have hPbig_sum0 : ∑ p ∈ Pbig, g p = 0 :=
          le_antisymm (hPbig_le_restHi.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr_le0) hS.le))
            (Finset.sum_nonneg fun p hp => hg_nn_ge2 p (by rw [hPbig_eq, Finset.mem_filter] at hp; exact hp.2.two_le))
        have hPbig_one : ∏ p ∈ Pbig, (1 - g p) = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          have hgp0 : g p = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun q hq => hg_nn_ge2 q (by rw [hPbig_eq, Finset.mem_filter] at hq; exact hq.2.two_le))).mp hPbig_sum0 p hp
          rw [hgp0, sub_zero]
        rw [hPbig_one, mul_one]; exact hsurv0_mem.2.1
    · rw [hprod_split]
      set s1 := (small.foldl (fun (acc : ℤ × ℤ) p =>
        let p1 : ℤ := ((p - 1 : ℕ) : ℤ)
        let p2 : ℤ := ((p - 2 : ℕ) : ℤ)
        ((acc.1 * p2) / p1, ceilDiv (acc.2 * p2) p1)) (SCALE, SCALE)).2
      have hPsmall_nn : 0 ≤ ∏ p ∈ Psmall, (1 - g p) :=
        Finset.prod_nonneg fun p hp => by
          have hp3 : 3 ≤ p := (hPsmall_primes p (List.mem_toFinset.mp hp)).2
          dsimp [g]; have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hs1_nn : 0 ≤ (s1 : ℝ) / (SCALE : ℝ) := hPsmall_nn.trans hsurv0_mem.2.2
      change _ ≤ (((if bltInt 0 restLo = true then ceilDiv (s1 * (expNegI restLo.toNat SCALE.toNat).hi) SCALE else s1 : ℤ) : ℝ) / (SCALE : ℝ))
      by_cases hlpos : 0 < restLo
      · simp only [bltInt_eq, decide_eq_true_eq, hlpos, ↓reduceIte]
        have hS_toNat : 0 < SCALE.toNat := by decide
        have hex := (expNegI_mem (num := restLo.toNat) (den := SCALE.toNat) hS_toNat).2
        have harg : ((restLo.toNat : ℝ) / (SCALE.toNat : ℝ)) = (restLo : ℝ) / (SCALE : ℝ) := by
          have h1 : (restLo.toNat : ℝ) = (restLo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlpos.le
          have h2 : (SCALE.toNat : ℝ) = (SCALE : ℝ) := by unfold SCALE; norm_num
          rw [h1, h2]
        rw [harg] at hex
        have hPbig_le : ∏ p ∈ Pbig, (1 - g p) ≤ ((expNegI restLo.toNat SCALE.toNat).hi : ℝ) / (SCALE : ℝ) :=
          hPbig_prod_bounds.2.trans hex
        have hPbig_nn : 0 ≤ ∏ p ∈ Pbig, (1 - g p) := (Real.exp_pos _).le.trans hPbig_prod_bounds.1
        have hmul := mul_le_mul hsurv0_mem.2.2 hPbig_le hPbig_nn hs1_nn
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (s1 * (expNegI restLo.toNat SCALE.toNat).hi) SCALE_pos) hS.le
        have hrew : ((s1 : ℝ) / (SCALE : ℝ)) * (((expNegI restLo.toNat SCALE.toNat).hi : ℝ) / (SCALE : ℝ)) =
            ((s1 * (expNegI restLo.toNat SCALE.toNat).hi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
        exact hmul.trans (hrew.le.trans hcd)
      · simp only [bltInt_eq, decide_eq_true_eq, hlpos, ↓reduceIte]
        have hPbig_le1 : ∏ p ∈ Pbig, (1 - g p) ≤ 1 := by
          have hpr : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 - g p ∧ 1 - g p ≤ 1) → ∏ p ∈ s, (1 - g p) ≤ 1 := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ih =>
              intro hb
              rw [Finset.prod_insert ha]
              have hprod_le := ih fun q hq => hb q (Finset.mem_insert_of_mem hq)
              have hprod_nn := Finset.prod_nonneg fun q hq => (hb q (Finset.mem_insert_of_mem hq)).1
              have ha_le := (hb a (Finset.mem_insert_self a s)).2
              have h1 := mul_le_mul_of_nonneg_right ha_le hprod_nn
              linarith
          exact hpr Pbig fun p hp => by
            rw [hPbig_eq, Finset.mem_filter, Finset.mem_Ioc] at hp
            have hp_gt : w < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1
            have hgp0 : 0 ≤ g p := hg_nn_ge2 p hp.2.two_le
            refine ⟨?_, by linarith⟩
            dsimp [g]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
        exact (mul_le_of_le_one_right hPsmall_nn hPbig_le1).trans hsurv0_mem.2.2

/-! ## 6. Soundness of `computeKernelMomentsSci` and `computeGAlpha1Hi` (`MellinSpectral`) -/

/-- Outward soundness of `computeKernelMomentsSci` enclosing the `Δ = 1 / 1000`
    `MellinSpectral.linearKernelMoment_bounds` normalized factors (`m0`, `m1`). -/
theorem computeKernelMomentsSci_sound :
    let Δ : ℝ := 1 / 1000
    let s : ℝ := Real.exp (3 * Δ / 2)
    (∫ t in Set.Ioi (0 : ℝ), ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      s * computeKernelMomentsSci.1.val ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      s * computeKernelMomentsSci.2.val ∧
    SciHi.MemUpper s (expSciHiRat 3 2000) := by
  intro Δ s
  have hS := SCALE_real_pos
  have h10 : (10 : ℝ) ^ (-10 : ℤ) = (SCALE : ℝ)⁻¹ := by
    unfold SCALE; norm_num
  have hlin := linearKernelMoment_bounds (Δ := Δ) (by norm_num) (by norm_num)
  have hfar : (2 : ℝ) / Δ = 2000 := by dsimp [Δ]; norm_num
  have h2000 := (logRatI_mem_of_le (num := 2000) (den := 1) (by decide) (by decide) (by decide)).2
  have h5 := (logRatI_mem_of_le (num := 5) (den := 1) (by decide) (by decide) (by decide)).2
  simp only [Nat.cast_one, div_one] at h2000 h5
  have h53 := (GridI.ofRatParts_mem 5 (den := 3) (by decide)).2
  have h23 := (GridI.ofRatParts_mem 2 (den := 3) (by decide)).2
  have h41999 := (GridI.ofRatParts_mem (4 * 1999) (den := 2000) (by decide)).2
  have h22000 := (GridI.ofRatParts_mem 2 (den := 2000) (by decide)).2
  have hl2000_nn : 0 ≤ Real.log 2000 := Real.log_nonneg (by norm_num)
  have hl5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine hlin.1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [hfar]
    unfold computeKernelMomentsSci
    dsimp only
    refine (SciHi.normPos_mem (by positivity) _ (-10) ?_).2
    rw [h10, ← div_eq_mul_inv]; push_cast; rw [add_div]
    norm_num at h53; linarith
  · refine hlin.2.1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [hfar]
    unfold computeKernelMomentsSci
    dsimp only
    refine (SciHi.normPos_mem (by positivity) _ (-10) ?_).2
    rw [h10, ← div_eq_mul_inv]
    have hsq : Real.log 2000 ^ 2 / 2 ≤ ((ceilDiv ((logRatI 2000 1).hi * (logRatI 2000 1).hi) (2 * SCALE) : ℤ) : ℝ) / (SCALE : ℝ) := by
      have h1 : Real.log 2000 ^ 2 ≤ (((logRatI 2000 1).hi : ℝ) / (SCALE : ℝ)) ^ 2 := pow_le_pow_left₀ hl2000_nn h2000 2
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((logRatI 2000 1).hi * (logRatI 2000 1).hi) (d := 2 * SCALE) (by have := SCALE_pos; omega)) hS.le
      have hrew : (((logRatI 2000 1).hi : ℝ) / (SCALE : ℝ)) ^ 2 / 2 =
          (((logRatI 2000 1).hi * (logRatI 2000 1).hi : ℤ) : ℝ) / ((2 * SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact h2.trans (hrew.le.trans hcd)
    have h23l5 : (2 / 3 : ℝ) * Real.log 5 ≤
        ((ceilDiv ((GridI.ofRatParts 2 3).hi * (logRatI 5 1).hi) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
      have h23' : (2 / 3 : ℝ) ≤ ((GridI.ofRatParts 2 3).hi : ℝ) / (SCALE : ℝ) := by norm_num at h23; exact h23
      have h1 := mul_le_mul h23' h5 hl5_nn (le_trans (by norm_num : (0 : ℝ) ≤ 2 / 3) h23')
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((GridI.ofRatParts 2 3).hi * (logRatI 5 1).hi) SCALE_pos) hS.le
      have hrew : (((GridI.ofRatParts 2 3).hi : ℝ) / (SCALE : ℝ)) * (((logRatI 5 1).hi : ℝ) / (SCALE : ℝ)) =
          (((GridI.ofRatParts 2 3).hi * (logRatI 5 1).hi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      exact h1.trans (hrew.le.trans hcd)
    push_cast; simp only [add_div]; rw [div_self hS.ne']
    norm_num at h41999 h22000
    linarith
  · have harg : s = Real.exp (((3 : ℤ) : ℝ) / ((2000 : ℕ) : ℝ)) := by dsimp [s, Δ]; norm_num
    rw [harg]
    exact expSciHiRat_mem (num := 3) (den := 2000) (by decide) (by decide)

private lemma summable_inv_rpow_32 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
  simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)

private lemma summable_log_div_rpow_32 : Summable (fun n : ℕ => Real.log (n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
  have hdom : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h1 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
    simpa [div_eq_mul_inv] using h1.mul_left (4 : ℝ)
  refine Summable.of_nonneg_of_le (fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)) (by positivity)) ?_ hdom
  intro n
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hpow]
    have h14 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have h54 : (0 : ℝ) < (n : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    rw [div_le_div_iff₀ (mul_pos h14 h54) h54]
    nlinarith

private lemma summable_vonMangoldt_div_rpow_32 :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    (fun n => div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity))
    summable_log_div_rpow_32

private lemma dirichletLogDeriv_mul_zeta_le :
    dirichletLogDeriv (3 / 2) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ (3 / 2 : ℝ))) ≤
      ∑' n : ℕ, Real.log (n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
  unfold dirichletLogDeriv
  set A : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (3 / 2 : ℝ))
  set B : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ (3 / 2 : ℝ))
  set C : ℕ → ℝ := fun n => Real.log (n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))
  have hAs : Summable A := summable_vonMangoldt_div_rpow_32
  have hBs : Summable B := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp [B]; split_ifs <;> positivity)
      (fun n => by dsimp [B]; split_ifs <;> [positivity; exact le_rfl]) summable_inv_rpow_32
  have hCs : Summable C := summable_log_div_rpow_32
  have hCnn : ∀ n, 0 ≤ C n := fun n => by
    dsimp [C]; by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)) (by positivity)
  have hpart : ∀ M : ℕ, (∑ n ∈ Finset.range (M + 1), A n) * (∑ m ∈ Finset.range (M + 1), B m) ≤ ∑' k : ℕ, C k := by
    intro M
    rw [Finset.sum_mul_sum]
    have hle_big :
        (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), A p.1 * B p.2) ≤
        ∑ k ∈ Finset.Icc 1 (M * M), C k := by
      -- Map `(n, m)` with `1 ≤ n, m ≤ M` to `k = n * m ∈ Icc 1 (M * M)` via fiberwise sum
      have hzero : (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), A p.1 * B p.2) =
          ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, A p.1 * B p.2 := by
        symm; refine Finset.sum_subset (Finset.product_subset_product ?_ ?_) ?_
        · intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
        · intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
        · intro p hp hnot
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp hnot
          by_cases h1 : p.1 = 0
          · simp [A, h1]
          · have h2 : p.2 = 0 := by omega
            simp [B, h2]
      rw [hzero]
      have hmaps : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, p.1 * p.2 ∈ Finset.Icc 1 (M * M) := fun p hp => by
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1 hp.2.1, Nat.mul_le_mul hp.1.2 hp.2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne0 : k ≠ 0 := by omega
      have hfib : (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 * p.2 = k), A p.1 * B p.2) ≤
          ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d / ((k : ℝ) ^ (3 / 2 : ℝ)) := by
        set S := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 * p.2 = k)
        have hinj_eq : ∀ p ∈ S,
            A p.1 * B p.2 = ArithmeticFunction.vonMangoldt p.1 / ((k : ℝ) ^ (3 / 2 : ℝ)) := fun p hp => by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          have hp2_ne : p.2 ≠ 0 := by omega
          dsimp [A, B]; simp only [hp2_ne, ↓reduceIte]
          rw [div_mul_div_comm, mul_one, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hp.2]
        rw [Finset.sum_congr rfl hinj_eq]
        have hfst_inj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
          intro p hp q hq hpeq
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
          have hp1 : 0 < p.1 := by omega
          have hmul : p.1 * p.2 = p.1 * q.2 := by rw [hp.2, ← hq.2, hpeq]
          exact Prod.ext hpeq (Nat.eq_of_mul_eq_mul_left hp1 hmul)
        rw [← Finset.sum_image (f := fun d => ArithmeticFunction.vonMangoldt d / ((k : ℝ) ^ (3 / 2 : ℝ))) hfst_inj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, hk_ne0⟩
      have hdiv_sum : (∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d / ((k : ℝ) ^ (3 / 2 : ℝ))) = C k := by
        rw [← Finset.sum_div, ArithmeticFunction.vonMangoldt_sum]
      exact hfib.trans_eq hdiv_sum
    rw [← Finset.sum_product']
    exact hle_big.trans (hCs.sum_le_tsum _ (fun k _ => hCnn k))
  have htA : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), A n) Filter.atTop (nhds (∑' n, A n)) :=
    (hAs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have htB : Filter.Tendsto (fun M : ℕ => ∑ m ∈ Finset.range (M + 1), B m) Filter.atTop (nhds (∑' m, B m)) :=
    (hBs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  exact le_of_tendsto (htA.mul htB) (Filter.Eventually.of_forall hpart)

private lemma rpow_neg_half_diff_le (a : ℝ) (ha : 0 < a) :
    2 * a ^ (-(1 / 2 : ℝ)) - 2 * (a + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 / a ^ (3 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun x => -2 * x ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt f (x ^ (-(3 / 2 : ℝ))) x := fun x hx => by
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := -(1 / 2 : ℝ))).const_mul (-2)
    convert hd using 1
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-(3 / 2 : ℝ))) (by linarith : a < a + 1)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hdiff : f (a + 1) - f a = 2 * a ^ (-(1 / 2 : ℝ)) - 2 * (a + 1) ^ (-(1 / 2 : ℝ)) := by dsimp [f]; ring
  rw [hdiff, show a + 1 - a = 1 by ring, div_one] at hslope
  rw [← hslope, Real.rpow_neg (lt_trans ha hc.1).le, ← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hc.1.le (by norm_num))

private lemma log_div_rpow_32_le_diff (a : ℝ) (ha : 64 ≤ a) :
    Real.log (a + 1) / (a + 1) ^ (3 / 2 : ℝ) ≤
      (2 * Real.log a + 4) * a ^ (-(1 / 2 : ℝ)) - (2 * Real.log (a + 1) + 4) * (a + 1) ^ (-(1 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun x => -(2 * Real.log x + 4) * x ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt g (Real.log x / x ^ (3 / 2 : ℝ)) x := fun x hx => by
    have hx_pos : 0 < x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t => -(2 * Real.log t + 4)) (-(2 / x)) x := by
      have h := ((Real.hasDerivAt_log hx_pos.ne').const_mul 2).add_const 4
      convert h.neg using 1; ring
    have h2 : HasDerivAt (fun t => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) x := by
      have h := Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := -(1 / 2 : ℝ))
      convert h using 1; congr 2; norm_num
    have hmul := h1.mul h2
    convert hmul using 1
    have hpow : x ^ (-(1 / 2 : ℝ)) / x = x ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; congr 1; norm_num
    have hpow2 : (x ^ (3 / 2 : ℝ))⁻¹ = x ^ (-(3 / 2 : ℝ)) := (Real.rpow_neg hx_pos.le (3 / 2)).symm
    rw [div_eq_mul_inv, hpow2]
    calc Real.log x * x ^ (-(3 / 2 : ℝ))
        = -(2 * (x ^ (-(1 / 2 : ℝ)) / x)) + (2 * Real.log x + 4) * (1 / 2) * x ^ (-(3 / 2 : ℝ)) := by rw [hpow]; ring
      _ = -(2 / x) * x ^ (-(1 / 2 : ℝ)) + -(2 * Real.log x + 4) * (-(1 / 2) * x ^ (-(3 / 2 : ℝ))) := by ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => Real.log x / x ^ (3 / 2 : ℝ))
    (by linarith : a < a + 1)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hdiff : g (a + 1) - g a =
      (2 * Real.log a + 4) * a ^ (-(1 / 2 : ℝ)) - (2 * Real.log (a + 1) + 4) * (a + 1) ^ (-(1 / 2 : ℝ)) := by
    dsimp [g]; ring
  rw [hdiff, show a + 1 - a = 1 by ring, div_one] at hslope
  rw [← hslope]
  -- Show `h(x) = log x / x^{3/2}` is antitone on `[c, a + 1]` since `h'(x) = (1 - 3/2 * log x) / x^{5/2} ≤ 0` for `x ≥ 64`
  have hanti : AntitoneOn (fun x : ℝ => Real.log x / x ^ (3 / 2 : ℝ)) (Set.Icc a (a + 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a (a + 1))
    · intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact ((Real.continuousAt_log hx_pos.ne').div (Real.continuousAt_rpow_const x (3 / 2) (Or.inl hx_pos.ne'))
        (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt
    · intro x hx
      have hx_pos : 0 < x := by linarith [(interior_subset hx).1]
      exact ((Real.differentiableAt_log hx_pos.ne').div
        (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := (3 / 2 : ℝ))).differentiableAt
        (Real.rpow_pos_of_pos hx_pos _).ne').differentiableWithinAt
    · intro x hx
      have hx_ge : 64 ≤ x := le_trans ha (interior_subset hx).1
      have hx_pos : 0 < x := by linarith
      have hd : HasDerivAt (fun t : ℝ => Real.log t / t ^ (3 / 2 : ℝ))
          ((1 - (3 / 2 : ℝ) * Real.log x) / x ^ (5 / 2 : ℝ)) x := by
        have h1 := (Real.hasDerivAt_log hx_pos.ne').div
          (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := (3 / 2 : ℝ))) (Real.rpow_pos_of_pos hx_pos _).ne'
        convert h1 using 1
        have h32 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
        have hsq : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
        have hp1 : x ^ (3 / 2 : ℝ) / x = x ^ (1 / 2 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; norm_num
        have hp2 : x ^ (1 / 2 : ℝ) / x ^ (3 : ℝ) = (x ^ (5 / 2 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le 3, ← Real.rpow_add hx_pos, ← Real.rpow_neg hx_pos.le (5 / 2)]
          congr 1; norm_num
        rw [h32, hsq]
        calc (1 - (3 / 2 : ℝ) * Real.log x) / x ^ (5 / 2 : ℝ)
            = (1 - (3 / 2 : ℝ) * Real.log x) * (x ^ (1 / 2 : ℝ) / x ^ (3 : ℝ)) := by rw [hp2, div_eq_mul_inv]
          _ = (x ^ (1 / 2 : ℝ) - (3 / 2 : ℝ) * Real.log x * x ^ (1 / 2 : ℝ)) / x ^ (3 : ℝ) := by ring
          _ = (x⁻¹ * x ^ (3 / 2 : ℝ) - Real.log x * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))) / x ^ (3 : ℝ) := by
              rw [← hp1]; ring
      rw [hd.deriv]
      have hlog64 : (2 : ℝ) ≤ Real.log x := by
        have h1 : Real.exp 2 ≤ 64 := by
          have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he 2
          rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
        exact (Real.le_log_iff_exp_le hx_pos).mpr (h1.trans hx_ge)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos hx_pos _).le
  exact hanti ⟨hc.1.le, hc.2.le⟩ ⟨by linarith, le_rfl⟩ hc.2.le

/-- **Outward Soundness of `computeGAlpha1Hi`**:
    `MellinSpectral.clampedGAlpha 1 ≤ (computeGAlpha1Hi : ℝ) / (SCALE : ℝ)`. -/
theorem computeGAlpha1Hi_sound :
    clampedGAlpha 1 ≤ (computeGAlpha1Hi : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have h2S_pos : 0 < 2 * SCALE.toNat := by decide
  have h2S_cast : ((2 * SCALE.toNat : ℕ) : ℝ) = 2 * (SCALE : ℝ) := by
    unfold SCALE; norm_num
  set B : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ (3 / 2 : ℝ))
  set C : ℕ → ℝ := fun n => Real.log (n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))
  have hBs : Summable B := Summable.of_nonneg_of_le (fun n => by dsimp [B]; split_ifs <;> positivity)
    (fun n => by dsimp [B]; split_ifs <;> [positivity; exact le_rfl]) summable_inv_rpow_32
  have hCs : Summable C := summable_log_div_rpow_32
  -- Inductive bound for the 63-term foldl over `n = 2 .. 64`
  have hfold63 :
      let res := (List.range 63).foldl (fun (acc : ℤ × ℤ) k =>
        let n := k + 2
        let ln := logRatI n 1
        let wLo := (expNegI (3 * ln.hi.toNat) (2 * SCALE.toNat)).lo
        let wHi := (expNegI (3 * ln.lo.toNat) (2 * SCALE.toNat)).hi
        (acc.1 + wLo, acc.2 + ceilDiv (wHi * ln.hi) SCALE)) (SCALE, 0)
      (res.1 : ℝ) / (SCALE : ℝ) ≤ ∑ n ∈ Finset.range 65, B n ∧
      ∑ n ∈ Finset.range 65, C n ≤ (res.2 : ℝ) / (SCALE : ℝ) := by
    have hgen : ∀ (m : ℕ), m ≤ 63 →
        let res := (List.range m).foldl (fun (acc : ℤ × ℤ) k =>
          let n := k + 2
          let ln := logRatI n 1
          let wLo := (expNegI (3 * ln.hi.toNat) (2 * SCALE.toNat)).lo
          let wHi := (expNegI (3 * ln.lo.toNat) (2 * SCALE.toNat)).hi
          (acc.1 + wLo, acc.2 + ceilDiv (wHi * ln.hi) SCALE)) (SCALE, 0)
        (res.1 : ℝ) / (SCALE : ℝ) ≤ ∑ n ∈ Finset.range (m + 2), B n ∧
        ∑ n ∈ Finset.range (m + 2), C n ≤ (res.2 : ℝ) / (SCALE : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        simp [B, C, div_self hS.ne']
      | succ k ih =>
        intro hk
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        set n : ℕ := k + 2
        have hn_ge2 : 2 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hln := logRatI_mem_of_le (num := n) (den := 1) (by decide) (by omega) (by omega)
        simp only [Nat.cast_one, div_one] at hln
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hlnHi_nn : 0 ≤ (logRatI n 1).hi := by
          have : (0 : ℝ) ≤ ((logRatI n 1).hi : ℝ) / (SCALE : ℝ) := hlog_nn.trans hln.2
          have : (0 : ℝ) ≤ ((logRatI n 1).hi : ℝ) := by have := (le_div_iff₀ hS).mp this; linarith
          exact_mod_cast this
        have hlnLo_nn : 0 ≤ (logRatI n 1).lo := by
          have hm := List.all_eq_true.mp logRatI_lo_nonneg_2_to_64 k (List.mem_range.mpr (by omega))
          simpa [bleInt_eq, n] using hm
        have hBn_eq : B n = Real.exp (-((3 : ℝ) * Real.log (n : ℝ) / 2)) := by
          have hn0 : n ≠ 0 := by omega
          simp only [B, hn0, ↓reduceIte]
          rw [one_div, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]; congr 1; ring
        have hwLo_le : ((expNegI (3 * (logRatI n 1).hi.toNat) (2 * SCALE.toNat)).lo : ℝ) / (SCALE : ℝ) ≤ B n := by
          have he := (expNegI_mem (num := 3 * (logRatI n 1).hi.toNat) (den := 2 * SCALE.toNat) h2S_pos).1
          rw [hBn_eq]
          refine he.trans (Real.exp_le_exp.mpr ?_)
          rw [Nat.cast_mul, Nat.cast_ofNat, h2S_cast]
          have hto : ((logRatI n 1).hi.toNat : ℝ) = ((logRatI n 1).hi : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hlnHi_nn
          rw [hto]
          have h1 : 3 * Real.log (n : ℝ) / 2 ≤ 3 * ((logRatI n 1).hi : ℝ) / (2 * (SCALE : ℝ)) := by
            have := hln.2
            calc 3 * Real.log (n : ℝ) / 2 ≤ 3 * (((logRatI n 1).hi : ℝ) / (SCALE : ℝ)) / 2 := by linarith
              _ = 3 * ((logRatI n 1).hi : ℝ) / (2 * (SCALE : ℝ)) := by ring
          linarith
        have hwHi_ge : B n ≤ ((expNegI (3 * (logRatI n 1).lo.toNat) (2 * SCALE.toNat)).hi : ℝ) / (SCALE : ℝ) := by
          have he := (expNegI_mem (num := 3 * (logRatI n 1).lo.toNat) (den := 2 * SCALE.toNat) h2S_pos).2
          rw [hBn_eq]
          refine le_trans (Real.exp_le_exp.mpr ?_) he
          rw [Nat.cast_mul, Nat.cast_ofNat, h2S_cast]
          have hto : ((logRatI n 1).lo.toNat : ℝ) = ((logRatI n 1).lo : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hlnLo_nn
          rw [hto]
          have h1 : 3 * ((logRatI n 1).lo : ℝ) / (2 * (SCALE : ℝ)) ≤ 3 * Real.log (n : ℝ) / 2 := by
            have := hln.1
            calc 3 * ((logRatI n 1).lo : ℝ) / (2 * (SCALE : ℝ)) = 3 * (((logRatI n 1).lo : ℝ) / (SCALE : ℝ)) / 2 := by ring
              _ ≤ 3 * Real.log (n : ℝ) / 2 := by linarith
          linarith
        have hCn_le : C n ≤ ((ceilDiv ((expNegI (3 * (logRatI n 1).lo.toNat) (2 * SCALE.toNat)).hi * (logRatI n 1).hi) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
          have hCeq : C n = B n * Real.log (n : ℝ) := by
            have hn0 : n ≠ 0 := by omega
            simp only [B, C, hn0, ↓reduceIte]; ring
          rw [hCeq]
          have hBn_nn : 0 ≤ B n := by rw [hBn_eq]; exact (Real.exp_pos _).le
          have hmul := mul_le_mul hwHi_ge hln.2 hlog_nn (hBn_nn.trans hwHi_ge)
          have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((expNegI (3 * (logRatI n 1).lo.toNat) (2 * SCALE.toNat)).hi * (logRatI n 1).hi) SCALE_pos) hS.le
          have hrew : (((expNegI (3 * (logRatI n 1).lo.toNat) (2 * SCALE.toNat)).hi : ℝ) / (SCALE : ℝ)) * (((logRatI n 1).hi : ℝ) / (SCALE : ℝ)) =
              (((expNegI (3 * (logRatI n 1).lo.toNat) (2 * SCALE.toNat)).hi * (logRatI n 1).hi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
          exact hmul.trans (hrew.le.trans hcd)
        rw [Finset.sum_range_succ (f := B), Finset.sum_range_succ (f := C)]
        have hk2 : k + 1 + 2 = (k + 2) + 1 := by omega
        constructor
        · push_cast; rw [add_div]; linarith
        · push_cast; rw [add_div]; linarith
    exact hgen 63 le_rfl
  -- Tail lower bound on `∑' m, B (m + 65)` via telescoping `rpow_neg_half_diff_le`
  have hB_tail : 2 * Real.exp (-(Real.log 65 / 2)) ≤ ∑' m : ℕ, B (m + 65) := by
    have h65_eq : 2 * Real.exp (-(Real.log 65 / 2)) = 2 * (65 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 65)]; congr 2; ring
    rw [h65_eq]
    have hsum_k : ∀ K : ℕ, 2 * (65 : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * ((K + 65 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ∑ m ∈ Finset.range K, B (m + 65) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep := rpow_neg_half_diff_le ((k + 65 : ℕ) : ℝ) (by positivity)
        have hBk : B (k + 65) = 1 / ((k + 65 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          have hk65 : k + 65 ≠ 0 := by omega
          simp only [B, hk65, ↓reduceIte]
        have hcast : ((k + 65 : ℕ) : ℝ) + 1 = ((k + 1 + 65 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at hstep
        rw [hBk]; linarith
    have ht_zero : Filter.Tendsto (fun K : ℕ => 2 * (65 : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * ((K + 65 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds (2 * (65 : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 : Filter.Tendsto (fun K : ℕ => ((K + 65 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 65)
      exact h1.comp h2
    have hBs65 : Summable (fun m : ℕ => B (m + 65)) := (summable_nat_add_iff 65).mpr hBs
    have hle := le_of_tendsto_of_tendsto ht_zero hBs65.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hsum_k)
    simpa using hle
  -- Tail upper bound on `∑' m, C (m + 65)` via telescoping `log_div_rpow_32_le_diff`
  have hC_tail : ∑' m : ℕ, C (m + 65) ≤ Real.exp (-(Real.log 64 / 2)) * (2 * Real.log 64 + 4) := by
    have h64_eq : Real.exp (-(Real.log 64 / 2)) * (2 * Real.log 64 + 4) =
        (2 * Real.log 64 + 4) * (64 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 64)]; ring_nf
    rw [h64_eq]
    have hsum_k : ∀ K : ℕ, ∑ m ∈ Finset.range K, C (m + 65) ≤
        (2 * Real.log 64 + 4) * (64 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have htele : ∀ K : ℕ, ∑ m ∈ Finset.range K, C (m + 65) ≤
          (2 * Real.log 64 + 4) * (64 : ℝ) ^ (-(1 / 2 : ℝ)) -
            (2 * Real.log ((K + 64 : ℕ) : ℝ) + 4) * ((K + 64 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        intro K
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hstep := log_div_rpow_32_le_diff ((k + 64 : ℕ) : ℝ) (by exact_mod_cast (by omega : 64 ≤ k + 64))
          have hcast : ((k + 64 : ℕ) : ℝ) + 1 = ((k + 65 : ℕ) : ℝ) := by push_cast; ring
          have hcast2 : ((k + 1 + 64 : ℕ) : ℝ) = ((k + 65 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast] at hstep
          rw [hcast2]; dsimp [C]; linarith
      intro K
      have hnn : 0 ≤ (2 * Real.log ((K + 64 : ℕ) : ℝ) + 4) * ((K + 64 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine mul_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have : 0 ≤ Real.log ((K + 64 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 64))
        linarith
      linarith [htele K]
    have hCs65 : Summable (fun m : ℕ => C (m + 65)) := (summable_nat_add_iff 65).mpr hCs
    exact le_of_tendsto hCs65.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hsum_k)
  -- Assemble all bounds into `computeGAlpha1Hi`!
  unfold computeGAlpha1Hi
  dsimp only
  set pair := (List.range 63).foldl (fun (acc : ℤ × ℤ) k =>
    let n := k + 2
    let ln := logRatI n 1
    let wLo := (expNegI (3 * ln.hi.toNat) (2 * SCALE.toNat)).lo
    let wHi := (expNegI (3 * ln.lo.toNat) (2 * SCALE.toNat)).hi
    (acc.1 + wLo, acc.2 + ceilDiv (wHi * ln.hi) SCALE)) (SCALE, 0)
  set zLo := pair.1
  set mdHi := pair.2
  set ln65Hi := (logRatI 65 1).hi
  set zLo1 := zLo + 2 * (expNegI ln65Hi.toNat (2 * SCALE.toNat)).lo
  set ln64 := logRatI 64 1
  set mdHi1 := mdHi + ceilDiv ((expNegI ln64.lo.toNat (2 * SCALE.toNat)).hi * (2 * ln64.hi + 4 * SCALE)) SCALE
  set dirHi := ceilDiv (mdHi1 * SCALE) zLo1
  set digHi := (GridI.ofRatParts 2 27).hi
  set raw := 2 * (dirHi + digHi) - (logRatI 628 100).lo
  have hln65 := logRatI_mem_of_le (num := 65) (den := 1) (by decide) (by decide) (by decide)
  have hln64 := logRatI_mem_of_le (num := 64) (den := 1) (by decide) (by decide) (by decide)
  simp only [Nat.cast_one, div_one] at hln65 hln64
  have hln65_nn : 0 ≤ ln65Hi := gAlpha1_aux_signs.1
  have hln64lo_nn : 0 ≤ ln64.lo := gAlpha1_aux_signs.2.1
  have hzLo1_pos : (0 : ℤ) < zLo1 := gAlpha1_aux_signs.2.2
  have hzLo1_le : (zLo1 : ℝ) / (SCALE : ℝ) ≤ ∑' n : ℕ, B n := by
    rw [← hBs.sum_add_tsum_nat_add 65]
    have he65 := (expNegI_mem (num := ln65Hi.toNat) (den := 2 * SCALE.toNat) h2S_pos).1
    have hto : (ln65Hi.toNat : ℝ) = (ln65Hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hln65_nn
    rw [hto, h2S_cast] at he65
    have harg : Real.log 65 / 2 ≤ (ln65Hi : ℝ) / (2 * (SCALE : ℝ)) := by
      have := hln65.2
      calc Real.log 65 / 2 ≤ ((ln65Hi : ℝ) / (SCALE : ℝ)) / 2 := by linarith
        _ = (ln65Hi : ℝ) / (2 * (SCALE : ℝ)) := by ring
    have hexp_le : ((expNegI ln65Hi.toNat (2 * SCALE.toNat)).lo : ℝ) / (SCALE : ℝ) ≤ Real.exp (-(Real.log 65 / 2)) :=
      he65.trans (Real.exp_le_exp.mpr (by linarith))
    dsimp [zLo1]; push_cast; rw [add_div, mul_div_assoc]
    linarith [hfold63.1, hB_tail, hexp_le]
  have hmdHi1_ge : ∑' n : ℕ, C n ≤ (mdHi1 : ℝ) / (SCALE : ℝ) := by
    rw [← hCs.sum_add_tsum_nat_add 65]
    have he64 := (expNegI_mem (num := ln64.lo.toNat) (den := 2 * SCALE.toNat) h2S_pos).2
    have hto : (ln64.lo.toNat : ℝ) = (ln64.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hln64lo_nn
    rw [hto, h2S_cast] at he64
    have harg : (ln64.lo : ℝ) / (2 * (SCALE : ℝ)) ≤ Real.log 64 / 2 := by
      have := hln64.1
      calc (ln64.lo : ℝ) / (2 * (SCALE : ℝ)) = ((ln64.lo : ℝ) / (SCALE : ℝ)) / 2 := by ring
        _ ≤ Real.log 64 / 2 := by linarith
    have hexp_ge : Real.exp (-(Real.log 64 / 2)) ≤ ((expNegI ln64.lo.toNat (2 * SCALE.toNat)).hi : ℝ) / (SCALE : ℝ) :=
      (Real.exp_le_exp.mpr (by linarith)).trans he64
    have hlin64 : 2 * Real.log 64 + 4 ≤ ((2 * ln64.hi + 4 * SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hS.ne']; linarith [hln64.2]
    have hlog64_nn : 0 ≤ 2 * Real.log 64 + 4 := by
      have : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num); linarith
    have hmul := mul_le_mul hexp_ge hlin64 hlog64_nn ((Real.exp_pos _).le.trans hexp_ge)
    have hcd := div_le_div_of_nonneg_right
      (le_ceilDiv_real ((expNegI ln64.lo.toNat (2 * SCALE.toNat)).hi * (2 * ln64.hi + 4 * SCALE)) SCALE_pos) hS.le
    have hrew : (((expNegI ln64.lo.toNat (2 * SCALE.toNat)).hi : ℝ) / (SCALE : ℝ)) * (((2 * ln64.hi + 4 * SCALE : ℤ) : ℝ) / (SCALE : ℝ)) =
        (((expNegI ln64.lo.toNat (2 * SCALE.toNat)).hi * (2 * ln64.hi + 4 * SCALE) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
    dsimp [mdHi1]; push_cast; rw [add_div]
    linarith [hfold63.2, hC_tail, hmul.trans (hrew.le.trans hcd)]
  have hdir_le : dirichletLogDeriv (3 / 2) ≤ (dirHi : ℝ) / (SCALE : ℝ) := by
    have hzLo1R : (0 : ℝ) < (zLo1 : ℝ) := by exact_mod_cast hzLo1_pos
    have hBpos : 0 < ∑' n : ℕ, B n := lt_of_lt_of_le (div_pos hzLo1R hS) hzLo1_le
    have hD_nn : 0 ≤ dirichletLogDeriv (3 / 2) :=
      tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    have h1 : dirichletLogDeriv (3 / 2) * ((zLo1 : ℝ) / (SCALE : ℝ)) ≤ (mdHi1 : ℝ) / (SCALE : ℝ) :=
      (mul_le_mul_of_nonneg_left hzLo1_le hD_nn).trans (dirichletLogDeriv_mul_zeta_le.trans hmdHi1_ge)
    have h2 : dirichletLogDeriv (3 / 2) ≤ ((mdHi1 * SCALE : ℤ) : ℝ) / (zLo1 : ℝ) / (SCALE : ℝ) := by
      have hdiv := (le_div_iff₀ (div_pos hzLo1R hS)).mpr h1
      convert hdiv using 1
      push_cast; field_simp [hS.ne', hzLo1R.ne']
    exact h2.trans (div_le_div_of_nonneg_right (le_ceilDiv_real (mdHi1 * SCALE) hzLo1_pos) hS.le)
  have hdig := (GridI.ofRatParts_mem 2 (den := 27) (by decide)).2
  have h628 := (logRatI_mem_of_le (num := 628) (den := 100) (by decide) (by decide) (by decide)).1
  have h628_eq : ((628 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = (628 / 100 : ℝ) := by norm_num
  rw [h628_eq] at h628
  have hraw_ge : 2 * dirichletLogDeriv (1 / 2 + 1) + 1 / (3 * (1 / 2 + 1) ^ 2) - Real.log (628 / 100) ≤
      (raw : ℝ) / (SCALE : ℝ) := by
    have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    have h427 : (1 : ℝ) / (3 * (1 / 2 + 1) ^ 2) = 2 * ((2 : ℤ) / (27 : ℕ) : ℝ) := by norm_num
    rw [h427, h32]
    dsimp [raw]; push_cast; rw [sub_div, mul_div_assoc, add_div]
    linarith [hdir_le, hdig, h628]
  unfold clampedGAlpha
  split_ifs with hneg
  · have hraw_neg : raw < 0 := by simpa [bltInt_eq] using hneg
    have hrawR : (raw : ℝ) / (SCALE : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hraw_neg.le) hS.le
    simp only [Int.cast_zero, zero_div]
    exact max_le le_rfl (hraw_ge.trans hrawR)
  · have hraw_nn : 0 ≤ raw := by simpa [bltInt_eq] using hneg
    exact max_le (div_nonneg (by exact_mod_cast hraw_nn) hS.le) hraw_ge

end BuchstabSwitchingK2.FiniteSlabs
