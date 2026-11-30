import Mathlib

theorem Conjectures.Cuts.Task5582214e939dcac22ea2877e :
    (∀ (x1 : ℕ),   Nat.Prime x1 →     ∀ (x3 x4 : ZMod x1),       x3 ≠ (0 : ZMod x1) →         ∀ (x6 : Fin (4 : ℕ) → ZMod x1),           Function.Injective x6 →             have x8 : Fin x1 × Fin (4 : ℕ) → ℤ := fun (x8 : Fin x1 × Fin (4 : ℕ)) => ↑↑x8.1;             have x9 : Fin x1 × Fin (4 : ℕ) → ℤ := fun (x9 : Fin x1 × Fin (4 : ℕ)) => ↑(x3 * ↑↑x9.1 ^ (2 : ℕ) + x4 * ↑↑x9.1 + x6 x9.2).val;             ∀ (x10 : Fin x1 × Fin (4 : ℕ)) (x11 x12 : ℤ), x11 ≠ (0 : ℤ) → (∃ (x14 : Fin x1 × Fin (4 : ℕ)), x14 ≠ x10 ∧ x11 * (x9 x14 - x9 x10) = x12 * (x8 x14 - x8 x10)) → ∃ (x15 : ℕ) (x16 : ℤ), (1 : ℕ) ≤ x15 ∧ x15 < x1 ∧ |x16| < ↑x1 ∧ x15.Coprime x16.natAbs ∧ ∀ (x17 : Fin x1 × Fin (4 : ℕ)), x11 * (x9 x17 - x9 x10) = x12 * (x8 x17 - x8 x10) ↔ ↑x15 * (x9 x17 - x9 x10) = x16 * (x8 x17 - x8 x10)) := by
  intro p hp A b _hA L hL x y u a s ha ⟨v, hvu, hcol⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hxv_ne : x v - x u ≠ 0 := by
    intro hdx
    have hx_eq : x v = x u := sub_eq_zero.mp hdx
    have hv1 : v.1 = u.1 := by
      apply Fin.ext
      exact Int.ofNat.inj hx_eq
    have hay : a * (y v - y u) = 0 := by
      rw [hcol, hdx, mul_zero]
    have hy_eq : y v = y u := sub_eq_zero.mp ((mul_eq_zero.mp hay).resolve_left ha)
    have hval :
        (A * ↑↑v.1 ^ (2 : ℕ) + b * ↑↑v.1 + L v.2).val =
        (A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val :=
      Int.ofNat.inj hy_eq
    have hmod :
        A * ↑↑v.1 ^ (2 : ℕ) + b * ↑↑v.1 + L v.2 =
        A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2 :=
      ZMod.val_injective p hval
    rw [hv1] at hmod
    have hLv : L v.2 = L u.2 := add_left_cancel hmod
    have hv2 : v.2 = u.2 := hL hLv
    exact hvu (Prod.ext hv1 hv2)
  set g : ℕ := Nat.gcd a.natAbs s.natAbs
  have ha_abs_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s.natAbs ha_abs_pos
  have hg_ne : g ≠ 0 := hg_pos.ne'
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs s.natAbs
  have hgs : g ∣ s.natAbs := Nat.gcd_dvd_right a.natAbs s.natAbs
  set σ : ℤ := if 0 < a then 1 else -1
  have hσ_ne : σ ≠ 0 := by
    dsimp [σ]
    split_ifs <;> norm_num
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]
    split_ifs <;> norm_num
  have hσ_abs : σ.natAbs = 1 := by
    dsimp [σ]
    split_ifs <;> decide
  have hσa : σ * a = (a.natAbs : ℤ) := by
    dsimp [σ]
    split_ifs with hpos
    · rw [one_mul, Int.natAbs_of_nonneg (le_of_lt hpos)]
    · have hneg : a ≤ 0 := le_of_not_gt hpos
      rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos hneg]
  set a' : ℕ := a.natAbs / g
  set s' : ℤ := (σ * s) / (g : ℤ)
  have hga' : (g : ℤ) * (a' : ℤ) = σ * a := by
    rw [hσa]
    exact_mod_cast Nat.mul_div_cancel' hga
  have hgs_int : (g : ℤ) ∣ σ * s := by
    have h1 : (g : ℤ) ∣ s := Int.ofNat_dvd_left.mpr hgs
    exact dvd_mul_of_dvd_right h1 σ
  have hgs' : (g : ℤ) * s' = σ * s := Int.mul_ediv_cancel' hgs_int
  have ha_eq : a = (σ * (g : ℤ)) * (a' : ℤ) := by
    calc a = (σ * σ) * a := by rw [hσ_sq, one_mul]
      _ = σ * (σ * a) := by ring
      _ = σ * ((g : ℤ) * (a' : ℤ)) := by rw [hga']
      _ = (σ * (g : ℤ)) * (a' : ℤ) := by ring
  have hs_eq : s = (σ * (g : ℤ)) * s' := by
    calc s = (σ * σ) * s := by rw [hσ_sq, one_mul]
      _ = σ * (σ * s) := by ring
      _ = σ * ((g : ℤ) * s') := by rw [hgs']
      _ = (σ * (g : ℤ)) * s' := by ring
  have hσg_ne : σ * (g : ℤ) ≠ 0 := mul_ne_zero hσ_ne (Nat.cast_ne_zero.mpr hg_ne)
  have hiff : ∀ (w : Fin p × Fin (4 : ℕ)),
      a * (y w - y u) = s * (x w - x u) ↔ (a' : ℤ) * (y w - y u) = s' * (x w - x u) := by
    intro w
    constructor
    · intro hw
      apply mul_left_cancel₀ hσg_ne
      calc (σ * (g : ℤ)) * ((a' : ℤ) * (y w - y u))
          = ((σ * (g : ℤ)) * (a' : ℤ)) * (y w - y u) := by ring
        _ = a * (y w - y u) := by rw [← ha_eq]
        _ = s * (x w - x u) := hw
        _ = ((σ * (g : ℤ)) * s') * (x w - x u) := by rw [← hs_eq]
        _ = (σ * (g : ℤ)) * (s' * (x w - x u)) := by ring
    · intro hw
      calc a * (y w - y u)
          = (σ * (g : ℤ)) * ((a' : ℤ) * (y w - y u)) := by rw [ha_eq]; ring
        _ = (σ * (g : ℤ)) * (s' * (x w - x u)) := by rw [hw]
        _ = s * (x w - x u) := by rw [hs_eq]; ring
  have ha'_pos : 1 ≤ a' := by
    have hmul : g * a' = a.natAbs := Nat.mul_div_cancel' hga
    have ha'_ne : a' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact ha_abs_pos.ne hmul
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha'_ne)
  have hs'_abs : s'.natAbs = s.natAbs / g := by
    have hmul : g * s'.natAbs = s.natAbs := by
      have h1 := congrArg Int.natAbs hgs'
      simpa [Int.natAbs_mul, hσ_abs] using h1
    exact Nat.eq_div_of_mul_eq_right hg_ne hmul
  have hcop : Nat.Coprime a' s'.natAbs := by
    rw [hs'_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hcol' : (a' : ℤ) * (y v - y u) = s' * (x v - x u) := (hiff v).mp hcol
  have hcol_abs : a' * (y v - y u).natAbs = s'.natAbs * (x v - x u).natAbs := by
    have h1 := congrArg Int.natAbs hcol'
    simpa [Int.natAbs_mul] using h1
  have hdx_lt : (x v - x u).natAbs < p := by
    have hv_lt : (v.1 : ℕ) < p := v.1.isLt
    have hu_lt : (u.1 : ℕ) < p := u.1.isLt
    have hbound : |x v - x u| < (p : ℤ) := by
      rw [abs_lt]
      dsimp [x]
      omega
    exact_mod_cast (by rwa [Int.natCast_natAbs] : ((x v - x u).natAbs : ℤ) < (p : ℤ))
  have ha'_lt : a' < p := by
    have hdvd : a' ∣ s'.natAbs * (x v - x u).natAbs := ⟨(y v - y u).natAbs, hcol_abs.symm⟩
    have hdvd_dx : a' ∣ (x v - x u).natAbs := hcop.dvd_of_dvd_mul_left hdvd
    have hdx_pos : 0 < (x v - x u).natAbs := Int.natAbs_pos.mpr hxv_ne
    exact lt_of_le_of_lt (Nat.le_of_dvd hdx_pos hdvd_dx) hdx_lt
  have hs'_lt : |s'| < (p : ℤ) := by
    by_cases hdy : y v - y u = 0
    · have hs0 : s' * (x v - x u) = 0 := by
        rw [← hcol', hdy, mul_zero]
      have hs'0 : s' = 0 := (mul_eq_zero.mp hs0).resolve_right hxv_ne
      rw [hs'0, abs_zero]
      exact_mod_cast hp.pos
    · have hdy_pos : 0 < (y v - y u).natAbs := Int.natAbs_pos.mpr hdy
      have hdy_lt : (y v - y u).natAbs < p := by
        have hv_lt : (A * ↑↑v.1 ^ (2 : ℕ) + b * ↑↑v.1 + L v.2).val < p := ZMod.val_lt _
        have hu_lt : (A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val < p := ZMod.val_lt _
        have hbound : |y v - y u| < (p : ℤ) := by
          rw [abs_lt]
          dsimp [y]
          omega
        exact_mod_cast (by rwa [Int.natCast_natAbs] : ((y v - y u).natAbs : ℤ) < (p : ℤ))
      have hdvd : s'.natAbs ∣ a' * (y v - y u).natAbs := ⟨(x v - x u).natAbs, hcol_abs⟩
      have hdvd_dy : s'.natAbs ∣ (y v - y u).natAbs := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hlt_nat : s'.natAbs < p := lt_of_le_of_lt (Nat.le_of_dvd hdy_pos hdvd_dy) hdy_lt
      have hlt_int : ((s'.natAbs : ℕ) : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hlt_nat
      simpa [Int.natCast_natAbs] using hlt_int
  exact ⟨a', s', ha'_pos, ha'_lt, hs'_lt, hcop, hiff⟩
