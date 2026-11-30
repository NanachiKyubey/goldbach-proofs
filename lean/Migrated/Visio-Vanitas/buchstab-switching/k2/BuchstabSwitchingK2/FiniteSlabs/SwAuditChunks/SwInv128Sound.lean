import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128All
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveSound
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `SwInv128All` (`SwAuditChunks/SwInv128Sound.lean`)

Unconditionally certifies (zero GRH, using only `PrimeBitmaskSieve.segPrimeMask_spec`,
`SwQuadSieveSound.evalQuadMassHi28Seg_valid`, and `SwitchedAnalyticBridge` exp bounds):
- `eps128Val_eq_floor_exp`: `∀ k ∈ [512, 2432]`, `eps128Val k = Nat.floor (Real.exp (k / 128))`
- `inv128Val_valid`: `∀ k ∈ [513, 2432]`, `∑ p ∈ swBinPrimes 128 k, (1 : ℝ) / p ≤ inv128Val k / SW18`
- `sumInv128Group_valid`: coarse power-of-2 grids (`fsi ∣ 128`) inherit exact `∑ 1 / p` upper bounds
  on `k ≤ 19 * fsi`!
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

/-! ## 1. Soundness of `eps128Val` (`512 ≤ k ≤ 2432`) -/

private lemma SW22_NAT_eq : (SW22_NAT : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by
  unfold SW22_NAT; norm_num

private lemma SW22_NAT_pos : (0 : ℝ) < (SW22_NAT : ℝ) := by
  rw [SW22_NAT_eq]; positivity

private lemma expPosLo22_sound {num den : ℕ} (hden : 0 < den)
    (he : -100 ≤ (swExpPosLo20 num den).2 ∧ (swExpPosLo20 num den).2 ≤ 100) :
    (expPosLo22 num den : ℝ) / (SW22_NAT : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold expPosLo22
  have hlo := swExpPosLo20_sound num hden
  generalize swExpPosLo20 num den = p at hlo he ⊢
  rcases p with ⟨m, e⟩
  rcases hlo with ⟨hm_pos, hm_le⟩
  have hnb : bleInt m 0 = false := by simp [bleInt_eq]; lia
  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hshift_le : ((if bleInt 0 (e + 22) then m.toNat * (swPow10Int (e + 22).toNat).toNat
      else m.toNat / (swPow10Int (-(e + 22)).toNat).toNat : ℕ) : ℝ) ≤
      (m : ℝ) * (10 : ℝ) ^ (e + 22) := by
    by_cases h0 : 0 ≤ e + 22
    · have h0b : bleInt 0 (e + 22) = true := by simp [bleInt_eq, h0]
      simp only [h0b, ↓reduceIte]
      have hlt : (e + 22).toNat < 2 ^ 64 := by lia
      have hp_eq : ((swPow10Int (e + 22).toNat).toNat : ℝ) = (10 : ℝ) ^ (e + 22).toNat := by
        have hpos := swPow10Int_pos hlt
        have hr := swPow10Int_real hlt
        have hnat : ((swPow10Int (e + 22).toNat).toNat : ℤ) = swPow10Int (e + 22).toNat :=
          Int.toNat_of_nonneg hpos.le
        exact_mod_cast (by rw [← hr, ← hnat]; simp : (((swPow10Int (e + 22).toNat).toNat : ℤ) : ℝ) = (10 : ℝ) ^ (e + 22).toNat)
      have hm_eq : (m.toNat : ℝ) = (m : ℝ) := by
        have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
        exact_mod_cast this
      rw [Nat.cast_mul, hm_eq, hp_eq, ← zpow_natCast, Int.toNat_of_nonneg h0]
    · have h0b : bleInt 0 (e + 22) = false := by simp [bleInt_eq, h0]
      simp only [h0b]
      have hlt : (-(e + 22)).toNat < 2 ^ 64 := by lia
      set d := (swPow10Int (-(e + 22)).toNat).toNat
      have hd_pos : 0 < d := by
        have hpos := swPow10Int_pos hlt; dsimp [d]; lia
      have hd_eq : (d : ℝ) = (10 : ℝ) ^ (-(e + 22)).toNat := by
        have hpos := swPow10Int_pos hlt
        have hr := swPow10Int_real hlt
        have hnat : (d : ℤ) = swPow10Int (-(e + 22)).toNat := Int.toNat_of_nonneg hpos.le
        exact_mod_cast (by rw [← hr, ← hnat] : ((d : ℤ) : ℝ) = (10 : ℝ) ^ (-(e + 22)).toNat)
      have hm_eq : (m.toNat : ℝ) = (m : ℝ) := by
        have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
        exact_mod_cast this
      have hdiv : ((m.toNat / d : ℕ) : ℝ) ≤ (m.toNat : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
        exact_mod_cast Nat.div_mul_le_self m.toNat d
      refine hdiv.trans ?_
      rw [hm_eq, hd_eq, ← zpow_natCast, Int.toNat_of_nonneg (by lia), zpow_neg, div_eq_mul_inv, inv_inv]
  rw [div_le_iff₀ SW22_NAT_pos]
  refine hshift_le.trans ?_
  rw [SW22_NAT_eq, ← zpow_natCast, show (e + 22 : ℤ) = e + (22 : ℕ) by lia, zpow_add₀ h10.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm_le (zpow_pos h10 _).le

private lemma expPosHi22_sound {num den : ℕ} (hden : 0 < den)
    (hsmall : 16 * num ≤ den * 2 ^ 64)
    (he : -100 ≤ (expPosHi20 num den).2 ∧ (expPosHi20 num den).2 ≤ 100) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (expPosHi22 num den : ℝ) / (SW22_NAT : ℝ) := by
  unfold expPosHi22
  have hhi := expPosHi20_sound hden hsmall
  generalize expPosHi20 num den = p at hhi he ⊢
  rcases p with ⟨m, e⟩
  rcases hhi with ⟨hm_pos, hm_ge⟩
  have hnb : bleInt m 0 = false := by simp [bleInt_eq]; lia
  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hshift_ge : (m : ℝ) * (10 : ℝ) ^ (e + 22) ≤
      ((if bleInt 0 (e + 22) then m.toNat * (swPow10Int (e + 22).toNat).toNat
      else (m.toNat + (swPow10Int (-(e + 22)).toNat).toNat - 1) / (swPow10Int (-(e + 22)).toNat).toNat : ℕ) : ℝ) := by
    by_cases h0 : 0 ≤ e + 22
    · have h0b : bleInt 0 (e + 22) = true := by simp [bleInt_eq, h0]
      simp only [h0b, ↓reduceIte]
      have hlt : (e + 22).toNat < 2 ^ 64 := by lia
      have hp_eq : ((swPow10Int (e + 22).toNat).toNat : ℝ) = (10 : ℝ) ^ (e + 22).toNat := by
        have hpos := swPow10Int_pos hlt
        have hr := swPow10Int_real hlt
        have hnat : ((swPow10Int (e + 22).toNat).toNat : ℤ) = swPow10Int (e + 22).toNat :=
          Int.toNat_of_nonneg hpos.le
        exact_mod_cast (by rw [← hr, ← hnat]; simp : (((swPow10Int (e + 22).toNat).toNat : ℤ) : ℝ) = (10 : ℝ) ^ (e + 22).toNat)
      have hm_eq : (m.toNat : ℝ) = (m : ℝ) := by
        have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
        exact_mod_cast this
      rw [Nat.cast_mul, hm_eq, hp_eq, ← zpow_natCast, Int.toNat_of_nonneg h0]
    · have h0b : bleInt 0 (e + 22) = false := by simp [bleInt_eq, h0]
      simp only [h0b]
      have hlt : (-(e + 22)).toNat < 2 ^ 64 := by lia
      set d := (swPow10Int (-(e + 22)).toNat).toNat
      have hd_pos : 0 < d := by
        have hpos := swPow10Int_pos hlt; dsimp [d]; lia
      have hd_eq : (d : ℝ) = (10 : ℝ) ^ (-(e + 22)).toNat := by
        have hpos := swPow10Int_pos hlt
        have hr := swPow10Int_real hlt
        have hnat : (d : ℤ) = swPow10Int (-(e + 22)).toNat := Int.toNat_of_nonneg hpos.le
        exact_mod_cast (by rw [← hr, ← hnat] : ((d : ℤ) : ℝ) = (10 : ℝ) ^ (-(e + 22)).toNat)
      have hm_eq : (m.toNat : ℝ) = (m : ℝ) := by
        have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
        exact_mod_cast this
      have hcd : (m.toNat : ℝ) / (d : ℝ) ≤ (((m.toNat + d - 1) / d : ℕ) : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
        have h1 := Nat.div_add_mod (m.toNat + d - 1) d
        have h2 := Nat.mod_lt (m.toNat + d - 1) hd_pos
        rw [Nat.mul_comm] at h1
        exact_mod_cast (show m.toNat ≤ ((m.toNat + d - 1) / d) * d by lia)
      refine le_trans ?_ hcd
      rw [hm_eq, hd_eq, ← zpow_natCast, Int.toNat_of_nonneg (by lia), zpow_neg, div_eq_mul_inv, inv_inv]
  rw [le_div_iff₀ SW22_NAT_pos]
  refine le_trans ?_ hshift_ge
  rw [SW22_NAT_eq, ← zpow_natCast, show (e + 22 : ℤ) = e + (22 : ℕ) by lia, zpow_add₀ h10.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm_ge (zpow_pos h10 _).le

private lemma E128_LO22_le : (E128_LO22 : ℝ) / (SW22_NAT : ℝ) ≤ Real.exp (1 / 128 : ℝ) := by
  have he : -100 ≤ (swExpPosLo20 1 128).2 ∧ (swExpPosLo20 1 128).2 ≤ 100 := by decide
  simpa [E128_LO22] using expPosLo22_sound (num := 1) (den := 128) (by norm_num) he

private lemma E128_HI22_ge : Real.exp (1 / 128 : ℝ) ≤ (E128_HI22 : ℝ) / (SW22_NAT : ℝ) := by
  have he : -100 ≤ (expPosHi20 1 128).2 ∧ (expPosHi20 1 128).2 ≤ 100 := by decide
  simpa [E128_HI22] using expPosHi22_sound (num := 1) (den := 128) (by norm_num) (by decide) he

private lemma checkEps128Step_sound :
    ∀ (n k lo hi : ℕ),
      (lo : ℝ) / (SW22_NAT : ℝ) ≤ Real.exp ((k : ℝ) / 128) →
      Real.exp ((k : ℝ) / 128) ≤ (hi : ℝ) / (SW22_NAT : ℝ) →
      checkEps128Step E128_LO22 E128_HI22 n k lo hi = true →
      ∀ j < n, eps128Val (k + j) = Nat.floor (Real.exp (((k + j : ℕ) : ℝ) / 128))
  | 0, _, _, _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, k, lo, hi, hlo, hhi, hchk, j, hj => by
    unfold checkEps128Step at hchk
    by_cases heq : (lo / SW22_NAT == eps128Val k && hi / SW22_NAT == eps128Val k) = true
    · simp only [heq, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨hlo_q, hhi_q⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        have hS_pos : 0 < SW22_NAT := by unfold SW22_NAT; decide
        have h1 : (eps128Val k : ℝ) ≤ (lo : ℝ) / (SW22_NAT : ℝ) := by
          rw [← hlo_q, le_div_iff₀ SW22_NAT_pos]
          exact_mod_cast Nat.div_mul_le_self lo SW22_NAT
        have h2 : (hi : ℝ) / (SW22_NAT : ℝ) < (eps128Val k : ℝ) + 1 := by
          rw [← hhi_q, div_lt_iff₀ SW22_NAT_pos]
          have hd := Nat.div_add_mod hi SW22_NAT
          have hm := Nat.mod_lt hi hS_pos
          have hlt : hi < (hi / SW22_NAT + 1) * SW22_NAT := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (hi / SW22_NAT)]; lia
          exact_mod_cast hlt
        exact (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨h1.trans hlo, hhi.trans_lt h2⟩ |>.symm
      | succ j' =>
        have hS_pos : 0 < SW22_NAT := by unfold SW22_NAT; decide
        have hlo' : (((lo * E128_LO22) / SW22_NAT : ℕ) : ℝ) / (SW22_NAT : ℝ) ≤
            Real.exp (((k + 1 : ℕ) : ℝ) / 128) := by
          have hd : (((lo * E128_LO22) / SW22_NAT : ℕ) : ℝ) ≤
              ((lo * E128_LO22 : ℕ) : ℝ) / (SW22_NAT : ℝ) := by
            rw [le_div_iff₀ SW22_NAT_pos]
            exact_mod_cast Nat.div_mul_le_self (lo * E128_LO22) SW22_NAT
          have hmul : ((lo : ℝ) / (SW22_NAT : ℝ)) * ((E128_LO22 : ℝ) / (SW22_NAT : ℝ)) ≤
              Real.exp ((k : ℝ) / 128) * Real.exp (1 / 128 : ℝ) :=
            mul_le_mul hlo E128_LO22_le (by positivity) (Real.exp_pos _).le
          rw [← Real.exp_add] at hmul
          have harg : (k : ℝ) / 128 + 1 / 128 = ((k + 1 : ℕ) : ℝ) / 128 := by push_cast; ring
          rw [harg] at hmul
          calc (((lo * E128_LO22) / SW22_NAT : ℕ) : ℝ) / (SW22_NAT : ℝ)
              ≤ (((lo * E128_LO22 : ℕ) : ℝ) / (SW22_NAT : ℝ)) / (SW22_NAT : ℝ) :=
                div_le_div_of_nonneg_right hd SW22_NAT_pos.le
            _ = ((lo : ℝ) / (SW22_NAT : ℝ)) * ((E128_LO22 : ℝ) / (SW22_NAT : ℝ)) := by
                push_cast; ring
            _ ≤ Real.exp (((k + 1 : ℕ) : ℝ) / 128) := hmul
        have hhi' : Real.exp (((k + 1 : ℕ) : ℝ) / 128) ≤
            ((((hi * E128_HI22 + SW22_NAT - 1) / SW22_NAT : ℕ) : ℝ) / (SW22_NAT : ℝ)) := by
          have hcd : ((hi * E128_HI22 : ℕ) : ℝ) / (SW22_NAT : ℝ) ≤
              (((hi * E128_HI22 + SW22_NAT - 1) / SW22_NAT : ℕ) : ℝ) := by
            rw [div_le_iff₀ SW22_NAT_pos]
            have hgen : ∀ a b : ℕ, 0 < b → a ≤ ((a + b - 1) / b) * b := fun a b hb => by
              have h1 := Nat.div_add_mod (a + b - 1) b
              have h2 := Nat.mod_lt (a + b - 1) hb
              rw [Nat.mul_comm] at h1; lia
            exact_mod_cast hgen (hi * E128_HI22) SW22_NAT hS_pos
          have hmul : Real.exp ((k : ℝ) / 128) * Real.exp (1 / 128 : ℝ) ≤
              ((hi : ℝ) / (SW22_NAT : ℝ)) * ((E128_HI22 : ℝ) / (SW22_NAT : ℝ)) :=
            mul_le_mul hhi E128_HI22_ge (Real.exp_pos _).le (by positivity)
          rw [← Real.exp_add] at hmul
          have harg : (k : ℝ) / 128 + 1 / 128 = ((k + 1 : ℕ) : ℝ) / 128 := by push_cast; ring
          rw [harg] at hmul
          refine hmul.trans ?_
          rw [show ((hi : ℝ) / (SW22_NAT : ℝ)) * ((E128_HI22 : ℝ) / (SW22_NAT : ℝ)) =
              (((hi * E128_HI22 : ℕ) : ℝ) / (SW22_NAT : ℝ)) / (SW22_NAT : ℝ) by push_cast; ring]
          exact div_le_div_of_nonneg_right hcd SW22_NAT_pos.le
        have ih := checkEps128Step_sound n (k + 1) _ _ hlo' hhi' hchk j' (by lia)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih
    · simp [heq] at hchk

private theorem exp20_oct_ok_4 : (let e1 := (swExpPosLo20 4 1).2; let e2 := (expPosHi20 4 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_5 : (let e1 := (swExpPosLo20 5 1).2; let e2 := (expPosHi20 5 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_6 : (let e1 := (swExpPosLo20 6 1).2; let e2 := (expPosHi20 6 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_7 : (let e1 := (swExpPosLo20 7 1).2; let e2 := (expPosHi20 7 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_8 : (let e1 := (swExpPosLo20 8 1).2; let e2 := (expPosHi20 8 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_9 : (let e1 := (swExpPosLo20 9 1).2; let e2 := (expPosHi20 9 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_10 : (let e1 := (swExpPosLo20 10 1).2; let e2 := (expPosHi20 10 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_11 : (let e1 := (swExpPosLo20 11 1).2; let e2 := (expPosHi20 11 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_12 : (let e1 := (swExpPosLo20 12 1).2; let e2 := (expPosHi20 12 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_13 : (let e1 := (swExpPosLo20 13 1).2; let e2 := (expPosHi20 13 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_14 : (let e1 := (swExpPosLo20 14 1).2; let e2 := (expPosHi20 14 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_15 : (let e1 := (swExpPosLo20 15 1).2; let e2 := (expPosHi20 15 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_16 : (let e1 := (swExpPosLo20 16 1).2; let e2 := (expPosHi20 16 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_17 : (let e1 := (swExpPosLo20 17 1).2; let e2 := (expPosHi20 17 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_oct_ok_18 : (let e1 := (swExpPosLo20 18 1).2; let e2 := (expPosHi20 18 1).2; bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by decide +kernel
private theorem exp20_octaves_e_bound (i : ℕ) (hi : i < 15) :
    (let m := 4 + i
     let e1 := (swExpPosLo20 m 1).2
     let e2 := (expPosHi20 m 1).2
     bleInt (-100) e1 && bleInt e1 100 && bleInt (-100) e2 && bleInt e2 100) = true := by
  interval_cases i
  · exact exp20_oct_ok_4
  · exact exp20_oct_ok_5
  · exact exp20_oct_ok_6
  · exact exp20_oct_ok_7
  · exact exp20_oct_ok_8
  · exact exp20_oct_ok_9
  · exact exp20_oct_ok_10
  · exact exp20_oct_ok_11
  · exact exp20_oct_ok_12
  · exact exp20_oct_ok_13
  · exact exp20_oct_ok_14
  · exact exp20_oct_ok_15
  · exact exp20_oct_ok_16
  · exact exp20_oct_ok_17
  · exact exp20_oct_ok_18

theorem eps128Val_eq_floor_exp {k : ℕ} (h1 : 512 ≤ k) (h2 : k ≤ 2432) :
    eps128Val k = Nat.floor (Real.exp ((k : ℝ) / 128)) := by
  set i := min 14 ((k - 512) / 128)
  have hi : i < 15 := by dsimp [i]; lia
  have hmem : i ∈ List.range 15 := List.mem_range.mpr hi
  have hoct : checkEps128Octave (4 + i) = true :=
    List.all_eq_true.mp eps128_step_all_ok i hmem
  have he := exp20_octaves_e_bound i hi
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at he
  set m := 4 + i
  have hm_lo := expPosLo22_sound (num := m) (den := 1) one_pos ⟨he.1.1.1, he.1.1.2⟩
  have hm_hi := expPosHi22_sound (num := m) (den := 1) one_pos (by dsimp [m]; lia) ⟨he.1.2, he.2⟩
  have hm_arg : ((m : ℝ) / (1 : ℕ)) = ((128 * m : ℕ) : ℝ) / 128 := by push_cast; ring
  rw [hm_arg] at hm_lo hm_hi
  set j := k - 128 * m
  have hj_lt : j < 129 := by dsimp [j, m, i]; lia
  have hkj : 128 * m + j = k := by dsimp [j, m, i]; lia
  have hs := checkEps128Step_sound 129 (128 * m) _ _ hm_lo hm_hi hoct j hj_lt
  simpa [hkj] using hs

/-! ## 2. Exact Bit-Scanner Soundness (`evalExactInv18Seg_valid`) -/

private lemma scanExactInv18Word_valid :
    ∀ (n L0 w : ℕ) (acc : ℤ),
      1 ≤ L0 →
      (∑ j ∈ (Finset.range n).filter (fun j => w.testBit j),
        (1 : ℝ) / ((2 * (L0 + j) + 1 : ℕ) : ℝ)) + (acc : ℝ) / (SW18 : ℝ) ≤
        (scanExactInv18Word (2 * L0 + 1) n w acc : ℝ) / (SW18 : ℝ)
  | 0, _, _, _, _ => by simp [scanExactInv18Word]
  | n + 1, L0, w, acc, hL0 => by
    unfold scanExactInv18Word
    by_cases hw : w = 0
    · subst hw
      simp
    · have hwb : (w == 0) = false := beq_false_of_ne hw
      simp only [hwb, Bool.false_eq_true, ↓reduceIte]
      have hih := scanExactInv18Word_valid n (L0 + 1) (w >>> 1)
        (if (w &&& 1) == 1 then acc + ceilDiv SW18 ((2 * L0 + 1 : ℕ) : ℤ) else acc) (by lia)
      have hbase : 2 * L0 + 1 + 2 = 2 * (L0 + 1) + 1 := by lia
      rw [hbase]
      -- Split `range (n + 1)` into `0` and `j + 1` for `j ∈ range n`
      have hsplit : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => w.testBit j),
            (1 : ℝ) / ((2 * (L0 + j) + 1 : ℕ) : ℝ)) =
          (if w.testBit 0 then (1 : ℝ) / ((2 * L0 + 1 : ℕ) : ℝ) else 0) +
          (∑ j ∈ (Finset.range n).filter (fun j => (w >>> 1).testBit j),
            (1 : ℝ) / ((2 * (L0 + 1 + j) + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_filter, Finset.sum_range_succ', Finset.sum_filter, add_comm]
        refine congrArg₂ (· + ·) (by simp) ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.testBit_shiftRight, Nat.add_comm 1 j, show L0 + (j + 1) = L0 + 1 + j by lia]
      rw [hsplit]
      have hbit0 : ((w &&& 1) == 1) = w.testBit 0 := by
        rw [Nat.and_one_is_mod, Nat.testBit_zero]
        cases Nat.mod_two_eq_zero_or_one w with
        | inl h => simp [h]
        | inr h => simp [h]
      rw [hbit0] at hih ⊢
      by_cases hb : w.testBit 0 = true
      · simp only [hb, ↓reduceIte] at hih ⊢
        have hp_pos : (0 : ℤ) < (2 * L0 + 1 : ℕ) := by lia
        have hcd := le_ceilDiv_real SW18 hp_pos
        have hinv : (1 : ℝ) / ((2 * L0 + 1 : ℕ) : ℝ) ≤
            (ceilDiv SW18 ((2 * L0 + 1 : ℕ) : ℤ) : ℝ) / (SW18 : ℝ) := by
          have hpR : (0 : ℝ) < ((2 * L0 + 1 : ℕ) : ℝ) := by exact_mod_cast hp_pos
          rw [div_le_div_iff₀ hpR SW18_real_pos, one_mul]
          have hcd' : (SW18 : ℝ) / ((2 * L0 + 1 : ℕ) : ℝ) ≤ (ceilDiv SW18 ((2 * L0 + 1 : ℕ) : ℤ) : ℝ) := by
            simpa using hcd
          exact (div_le_iff₀ hpR).mp hcd'
        push_cast at hinv hih ⊢; rw [add_div] at hih
        linarith only [hinv, hih]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hih ⊢
        exact hih

private lemma scanExactInv18Words_valid :
    ∀ (nW L0 pm : ℕ) (acc : ℤ),
      1 ≤ L0 →
      (∑ j ∈ (Finset.range (nW * 64)).filter (fun j => pm.testBit j),
        (1 : ℝ) / ((2 * (L0 + j) + 1 : ℕ) : ℝ)) + (acc : ℝ) / (SW18 : ℝ) ≤
        (scanExactInv18Words (2 * L0 + 1) nW pm acc : ℝ) / (SW18 : ℝ)
  | 0, _, _, _, _ => by simp [scanExactInv18Words]
  | nW + 1, L0, pm, acc, hL0 => by
    unfold scanExactInv18Words
    by_cases hpm : pm = 0
    · subst hpm
      simp
    · have hpmb : (pm == 0) = false := beq_false_of_ne hpm
      simp only [hpmb, Bool.false_eq_true, ↓reduceIte]
      set w := pm &&& MASK64
      have hbase : 2 * L0 + 1 + 128 = 2 * (L0 + 64) + 1 := by lia
      rw [hbase]
      have hsplit : (∑ j ∈ (Finset.range ((nW + 1) * 64)).filter (fun j => pm.testBit j),
            (1 : ℝ) / ((2 * (L0 + j) + 1 : ℕ) : ℝ)) =
          (∑ j ∈ (Finset.range 64).filter (fun j => w.testBit j),
            (1 : ℝ) / ((2 * (L0 + j) + 1 : ℕ) : ℝ)) +
          (∑ j ∈ (Finset.range (nW * 64)).filter (fun j => (pm >>> 64).testBit j),
            (1 : ℝ) / ((2 * (L0 + 64 + j) + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
        have hr : (nW + 1) * 64 = 64 + nW * 64 := by lia
        rw [hr, Finset.sum_range_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj64 : j < 64 := Finset.mem_range.mp hj
          have hwbit : w.testBit j = pm.testBit j := by
            dsimp [w]; rw [Nat.testBit_and]
            have hm : MASK64.testBit j = true := by
              have hM : MASK64 = 2 ^ 64 - 1 := by rfl
              rw [hM, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj64
            simp [hm]
          rw [hwbit]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.testBit_shiftRight, Nat.add_assoc]
      rw [hsplit]
      set acc' := if w == 0 then acc else scanExactInv18Word (2 * L0 + 1) 64 w acc
      have hword : (∑ j ∈ (Finset.range 64).filter (fun j => w.testBit j),
            (1 : ℝ) / ((2 * (L0 + j) + 1 : ℕ) : ℝ)) + (acc : ℝ) / (SW18 : ℝ) ≤
          (acc' : ℝ) / (SW18 : ℝ) := by
        dsimp [acc']
        by_cases hw0 : w = 0
        · rw [hw0]; simp
        · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte]
          exact scanExactInv18Word_valid 64 L0 w acc hL0
      have hih := scanExactInv18Words_valid nW (L0 + 64) (pm >>> 64) acc' (by lia)
      linarith only [hword, hih]

theorem evalExactInv18Seg_valid {L0 W : ℕ}
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) ≤
      (evalExactInv18Seg L0 W : ℝ) / (SW18 : ℝ) := by
  unfold evalExactInv18Seg
  by_cases hW : W = 0
  · subst hW
    have hemp : oddPrimesIdx L0 L0 = ∅ := by unfold oddPrimesIdx; simp
    simp [hemp]
  · simp only [beq_false_of_ne hW, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hpm_lt, hpm_bit⟩ := segPrimeMask_spec hL0 hhi
    set nW := (W + 63) / 64
    have hW_le : W ≤ nW * 64 := by
      dsimp [nW]
      have h1 := Nat.div_add_mod (W + 63) 64
      have h2 := Nat.mod_lt (W + 63) (show 0 < 64 by norm_num)
      rw [Nat.mul_comm] at h1; lia
    have hscan := scanExactInv18Words_valid nW L0 (segPrimeMask L0 W) 0 hL0
    simp only [Int.cast_zero, zero_div, add_zero] at hscan
    refine le_trans ?_ hscan
    have heq : ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) =
        ∑ j ∈ (Finset.range (nW * 64)).filter (fun j => (segPrimeMask L0 W).testBit j),
          (1 : ℝ) / ((2 * (L0 + j) + 1 : ℕ) : ℝ) := by
      refine Finset.sum_nbij (fun i => i - L0) ?_ ?_ ?_ ?_
      · intro i hi
        have hm := Finset.mem_filter.mp hi
        have hI := Finset.mem_Ico.mp hm.1
        have hltW : i - L0 < W := by lia
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), ?_⟩
        rw [hpm_bit (i - L0) hltW, show L0 + (i - L0) = i by lia]
        exact decide_eq_true hm.2
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi₁).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi₂).1).1
        lia
      · intro j hj
        have hfm := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
        have hjlt : j < W := by
          by_contra hge
          have hbit_f : (segPrimeMask L0 W).testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hpm_lt (Nat.pow_le_pow_right (by norm_num) (by lia)))
          rw [hbit_f] at hfm; exact Bool.false_ne_true hfm.2
        have hpr : (2 * (L0 + j) + 1).Prime := by
          have hb := hfm.2; rw [hpm_bit j hjlt] at hb; exact of_decide_eq_true hb
        exact ⟨L0 + j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by lia, by lia⟩, hpr⟩), by lia⟩
      · intro i hi
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
        rw [show L0 + (i - L0) = i by lia]
    rw [heq]

/-! ## 3. Quad-Sieve Multi-Segment Soundness (`runQuadMassHi28`) & `inv128Val_valid` -/

private lemma runQuadMassHi28_valid_aux {ch segW : ℕ}
    (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512) (hsw : 0 < segW) :
    ∀ (f L L1 : ℕ) (acc : ℤ),
      1 ≤ L → L ≤ L1 → 2 * L1 ≤ 13368 * 13368 → L1 ≤ L + f * segW →
      ∑ i ∈ oddPrimesIdx L L1, (1 : ℝ) / ((2 * i : ℕ) : ℝ) + (acc : ℝ) / (SW28 : ℝ) ≤
        (runQuadMassHi28 ch segW f L L1 acc : ℝ) / (SW28 : ℝ)
  | 0, L, L1, acc, _, hLL1, _, hfuel => by
    have heq : L = L1 := by lia
    subst heq
    have hemp : oddPrimesIdx L L = ∅ := by unfold oddPrimesIdx; simp
    simp [runQuadMassHi28, hemp]
  | f + 1, L, L1, acc, hL, hLL1, hhi, hfuel => by
    unfold runQuadMassHi28
    by_cases hle : L1 ≤ L
    · simp only [hle, ↓reduceIte]
      have hemp : oddPrimesIdx L L1 = ∅ := by
        unfold oddPrimesIdx; rw [Finset.Ico_eq_empty (by lia), Finset.filter_empty]
      simp [hemp]
    · simp only [hle, ↓reduceIte]
      set W := min segW (L1 - L)
      have hseg := evalQuadMassHi28Seg_valid (W := W) hch hL (by dsimp [W]; lia)
      have hfuel' : L1 ≤ (L + W) + f * segW := by
        dsimp [W]
        by_cases hm : segW ≤ L1 - L
        · rw [Nat.min_eq_left hm]; nlinarith
        · rw [Nat.min_eq_right (by lia)]; lia
      have hih := runQuadMassHi28_valid_aux hch hsw f (L + W) L1 (acc + evalQuadMassHi28Seg ch L W)
        (by lia) (by dsimp [W]; lia) hhi hfuel'
      have hunion : oddPrimesIdx L L1 = oddPrimesIdx L (L + W) ∪ oddPrimesIdx (L + W) L1 := by
        ext i; simp only [oddPrimesIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hlt : i < L + W
          · exact Or.inl ⟨⟨h1, hlt⟩, hp⟩
          · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · have hWle : W ≤ L1 - L := Nat.min_le_right _ _; exact ⟨⟨h1, by lia⟩, hp⟩
          · exact ⟨⟨by lia, h2⟩, hp⟩
      have hdisj : Disjoint (oddPrimesIdx L (L + W)) (oddPrimesIdx (L + W) L1) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have a := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
        lia
      rw [hunion, Finset.sum_union hdisj]
      push_cast at hseg hih ⊢
      rw [add_div] at hih
      linarith only [hseg, hih]

private lemma sum_swBinPrimes_128_eq_oddPrimesIdx {k A B : ℕ}
    (hk1 : ¬ k ≤ 1)
    (hA : A = Nat.floor (Real.exp (((k - 1 : ℕ) : ℝ) / 128)))
    (hB : B = Nat.floor (Real.exp ((k : ℝ) / 128)))
    (hA3 : 3 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ swBinPrimes 128 k, (1 : ℝ) / (p : ℝ) =
      ∑ i ∈ oddPrimesIdx ((A + 1) / 2) ((B + 1) / 2), (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := by
  refine Finset.sum_nbij (fun p => (p - 1) / 2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, hk1, ↓reduceIte] at hp
    rcases hp with ⟨hhi, hpr, hp3, hlo⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | hodd
      · lia
      · exact hodd
    have h1 : A < p := by
      rw [hA]; exact (Nat.floor_lt (Real.exp_pos _).le).mpr (by simpa using hlo)
    have h2 : p ≤ B := by rw [hB]; simpa using hhi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by lia, by lia⟩, ?_⟩
    rwa [show 2 * ((p - 1) / 2) + 1 = p by lia]
  · intro p₁ hp₁ p₂ hp₂ h
    have hp1 := Finset.mem_filter.mp hp₁
    have hp2 := Finset.mem_filter.mp hp₂
    have ho1 : p₁ % 2 = 1 := by
      rcases hp1.2.1.eq_two_or_odd with h2 | ho
      · have := hp1.2.2.1; lia
      · exact ho
    have ho2 : p₂ % 2 = 1 := by
      rcases hp2.2.1.eq_two_or_odd with h2 | ho
      · have := hp2.2.2.1; lia
      · exact ho
    lia
  · intro i hi
    have hm := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    have hI := Finset.mem_Ico.mp hm.1
    set p := 2 * i + 1
    have hpA : A < p := by dsimp [p]; lia
    have hpB : p ≤ B := by dsimp [p]; lia
    have hp3 : 3 ≤ p := by lia
    have hp_mem : p ∈ swBinPrimes 128 k := by
      simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, hk1, ↓reduceIte]
      refine ⟨by simpa [← hB] using hpB, hm.2, hp3, ?_⟩
      have hfl : Nat.floor (Real.exp (((k - 1 : ℕ) : ℝ) / 128)) < p := by rwa [← hA]
      simpa using (Nat.floor_lt (Real.exp_pos _).le).mp hfl
    exact ⟨p, Finset.mem_coe.mpr hp_mem, by dsimp [p]; lia⟩
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have ho : p % 2 = 1 := by
      rcases hp'.2.1.eq_two_or_odd with h2 | ho
      · have := hp'.2.2.1; lia
      · exact ho
    rw [show 2 * ((p - 1) / 2) + 1 = p by lia]

/-- **Master Soundness of `inv128Val` (`513 ≤ k ≤ 2432`)**:
    Every `1/128`-bin `k ∈ [513, 2432]` (`[4, 19]`) satisfies
    `∑ p ∈ swBinPrimes 128 k, 1 / p ≤ inv128Val k / SW18` unconditionally! -/
theorem inv128Val_valid {k : ℕ} (h1 : 513 ≤ k) (h2 : k ≤ 2432) :
    ∑ p ∈ swBinPrimes 128 k, (1 : ℝ) / (p : ℝ) ≤ (inv128Val k : ℝ) / (SW18 : ℝ) := by
  rw [← inv128Val_eq h1 h2]
  set A := eps128Val (k - 1)
  set B := eps128Val k
  have hA_eq : A = Nat.floor (Real.exp (((k - 1 : ℕ) : ℝ) / 128)) := eps128Val_eq_floor_exp (by lia) (by lia)
  have hB_eq : B = Nat.floor (Real.exp ((k : ℝ) / 128)) := eps128Val_eq_floor_exp (by lia) h2
  have hA3 : 3 ≤ A := by
    rw [hA_eq]
    refine Nat.le_floor ?_
    have h4 : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / 128 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (show 4 * 128 ≤ k - 1 by lia)
    have h3e : (3 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h3e.trans (Real.exp_le_exp.mpr h4)
  have hAB : A ≤ B := by
    rw [hA_eq, hB_eq]
    exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by norm_num)))
  have hB_le : B ≤ 178482300 := by
    have h2432 : eps128Val 2432 = 178482300 := by decide +kernel
    have h2432_fl := eps128Val_eq_floor_exp (k := 2432) (by norm_num) le_rfl
    rw [h2432] at h2432_fl
    rw [hB_eq, h2432_fl]
    exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)))
  rw [sum_swBinPrimes_128_eq_oddPrimesIdx (by lia) hA_eq hB_eq hA3 hAB]
  unfold certInv128FromL
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0 : 1 ≤ L0 := by dsimp [L0]; lia
  have hhi : 2 * L1 ≤ 13368 * 13368 := by dsimp [L1]; lia
  by_cases hle : L1 ≤ L0
  · simp only [hle, ↓reduceIte, Int.cast_zero, zero_div]
    have hemp : oddPrimesIdx L0 L1 = ∅ := by
      unfold oddPrimesIdx; rw [Finset.Ico_eq_empty (by lia), Finset.filter_empty]
    simp [hemp]
  · simp only [hle, ↓reduceIte]
    by_cases hk : k ≤ 1536
    · simp only [hk, ↓reduceIte]
      have h := evalExactInv18Seg_valid (L0 := L0) (W := L1 - L0) hL0 (by lia)
      rwa [show L0 + (L1 - L0) = L1 by lia] at h
    · simp only [hk, ↓reduceIte]
      set ch := chInv128ForBin k
      set sw := segWInv128ForCh ch
      have hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512 := by
        dsimp [ch, chInv128ForBin]; split_ifs <;> simp
      have hsw : 0 < sw := by
        dsimp [sw, segWInv128ForCh]; split_ifs <;> norm_num
      have hfuel : L1 ≤ L0 + ((L1 - L0) / sw + 2) * sw := by
        have h1 := Nat.div_add_mod (L1 - L0) sw
        have h2 := Nat.mod_lt (L1 - L0) hsw
        have h3 := Nat.add_mul ((L1 - L0) / sw) 2 sw
        rw [Nat.mul_comm] at h1; lia
      have hrun := runQuadMassHi28_valid_aux hch hsw ((L1 - L0) / sw + 2) L0 L1 0 hL0 (by lia) hhi hfuel
      simp only [Int.cast_zero, zero_div, add_zero] at hrun
      have h1p : ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) ≤
          ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * i : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi1 : 1 ≤ i := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1; lia
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 2 * i by lia)) (by exact_mod_cast (show 2 * i ≤ 2 * i + 1 by lia))
      have hcd := le_ceilDiv_real (runQuadMassHi28 ch sw ((L1 - L0) / sw + 2) L0 L1 0) SCALE_pos
      have hS28 : (SW28 : ℝ) = (SCALE : ℝ) * (SW18 : ℝ) := by exact_mod_cast SW28_eq_SCALE_mul_SW18
      calc ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ)
          ≤ ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * i : ℕ) : ℝ) := h1p
        _ ≤ (runQuadMassHi28 ch sw ((L1 - L0) / sw + 2) L0 L1 0 : ℝ) / (SW28 : ℝ) := hrun
        _ = ((runQuadMassHi28 ch sw ((L1 - L0) / sw + 2) L0 L1 0 : ℝ) / (SCALE : ℝ)) / (SW18 : ℝ) := by
            rw [hS28, div_div]
        _ ≤ (ceilDiv (runQuadMassHi28 ch sw ((L1 - L0) / sw + 2) L0 L1 0) SCALE : ℝ) / (SW18 : ℝ) :=
            div_le_div_of_nonneg_right hcd SW18_real_pos.le

/-- Coarse grid soundness (`fsi ∣ 128`, `4 * fsi < k ≤ 19 * fsi`):
    `∑ p ∈ swBinPrimes fsi k, 1 / p ≤ sumInv128Group inv128Val ((k - 1) * step + 1) step 0 / SW18`. -/
theorem sumInv128Group_valid {fsi k : ℕ} (hfsi : 0 < fsi) (hdiv : fsi ∣ 128)
    (hlo : 4 * fsi < k) (hhi : k ≤ 19 * fsi) :
    let step := 128 / fsi
    ∑ p ∈ swBinPrimes fsi k, (1 : ℝ) / (p : ℝ) ≤
      (sumInv128Group inv128Val ((k - 1) * step + 1) step 0 : ℝ) / (SW18 : ℝ) := by
  intro step
  have hst : fsi * step = 128 := Nat.mul_div_cancel' hdiv
  have haux : ∀ (n base : ℕ) (acc : ℤ),
      513 ≤ base → base + n ≤ 2433 →
      (∑ j ∈ Finset.Ico base (base + n), ∑ p ∈ swBinPrimes 128 j, (1 : ℝ) / (p : ℝ)) +
        (acc : ℝ) / (SW18 : ℝ) ≤
        (sumInv128Group inv128Val base n acc : ℝ) / (SW18 : ℝ) := by
    intro n
    induction n with
    | zero => intro base acc _ _; simp [sumInv128Group]
    | succ n ih =>
      intro base acc hb1 hb2
      unfold sumInv128Group
      have h1 := inv128Val_valid hb1 (by lia)
      have h2 := ih (base + 1) (acc + inv128Val base) (by lia) (by lia)
      have hIco : Finset.Ico base (base + (n + 1)) = insert base (Finset.Ico (base + 1) (base + 1 + n)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
      rw [hIco, Finset.sum_insert (by simp)]
      push_cast at h2; rw [add_div] at h2
      linarith only [h1, h2]
  have hstep_pos : 0 < step := by nlinarith
  have hk_gt1 : ¬ k ≤ 1 := by nlinarith
  have hpart : swBinPrimes fsi k =
      (Finset.Ico ((k - 1) * step + 1) ((k - 1) * step + 1 + step)).biUnion (swBinPrimes 128) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Ico, swBinPrimes, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff, hk_gt1, ↓reduceIte]
    constructor
    · rintro ⟨h2, hpr, hp3, h1⟩
      have hlo_eq : (((k - 1 : ℕ) : ℝ) / (fsi : ℝ)) = ((((k - 1) * step : ℕ) : ℝ) / 128) := by
        have h128 : (128 : ℝ) = (fsi : ℝ) * (step : ℝ) := by exact_mod_cast hst.symm
        rw [h128]; push_cast; field_simp [Nat.cast_ne_zero.mpr hfsi.ne']
      have hhi_eq : ((k : ℝ) / (fsi : ℝ)) = ((((k - 1) * step + step : ℕ) : ℝ) / 128) := by
        have h128 : (128 : ℝ) = (fsi : ℝ) * (step : ℝ) := by exact_mod_cast hst.symm
        have hk1 : (k - 1) * step + step = k * step := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by lia)]
        rw [hk1, h128]; push_cast; field_simp [Nat.cast_ne_zero.mpr hfsi.ne']
      rw [hlo_eq] at h1; rw [hhi_eq] at h2
      have hex : ∃ m ∈ Finset.Ico ((k - 1) * step + 1) ((k - 1) * step + 1 + step),
          p ≤ Nat.floor (Real.exp ((m : ℝ) / 128)) :=
        ⟨(k - 1) * step + step, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, h2⟩
      classical
      set S := (Finset.Ico ((k - 1) * step + 1) ((k - 1) * step + 1 + step)).filter
        (fun (m : ℕ) => p ≤ Nat.floor (Real.exp ((m : ℝ) / 128)))
      have hS_ne : S.Nonempty := by
        obtain ⟨m, hm1, hm2⟩ := hex; exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩
      set j := S.min' hS_ne
      have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
      have hjI := Finset.mem_Ico.mp hj_mem.1
      have hkm1s : 1 ≤ (k - 1) * step := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by lia) (by lia))
      have hj_gt1 : ¬ j ≤ 1 := by dsimp [j] at hjI ⊢; lia
      refine ⟨j, hjI, hj_mem.2, hpr, hp3, ?_⟩
      simp only [hj_gt1, ↓reduceIte]
      by_cases hj0 : j = (k - 1) * step + 1
      · rw [hj0, Nat.add_sub_cancel]; exact h1
      · by_contra hle
        push Not at hle
        have hfl : p ≤ Nat.floor (Real.exp (((j - 1 : ℕ) : ℝ) / 128)) :=
          Nat.le_floor hle
        have hj1_mem : j - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by lia, by lia⟩, hfl⟩
        have hmin := Finset.min'_le S (j - 1) hj1_mem
        lia
    · rintro ⟨j, ⟨hj1, hj2⟩, h2, hpr, hp3, h1⟩
      have hkm1s : 1 ≤ (k - 1) * step := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by lia) (by lia))
      have hj_gt1 : ¬ j ≤ 1 := by lia
      simp only [hj_gt1, ↓reduceIte] at h1
      have hlo_le : (((k - 1 : ℕ) : ℝ) / (fsi : ℝ)) ≤ (((j - 1 : ℕ) : ℝ) / 128) := by
        have h128 : (128 : ℝ) = (fsi : ℝ) * (step : ℝ) := by exact_mod_cast hst.symm
        rw [h128, div_le_div_iff₀ (Nat.cast_pos.mpr hfsi) (by positivity)]
        have hle1 : (k - 1) * step ≤ j - 1 := by lia
        have hle2 : (k - 1) * step * fsi ≤ (j - 1) * fsi := Nat.mul_le_mul_right fsi hle1
        have hcomm : (k - 1) * (fsi * step) = (k - 1) * step * fsi := by ring
        exact_mod_cast (hcomm.symm ▸ hle2)
      have hhi_le : ((j : ℝ) / 128) ≤ ((k : ℝ) / (fsi : ℝ)) := by
        have h128 : (128 : ℝ) = (fsi : ℝ) * (step : ℝ) := by exact_mod_cast hst.symm
        rw [h128, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hfsi)]
        have hk1 : (k - 1) * step + step = k * step := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by lia)]
        exact_mod_cast (show j * fsi ≤ k * (fsi * step) by nlinarith)
      refine ⟨le_trans h2 (Nat.floor_mono (Real.exp_le_exp.mpr hhi_le)), hpr, hp3,
              lt_of_le_of_lt (Real.exp_le_exp.mpr hlo_le) h1⟩
  have hk1_top : (k - 1) * step + step = k * step := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by lia)]
  have hlo_b : 512 ≤ (k - 1) * step := by
    have : 4 * fsi ≤ k - 1 := by lia
    have hmul : 4 * fsi * step ≤ (k - 1) * step := Nat.mul_le_mul_right step this
    rw [Nat.mul_assoc, hst] at hmul; lia
  have hhi_b : (k - 1) * step + step ≤ 2432 := by
    rw [hk1_top]
    have hmul : k * step ≤ 19 * fsi * step := Nat.mul_le_mul_right step hhi
    rw [Nat.mul_assoc, hst] at hmul; lia
  have hdisj : ((Finset.Ico ((k - 1) * step + 1) ((k - 1) * step + 1 + step) : Set ℕ)).PairwiseDisjoint
      (swBinPrimes 128) := by
    intro a ha b hb hab
    have haI := Finset.mem_Ico.mp ha
    have hbI := Finset.mem_Ico.mp hb
    exact swBinPrimes_pairwiseDisjoint 128 (by norm_num)
      (Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
      (Finset.mem_Icc.mpr ⟨by lia, by lia⟩) hab
  rw [hpart, Finset.sum_biUnion hdisj]
  have hfin := haux step ((k - 1) * step + 1) 0 (by lia) (by lia)
  simpa using hfin

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
