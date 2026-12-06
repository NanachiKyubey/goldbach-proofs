import Goldbach.ProgressionAuxCongruence
import Goldbach.ProgressionAuxSingular
import Goldbach.ProgressionAuxAssembly

namespace Goldbach.Progression

open Finset
open scoped Classical

lemma pair_row_count (kind : PairKind) {d l m c n J : ℕ} (hl : 0 < l) (hm : 0 < m)
    (hdl : d.Coprime l) (hdm : d.Coprime m)
    (hpos : ∀ t < J, kind = .sum → c + d * t ≤ n) :
    |(((range J).filter (fun t => l ∣ c + d * t ∧ m ∣ secondAt kind n (c + d * t))).card : ℝ) -
      (J : ℝ) * ModelCount.gterm l m n| ≤ 1 := by
  let a := match kind with | .sum => n | .difference => m * n - n
  let v := residueOffset l d c 0
  let w := residueOffset m d c a
  let g := l.gcd m
  have hw (t : ℕ) (ht : t < J) :
      m ∣ secondAt kind n (c + d * t) ↔ c + d * t ≡ a [MOD m] := by
    cases kind
    · exact (Nat.modEq_iff_dvd' (hpos t ht rfl)).symm
    · have hn : n ≤ m * n := Nat.le_mul_of_pos_left _ hm
      have hz : m * n ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m n)
      change m ∣ c + d * t + n ↔ c + d * t ≡ m * n - n [MOD m]
      rw [← Nat.modEq_zero_iff_dvd]
      constructor
      · intro h
        apply Nat.ModEq.add_right_cancel' n
        rw [Nat.sub_add_cancel hn]
        exact h.trans hz.symm
      · intro h
        have h' := h.add_right n
        rw [Nat.sub_add_cancel hn] at h'
        exact h'.trans hz
  have hdiv : g ∣ a ↔ g ∣ n := by
    cases kind
    · rfl
    · exact Nat.dvd_sub_iff_right (Nat.le_mul_of_pos_left _ hm)
        ((Nat.gcd_dvd_right l m).mul_right n)
  have hcompat : v ≡ w [MOD g] ↔ g ∣ n := by
    have h1 : c + d * v ≡ 0 [MOD g] :=
      ((linear_residue hl hdl c 0 v).mpr Nat.ModEq.rfl).of_dvd (Nat.gcd_dvd_left l m)
    have h2 : c + d * w ≡ a [MOD g] :=
      ((linear_residue hm hdm c a w).mpr Nat.ModEq.rfl).of_dvd (Nat.gcd_dvd_right l m)
    constructor
    · intro e
      have e' : c + d * v ≡ c + d * w [MOD g] := (e.mul_left d).add_left c
      exact hdiv.mp (Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (e'.symm.trans h1)))
    · intro e
      have ha0 : a ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (hdiv.mpr e)
      have h : c + d * v ≡ c + d * w [MOD g] := h1.trans (h2.trans ha0).symm
      have hcop : g.Coprime d := hdl.symm.coprime_dvd_left (Nat.gcd_dvd_left l m)
      exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_left_cancel' c h)
  have hset :
      (range J).filter (fun t => l ∣ c + d * t ∧ m ∣ secondAt kind n (c + d * t)) =
      (range J).filter (fun t => t ≡ v [MOD l] ∧ t ≡ w [MOD m]) := by
    refine filter_congr fun t ht => ?_
    rw [hw t (mem_range.mp ht), linear_dvd hl hdl c t, linear_residue hm hdm c a t]
  rw [hset]
  by_cases h : g ∣ n
  · obtain ⟨x, hx₁, hx₂⟩ := Nat.chineseRemainder' (hcompat.mpr h)
    have hset' : (range J).filter (fun t => t ≡ v [MOD l] ∧ t ≡ w [MOD m]) =
        (range J).filter (fun t => t ≡ x [MOD l.lcm m]) := by
      refine filter_congr fun t _ => ⟨?_, ?_⟩
      · rintro ⟨ht₁,ht₂⟩
        exact Nat.mod_lcm (ht₁.trans hx₁.symm) (ht₂.trans hx₂.symm)
      · intro ht
        exact ⟨(ht.of_dvd (Nat.dvd_lcm_left l m)).trans hx₁,
          (ht.of_dvd (Nat.dvd_lcm_right l m)).trans hx₂⟩
    rw [hset']
    have hb := card_range_modEq_approx (u := J) (v := x) (Nat.lcm_pos hl hm)
    unfold ModelCount.gterm
    rw [if_pos (show l.gcd m ∣ n from h)]
    have hgl : (g : ℝ) * (l.lcm m : ℝ) = (l : ℝ) * m := by
      exact_mod_cast Nat.gcd_mul_lcm l m
    rw [← hgl]
    have hg : 0 < (g : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hl)
    have hlcm : 0 < (l.lcm m : ℝ) := Nat.cast_pos.mpr (Nat.lcm_pos hl hm)
    have he : (J : ℝ) * ((g : ℝ) / ((g : ℝ) * (l.lcm m : ℝ))) = (J : ℝ) / (l.lcm m : ℝ) := by
      field_simp
    rwa [he]
  · have he : (range J).filter (fun t => t ≡ v [MOD l] ∧ t ≡ w [MOD m]) = ∅ := by
      refine filter_eq_empty_iff.mpr fun t _ ⟨ht₁,ht₂⟩ => h (hcompat.mp ?_)
      exact (ht₁.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (ht₂.of_dvd (Nat.gcd_dvd_right _ _))
    rw [he]
    simp [ModelCount.gterm, g, h]

/-- Truncated model correlation along a row. The error comes from rounding the two
divisibility conditions to a single congruence. -/
theorem model_row_pair_approx (kind : PairKind) (R d c n J : ℕ)
    (hpos : ∀ t < J, kind = .sum → c + d * t ≤ n) :
    |(∑ t ∈ range J, progressionModel R d (c + d * t) *
        progressionModel R d (secondAt kind n (c + d * t))) -
      (J : ℝ) * progressionSingular R d n| ≤ weightMass R d ^ 2 := by
  let D := modelDivisors R d
  let w := progressionWeight R d
  let x := fun t => c + d * t
  let y := fun t => secondAt kind n (x t)
  let N := fun l m => (((range J).filter (fun t => l ∣ x t ∧ m ∣ y t)).card : ℝ)
  have hN (l : ℕ) (hl : l ∈ D) (m : ℕ) (hm : m ∈ D) :
      |N l m - (J : ℝ) * ModelCount.gterm l m n| ≤ 1 :=
    pair_row_count kind (mem_modelDivisors.mp hl).1 (mem_modelDivisors.mp hm).1
      (mem_modelDivisors.mp hl).2.2.symm (mem_modelDivisors.mp hm).2.2.symm hpos
  unfold progressionModel
  rw [ModelCount.pair_expand (range J) D x y w, ← progression_singular_eq]
  exact ModelCount.quad_error D w N (fun l m => ModelCount.gterm l m n) J 1 hN |>.trans_eq
    (by simp [weightMass, D, w])

/-- Uniform second moment of the folded model. -/
theorem model_energy_bound : ModelEnergyBound := by
  refine ⟨6048, 3, by norm_num, ?_⟩
  intro X d H c hX hd hH hshort
  let L := Real.log (2 * (X : ℝ))
  let R := Nat.nthRoot 6 H
  have hL : 1 ≤ L := log_scale_ge_one hX
  obtain ⟨hR, hR6, _, _⟩ := floor_cutoff_facts hH
  change 1 ≤ R at hR
  change R ^ 6 ≤ H at hR6
  have hHX : H ≤ X := (show H ≤ 4 * H by omega).trans
    ((Nat.le_mul_of_pos_left _ hd).trans hshort)
  have hdX := (Nat.le_mul_of_pos_right d (show 0 < 4 * H by omega)).trans hshort
  have hRX : R ≤ X := (Nat.le_self_pow (by decide : 6 ≠ 0) R).trans (hR6.trans hHX)
  have hlog (k : ℕ) (hk : 0 < k) (hkX : k ≤ X) : Real.log k ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr hk) (by exact_mod_cast (show k ≤ 2 * X by omega))
  have hscale : rowScale d ≤ 6 * L := (rowScale_le d hd).trans (by linarith [hlog d hd hdX])
  have hS : progressionSingular R d 0 ≤ 6 * L :=
    (singular_zero_le R d).trans ((ModelCount.selbergG_le R hR).trans (by linarith [hlog R hR hRX]))
  have hm : weightMass R d ^ 2 ≤ 144 * (H : ℝ) := by
    have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hp : (R : ℝ) ^ 4 ≤ (H : ℝ) :=
      (pow_le_pow_right₀ hRreal (show 4 ≤ 6 by decide)).trans (by exact_mod_cast hR6)
    have hw := pow_le_pow_left₀ (weightMass_nonneg R d) (weight_mass_coarse R d hR) 2
    nlinarith only [hw, hp]
  by_cases hc : c.Coprime d
  · have happrox := model_row_pair_approx .difference R d c 0 (4 * H) (by
      intro t ht h
      cases h)
    simp only [secondAt, Nat.add_zero, ← pow_two] at happrox
    have hp := (abs_le.mp happrox).2
    have he : ∑ t ∈ range (4 * H), progressionModel R d (c + d * t) ^ 2 ≤ 168 * (H : ℝ) * L := by
      have hs := mul_le_mul_of_nonneg_left hS (show 0 ≤ ((4 * H : ℕ) : ℝ) by positivity)
      have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 144 * (H : ℝ) by positivity)
      push_cast at hp hs
      linarith only [hp, hs, hh, hm]
    simp only [rowModel, Nat.coprime_add_mul_left_left, if_pos hc, mul_pow, ← mul_sum]
    have hf := mul_le_mul (pow_le_pow_left₀ (rowScale_nonneg d) hscale 2) he
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    refine hf.trans_eq ?_
    ring
  · simp only [rowModel, Nat.coprime_add_mul_left_left, if_neg hc, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero]
    have := log_scale_ge_one hX
    positivity

end Goldbach.Progression
