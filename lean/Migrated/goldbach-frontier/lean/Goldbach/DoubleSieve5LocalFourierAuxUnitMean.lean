import Goldbach.DoubleSieve5Poisson
import Mathlib.Data.ZMod.Units

/-! The principal coefficient on an exact gcd stratum, averaged over the full unit group. -/

namespace Goldbach.DoubleSieve5LocalFourier

open Finset DS5Plan DoubleSieve5Poisson
open scoped Classical

noncomputable section

private theorem mean_map_surjective {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (∑ x : G, F (f x)) / (Fintype.card G : ℂ) = (∑ y : H, F y) / (Fintype.card H : ℂ) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := H)).ne'
  have hleft (y : H) : (∑ x : G, F (y * f x)) = ∑ x : G, F (f x) := by
    obtain ⟨x₀, rfl⟩ := hf y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft x₀) (fun x => F (f x))
  have hright (x : G) : (∑ y : H, F (y * f x)) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight (f x)) F
  apply (div_eq_div_iff hG hH).mpr
  calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp only [hleft, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by simp only [hright, sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The average over unit numerators of the character for a fixed divisor product `D` and
a reduced residual product `k`. This includes `h = 1`. -/
theorem exact_gcd_unit_mean {q D h k : ℕ} [NeZero q] [NeZero h]
    (hh : h = q / q.gcd D) (hk : k.Coprime h) :
    (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * ((D * k : ℕ) : ZMod q))) /
        (Nat.totient q : ℂ) = ((srMu h / Nat.totient h : ℝ) : ℂ) := by
  let g := q.gcd D
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hgD : g ∣ D := Nat.gcd_dvd_right _ _
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
  have hq : g * h = q := by rw [hh]; exact Nat.mul_div_cancel_left' hgq
  have hD : g * (D / g) = D := Nat.mul_div_cancel_left' hgD
  have hhq : h ∣ q := ⟨g, by rw [← hq, Nat.mul_comm]⟩
  have hcop : (D / g).Coprime h := by
    rw [hh]
    exact (Nat.coprime_div_gcd_div_gcd hgp).symm
  let c := ZMod.unitOfCoprime ((D / g) * k) (hcop.mul_left hk)
  let f := ZMod.unitsMap hhq
  have phase (a : (ZMod q)ˣ) :
      ZMod.stdAddChar ((a : ZMod q) * ((D * k : ℕ) : ZMod q)) =
        ZMod.stdAddChar ((c : ZMod h) * (f a : ZMod h)) := by
    let n := (a : ZMod q).val
    have hcast : (f a : ZMod h) = (n : ZMod h) := by
      change (ZMod.castHom hhq (ZMod h)) (a : ZMod q) = _
      conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod q), map_natCast]
    have hcastq : (a : ZMod q) = (n : ZMod q) := (ZMod.natCast_zmod_val _).symm
    rw [hcastq, hcast, show (c : ZMod h) = (((D / g) * k : ℕ) : ZMod h) from ZMod.coe_unitOfCoprime _ _]
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    have hphase (N : ℕ) [NeZero N] (j : ℕ) : ZMod.stdAddChar (j : ZMod N) = e ((j : ℝ) / N) := by
      simpa only [Int.cast_natCast] using (stdAddChar_int (q := N) (j : ℤ))
    rw [hphase, hphase]
    push_cast
    congr 1
    have hqR : (q : ℝ) = (g : ℝ) * h := by exact_mod_cast hq.symm
    have hDR : (D : ℝ) = (g : ℝ) * (D / g : ℕ) := by exact_mod_cast hD.symm
    rw [hqR, hDR]
    field_simp [show (g : ℝ) ≠ 0 by exact_mod_cast hgp.ne',
      show (h : ℝ) ≠ 0 by exact_mod_cast NeZero.ne h]
  simp_rw [phase]
  rw [← ZMod.card_units_eq_totient q, mean_map_surjective f (ZMod.unitsMap_surjective hhq)
      (fun b : (ZMod h)ˣ => ZMod.stdAddChar ((c : ZMod h) * (b : ZMod h))),
    ZMod.card_units_eq_totient h, sum_units_stdAddChar_mul]
  simp only [srMu, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]

private theorem unitMean_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (f : ι → (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ∑ i ∈ s, f i a) / (Nat.totient q : ℂ) =
      ∑ i ∈ s, (∑ a : (ZMod q)ˣ, f i a) / (Nat.totient q : ℂ) := by
  rw [Finset.sum_comm, Finset.sum_div]

/-- The full-unit mean on the chart is precisely the Ramanujan coefficient times the
additive offset transform of the three discrete factors. -/
theorem principal_chart_mean (X : ℕ) (b : TwoSmoothBox) {q h : ℕ} [NeZero q] [NeZero h]
    (d : ℕ × ℕ × ℕ) (hd : d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q)
    (hh : h = q / q.gcd (d.1 * d.2.1 * d.2.2)) (β : ℝ) :
    let T := maskedBox X b d (q / d.1, q / d.2.1, q / d.2.2)
    (∑ a : (ZMod q)ˣ, chart T β a) / (Nat.totient q : ℂ) =
      ((srMu h / Nat.totient h : ℝ) : ℂ) * T β := by
  let R : ℂ := ((srMu h / Nat.totient h : ℝ) : ℂ)
  let D := d.1 * d.2.1 * d.2.2
  have hh₀ : h ∣ q / d.1 := hh ▸ ds5_reduced_modulus_dvd hd.1 ⟨d.2.1 * d.2.2, by ring⟩
  have hh₁ : h ∣ q / d.2.1 := hh ▸ ds5_reduced_modulus_dvd hd.2.1 ⟨d.1 * d.2.2, by ring⟩
  have hh₂ : h ∣ q / d.2.2 := hh ▸ ds5_reduced_modulus_dvd hd.2.2 ⟨d.1 * d.2.1, by ring⟩
  simp only [chart, maskedBox, boxSumWith]
  simp_rw [unitMean_sum, mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases H : (n : ℝ) ∈ b.nCut ∧ (u : ℝ) ∈ b.vCut ∧ (v : ℝ) ∈ b.wCut ∧
    ((n * u * v : ℕ) : ℝ) ∈ b.productCut ∧ n * u * v ≤ Y X ∧
    (d.1 ∣ n ∧ d.2.1 ∣ u ∧ d.2.2 ∣ v ∧
      (n / d.1).Coprime (q / d.1) ∧ (u / d.2.1).Coprime (q / d.2.1) ∧ (v / d.2.2).Coprime (q / d.2.2))
  · simp only [if_pos H]
    obtain ⟨_, _, _, _, _, hdn, hdu, hdv, hn, hu, hv⟩ := H
    let k := (n / d.1) * (u / d.2.1) * (v / d.2.2)
    let C := b.c n * smooth b.leftLog u * smooth b.rightLog v
    let m := n * u * v
    have hk : k.Coprime h := ((hn.coprime_dvd_right hh₀).mul_left
      (hu.coprime_dvd_right hh₁)).mul_left (hv.coprime_dvd_right hh₂)
    have hm : m = D * k := calc
      _ = (d.1 * (n / d.1)) * (d.2.1 * (u / d.2.1)) * (d.2.2 * (v / d.2.2)) := by
        rw [Nat.mul_div_cancel_left' hdn, Nat.mul_div_cancel_left' hdu, Nat.mul_div_cancel_left' hdv]
      _ = _ := by dsimp [D, k]; ring
    have hp (a : (ZMod q)ˣ) :
        C * e ((m : ℝ) * (((a : ZMod q).val : ℝ) / q + β)) =
          (C * e ((m : ℝ) * β)) * ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) := by
      rw [mul_add, e_add]
      have hm' := stdAddChar_mul_natCast q (a : ZMod q).val m
      rw [ZMod.natCast_zmod_val] at hm'
      rw [← hm']
      ring
    have hmean := exact_gcd_unit_mean hh hk
    rw [← hm] at hmean
    change (∑ a : (ZMod q)ˣ, C * e ((m : ℝ) * (((a : ZMod q).val : ℝ) / q + β))) /
      (Nat.totient q : ℂ) = R * (C * e ((m : ℝ) * β))
    simp_rw [hp, ← mul_sum, mul_div_assoc, hmean]
    exact mul_comm _ _
  · simp only [if_neg H, sum_const_zero, zero_div, mul_zero]

end

end Goldbach.DoubleSieve5LocalFourier
