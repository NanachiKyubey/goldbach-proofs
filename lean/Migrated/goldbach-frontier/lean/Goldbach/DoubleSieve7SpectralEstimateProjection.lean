import Goldbach.DoubleSieve7SpectralEstimateRamanujan

namespace Goldbach.DS7

open Finset DS5Plan DoubleSieve5TypeI2Shell

noncomputable section

theorem sum_dualPhase_units {h c n : ℕ} [NeZero h] (hc : c.Coprime h) (hn : n.Coprime h) (k : ℤ) :
    (∑ a : (ZMod h)ˣ, dualPhase c n (a : ZMod h) k) = ramanujanCharacter h k := by
  let u := ZMod.unitOfCoprime c hc
  let v := ZMod.unitOfCoprime n hn
  let w := (-1 : (ZMod h)ˣ) * u⁻¹ * v⁻¹
  have hw : (w : ZMod h) = -(c : ZMod h)⁻¹ * invResidue n := by
    dsimp only [w]
    rw [Units.val_mul, Units.val_mul, Units.coe_neg_one, ← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit]
    simp only [u, v, ZMod.coe_unitOfCoprime, neg_mul, one_mul, invResidue]
  unfold ramanujanCharacter
  refine Fintype.sum_equiv ((Equiv.inv (ZMod h)ˣ).trans (Equiv.mulLeft w)) _ _ (fun a => ?_)
  change dualPhase c n (a : ZMod h) k = ZMod.stdAddChar ((k : ZMod h) * (↑(w * a⁻¹) : ZMod h))
  rw [dualPhase, Units.val_mul, hw, ← ZMod.inv_coe_unit]
  congr 1
  ring

private theorem sum_shortNumerators_natAbs (K : ℕ) (G : ℕ → ℝ) :
    (∑ k ∈ (shortNumerators K).erase 0, G k.natAbs) = 2 * ∑ j ∈ Icc 1 K, G j := by
  let S := (shortNumerators K).erase 0
  let T := (Icc 1 K) ×ˢ (univ : Finset Bool)
  let E (k : ℤ) := (k.natAbs, decide (k < 0))
  let F (p : ℕ × Bool) : ℤ := if p.2 then -(p.1 : ℤ) else p.1
  have he : (∑ k ∈ S, G k.natAbs) = ∑ p ∈ T, G p.1 := by
    refine sum_nbij' E F ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      obtain ⟨hn, hi⟩ := mem_erase.mp hk
      obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hi
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn, ?_⟩, mem_univ _⟩
      by_cases hz : 0 ≤ k
      · exact_mod_cast ((Int.natAbs_of_nonneg hz).trans_le hk₂)
      · have hneg : 0 ≤ -k := by omega
        have h := Int.natAbs_of_nonneg hneg
        rw [Int.natAbs_neg] at h
        exact_mod_cast (h.trans_le (by omega : -k ≤ (K : ℤ)))
    · rintro ⟨n, s⟩ hp
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (mem_product.mp hp).1
      cases s <;> simp [S, F, shortNumerators] <;> omega
    · intro k hk
      by_cases hz : 0 ≤ k
      · simp [F, E, not_lt_of_ge hz, Int.natAbs_of_nonneg hz]
      · have hneg : 0 ≤ -k := by omega
        have hi := Int.natAbs_of_nonneg hneg
        rw [Int.natAbs_neg] at hi
        simp [F, E, lt_of_not_ge hz, hi]
    · rintro ⟨n, s⟩ hp
      have h : (0 : ℤ) < n := by have := (mem_Icc.mp (mem_product.mp hp).1).1; omega
      have hn : 0 < n := by omega
      cases s <;> simp [F, E, hn, not_lt_of_ge h.le]
  rw [he]
  simp only [T, sum_product, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_sum]

private theorem commonDivisorWeight_comm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    commonDivisorWeight a b = commonDivisorWeight b a := by
  unfold commonDivisorWeight
  congr 1
  ext d
  simp [Nat.mem_divisors, ha.ne', hb.ne', and_comm]

/-- Removing projection costs the unit mean, which is controlled by the
average of the Ramanujan sums over the signed nonzero products. -/
theorem norm_shortPoisson_mean_le {h c K : ℕ} [NeZero h] (hc : c.Coprime h)
    (I : Finset ℕ) (u : ℝ) (b : ℕ → ℤ → ℝ → ℂ) {U : ℝ} (hU : 0 ≤ U)
    (hb₀ : ∀ n ∈ I, b n 0 u = 0)
    (hb : ∀ n ∈ I, ∀ k ∈ shortNumerators K, ‖b n k u‖ ≤ U) :
    ‖(∑ a : (ZMod h)ˣ, shortPoissonSum c I (shortNumerators K) u b (a : ZMod h)) /
      (h.totient : ℂ)‖ ≤ (I.card : ℝ) * U * (2 * K * h.divisors.card) / h.totient := by
  let J := shortNumerators K
  let I' := I.filter (fun n => n.Coprime h)
  have ha : (∑ a : (ZMod h)ˣ, shortPoissonSum c I J u b (a : ZMod h)) =
      ∑ n ∈ I', ∑ k ∈ J, b n k u * ramanujanCharacter h k := by
    simp only [shortPoissonSum]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_dualPhase_units hc ((mem_filter.mp hn).2)]
  rw [norm_div, Complex.norm_natCast, ha]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hJ : (0 : ℤ) ∈ J := by simp [J, shortNumerators]
  have hW (n : ℕ) (hn : n ∈ I') :
      ‖∑ k ∈ J, b n k u * ramanujanCharacter h k‖ ≤ U * (2 * K * h.divisors.card) := by
    rw [← sum_erase_add J (fun k => b n k u * ramanujanCharacter h k) hJ,
      hb₀ n (mem_filter.mp hn).1, zero_mul, add_zero]
    calc
      _ ≤ ∑ k ∈ J.erase 0, U * commonDivisorWeight k.natAbs h := by
        refine norm_sum_le_of_le _ fun k hk => ?_
        obtain ⟨hk₀, hkJ⟩ := mem_erase.mp hk
        rw [norm_mul, commonDivisorWeight_comm (Int.natAbs_pos.mpr hk₀) (NeZero.pos h)]
        exact mul_le_mul (hb n (mem_filter.mp hn).1 k hkJ) (norm_ramanujanCharacter_le hk₀) (norm_nonneg _) hU
      _ = U * (2 * ∑ j ∈ Icc 1 K, commonDivisorWeight j h) := by
        rw [← mul_sum, sum_shortNumerators_natAbs K (fun j => commonDivisorWeight j h)]
      _ ≤ _ := by
        rw [mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_commonDivisorWeight_le K h)
          (by norm_num)) hU
  calc
    _ ≤ ∑ _n ∈ I', U * (2 * K * h.divisors.card) := norm_sum_le_of_le _ hW
    _ = (I'.card : ℝ) * U * (2 * K * h.divisors.card) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      have hcard : (I'.card : ℝ) ≤ (I.card : ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
      gcongr

end

end Goldbach.DS7
