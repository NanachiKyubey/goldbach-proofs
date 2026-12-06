import Goldbach.DoubleSieve7Determinant
import Goldbach.DoubleSieve7PoissonDyad

namespace Goldbach.DS7

open Finset DS5Plan DoubleSieve5Poisson DoubleSieve5TypeI2Shell

noncomputable section

private theorem sum_liftedNumerators {M : Type*} [AddCommMonoid M] (g h : ℕ) (hh : 0 < h)
    (F : ℕ → M) : (∑ a ∈ liftedNumerators g h, F a) =
      ∑ a ∈ reducedNumerators h, ∑ t ∈ range g, F (a + h * t) := by
  have hcop (a : ℕ) : (a % h).Coprime h ↔ a.Coprime h := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm a h, Nat.gcd_rec h a]
  rw [← sum_product (f := fun p : ℕ × ℕ => F (p.1 + h * p.2))]
  refine sum_nbij' (fun a => (a % h, a / h)) (fun p => p.1 + h * p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh), (hcop _).mpr hc⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr (mem_range.mp ha))⟩
  · intro p hp
    obtain ⟨ha, ht⟩ := mem_product.mp hp
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    have hal := mem_range.mp ha
    have htl := mem_range.mp ht
    have hlt : p.1 + h * p.2 < g * h := calc
      _ < h + h * p.2 := Nat.add_lt_add_right hal _
      _ = (p.2 + 1) * h := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ htl
    refine mem_filter.mpr ⟨mem_range.mpr hlt, (hcop _).mp ?_⟩
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hal]
  · intro a _
    exact Nat.mod_add_div a h
  · intro p hp
    have ha := mem_range.mp (mem_filter.mp (mem_product.mp hp).1).1
    simp [Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]
  · intro a _
    congr 1
    exact (Nat.mod_add_div a h).symm

/-- Completing the lifts contributes `g` on divisible frequencies. The
remaining first argument of the reduced character is signed. -/
theorem lifted_fourier {g h : ℕ} [NeZero h] (hg : 0 < g) (f : ℤ) (F : ZMod h → ℂ) :
    (∑ a ∈ liftedNumerators g h, e ((f : ℝ) * a / (g * h : ℕ)) * F (a : ZMod h)) =
      if (g : ℤ) ∣ f then (g : ℂ) * ∑ a : (ZMod h)ˣ,
        ZMod.stdAddChar (((f / (g : ℤ) : ℤ) : ZMod h) * (a : ZMod h)) * F a else 0 := by
  have hh := NeZero.pos h
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  rw [sum_liftedNumerators g h hh]
  have hsep (a t : ℕ) :
      e ((f : ℝ) * (↑(a + h * t) : ℝ) / (g * h : ℕ)) * F (↑(a + h * t) : ZMod h) =
        (e ((f : ℝ) * a / (g * h : ℕ)) * F (a : ZMod h)) * e ((f : ℝ) * t / g) := by
    have he : (f : ℝ) * (↑(a + h * t) : ℝ) / (g * h : ℕ) =
        (f : ℝ) * a / (g * h : ℕ) + (f : ℝ) * t / g := by
      push_cast
      field_simp
    rw [he, Fourier.e_add]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    ring
  simp_rw [hsep, ← mul_sum, Fourier.sum_e_range g hg]
  split_ifs with hf
  · obtain ⟨j, rfl⟩ := hf
    rw [sum_reducedNumerators, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hj : ((g : ℤ) * j) / (g : ℤ) = j := Int.mul_ediv_cancel_left _ (by exact_mod_cast hg.ne')
    rw [hj]
    have hphase : e ((((g : ℤ) * j : ℤ) : ℝ) * ((a : ZMod h).val : ℝ) / (g * h : ℕ)) =
        ZMod.stdAddChar ((j : ZMod h) * ((a : ZMod h).val : ZMod h)) := by
      have he := stdAddChar_int (q := h) (j * ((a : ZMod h).val : ℤ))
      push_cast at he ⊢
      rw [he]
      congr 1
      field_simp
    rw [hphase, ZMod.natCast_zmod_val]
    ring
  · simp

def reducedKloosterman {h : ℕ} [NeZero h] (R : ℕ) (f d : ℤ) : ℂ :=
  Kloosterman.sum (f : ZMod h) (-(d : ZMod h) * (R : ZMod h)⁻¹)

/-- Fixing the sign of the determinant gives precisely the Pascadi sign
after taking the absolute value of the first frequency. -/
theorem reducedKloosterman_natAbs {h : ℕ} [NeZero h] (R : ℕ) (f s : ℤ) (j : ℕ) :
    reducedKloosterman (h := h) R f (s * j) = Kloosterman.sum (f.natAbs : ZMod h)
      (((if 0 ≤ f then -s else s : ℤ) : ZMod h) * (j : ZMod h) * (R : ZMod h)⁻¹) := by
  unfold reducedKloosterman
  by_cases hf : 0 ≤ f
  · have he : (f.natAbs : ℤ) = f := Int.natAbs_of_nonneg hf
    have he' : (f.natAbs : ZMod h) = (f : ZMod h) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod h)) he
    simp only [if_pos hf, he', Int.cast_neg, Int.cast_mul, Int.cast_natCast, neg_mul]
  · have hneg : 0 ≤ -f := by omega
    have he : (f.natAbs : ℤ) = -f := by
      simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg hneg
    have he' : (f.natAbs : ZMod h) = -(f : ZMod h) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ZMod h)) he
    rw [← Kloosterman.sum_neg]
    simp only [if_neg hf, he', Int.cast_mul, Int.cast_natCast, neg_mul, neg_neg]

private theorem phase_mul_conj {h c n₁ n₂ : ℕ} [NeZero h]
    (hc : c.Coprime h) (hn₁ : n₁.Coprime h) (hn₂ : n₂.Coprime h)
    (a : ZMod h) (p : ℤ × ℤ) :
    dualPhase c n₁ a p.1 * (starRingEnd ℂ) (dualPhase c n₂ a p.2) =
      ZMod.stdAddChar (-(shortDeterminant n₁ n₂ p : ZMod h) * ((c * n₁ * n₂ : ℕ) : ZMod h)⁻¹ * a⁻¹) := by
  let C := ZMod.unitOfCoprime c hc
  let N₁ := ZMod.unitOfCoprime n₁ hn₁
  let N₂ := ZMod.unitOfCoprime n₂ hn₂
  have hR : ((C * N₁ * N₂ : (ZMod h)ˣ) : ZMod h) = ((c * n₁ * n₂ : ℕ) : ZMod h) := by
    simp only [C, N₁, N₂, Units.val_mul, ZMod.coe_unitOfCoprime, Nat.cast_mul]
  have hc₁ : (n₁ : ZMod h) * invResidue n₁ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨N₁, ZMod.coe_unitOfCoprime _ _⟩
  have hc₂ : (n₂ : ZMod h) * invResidue n₂ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨N₂, ZMod.coe_unitOfCoprime _ _⟩
  rw [dualPhase, dualPhase, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← hR,
    ZMod.inv_coe_unit, mul_inv_rev, mul_inv_rev]
  simp only [Units.val_mul, ← ZMod.inv_coe_unit, C, N₁, N₂, ZMod.coe_unitOfCoprime,
    shortDeterminant, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  congr 1
  calc
    _ = (-(c : ZMod h)⁻¹ * a⁻¹ * (p.1 : ZMod h) * invResidue n₁) *
        ((n₂ : ZMod h) * invResidue n₂) -
        (-(c : ZMod h)⁻¹ * a⁻¹ * (p.2 : ZMod h) * invResidue n₂) *
        ((n₁ : ZMod h) * invResidue n₁) := by rw [hc₁, hc₂, mul_one, mul_one, sub_eq_add_neg]
    _ = _ := by unfold invResidue; ring

/-- The unprojected square on the enlarged lifts, with both signs of the
Fourier frequency and of the determinant kept in the classical sum. -/
theorem lifted_shortPoisson_square {g h c : ℕ} [NeZero h] (hg : 0 < g) (hc : h.Coprime c)
    (f : ℤ) (I : Finset ℕ) (K : ℕ) (D : ℕ → ℕ → Finset ℤ)
    (hD : ∀ n₁ n₂ p, p ∈ shortNumerators K ×ˢ shortNumerators K → shortDeterminant n₁ n₂ p ∈ D n₁ n₂)
    (b : ℕ → ℤ → ℝ → ℂ) (u : ℝ) :
    (∑ a ∈ liftedNumerators g h, e ((f : ℝ) * a / (g * h : ℕ)) *
      ((‖shortPoissonSum c I (shortNumerators K) u b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)) =
      if (g : ℤ) ∣ f then (g : ℂ) *
        ∑ n₁ ∈ I.filter (fun n => n.Coprime h), ∑ n₂ ∈ I.filter (fun n => n.Coprime h),
          ∑ d ∈ D n₁ n₂,
            determinantCoeff K n₁ n₂ (fun p => b n₁ p.1 u * (starRingEnd ℂ) (b n₂ p.2 u)) d *
              reducedKloosterman (h := h) (c * n₁ * n₂) (f / (g : ℤ)) d
      else 0 := by
  rw [lifted_fourier hg f (fun a => ((‖shortPoissonSum c I (shortNumerators K) u b a‖ ^ 2 : ℝ) : ℂ))]
  split_ifs <;> try rfl
  congr 1
  let E := I.filter (fun n => n.Coprime h)
  let J := shortNumerators K
  let Q (n₁ n₂ : ℕ) (p : ℤ × ℤ) := b n₁ p.1 u * (starRingEnd ℂ) (b n₂ p.2 u)
  let Φ (n₁ n₂ : ℕ) (d : ℤ) (a : ZMod h) :=
    ZMod.stdAddChar (-(d : ZMod h) * ((c * n₁ * n₂ : ℕ) : ZMod h)⁻¹ * a⁻¹)
  have hopen (a : ZMod h) :
      ((‖shortPoissonSum c I J u b a‖ ^ 2 : ℝ) : ℂ) = ∑ n₁ ∈ E, ∑ n₂ ∈ E, ∑ d ∈ D n₁ n₂,
        determinantCoeff K n₁ n₂ (Q n₁ n₂) d * Φ n₁ n₂ d a := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', shortPoissonSum, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun n₁ hn₁ => sum_congr rfl fun n₂ hn₂ => ?_
    let W (p : ℤ × ℤ) := b n₁ p.1 u * dualPhase c n₁ a p.1 *
      (starRingEnd ℂ) (b n₂ p.2 u * dualPhase c n₂ a p.2)
    rw [map_sum, Finset.sum_mul_sum, ← sum_product (f := W)]
    have hgroup : (∑ p ∈ J ×ˢ J, Q n₁ n₂ p * Φ n₁ n₂ (shortDeterminant n₁ n₂ p) a) =
        ∑ d ∈ D n₁ n₂, determinantCoeff K n₁ n₂ (Q n₁ n₂) d * Φ n₁ n₂ d a := by
      rw [← sum_fiberwise_of_maps_to (g := shortDeterminant n₁ n₂) (fun p hp => hD n₁ n₂ p hp)]
      refine sum_congr rfl fun d _ => ?_
      rw [determinantCoeff, sum_mul]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    rw [← hgroup]
    refine sum_congr rfl fun p _ => ?_
    calc
      W p = Q n₁ n₂ p * (dualPhase c n₁ a p.1 * (starRingEnd ℂ) (dualPhase c n₂ a p.2)) := by
        dsimp only [Q, W]
        rw [map_mul]
        ring
      _ = _ := by
        rw [phase_mul_conj hc.symm (mem_filter.mp hn₁).2 (mem_filter.mp hn₂).2]
  let Ψ (a : (ZMod h)ˣ) := ZMod.stdAddChar (((f / (g : ℤ) : ℤ) : ZMod h) * (a : ZMod h))
  have hex : (∑ a : (ZMod h)ˣ, Ψ a * ((‖shortPoissonSum c I J u b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ a : (ZMod h)ˣ, ∑ n₁ ∈ E, ∑ n₂ ∈ E, ∑ d ∈ D n₁ n₂,
        Ψ a * (determinantCoeff K n₁ n₂ (Q n₁ n₂) d * Φ n₁ n₂ d a) := by
    refine sum_congr rfl fun a _ => ?_
    rw [hopen (a : ZMod h)]
    simp only [mul_sum]
  change (∑ a : (ZMod h)ˣ, Ψ a * ((‖shortPoissonSum c I J u b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)) = _
  rw [hex, sum_comm]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n₂ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [reducedKloosterman, Kloosterman.sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold Φ Ψ
  rw [ZMod.inv_coe_unit, AddChar.map_add_eq_mul]
  ring

end

end Goldbach.DS7
