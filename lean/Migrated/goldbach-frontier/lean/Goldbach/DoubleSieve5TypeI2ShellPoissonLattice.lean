import Goldbach.DoubleSieve5TypeI2ShellDual
import Mathlib.Data.ZMod.Units

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Function DS5Plan DoubleSieve5Poisson
open scoped Classical ContDiff

noncomputable section

def dividedShort (X q h d : ℕ) (b : TwoSmoothBox) : Finset ℕ :=
  (shortDenominators h (b.short / d)).filter fun n =>
    d * n ∈ dyad X b.short ∧ n.Coprime (q / d)

theorem mem_dividedShort {X q h d n : ℕ} {b : TwoSmoothBox} (hd : 0 < d)
    (hh : h ∣ q / d) :
    n ∈ dividedShort X q h d b ↔ d * n ∈ dyad X b.short ∧ n.Coprime (q / d) := by
  refine ⟨fun hn => (Finset.mem_filter.mp hn).2, ?_⟩
  rintro ⟨hn, hc⟩
  refine Finset.mem_filter.mpr ⟨?_, hn, hc⟩
  obtain ⟨hnl, hnu⟩ := (Finset.mem_filter.mp hn).2
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlow : b.short / d ≤ (n : ℝ) := (div_le_iff₀ hdR).2 (by
    simpa [Nat.cast_mul, mul_comm] using hnl)
  have hhigh : (n : ℝ) < 2 * (b.short / d) := by
    rw [← mul_div_assoc, lt_div_iff₀ hdR]
    simpa [Nat.cast_mul, mul_comm] using hnu
  have hs : 0 ≤ b.short / d := by linarith only [hhigh, Nat.cast_nonneg (α := ℝ) n]
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.ceil_le.mpr hlow, Nat.le_floor (by linarith only [hhigh, hs])⟩, hc.coprime_dvd_right hh⟩

private theorem sum_dividedShort {X q h d : ℕ} {b : TwoSmoothBox} (hd : 0 < d) (hh : h ∣ q / d)
    (G : ℕ → ℂ) :
    (∑ n ∈ (dyad X b.short).filter (fun n => d ∣ n ∧ (n / d).Coprime (q / d)), G n) =
      ∑ n ∈ dividedShort X q h d b, G (d * n) := by
  refine Finset.sum_nbij' (fun n => n / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hdiv, hc⟩ := Finset.mem_filter.mp hn
    exact (mem_dividedShort hd hh).mpr ⟨by rwa [Nat.mul_div_cancel' hdiv], hc⟩
  · intro n hn
    obtain ⟨hn, hc⟩ := (mem_dividedShort hd hh).mp hn
    exact Finset.mem_filter.mpr ⟨hn, dvd_mul_right _ _, by simpa [Nat.mul_comm d n, hd] using hc⟩
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1
  · intro n _
    exact Nat.mul_div_cancel_left n hd
  · intro n hn
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1]

/-- The compact support of a scaled smooth weight gives the exact positive
integer lattice used in the frozen chart. -/
theorem smooth_scaled_lattice_sum {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {W : ℝ → ℝ → ℂ}
    (hS : ∀ u v : ℝ, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W u v = 0)
    (G : ℤ × ℤ → ℂ) :
    (∑' p : ℤ × ℤ, W ((p.1 : ℝ) / A) ((p.2 : ℝ) / B) * G p) =
      ∑ u ∈ Icc 1 ⌊3 * A⌋₊, ∑ v ∈ Icc 1 ⌊3 * B⌋₊,
        W ((u : ℝ) / A) ((v : ℝ) / B) * G ((u : ℤ), (v : ℤ)) := by
  let E : ℕ × ℕ ↪ ℤ × ℤ := ⟨fun p => ((p.1 : ℤ), (p.2 : ℤ)), by
    intro p q hp
    have h₁ : (p.1 : ℤ) = (q.1 : ℤ) := congrArg Prod.fst hp
    have h₂ : (p.2 : ℤ) = (q.2 : ℤ) := congrArg Prod.snd hp
    exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)⟩
  let I := Icc 1 ⌊3 * A⌋₊ ×ˢ Icc 1 ⌊3 * B⌋₊
  have hcoord {a : ℝ} (ha : 0 < a) (p : ℤ) (hp : (p : ℝ) / a ∈ Set.Icc (1 / 2 : ℝ) 3) :
      p.toNat ∈ Icc 1 ⌊3 * a⌋₊ ∧ (p.toNat : ℤ) = p := by
    have h₁ : (0 : ℝ) < p :=
      (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) ha).trans_le ((le_div_iff₀ ha).mp hp.1)
    have h₂ := (div_le_iff₀ ha).mp hp.2
    have hpi : (0 : ℤ) < p := by exact_mod_cast h₁
    have hp' := Int.toNat_of_nonneg hpi.le
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, hp'⟩
    exact_mod_cast (show ((p.toNat : ℤ) : ℝ) ≤ 3 * a by rwa [hp'])
  have hzero (p : ℤ × ℤ) (hp : p ∉ I.map E) :
      W ((p.1 : ℝ) / A) ((p.2 : ℝ) / B) * G p = 0 := by
    apply mul_eq_zero.mpr
    left
    apply hS
    by_contra! h
    have ⟨h₁, e₁⟩ := hcoord hA p.1 h.1
    have ⟨h₂, e₂⟩ := hcoord hB p.2 h.2
    exact hp (Finset.mem_map.mpr ⟨(p.1.toNat, p.2.toNat), Finset.mem_product.mpr ⟨h₁, h₂⟩,
      Prod.ext e₁ e₂⟩)
  rw [tsum_eq_sum (s := I.map E) hzero, Finset.sum_map]
  simp only [I, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change W (((u : ℤ) : ℝ) / A) (((v : ℤ) : ℝ) / B) * G ((u : ℤ), (v : ℤ)) = _
  push_cast
  rfl

private theorem residue_phase_eq {q h V n : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (u : (ZMod h)ˣ) (hu : (u : ZMod h) = ((V / q.gcd V : ℕ) : ZMod h))
    (hn : n.Coprime h) (a : (ZMod q)ˣ) (p : ℤ × ℤ) :
    ZMod.stdAddChar (-(p.1 : ZMod h) * (p.2 : ZMod h) *
        (((a : ZMod q).val * (V / q.gcd V) * n : ℕ) : ZMod h)⁻¹) =
      ZMod.stdAddChar
        ((↑((-1 : (ZMod h)ˣ) * u⁻¹ * (ZMod.unitsMap hh a)⁻¹) : ZMod h) *
          (↑(p.1 * p.2) : ZMod h) * invResidue n) := by
  let v : (ZMod h)ˣ := ZMod.unitOfCoprime n hn
  have hc : ((ZMod.unitsMap hh a : (ZMod h)ˣ) : ZMod h) =
      ((a : ZMod q).val : ZMod h) :=
    (ZMod.unitsMap_val hh a).trans (ZMod.cast_eq_val (a : ZMod q))
  have he : ((((ZMod.unitsMap hh a) * u * v : (ZMod h)ˣ) : ZMod h)) =
      (((a : ZMod q).val * (V / q.gcd V) * n : ℕ) : ZMod h) := by
    simp only [Units.val_mul, hc, hu, v, ZMod.coe_unitOfCoprime, Nat.cast_mul]
  congr 1
  rw [← he, ZMod.inv_coe_unit, mul_inv_rev, mul_inv_rev]
  simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul]
  rw [← show (↑(v⁻¹) : ZMod h) = invResidue n from rfl]
  ring

/-- Apply complete double Poisson after dividing the short coordinate.
The reduced chart uses the inverse of the lifted numerator and a fixed unit. -/
theorem smoothChart_dual {X q h d₀ d₁ d₂ t₁ t₂ : ℕ} [NeZero q] [NeZero h]
    {b : TwoSmoothBox} (W : ℕ → ℝ → ℝ → ℂ) (a : (ZMod q)ˣ)
    (hd : d₀ ∣ q) (hdiv : h ∣ q) (hh : h = q / q.gcd (d₀ * (d₁ * t₁) * (d₂ * t₂)))
    (hA : 0 < b.left / (d₁ * t₁ : ℕ)) (hB : 0 < b.right / (d₂ * t₂ : ℕ))
    (hW : ∀ n, ContDiff ℝ ∞ (uncurry (W n)))
    (hS : ∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) :
    let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
    let A := b.left / (d₁ * t₁ : ℕ)
    let B := b.right / (d₂ * t₂ : ℕ)
    ∀ (z : (ZMod h)ˣ), (z : ZMod h) = ((V / q.gcd V : ℕ) : ZMod h) →
      smoothChart X b d₀ d₁ d₂ t₁ t₂ W a =
        ∑ n ∈ dividedShort X q h d₀ b,
          b.c (d₀ * n) * (((A * B / h : ℝ) : ℂ) * ∑' p : ℤ × ℤ,
            ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) *
              ZMod.stdAddChar
                ((↑((-1 : (ZMod h)ˣ) * z⁻¹ * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
                  (↑(p.1 * p.2) : ZMod h) * invResidue n)) := by
  dsimp only
  intro z hz
  let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
  let A := b.left / (d₁ * t₁ : ℕ)
  let B := b.right / (d₂ * t₂ : ℕ)
  have hd₀ : 0 < d₀ := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have hshort : h ∣ q / d₀ := by
    rw [hh]
    exact ds5_reduced_modulus_dvd hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  unfold smoothChart
  rw [sum_dividedShort hd₀ hshort]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := (mem_dividedShort hd₀ hshort).mp hn
  have hcompact : HasCompactSupport (uncurry (W (d₀ * n))) := by
    apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc)
    intro p hp
    apply hS
    simpa only [Set.mem_prod, not_and_or] using hp
  have hp := ds5_poisson_exact_gcd a A B (W (d₀ * n)) hd hn'.2 hh hA hB (hW _) hcompact
  dsimp only at hp
  simp_rw [residue_phase_eq hdiv z hz (hn'.2.coprime_dvd_right hshort)] at hp
  rw [← hp]
  let G (p : ℤ × ℤ) := e (((a : ZMod q).val : ℝ) * V * n * (p.1 : ℝ) * (p.2 : ℝ) / q)
  rw [smooth_scaled_lattice_sum hA hB (hS _) G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : ZMod.stdAddChar ((a : ZMod q) * ((d₀ * n * d₁ * d₂ * t₁ * t₂ * u * v : ℕ) : ZMod q)) =
      G ((u : ℤ), (v : ℤ)) := by
    calc
      _ = ZMod.stdAddChar (((((a : ZMod q).val * V * n * u * v : ℕ) : ℤ)) : ZMod q) := by
        rw [Int.cast_natCast]
        push_cast
        rw [ZMod.natCast_zmod_val]
        unfold V
        push_cast
        ring
      _ = _ := by
        rw [stdAddChar_int]
        unfold G
        push_cast
        ring
  rw [he]
  ring

end

end Goldbach.DoubleSieve5TypeI2Shell
