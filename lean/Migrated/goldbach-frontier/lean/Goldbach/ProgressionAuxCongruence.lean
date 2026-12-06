import Goldbach.ProgressionAuxResidues
import Goldbach.ModelCountAux1

namespace Goldbach.Progression

open Finset
open scoped Classical

/-- Least residue of the solution of `c + d t ≡ a [MOD l]` when `d` is a unit. -/
noncomputable def residueOffset (l d c a : ℕ) : ℕ :=
  (((d : ZMod l)⁻¹) * ((a : ZMod l) - (c : ZMod l))).val

lemma residueOffset_lt {l : ℕ} (hl : 0 < l) (d c a : ℕ) : residueOffset l d c a < l := by
  let : NeZero l := ⟨hl.ne'⟩
  exact ZMod.val_lt _

lemma linear_residue {l d : ℕ} (hl : 0 < l) (hd : d.Coprime l) (c a t : ℕ) :
    c + d * t ≡ a [MOD l] ↔ t ≡ residueOffset l d c a [MOD l] := by
  let : NeZero l := ⟨hl.ne'⟩
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, residueOffset,
    ZMod.natCast_zmod_val]
  have hunit := ZMod.coe_mul_inv_eq_one d hd
  constructor
  · intro h
    have h' : (d : ZMod l) * (t : ZMod l) = (a : ZMod l) - (c : ZMod l) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact h
    rw [← h', ← mul_assoc, mul_comm ((d : ZMod l)⁻¹), hunit, one_mul]
  · intro h
    rw [h, ← mul_assoc, hunit, one_mul]
    abel

lemma linear_dvd {l d : ℕ} (hl : 0 < l) (hd : d.Coprime l) (c t : ℕ) :
    l ∣ c + d * t ↔ t ≡ residueOffset l d c 0 [MOD l] := by
  rw [← Nat.modEq_zero_iff_dvd, linear_residue hl hd]

def classLength (l v u : ℕ) : ℕ := (u + l - 1 - v) / l

lemma class_index_iff {l v u k : ℕ} (hl : 0 < l) (hv : v < l) :
    k < classLength l v u ↔ v + l * k < u := by
  rw [← Nat.succ_le_iff, classLength, Nat.le_div_iff_mul_le hl,
    Nat.succ_mul, Nat.mul_comm k l]
  omega

lemma sum_residue_class {A : Type*} [AddCommMonoid A] {l v u : ℕ} (hl : 0 < l) (hv : v < l)
    (f : ℕ → A) :
    ∑ t ∈ (range u).filter (fun t => t ≡ v [MOD l]), f t =
      ∑ k ∈ range (classLength l v u), f (v + l * k) := by
  refine sum_nbij' (fun t => t / l) (fun k => v + l * k) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht', hs⟩ := mem_filter.mp ht
    have he : t % l = v := Eq.trans (show t % l = v % l from hs) (Nat.mod_eq_of_lt hv)
    exact mem_range.mpr ((class_index_iff hl hv).mpr (by rw [← he, Nat.mod_add_div]; exact mem_range.mp ht'))
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr ((class_index_iff hl hv).mp (mem_range.mp hk)), ?_⟩
    rw [Nat.mul_comm l k, Nat.add_mul_modulus_modEq_iff]
  · intro t ht
    have hs : t % l = v % l := (mem_filter.mp ht).2
    have he : t % l = v := hs.trans (Nat.mod_eq_of_lt hv)
    rw [← he, Nat.mod_add_div]
  · intro k _
    rw [Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hv, zero_add]
  · intro t ht
    have hs : t % l = v % l := (mem_filter.mp ht).2
    have he : t % l = v := hs.trans (Nat.mod_eq_of_lt hv)
    rw [← he, Nat.mod_add_div]

lemma class_length_approx {l v u : ℕ} (hl : 0 < l) (hv : v < l) :
    |(classLength l v u : ℝ) - (u : ℝ) / l| ≤ 1 := by
  let K := classLength l v u
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hK : u + l - 1 - v < l * (K + 1) := Nat.lt_mul_div_succ _ hl
  have hK' : l * K ≤ u + l - 1 - v := Nat.mul_div_le _ _
  have hnlo : u ≤ l * K + l := by rw [Nat.mul_add, Nat.mul_one] at hK; omega
  have hnhi : l * K ≤ u + l := by omega
  have hlo : (u : ℝ) ≤ (l : ℝ) * K + l := by exact_mod_cast hnlo
  have hhi : (l : ℝ) * K ≤ u + l := by exact_mod_cast hnhi
  rw [abs_le]
  change -(1 : ℝ) ≤ (K : ℝ) - (u : ℝ) / l ∧ (K : ℝ) - (u : ℝ) / l ≤ 1
  constructor
  · have := (div_le_iff₀ hl').mpr (show (u : ℝ) ≤ ((K : ℝ) + 1) * l by linarith)
    linarith
  · have := (le_div_iff₀ hl').mpr (show ((K : ℝ) - 1) * l ≤ (u : ℝ) by linarith)
    linarith

lemma class_length_full {l v u : ℕ} (hl : 0 < l) (hv : v < l) (hlu : l ∣ u) :
    classLength l v u = u / l := by
  obtain ⟨k, rfl⟩ := hlu
  have h : l * k + l - 1 - v = (l - 1 - v) + l * k := by omega
  rw [classLength, h, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt (show l - 1 - v < l by omega),
    zero_add, Nat.mul_div_cancel_left _ hl]

/-- The error in counting a residue class over a prefix of length `u`. -/
lemma card_range_modEq_approx {l v u : ℕ} (hl : 0 < l) :
    |(((range u).filter (fun t => t ≡ v [MOD l])).card : ℝ) - (u : ℝ) / l| ≤ 1 := by
  have hset : (range u).filter (fun t => t ≡ v [MOD l]) =
      (range u).filter (fun t => t ≡ v % l [MOD l]) := by
    refine filter_congr fun t _ => ?_
    exact ⟨fun h => h.trans (Nat.mod_modEq _ _).symm, fun h => h.trans (Nat.mod_modEq _ _)⟩
  rw [hset, card_eq_sum_ones, sum_residue_class hl (Nat.mod_lt _ hl)]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  exact class_length_approx hl (Nat.mod_lt _ hl)

end Goldbach.Progression
