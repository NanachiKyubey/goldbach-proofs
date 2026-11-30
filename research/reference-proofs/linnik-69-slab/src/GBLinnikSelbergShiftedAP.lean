import GBLinnikSelbergWeightedProgression

open Finset
open scoped Classical
noncomputable section
namespace GBLinnikSelbergShiftedAP

lemma residue_eq_dvd_add (q h n : ℕ) [NeZero q] :
    n % q = ((-(h:ZMod q)).val) % q ↔ q ∣ n+h := by
  rw [← ZMod.natCast_eq_natCast_iff' n ((-(h:ZMod q)).val) q,
    ZMod.natCast_zmod_val, ← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

theorem shifted_ap_error (q h : ℕ) [NeZero q] (hh : Nat.Coprime h q)
    (R : Finset ℕ) (w : ℕ → ℝ) (A B : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ R, χ (k : ZMod q) * (w k : ℂ)) -
        (if χ = 1 then (A : ℂ) else 0)‖ ≤ B) :
    |(∑ k ∈ R, if q∣k+h then w k else 0) - A/(q.totient:ℝ)| ≤ B := by
  let a := (-(h:ZMod q)).val
  have ha : Nat.Coprime a q := by
    apply (ZMod.isUnit_iff_coprime a q).mp
    dsimp [a]
    rw [ZMod.natCast_zmod_val]
    exact ((ZMod.isUnit_iff_coprime h q).mpr hh).neg
  have he := GBLinnikSelbergWeightedProgression.weighted_progression_error q a ha R w A B hχ
  rw [Finset.sum_filter] at he
  convert he using 3
  apply sum_congr rfl
  intro k hk
  have hk' : k % q = a % q ↔ q ∣ k + h := residue_eq_dvd_add q h k
  by_cases hd : q ∣ k+h <;> simp [hd, hk']
end GBLinnikSelbergShiftedAP
#print axioms GBLinnikSelbergShiftedAP.shifted_ap_error
