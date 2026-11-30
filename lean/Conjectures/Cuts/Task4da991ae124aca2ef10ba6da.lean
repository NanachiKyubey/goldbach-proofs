import Mathlib

theorem Conjectures.Cuts.Task4da991ae124aca2ef10ba6da : (by
  exact let allowed := fun M r : ℤ =>
      (M % 6=0 ∧ (r=1 ∨ r=5)) ∨ (M % 6=3 ∧ (r=2 ∨ r=4)) ∨
      ((M % 6=1 ∨ M % 6=5) ∧ r=0) ∨ ((M % 6=2 ∨ M % 6=4) ∧ r=3)
    ∀ M h : ℤ, 0 ≤ h → 3 < M-h → Nat.Prime (M-h).toNat → Nat.Prime (M+h).toNat →
      allowed M (h % 6)) := by
  intro allowed M h hh hlarge hp hq
  have unit (z : ℤ) (hz : 3 < z) (prime : Nat.Prime z.toNat) : z % 6=1 ∨ z % 6=5 := by
    have e := prime.eq_two_or_odd
    have zcast : (z.toNat:ℤ)=z := Int.toNat_of_nonneg (by omega)
    have hd : ¬ 3 ∣ z.toNat := fun v => by
      have hs := ((Nat.dvd_prime prime).mp v).resolve_left (by decide)
      omega
    have h2 : (z.toNat % 6) % 2=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]; omega
    have h3 : (z.toNat % 6) % 3≠0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
      exact fun he => hd (Nat.dvd_of_mod_eq_zero he)
    have bound := Nat.mod_lt z.toNat (by decide : 0<6)
    have U : z.toNat % 6=1 ∨ z.toNat % 6=5 := by interval_cases e : z.toNat % 6 <;> simp_all
    rw [←zcast]
    exact_mod_cast U
  have l := unit (M-h) hlarge hp
  have r := unit (M+h) (by omega) hq
  rw [Int.sub_emod] at l
  rw [Int.add_emod] at r
  have hm₀ := Int.emod_nonneg M (by decide : (6:ℤ)≠0)
  have hm₆ := Int.emod_lt_of_pos M (by decide : (0:ℤ)<6)
  have hh₀ := Int.emod_nonneg h (by decide : (6:ℤ)≠0)
  have hh₆ := Int.emod_lt_of_pos h (by decide : (0:ℤ)<6)
  dsimp [allowed]
  interval_cases eM : M % 6 <;> interval_cases eh : h % 6 <;> norm_num at *
