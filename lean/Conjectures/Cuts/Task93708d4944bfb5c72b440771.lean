import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Cuts.Task93708d4944bfb5c72b440771 :
    ∀ (x1 x2 : ℕ),   (0 : ℕ) < x1 →     x1 < x2 →       x1.Coprime x2 →         Even (x2 - x1) →           have x7 : ℕ := (x2 - x1) / (2 : ℕ);           have x8 : ℕ := (x2 + x1) / (2 : ℕ);           (0 : ℕ) < x7 ∧ x7 < x8 ∧ x7.Coprime x8 ∧ Odd (x8 - x7) ∧ x8 - x7 = x1 ∧ x8 + x7 = x2 ∧ x2 ≤ (2 : ℕ) * x8 := by
  intro u v hu huv hcop he
  let a := (v-u)/2
  let b := (v+u)/2
  change 0 < a ∧ a < b ∧ a.Coprime b ∧ Odd (b-a) ∧ b-a = u ∧ b+a = v ∧ v ≤ 2*b
  obtain ⟨k, hk⟩ := he
  have hd : b-a = u := by dsimp [a,b]; omega
  have hs : b+a = v := by dsimp [a,b]; omega
  have hg₁ : a.gcd b ∣ u := hd ▸ Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  have hg₂ : a.gcd b ∣ v := hs ▸ Nat.dvd_add (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  have hg : a.Coprime b := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg₁ hg₂)
  have ho : Odd u := by
    refine ⟨u/2, ?_⟩
    by_contra h
    have h₂u : 2 ∣ u := by omega
    have h₂v : 2 ∣ v := by omega
    have : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h₂u h₂v
    omega
  refine ⟨?_, ?_, hg, hd ▸ ho, hd, hs, ?_⟩ <;> dsimp [a,b] <;> omega
