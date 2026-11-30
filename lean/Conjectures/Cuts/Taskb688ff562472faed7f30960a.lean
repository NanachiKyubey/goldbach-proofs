import Mathlib

theorem Conjectures.Cuts.Taskb688ff562472faed7f30960a : (∀ (x1 x2 x3 x4 x5 x6 x7 : ℕ), Nat.Prime x2 → Nat.Prime x3 → Nat.Prime x4 → x3 < x4 → ¬x3 ∣ x1 → x1 = x2 + x3 * x4 → x2 ∣ x1 → Nat.Prime x5 → Nat.Prime x6 → Nat.Prime x7 → x6 < x7 → ¬x6 ∣ x1 → x1 = x5 + x6 * x7 → x5 ∣ x1 → x2 = x5) := by
  intro n p r v q s w hp hr hv hrv hrn hn hpn hq hs hw hsw hsn hn' hqn
  have shape {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
      (hbc : b < c) (hbn : ¬ b ∣ n) (he : n = a + b * c) (han : a ∣ n) :
      n = a * (b + 1) ∧ b + 1 ≤ a := by
    have hprod : a ∣ b * c := by
      have h := Nat.dvd_sub han (dvd_refl a)
      simpa only [he, Nat.add_sub_cancel_left] using h
    have hac : a = c := by
      rcases ha.dvd_mul.mp hprod with hab | hac
      · rcases (Nat.dvd_prime hb).mp hab with h | h
        · exact (ha.ne_one h).elim
        · exact (hbn (h ▸ han)).elim
      · exact ((Nat.dvd_prime hc).mp hac).resolve_left ha.ne_one
    constructor
    · calc
        n = a + b * a := by rw [he, hac]
        _ = a * (b + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a b, Nat.add_comm]
    · omega
  obtain ⟨h₁, h₂⟩ := shape hp hr hv hrv hrn hn hpn
  obtain ⟨h₃, h₄⟩ := shape hq hs hw hsw hsn hn' hqn
  by_contra he
  have hle : p ≤ s + 1 := by
    have h : p ∣ q * (s + 1) := h₃ ▸ hpn
    rcases hp.dvd_mul.mp h with h | h
    · exact (he (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)).elim
    · exact Nat.le_of_dvd (by omega) h
  have hle' : q ≤ r + 1 := by
    have h : q ∣ p * (r + 1) := h₁ ▸ hqn
    rcases hq.dvd_mul.mp h with h | h
    · exact (he (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one).symm).elim
    · exact Nat.le_of_dvd (by omega) h
  exact he (le_antisymm (hle.trans h₄) (hle'.trans h₂))
