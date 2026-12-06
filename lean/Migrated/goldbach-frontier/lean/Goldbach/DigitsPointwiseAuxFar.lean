import Goldbach.DigitsDefs

/-!
# Goldbach.DigitsPointwiseAuxFar: the nearest-integer calculus for `dg_pointwise` (module M5)

Everything here is elementary and independent of the digit sets.

* `FarInt δ x`: `x` is at distance `≥ δ` from every integer (the shift-invariant hypothesis
  `∀ j, FarInt (1/q) (g^j θ)` of the recipe).
* `farInt_pow_mul`: `q` squarefree, `q ∤ g`, `gcd(h,q) = 1` give `FarInt (1/q) (g^j (h/q))` for
  every `j` (`q ∤ g^j h`, so `g^j h - n q` is a non-zero integer).
* `exists_good_index`: if `FarInt (1/q) (g^j θ)` for all `j`, some `j ≤ Nat.log g q` has
  `FarInt (1/(2g)) (g^j θ)` ("a run of bad indices has length `≤ log_g q`").
-/

namespace Goldbach

namespace DigitsPointwise

/-- `x` is at distance at least `δ` from every integer. -/
def FarInt (δ x : ℝ) : Prop := ∀ n : ℤ, δ ≤ |x - n|

theorem not_farInt_iff (δ x : ℝ) : ¬ FarInt δ x ↔ ∃ n : ℤ, |x - n| < δ := by
  unfold FarInt
  simp only [not_forall, not_le]

/-- `q` squarefree, `q ∤ g`, `gcd(h, q) = 1` imply `q ∤ g^j h`. -/
theorem not_dvd_pow_mul (g q h : ℕ) (hq : Squarefree q) (hqg : ¬ q ∣ g) (hc : Nat.Coprime h q)
    (j : ℕ) : ¬ q ∣ g ^ j * h := by
  intro hdvd
  have h1 : q ∣ g ^ j := Nat.Coprime.dvd_of_dvd_mul_right hc.symm hdvd
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h2 : q = 1 := Nat.dvd_one.1 (by simpa using h1)
    exact hqg (h2 ▸ one_dvd g)
  · exact hqg ((hq.dvd_pow_iff_dvd (Nat.pos_iff_ne_zero.1 hj)).1 h1)

/-- The shift-invariant hypothesis at `θ = h/q`: `‖g^j h / q‖ ≥ 1/q` for every `j`. -/
theorem farInt_pow_mul (g q h : ℕ) (hq : Squarefree q) (hqg : ¬ q ∣ g) (hc : Nat.Coprime h q)
    (j : ℕ) : FarInt (1 / (q : ℝ)) ((g : ℝ) ^ j * ((h : ℝ) / q)) := by
  intro n
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqne : (q : ℝ) ≠ 0 := hqR.ne'
  have hne : ((g : ℤ) ^ j * h - n * q) ≠ 0 := by
    intro h0
    apply not_dvd_pow_mul g q h hq hqg hc j
    have hd : (q : ℤ) ∣ (g : ℤ) ^ j * h := ⟨n, by linarith⟩
    exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ |(((g : ℤ) ^ j * h - n * q : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have e1 : (g : ℝ) ^ j * ((h : ℝ) / q) - n = (((g : ℤ) ^ j * h - n * q : ℤ) : ℝ) / q := by
    push_cast
    field_simp
  rw [e1, abs_div, abs_of_pos hqR]
  gcongr

/-- A run of "bad" indices (`‖g^j θ‖ < 1/(2g)`) has length at most `Nat.log g q`: if
`‖g^j θ‖ ≥ 1/q` for all `j` then some `j ≤ Nat.log g q` has `‖g^j θ‖ ≥ 1/(2g)`. -/
theorem exists_good_index (g q : ℕ) (hg : 2 ≤ g) (hq : 0 < q) (θ : ℝ)
    (hθ : ∀ j : ℕ, FarInt (1 / (q : ℝ)) ((g : ℝ) ^ j * θ)) :
    ∃ j ≤ Nat.log g q, FarInt (1 / (2 * (g : ℝ))) ((g : ℝ) ^ j * θ) := by
  by_contra hcon
  have hbad : ∀ j ≤ Nat.log g q, ∃ n : ℤ, |(g : ℝ) ^ j * θ - n| < 1 / (2 * (g : ℝ)) :=
    fun j hj => (not_farInt_iff _ _).1 (fun hf => hcon ⟨j, hj, hf⟩)
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsmall : 1 / (2 * (g : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨m, hm⟩ := hbad 0 (Nat.zero_le _)
  rw [pow_zero, one_mul] at hm
  have key : ∀ j, j ≤ Nat.log g q → (g : ℝ) ^ j * |θ - m| < 1 / (2 * (g : ℝ)) := by
    intro j
    induction j with
    | zero => intro _; simpa using hm
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      obtain ⟨n, hn⟩ := hbad (j + 1) hj
      have hpos : (0 : ℝ) < (g : ℝ) ^ j := pow_pos hg0 j
      have hA : |(g : ℝ) ^ (j + 1) * θ - (g : ℝ) ^ (j + 1) * m| < 1 / 2 := by
        have e1 : (g : ℝ) ^ (j + 1) * θ - (g : ℝ) ^ (j + 1) * m
            = (g : ℝ) * ((g : ℝ) ^ j * (θ - m)) := by ring
        rw [e1, abs_mul, abs_mul, abs_of_pos hg0, abs_of_pos hpos]
        calc (g : ℝ) * ((g : ℝ) ^ j * |θ - m|) < (g : ℝ) * (1 / (2 * (g : ℝ))) :=
              mul_lt_mul_of_pos_left ih' hg0
          _ = 1 / 2 := by field_simp
      have h3 : n = (g : ℤ) ^ (j + 1) * m := by
        have h4 : |(((n - (g : ℤ) ^ (j + 1) * m : ℤ)) : ℝ)| < 1 := by
          have e2 : (((n - (g : ℤ) ^ (j + 1) * m : ℤ)) : ℝ)
              = ((g : ℝ) ^ (j + 1) * θ - (g : ℝ) ^ (j + 1) * m)
                - ((g : ℝ) ^ (j + 1) * θ - n) := by
            push_cast
            ring
          rw [e2]
          calc _ ≤ |(g : ℝ) ^ (j + 1) * θ - (g : ℝ) ^ (j + 1) * m|
                + |(g : ℝ) ^ (j + 1) * θ - n| := abs_sub _ _
            _ < 1 := by linarith
        have h5 : |(n - (g : ℤ) ^ (j + 1) * m : ℤ)| < 1 := by exact_mod_cast h4
        have h6 := Int.abs_lt_one_iff.1 h5
        linarith
      have h6 : ((n : ℤ) : ℝ) = (g : ℝ) ^ (j + 1) * m := by
        rw [h3]
        push_cast
        ring
      rw [h6] at hn
      have e3 : (g : ℝ) ^ (j + 1) * |θ - m|
          = |(g : ℝ) ^ (j + 1) * θ - (g : ℝ) ^ (j + 1) * m| := by
        rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hg0 _)]
      rw [e3]
      exact hn
  have hL := key (Nat.log g q) le_rfl
  have h0 := hθ 0 m
  rw [pow_zero, one_mul] at h0
  have hlt : q < g ^ (Nat.log g q + 1) := Nat.lt_pow_succ_log_self (by omega) q
  have hltR : (q : ℝ) < (g : ℝ) ^ (Nat.log g q + 1) := by exact_mod_cast hlt
  have hpowpos : (0 : ℝ) < (g : ℝ) ^ (Nat.log g q) := pow_pos hg0 _
  have h7 : (g : ℝ) ^ (Nat.log g q) * (1 / (q : ℝ)) < 1 / (2 * (g : ℝ)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h0 hpowpos.le) hL
  rw [mul_one_div, div_lt_div_iff₀ hqR (by positivity)] at h7
  have h8 : (g : ℝ) ^ (Nat.log g q + 1) = (g : ℝ) ^ (Nat.log g q) * g := pow_succ _ _
  have h9 : (0 : ℝ) < (g : ℝ) ^ (Nat.log g q + 1) := pow_pos hg0 _
  nlinarith [h7, hltR, h8, h9]

end DigitsPointwise

end Goldbach
