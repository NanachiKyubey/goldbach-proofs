import Mathlib

-- child 1 zh: 判定每个四的幂缩放层在所有有限模数上同时可解的充要模九条件。
-- child 1 en: Characterize simultaneous unit-valued norm solutions at every finite modulus on each power-of-four layer.
-- child 2 zh: 只对缩放因子的固定幂不超过区间长度的范围，估计处处局部可解、却在共同平方根筛界下没有平方和拆分的偶数。
-- child 2 en: Obtain a uniform power saving for locally soluble cores without a bounded norm split surviving the common square-root sieve, when a fixed power of the dilation is at most the length.
theorem Conjectures.Cuts.Cut364e76647e65a7b6f5482955
    (hLocal :
      let loc := fun w n : ℕ => ∃ a b c d : ℕ,
        (a^2+b^2+1)+(c^2+d^2+1) ≡ n [MOD w] ∧
        (a^2+b^2+1).Coprime w ∧ (c^2+d^2+1).Coprime w
      ∀ k m : ℕ, Even m →
        ((∀ w : ℕ, 0 < w → loc w (4^k*m+2)) ↔ (m % 9 ≠ 3 ∧ m % 9 ≠ 6)))
    (hSieve :
      let loc := fun w n : ℕ => ∃ a b c d : ℕ,
        (a^2+b^2+1)+(c^2+d^2+1) ≡ n [MOD w] ∧
        (a^2+b^2+1).Coprime w ∧ (c^2+d^2+1).Coprime w
      let sift := fun B v : ℕ => 1 < v ∧ ∀ p : ℕ, p.Prime → p ≤ B → p ∣ v → p=v
      let survives := fun k M m : ℕ => ∃ u v : ℕ, u+v=m ∧
        (∃ a b : ℕ, u=a^2+b^2) ∧ (∃ a b : ℕ, v=a^2+b^2) ∧
        sift (Nat.sqrt (4^k*M+1)) (4^k*u+1) ∧ sift (Nat.sqrt (4^k*M+1)) (4^k*v+1)
      ∃ (D : ℕ) (σ C : ℝ), 0 < D ∧ 0 < σ ∧ σ < 1 ∧ 1 ≤ C ∧
        ∀ k M : ℕ, 1 ≤ M → (4^k)^D ≤ M →
          ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
            (∀ m ∈ S, Even m ∧ ¬8 ∣ m ∧ (∀ w : ℕ, 0 < w → loc w (4^k*m+2)) ∧
              ¬survives k M m) → (S.card : ℝ) ≤ C*(M:ℝ)^(1-σ)) :
    (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : ℕ), x3 + x4 = x2 ∧ (∃ (x5 : ℕ) (x6 : ℕ), x3 = x5 ^ (2 : ℕ) + x6 ^ (2 : ℕ)) ∧ (∃ (x5 : ℕ) (x6 : ℕ), x4 = x5 ^ (2 : ℕ) + x6 ^ (2 : ℕ)) ∧ Nat.Prime ((4 : ℕ) ^ x1 * x3 + (1 : ℕ)) ∧ Nat.Prime ((4 : ℕ) ^ x1 * x4 + (1 : ℕ)); have x2 : ℕ → ℕ → Prop := fun (x2 x3 : ℕ) => Even x3 ∧ ¬(8 : ℕ) ∣ x3 ∧ x3 % (9 : ℕ) ≠ (3 : ℕ) ∧ x3 % (9 : ℕ) ≠ (6 : ℕ) ∧ ¬x1 x2 x3; ∃ (x3 : ℕ) (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (1 : ℝ) ≤ x5 ∧ ∀ (x6 x7 : ℕ), (1 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (∀ x11 ∈ x9, x2 x6 x11) → ↑x9.card ≤ x5 * ((4 : ℝ) ^ x6) ^ x3 * ↑x7 ^ ((1 : ℝ) - x4)) := by
  intro core bad
  obtain ⟨D,σ,C,hD,hσ,hσ1,hC,hrange⟩ := hSieve
  refine ⟨D,σ,C,hσ,hσ1,hC,?_⟩
  intro k M hM S hS hbad
  have hMreal : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hpow : (1:ℝ) ≤ (M:ℝ)^(1-σ) := Real.one_le_rpow hMreal (by linarith)
  have hscale : (1:ℝ) ≤ ((4:ℝ)^k)^D := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
  by_cases hsmall : (4^k)^D ≤ M
  · have valid {z : ℕ} (hz : z ≤ 4^k*M+1) (hz' : 1 < z)
        (hs : ∀ p : ℕ, p.Prime → p ≤ (4^k*M+1).sqrt → p ∣ z → p=z) : z.Prime := by
      by_contra hn
      have hp := Nat.minFac_prime (show z ≠ 1 by omega)
      have hsq := (Nat.minFac_sq_le_self (by omega : 0 < z) hn).trans hz
      have hle := Nat.le_sqrt.mpr (by simpa only [pow_two] using hsq)
      have he := hs _ hp hle (Nat.minFac_dvd z)
      exact hn (he ▸ hp)
    have h := hrange k M hM hsmall S hS (by
      intro m hm
      obtain ⟨he,h8,h3,h6,hfail⟩ := hbad m hm
      refine ⟨he,h8,(hLocal k m he).mpr ⟨h3,h6⟩,?_⟩
      rintro ⟨u,v,huv,hu,hv,hp,hq⟩
      have hmM := (Finset.mem_Icc.mp (hS hm)).2
      have hl (x : ℕ) (hx : x ≤ M) : 4^k*x+1 ≤ 4^k*M+1 := by gcongr
      exact hfail ⟨u,v,huv,hu,hv,valid (hl u (by omega)) hp.1 hp.2,
        valid (hl v (by omega)) hq.1 hq.2⟩)
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hscale) (by positivity))
  · have hcard : S.card ≤ M := by simpa [Nat.card_Icc] using Finset.card_le_card hS
    have hlarge : (M:ℝ) ≤ ((4:ℝ)^k)^D := by exact_mod_cast (le_of_not_ge hsmall)
    calc
      _ ≤ (M:ℝ) := Nat.cast_le.mpr hcard
      _ ≤ ((4:ℝ)^k)^D := hlarge
      _ ≤ C*((4:ℝ)^k)^D := le_mul_of_one_le_left (by positivity) hC
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
