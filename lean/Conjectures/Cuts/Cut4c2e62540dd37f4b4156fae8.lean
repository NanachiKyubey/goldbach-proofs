import Mathlib

-- child 1 zh: 初始筛上界：存在常数 C>0，使大 x 的 z₀ 筛余计数 R 不超过 C·x/√(log x)。
-- child 1 en: Initial sieve upper bound: some C>0 has the z0-sifted count R at most C*x/sqrt(log x) for large x.
-- child 2 zh: 终端带下界：存在常数 c>0，使大 x 且 z 落在立方窗口内时，终端带计数 Z 至少为 c·x/√(log x)。
-- child 2 en: Terminal band lower bound: some c>0 has the terminal count Z at least c*x/sqrt(log x) for large x in the cube window.

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Cut4c2e62540dd37f4b4156fae8
    (h₁ : let F := fun k : ℕ => 4*k^2+1; let z₀ := fun x : ℕ => Nat.nthRoot 5 (x^2); let K := fun x : ℕ => Finset.Ioc (x/2) x; let R := fun x : ℕ => (K x).filter (fun k => z₀ x < (F k).minFac); ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ((R x).card : ℝ) ≤ C * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)))
    (h₂ : let F := fun k : ℕ => 4*k^2+1; let K := fun x : ℕ => Finset.Ioc (x/2) x; let Z := fun x z : ℕ => (K x).filter (fun k => z < (F k).minFac); ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → 4*x^2+1 ≤ z^3 → (z-1)^3 < 4*x^2+1 → c * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)) ≤ ((Z x z).card : ℝ)) :
    (∃ a : ℝ, 0≤a ∧ a<1 ∧ ∃ N : ℕ, ∀ x z : ℕ, N≤x → 4*x^2+1≤z^3 → (z-1)^3<4*x^2+1 → let F := fun k : ℕ => 4*k^2+1; let z₀ := Nat.nthRoot 5 (x^2); let H := x / (Nat.log 2 (2+x))^2; let K := Finset.Ioc (x/2) x; let R := (K.filter fun k => z₀ < (F k).minFac).card; ((K.filter fun k => 2*z₀ < (F k).minFac ∧ (F k).minFac≤z).card : ℝ) ≤ a*R) := by
  obtain ⟨C, hC, N₁, hN₁⟩ := h₁
  obtain ⟨c, hc, N₂, hN₂⟩ := h₂
  let d : ℝ := min (c / C) (1 / 2)
  have hdpos : 0 < d := lt_min (div_pos hc hC) (by norm_num)
  have hdhalf : d ≤ 1 / 2 := min_le_right _ _
  have hdC : d * C ≤ c := by
    have hle : d ≤ c / C := min_le_left _ _
    calc d * C ≤ (c / C) * C := mul_le_mul_of_nonneg_right hle hC.le
      _ = c := div_mul_cancel₀ c hC.ne'
  refine ⟨1 - d, by linarith, by linarith, max (max N₁ N₂) 3, ?_⟩
  intro x z hx hz1 hz2
  intro F z₀ H K R
  have hx3 : 3 ≤ x := le_trans (le_max_right (max N₁ N₂) 3) hx
  have hxN₁ : N₁ ≤ x := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 3)) hx
  have hxN₂ : N₂ ≤ x := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 3)) hx
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hsq : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.mpr hlog
  have hL : 0 ≤ (x : ℝ) / Real.sqrt (Real.log (x : ℝ)) :=
    div_nonneg (Nat.cast_nonneg x) hsq.le
  have hR : ((R : ℕ) : ℝ) ≤ C * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)) := hN₁ x hxN₁
  have hZ : c * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)) ≤
      (((K.filter (fun k => z < (F k).minFac)).card : ℕ) : ℝ) := hN₂ x z hxN₂ hz1 hz2
  have hRb : ((R : ℕ) : ℝ) ≤ C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
    calc ((R : ℕ) : ℝ) ≤ C * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)) := hR
      _ = C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by ring
  have hsurv : d * ((R : ℕ) : ℝ) ≤
      (((K.filter (fun k => z < (F k).minFac)).card : ℕ) : ℝ) := by
    calc d * ((R : ℕ) : ℝ) ≤ d * (C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ)))) :=
          mul_le_mul_of_nonneg_left hRb hdpos.le
      _ = (d * C) * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by ring
      _ ≤ c * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) :=
          mul_le_mul_of_nonneg_right hdC hL
      _ = c * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)) := by ring
      _ ≤ (((K.filter (fun k => z < (F k).minFac)).card : ℕ) : ℝ) := hZ
  have hpow : ∀ {a b n : ℕ}, 0 < n → a ^ n ≤ b ^ n → a ≤ b := by
    intro a b n hn h
    by_contra hab
    have hp1 : b + 1 ≤ a := by omega
    have hp2 : (b + 1) ^ n ≤ a ^ n := Nat.pow_le_pow_left hp1 n
    have hp3 : b ^ n < (b + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have hz₀' : 2 * Nat.nthRoot 5 (x ^ 2) ≤ z := by
    have hx0 : x ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have h5 : Nat.nthRoot 5 (x ^ 2) ^ 5 ≤ x ^ 2 :=
      Nat.pow_nthRoot_le (n := 5) (a := x ^ 2) (Or.inl (by norm_num))
    have h15 : Nat.nthRoot 5 (x ^ 2) ^ 15 ≤ x ^ 6 := by
      calc Nat.nthRoot 5 (x ^ 2) ^ 15 = (Nat.nthRoot 5 (x ^ 2) ^ 5) ^ 3 := by ring
        _ ≤ (x ^ 2) ^ 3 := Nat.pow_le_pow_left h5 3
        _ = x ^ 6 := by ring
    have hx4 : 32 ≤ x ^ 4 := by
      have h : 3 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx3 4
      omega
    have hp5 : (2 * Nat.nthRoot 5 (x ^ 2) ^ 3) ^ 5 ≤ (x ^ 2) ^ 5 := by
      calc (2 * Nat.nthRoot 5 (x ^ 2) ^ 3) ^ 5 = 32 * Nat.nthRoot 5 (x ^ 2) ^ 15 := by ring
        _ ≤ 32 * x ^ 6 := Nat.mul_le_mul_left 32 h15
        _ ≤ x ^ 4 * x ^ 6 := Nat.mul_le_mul_right (x ^ 6) hx4
        _ = (x ^ 2) ^ 5 := by ring
    have hle : 2 * Nat.nthRoot 5 (x ^ 2) ^ 3 ≤ x ^ 2 := hpow (by norm_num) hp5
    have h8 : 8 * Nat.nthRoot 5 (x ^ 2) ^ 3 ≤ 4 * x ^ 2 := by omega
    have hcube : (2 * Nat.nthRoot 5 (x ^ 2)) ^ 3 ≤ z ^ 3 := by
      have hthis : (2 * Nat.nthRoot 5 (x ^ 2)) ^ 3 = 8 * Nat.nthRoot 5 (x ^ 2) ^ 3 := by ring
      omega
    exact hpow (by norm_num) hcube
  have hz₀ : 2 * z₀ ≤ z := hz₀'
  have hpart : ∀ (s : Finset ℕ) (g : ℕ → ℕ) (lo hi : ℕ), lo ≤ hi →
      (s.filter (fun k => lo < (g k).minFac)).card =
        (s.filter (fun k => hi < (g k).minFac)).card +
          (s.filter (fun k => lo < (g k).minFac ∧ (g k).minFac ≤ hi)).card := by
    intro s g lo hi hlohi
    let upper := s.filter (fun k => hi < (g k).minFac)
    let band := s.filter (fun k => lo < (g k).minFac ∧ (g k).minFac ≤ hi)
    have hpartition :
        s.filter (fun k => lo < (g k).minFac) = upper ∪ band := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union, upper, band]
      constructor
      · intro hk
        by_cases hupper : hi < (g k).minFac
        · exact Or.inl ⟨hk.1, hupper⟩
        · exact Or.inr ⟨hk.1, hk.2, Nat.le_of_not_gt hupper⟩
      · rintro (⟨hks, hupper⟩ | ⟨hks, hlo, _⟩)
        · exact ⟨hks, lt_of_le_of_lt hlohi hupper⟩
        · exact ⟨hks, hlo⟩
    have hdisjoint : Disjoint upper band := by
      refine Finset.disjoint_left.mpr ?_
      intro k hkupper hkband
      have hupper : hi < (g k).minFac := (Finset.mem_filter.mp hkupper).2
      have hband : (g k).minFac ≤ hi := (Finset.mem_filter.mp hkband).2.2
      exact (not_lt_of_ge hband) hupper
    rw [hpartition, Finset.card_union_of_disjoint hdisjoint]
  have hpa := hpart K F z₀ (2 * z₀) (by omega)
  have hpb := hpart K F (2 * z₀) z hz₀
  have hsum : ((K.filter (fun k => 2 * z₀ < (F k).minFac ∧ (F k).minFac ≤ z)).card : ℕ) +
      ((K.filter (fun k => z < (F k).minFac)).card : ℕ) ≤
      ((K.filter (fun k => z₀ < (F k).minFac)).card : ℕ) := by
    omega
  have hsumR : ((K.filter (fun k => 2 * z₀ < (F k).minFac ∧ (F k).minFac ≤ z)).card : ℕ) +
      ((K.filter (fun k => z < (F k).minFac)).card : ℕ) ≤ (R : ℕ) := hsum
  have hcast : (((K.filter (fun k => 2 * z₀ < (F k).minFac ∧ (F k).minFac ≤ z)).card : ℝ) +
      ((K.filter (fun k => z < (F k).minFac)).card : ℝ)) ≤ ((R : ℕ) : ℝ) := by
    have h1 : (((K.filter (fun k => 2 * z₀ < (F k).minFac ∧ (F k).minFac ≤ z)).card +
        (K.filter (fun k => z < (F k).minFac)).card : ℕ) : ℝ) ≤ ((R : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsumR
    rw [Nat.cast_add] at h1
    exact h1
  linarith
