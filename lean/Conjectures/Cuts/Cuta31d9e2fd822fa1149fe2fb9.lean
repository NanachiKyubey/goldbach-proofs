import Mathlib

/- B13 Fourier identities and divisor estimate are adapted from
goldbach-proofs, Conjectures/Goldbach/B13BilateralVaughanReduction.lean,
which attributes the divisor estimate to goldbach-proofs PR #2468,
revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/

open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.Cuts.Cuta31d9e2fd822fa1149fe2fb9 :
  (let P := fun (t : ℝ) => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
    let F := fun (n : ℕ) (x : ℝ) => ⌊(n : ℝ)^x⌋₊
    let D := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
    let WL := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/16) < a ∧ a ≤ F n (1/4) ∧
      max (F n (1/16)) 0 < m / a ∧ m / a ≤ n, (∑ d ∈ a.divisors with F n (1/16) < d,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m / a)
    let WR := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/3) < a ∧ a ≤ F n (2/3) ∧
      F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧ (m / a ≤ F n (111/256)),
      (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ArithmeticFunction.vonMangoldt (m / a)
    let S := fun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) => ∑ m ∈ Finset.Ioo (F n (63/64)) (n-F n (63/64)),
      (a m : ℂ)*P ((m:ℝ)*t)
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → Even n →
      |(∫ t in (0:ℝ)..1, (D n)ᶜ.indicator (fun x =>
        S n (WL n) x * S n (WR n) x * P (-(n:ℝ)*x)) t).re| ≤ ε*n) →
  (let P := fun (t : ℝ) => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
    let F := fun (n : ℕ) (x : ℝ) => ⌊(n : ℝ)^x⌋₊
    let D := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
    let WL := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/16) < a ∧ a ≤ F n (1/4) ∧
      max (F n (1/16)) 0 < m / a ∧ m / a ≤ n, (∑ d ∈ a.divisors with F n (1/16) < d,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m / a)
    let WR := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/3) < a ∧ a ≤ F n (2/3) ∧
      F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧ (F n (111/256) < m / a ∧ m / a ≤ F n (1/2)),
      (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ArithmeticFunction.vonMangoldt (m / a)
    let S := fun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) => ∑ m ∈ Finset.Ioo (F n (63/64)) (n-F n (63/64)),
      (a m : ℂ)*P ((m:ℝ)*t)
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → Even n →
      |(∫ t in (0:ℝ)..1, (D n)ᶜ.indicator (fun x =>
        S n (WL n) x * S n (WR n) x * P (-(n:ℝ)*x)) t).re| ≤ ε*n) →
  (let P := fun (t : ℝ) => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
    let F := fun (n : ℕ) (x : ℝ) => ⌊(n : ℝ)^x⌋₊
    let D := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
    let WL := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/16) < a ∧ a ≤ F n (1/4) ∧
      max (F n (1/16)) 0 < m / a ∧ m / a ≤ n, (∑ d ∈ a.divisors with F n (1/16) < d,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m / a)
    let WR := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/3) < a ∧ a ≤ F n (2/3) ∧
      F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧ (F n (111/256) < m / a ∧ F n (1/2) < m / a),
      (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ArithmeticFunction.vonMangoldt (m / a)
    let S := fun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) => ∑ m ∈ Finset.Ioo (F n (63/64)) (n-F n (63/64)),
      (a m : ℂ)*P ((m:ℝ)*t)
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → Even n →
      |(∫ t in (0:ℝ)..1, (D n)ᶜ.indicator (fun x =>
        S n (WL n) x * S n (WR n) x * P (-(n:ℝ)*x)) t).re| ≤ ε*n) →
  (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 (1 / 3 : ℝ) ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑((256 : ℕ) * x2 x3 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x5 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 x8 x9 : ℕ) => ∑ x10 ∈ x9.divisors with x5 < x10 ∧ x10 ≤ x6 ∧ Max.max (x2 x4 (1 / 16 : ℝ)) x7 < x9 / x10 ∧ x9 / x10 ≤ x8, (∑ x11 ∈ x10.divisors with x2 x4 (1 / 16 : ℝ) < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x9 / x10); have x5 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℕ → ℝ) (x7 : ℝ) => ∑ x8 ∈ Finset.Ioo (x2 x5 (63 / 64 : ℝ)) (x5 - x2 x5 (63 / 64 : ℝ)), (↑(x6 x8) : ℂ) * x1 ((↑x8 : ℝ) * x7); have x6 : ℕ → ℕ := fun (x6 : ℕ) => x2 x6 (33 / 64 : ℝ); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x10)ᶜ.indicator (fun (x14 : ℝ) => x5 x10 (x4 x10 (x2 x10 (1 / 16 : ℝ)) (x2 x10 (1 / 4 : ℝ)) (0 : ℕ) x10) x14 * x5 x10 (x4 x10 (x2 x10 (1 / 3 : ℝ)) (x2 x10 (2 / 3 : ℝ)) (0 : ℕ) (x6 x10)) x14 * x1 (-(↑x10 : ℝ) * x14)) x13).re| ≤ x7 * (↑x10 : ℝ)) := by
  let support (n U : ℕ) : Finset ℕ :=
    (Icc 1 n).filter (fun m => ∃ b, U < b ∧ ¬b.Prime ∧ IsPrimePow b ∧ b ∣ m)

  let multiples (n b : ℕ) : Finset ℕ := (Icc 1 n).filter (b ∣ ·)

  let firstPowerAbove (U p : ℕ) : ℕ := p^(Nat.log p U+1)

  have firstPower_gt {U p : ℕ} (hp : 1 < p) : U < firstPowerAbove U p :=
    Nat.lt_pow_succ_log_self hp U

  have firstPower_dvd {U p k : ℕ} (hU : 0 < U) (hp : 1 < p) (hk : U < p^k) :
      firstPowerAbove U p ∣ p^k := by
    have hlog : p^Nat.log p U ≤ U := Nat.pow_log_le_self p hU.ne'
    have hk' : Nat.log p U < k := by
      by_contra! h
      exact (not_lt_of_ge ((pow_le_pow_right₀ hp.le h).trans hlog)) hk
    exact pow_dvd_pow _ hk'

  have multiples_card_le (n b : ℕ) (hb : 0 < b) : (multiples n b).card ≤ n/b := by
    rw [← show (Icc 1 (n/b)).card = n/b by simp [Nat.card_Icc]]
    refine card_le_card_of_injOn (fun m => m/b) ?_ ?_
    · intro m hm
      obtain ⟨hm', hdiv⟩ := mem_filter.mp (show m∈multiples n b from hm)
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hm'
      have hm0 : 0 < m := by omega
      have hquot : 0 < m/b := Nat.div_pos (Nat.le_of_dvd hm0 hdiv) hb
      exact mem_Icc.mpr ⟨hquot, Nat.div_le_div_right hle⟩
    · intro m hm k hk heq
      have hm' := Nat.div_mul_cancel (mem_filter.mp (show m∈multiples n b from hm)).2
      have hk' := Nat.div_mul_cancel (mem_filter.mp (show k∈multiples n b from hk)).2
      change m/b=k/b at heq
      rw [heq, hk'] at hm'
      exact hm'.symm

  have power_support_subset (n U S Q : ℕ) (hU : 0 < U) (hSq : S^2 ≤ U) :
      support n U ⊆
        ((Ioc S n).biUnion (fun p => multiples n (p^2))) ∪
        ((Icc 2 Q).biUnion (fun p => multiples n (firstPowerAbove U p))) ∪
        ((Ioc Q n).biUnion (fun p => multiples n (p^3))) := by
    intro m hm
    unfold support at hm
    obtain ⟨hint, b, hUb, hnp, hpow, hbm⟩ := mem_filter.mp hm
    obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff b).mp hpow
    have hp2 := hp.two_le
    have hk2 : 2 ≤ k := by
      by_contra! h
      have h1 : k=1 := by omega
      have hp' : p=b := by simpa [h1] using hpk
      exact hnp (hp' ▸ hp)
    have hmp : 0 < m := (mem_Icc.mp hint).1
    have hpn : p ≤ n := by
      have hpb : p ∣ b := by rw [← hpk]; simpa using (pow_dvd_pow p (show 1 ≤ k by omega))
      exact (Nat.le_of_dvd hmp (hpb.trans hbm)).trans (mem_Icc.mp hint).2
    by_cases htwo : k=2
    · have hU2 : U < p^2 := by simpa [← hpk, htwo] using hUb
      have hS : S < p := by
        by_contra! h
        exact (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans hSq)) hU2
      have hpdiv : p^2 ∣ m := by simpa [← hpk, htwo] using hbm
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨p, mem_Ioc.mpr ⟨hS,hpn⟩, mem_filter.mpr ⟨hint,hpdiv⟩⟩))
    · by_cases hsmall : p ≤ Q
      · have hpdiv : firstPowerAbove U p ∣ m :=
          (firstPower_dvd (p := p) (k := k) hU (by omega) (by simpa only [hpk] using hUb)).trans
            (by simpa only [hpk] using hbm)
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_Icc.mpr ⟨hp2,hsmall⟩, mem_filter.mpr ⟨hint,hpdiv⟩⟩))
      · have hpdiv : p^3 ∣ m :=
          (pow_dvd_pow p (show 3 ≤ k by omega)).trans (by simpa only [hpk] using hbm)
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_Ioc.mpr ⟨lt_of_not_ge hsmall,hpn⟩, mem_filter.mpr ⟨hint,hpdiv⟩⟩)

  have support_card_le_three_sums (n U S Q : ℕ) (hU : 0 < U) (hSq : S^2 ≤ U) :
      (support n U).card ≤
        (∑ p ∈ Ioc S n, n/(p^2)) + (∑ p ∈ Icc 2 Q, n/(firstPowerAbove U p)) +
          ∑ p ∈ Ioc Q n, n/(p^3) := by
    have hn (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p∈P, 0 < f p) :
        (P.biUnion (fun p => multiples n (f p))).card ≤ ∑ p ∈ P,n/f p :=
      Finset.card_biUnion_le.trans (sum_le_sum fun p hp => multiples_card_le n (f p) (hP p hp))
    refine (card_le_card (power_support_subset n U S Q hU hSq)).trans ?_
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact hn _ _ (fun p hp => pow_pos (Nat.zero_lt_of_lt (mem_Ioc.mp hp).1) _)
    · exact hn _ _ (fun p hp => hU.trans (firstPower_gt (by have := (mem_Icc.mp hp).1; omega)))
    · exact hn _ _ (fun p hp => pow_pos (Nat.zero_lt_of_lt (mem_Ioc.mp hp).1) _)

  have interval_telescopes (S n : ℕ) (h : S ≤ n) (f : ℕ → ℝ) :
      (∑ p ∈ Ioc S n, (f (p-1)-f p)) = f S-f n := by
    induction n with
    | zero =>
        have hs : S=0 := by omega
        simp [hs]
    | succ n ih =>
        by_cases hs : S ≤ n
        · rw [sum_Ioc_succ_top hs, ih hs]
          simp
        · have hh : S=n+1 := by omega
          simp [hh]

  have square_tail_le (S n : ℕ) (hS : 0 < S) :
      (∑ p ∈ Ioc S n, (1:ℝ)/(p:ℝ)^2) ≤ 1/(S:ℝ) := by
    by_cases hn : S ≤ n
    · calc
        _ ≤ ∑ p ∈ Ioc S n, ((1:ℝ)/((p-1:ℕ):ℝ) - 1/(p:ℝ)) := by
          apply sum_le_sum
          intro p hp
          have h₂ : 2 ≤ p := by have := (mem_Ioc.mp hp).1; omega
          have hp' : (2:ℝ) ≤ p := by exact_mod_cast h₂
          have hp0 : (0:ℝ) < p := by linarith
          have hm : (0:ℝ) < (p:ℝ)-1 := by linarith
          rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
          field_simp
          nlinarith
        _ = _ - 1/(n:ℝ) := interval_telescopes S n hn (fun p => 1/(p:ℝ))
        _ ≤ _ := sub_le_self _ (by positivity)
    · have hempty : Ioc S n = ∅ := by ext p; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [hempty, sum_empty]
      positivity

  have cube_tail_le (Q n : ℕ) (hQ : 0 < Q) :
      (∑ p ∈ Ioc Q n, (1:ℝ)/(p:ℝ)^3) ≤ 1/(Q:ℝ)^2 := by
    have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
    calc
      _ ≤ ∑ p ∈ Ioc Q n, (1/(Q:ℝ))*(1/(p:ℝ)^2) := by
        apply sum_le_sum
        intro p hp
        have hp' : (Q:ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp hp).1.le
        have hp0 : (0:ℝ) < p := hQr.trans_le hp'
        calc
          _ = (1/(p:ℝ))*(1/(p:ℝ)^2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hQr hp') (by positivity)
      _ = (1/(Q:ℝ))*(∑ p ∈ Ioc Q n, (1:ℝ)/(p:ℝ)^2) := (mul_sum ..).symm
      _ ≤ (1/(Q:ℝ))*(1/(Q:ℝ)) := mul_le_mul_of_nonneg_left (square_tail_le Q n hQ) (by positivity)
      _ = _ := by rw [← pow_two, div_pow, one_pow]

  have cast_div_le (n b : ℕ) (hb : 0 < b) : ((n/b : ℕ):ℝ) ≤ (n:ℝ)/(b:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mpr
    exact_mod_cast Nat.div_mul_le_self n b

  have support_card_le (n U S Q : ℕ) (hU : 0 < U) (hS : 0 < S) (hQ : 0 < Q)
      (hSq : S^2 ≤ U) :
      ((support n U).card : ℝ) ≤ (n:ℝ)/S + (Q:ℝ)*((n:ℝ)/U) + (n:ℝ)/(Q:ℝ)^2 := by
    have hs : (∑ p ∈ Ioc S n, ((n/(p^2):ℕ):ℝ)) ≤ (n:ℝ)/S := by
      calc
        _ ≤ ∑ p ∈ Ioc S n, (n:ℝ)*((1:ℝ)/(p:ℝ)^2) := by
          apply sum_le_sum
          intro p hp
          have hp0 : 0 < p := Nat.zero_lt_of_lt (mem_Ioc.mp hp).1
          have h := cast_div_le n (p^2) (by positivity)
          push_cast at h
          simpa only [div_eq_mul_inv, one_mul] using h
        _ = (n:ℝ)*(∑ p ∈ Ioc S n, (1:ℝ)/(p:ℝ)^2) := (mul_sum ..).symm
        _ ≤ _ := by rw [show (n:ℝ)/S = (n:ℝ)*(1/(S:ℝ)) by ring]; gcongr; exact square_tail_le S n hS
    have hq : (∑ p ∈ Ioc Q n, ((n/(p^3):ℕ):ℝ)) ≤ (n:ℝ)/(Q:ℝ)^2 := by
      calc
        _ ≤ ∑ p ∈ Ioc Q n, (n:ℝ)*((1:ℝ)/(p:ℝ)^3) := by
          apply sum_le_sum
          intro p hp
          have hp0 : 0 < p := Nat.zero_lt_of_lt (mem_Ioc.mp hp).1
          have h := cast_div_le n (p^3) (by positivity)
          push_cast at h
          simpa only [div_eq_mul_inv, one_mul] using h
        _ = (n:ℝ)*(∑ p ∈ Ioc Q n, (1:ℝ)/(p:ℝ)^3) := (mul_sum ..).symm
        _ ≤ _ := by rw [show (n:ℝ)/(Q:ℝ)^2 = (n:ℝ)*(1/(Q:ℝ)^2) by ring]; gcongr; exact cube_tail_le Q n hQ
    have hsmall : (∑ p ∈ Icc 2 Q, ((n/(firstPowerAbove U p):ℕ):ℝ)) ≤ (Q:ℝ)*((n:ℝ)/U) := by
      calc
        _ ≤ ∑ _p ∈ Icc 2 Q, (n:ℝ)/U := by
          apply sum_le_sum
          intro p hp
          have h := firstPower_gt (U := U) (p := p) (by have := (mem_Icc.mp hp).1; omega)
          exact (cast_div_le n (firstPowerAbove U p) (hU.trans h)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hU) (by exact_mod_cast h.le))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show (Icc 2 Q).card ≤ Q by rw [Nat.card_Icc]; omega)
    have hcard : ((support n U).card : ℝ) ≤
        (∑ p ∈ Ioc S n, ((n/(p^2):ℕ):ℝ)) + (∑ p ∈ Icc 2 Q, ((n/(firstPowerAbove U p):ℕ):ℝ)) +
          ∑ p ∈ Ioc Q n, ((n/(p^3):ℕ):ℝ) := by exact_mod_cast support_card_le_three_sums n U S Q hU hSq
    exact hcard.trans (add_le_add (add_le_add hs hsmall) hq)

  let targetDivisorSupport (n U : ℕ) : Finset ℕ :=
    ((n.divisors).filter (fun b => U<b)).biUnion (multiples n)

  have target_divisor_support_card_le (n U : ℕ) (hU : 0 < U) :
      ((targetDivisorSupport n U).card : ℝ) ≤ (n.divisors.card : ℝ)*((n:ℝ)/U) := by
    let indices := (n.divisors).filter (fun b => U<b)
    have hcount : (targetDivisorSupport n U).card ≤ ∑ b ∈ indices,(multiples n b).card :=
      card_biUnion_le
    calc
      _ ≤ ∑ b ∈ indices, ((multiples n b).card : ℝ) := by exact_mod_cast hcount
      _ ≤ ∑ _b ∈ indices, (n:ℝ)/U := by
        apply sum_le_sum
        intro b hb
        have hUb := (mem_filter.mp hb).2
        have hb' := hU.trans hUb
        have hNat : ((multiples n b).card : ℝ) ≤ ((n/b : ℕ):ℝ) := by exact_mod_cast multiples_card_le n b hb'
        exact (hNat.trans (cast_div_le n b hb')).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hU) (by exact_mod_cast hUb.le))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_filter_le (s := n.divisors) (p := fun b => U < b)

  let primeOnlyWeight (n U l u q m : ℕ) : ℝ :=
    ∑ a ∈ m.divisors with l < a ∧ a ≤ u ∧ U < m/a ∧ m/a ≤ q ∧ (m/a).Prime ∧ ¬m/a ∣ n,
      (∑ d ∈ a.divisors with U < d, ((ArithmeticFunction.moebius d : ℤ):ℝ)) *
        ArithmeticFunction.vonMangoldt (m/a)

  let quotientWeight (U l u q m : ℕ) : ℝ :=
    ∑ a ∈ m.divisors with l < a ∧ a ≤ u ∧ U < m/a ∧ m/a ≤ q,
      (∑ d ∈ a.divisors with U < d, ((ArithmeticFunction.moebius d : ℤ):ℝ)) *
        ArithmeticFunction.vonMangoldt (m/a)

  have masked_weight_bound (n U m : ℕ) (hn : 0 < n) (hm : m ≤ n)
      (P : ℕ → Prop) [DecidablePred P] :
      |∑ a ∈ m.divisors with P a,
        (∑ d ∈ a.divisors with U < d, ((ArithmeticFunction.moebius d : ℤ):ℝ)) *
          ArithmeticFunction.vonMangoldt (m/a)| ≤ (m.divisors.card : ℝ)^2*Real.log n := by
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hlog := Real.log_nonneg hnR
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ m.divisors.filter P, (m.divisors.card : ℝ)*Real.log n := by
        apply sum_le_sum
        intro a ha
        have h_a := (mem_filter.mp ha).1
        have hm0 : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors h_a)
        have ha0 := Nat.pos_of_mem_divisors h_a
        have hquot := Nat.div_pos (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors h_a)) ha0
        have hMangoldt : ArithmeticFunction.vonMangoldt (m/a) ≤ Real.log n :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hquot)
            (by exact_mod_cast (Nat.div_le_self m a).trans hm))
        have hMoebius : ‖∑ d ∈ a.divisors with U<d, ((ArithmeticFunction.moebius d : ℤ):ℝ)‖ ≤
            (m.divisors.card:ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _d ∈ a.divisors with U < _d, (1:ℝ) := by
              apply sum_le_sum
              intro d _
              rw [Real.norm_eq_abs]
              exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
            _ ≤ ∑ _d ∈ m.divisors, (1:ℝ) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro d hd
                refine Nat.mem_divisors.mpr ⟨?_,hm0.ne'⟩
                exact (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1).trans (Nat.dvd_of_mem_divisors h_a)
              · intros; norm_num
            _ = _ := by simp
        rw [norm_mul, Real.norm_eq_abs (ArithmeticFunction.vonMangoldt _),
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul hMoebius hMangoldt ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ ≤ ∑ _a ∈ m.divisors, (m.divisors.card : ℝ)*Real.log n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hlog)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

  have quotient_weight_bound (n U l u q m : ℕ) (hn : 0 < n) (hm : m≤n) :
      |quotientWeight U l u q m| ≤ (m.divisors.card : ℝ)^2*Real.log n :=
    masked_weight_bound n U m hn hm _

  have prime_weight_difference_bound (n U l u q m : ℕ) (hn : 0 < n) (hm : m≤n) :
      |quotientWeight U l u q m-primeOnlyWeight n U l u q m| ≤ 2*(m.divisors.card : ℝ)^2*Real.log n := by
    have hprime : |primeOnlyWeight n U l u q m| ≤ (m.divisors.card : ℝ)^2*Real.log n :=
      masked_weight_bound n U m hn hm _
    have hall := quotient_weight_bound n U l u q m hn hm
    have habs := abs_add_le (quotientWeight U l u q m) (-primeOnlyWeight n U l u q m)
    rw [← sub_eq_add_neg, abs_neg] at habs
    exact habs.trans (by linarith only [hall,hprime])

  have quotient_weight_eq_of_off_support (n U l u q m : ℕ) (hn : 0 < n) (hm : m ∈ Icc 1 n)
      (hpower : m ∉ support n U) (htarget : m ∉ targetDivisorSupport n U) :
      quotientWeight U l u q m = primeOnlyWeight n U l u q m := by
    unfold quotientWeight primeOnlyWeight
    simp only [sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases hlow : l < a ∧ a ≤ u ∧ U < m/a ∧ m/a ≤ q
    · obtain ⟨hl, hu, hU, hq⟩ := hlow
      let b := m/a
      have hbm : b ∣ m := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha)
      have hbN : ¬b ∣ n := by
        intro hd
        exact htarget (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,hU⟩,
          mem_filter.mpr ⟨hm,hbm⟩⟩)
      by_cases hprime : b.Prime
      · simp [b] at hprime hbN
        simp [hl, hu, hU, hq, hprime, hbN]
      · have hv : ArithmeticFunction.vonMangoldt b = 0 := by
          apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
          intro hi
          exact hpower (mem_filter.mpr ⟨hm, b, hU, hprime, hi, hbm⟩)
        simp [b] at hv
        simp [hv]
    · have hhigh : ¬(l < a ∧ a ≤ u ∧ U < m/a ∧ m/a ≤ q ∧ (m/a).Prime ∧ ¬m/a ∣ n) := by
        rintro ⟨hl, hu, hU, hq, -, -⟩
        exact hlow ⟨hl, hu, hU, hq⟩
      simp only [ite_eq_right hlow, ite_eq_right hhigh]

  have floor_facts {x : ℝ} (hx : 1 ≤ x) :
      0 < ⌊x⌋₊ ∧ (⌊x⌋₊:ℝ) ≤ x ∧ x ≤ 2*(⌊x⌋₊:ℝ) := by
    have hx0 : 0 ≤ x := by linarith
    have h1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
    have hf : (1:ℝ) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast h1
    exact ⟨by omega, Nat.floor_le hx0, by linarith [Nat.lt_floor_add_one x]⟩

  have floor_reciprocal {x : ℝ} (hx : 1 ≤ x) :
      (1:ℝ)/(⌊x⌋₊:ℝ) ≤ 2/x := by
    obtain ⟨h0, _, h2⟩ := floor_facts hx
    have hx' : 0 < x := by linarith
    exact (div_le_div_iff₀ (by exact_mod_cast h0) hx').mpr (by simpa using h2)

  have support_card_at_frozen_cut (n : ℕ) (hn : 1 ≤ n) :
      ((support n ⌊(n:ℝ)^(1/16:ℝ)⌋₊).card : ℝ) ≤ 8*(n:ℝ)^(31/32:ℝ) := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    let A : ℝ := (n:ℝ)^(1/48:ℝ)
    let B : ℝ := (n:ℝ)^(1/32:ℝ)
    let C : ℝ := (n:ℝ)^(1/16:ℝ)
    let Q := ⌊A⌋₊
    let S := ⌊B⌋₊
    let U := ⌊C⌋₊
    have hA : (1:ℝ) ≤ A := Real.one_le_rpow hn1 (by norm_num)
    have hB : (1:ℝ) ≤ B := Real.one_le_rpow hn1 (by norm_num)
    have hC : (1:ℝ) ≤ C := Real.one_le_rpow hn1 (by norm_num)
    obtain ⟨hQ, hQA, _⟩ := floor_facts hA
    obtain ⟨hS, hSB, _⟩ := floor_facts hB
    obtain ⟨hU, _, _⟩ := floor_facts hC
    have hBB : B^2 = C := by
      dsimp [B,C]
      rw [pow_two, ← Real.rpow_add hn0]
      norm_num
    have hSU : S^2 ≤ U := by
      apply (Nat.le_floor_iff (by linarith only [hC])).mpr
      rw [Nat.cast_pow, ← hBB]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hSB 2
    have hAB : A^2 = (n:ℝ)^(1/24:ℝ) := by
      dsimp [A]
      rw [pow_two, ← Real.rpow_add hn0]
      norm_num
    have hnB : (n:ℝ)/B = (n:ℝ)^(31/32:ℝ) := by
      dsimp [B]
      calc
        _ = (n:ℝ)^(1:ℝ)/(n:ℝ)^(1/32:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
    have hnA : (n:ℝ)/A^2 = (n:ℝ)^(23/24:ℝ) := by
      rw [hAB]
      calc
        _ = (n:ℝ)^(1:ℝ)/(n:ℝ)^(1/24:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
    have hnAC : A*((n:ℝ)/C) = (n:ℝ)^(23/24:ℝ) := by
      dsimp [A,C]
      rw [← mul_div_assoc]
      calc
        _ = ((n:ℝ)^(1/48:ℝ)*(n:ℝ)^(1:ℝ))/(n:ℝ)^(1/16:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn0, ← Real.rpow_sub hn0]; norm_num
    have hs : (n:ℝ)/S ≤ 2*(n:ℝ)^(31/32:ℝ) := by
      calc
        _ = (n:ℝ)*(1/(S:ℝ)) := by ring
        _ ≤ (n:ℝ)*(2/B) := mul_le_mul_of_nonneg_left (floor_reciprocal hB) hn0.le
        _ = _ := by rw [← hnB]; ring
    have hq : (n:ℝ)/(Q:ℝ)^2 ≤ 4*(n:ℝ)^(23/24:ℝ) := by
      calc
        _ = (n:ℝ)*(1/(Q:ℝ))^2 := by rw [div_pow, one_pow]; ring
        _ ≤ (n:ℝ)*(2/A)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (floor_reciprocal hA) 2) hn0.le
        _ = _ := by rw [← hnA, div_pow]; norm_num; ring
    have hd : (Q:ℝ)*((n:ℝ)/U) ≤ 2*(n:ℝ)^(23/24:ℝ) := by
      calc
        _ = (Q:ℝ)*((n:ℝ)*(1/(U:ℝ))) := by ring
        _ ≤ A*((n:ℝ)*(2/C)) := by
          exact mul_le_mul hQA (mul_le_mul_of_nonneg_left (floor_reciprocal hC) hn0.le)
            (by positivity) (by positivity)
        _ = _ := by rw [← hnAC]; ring
    have hpow : (n:ℝ)^(23/24:ℝ) ≤ (n:ℝ)^(31/32:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    refine (support_card_le n U S Q hU hS hQ hSU).trans ?_
    linarith only [hs, hq, hd, hpow]



  /- B13 Fourier identities and divisor estimate are adapted from
  goldbach-proofs, Conjectures/Goldbach/B13BilateralVaughanReduction.lean,
  which attributes the divisor estimate to goldbach-proofs PR #2468,
  revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/

  let frequency (k : ℤ) : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

  let mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (frequency k * (t : ℂ))

  have continuous_mode (k : ℤ) : Continuous (mode k) := by
    unfold mode
    fun_prop

  have mode_integral (k : ℤ) :
      (∫ t in (0 : ℝ)..1, mode k t) = if k = 0 then 1 else 0 := by
    by_cases zero : k = 0
    · simp [zero, mode, frequency]
    · have kNonzero : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr zero
      have piNonzero : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have frequencyNonzero : frequency k ≠ 0 := by
        exact mul_ne_zero kNonzero (mul_ne_zero (mul_ne_zero (by norm_num) piNonzero) Complex.I_ne_zero)
      change (∫ t in (0 : ℝ)..1, Complex.exp (frequency k * (t : ℂ))) = _
      rw [ite_eq_right zero, integral_exp_mul_complex frequencyNonzero]
      simp [frequency, Complex.exp_int_mul_two_pi_mul_I]

  have mode_mul_conj (j k : ℤ) (t : ℝ) :
      mode j t * star (mode k t) = mode (j - k) t := by
    change Complex.exp (frequency j * (t : ℂ)) *
      conj (Complex.exp (frequency k * (t : ℂ))) = _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    unfold mode frequency
    congr 1
    have conjTwo : (starRingEnd ℂ) 2 = 2 := by
      simpa only [Nat.cast_ofNat] using (map_natCast (starRingEnd ℂ) 2)
    simp [map_mul, Complex.conj_I, Int.cast_sub, conjTwo]
    ring

  have parseval_finite_modes (limit : ℕ) (coefficient : ℕ → ℂ) :
      (∫ t in (0 : ℝ)..1,
        ((‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2 : ℝ) : ℂ)) =
        ∑ j ∈ range limit, ((‖coefficient j‖ ^ 2 : ℝ) : ℂ) := by
    let entry (j k : ℕ) (t : ℝ) : ℂ :=
      coefficient j * star (coefficient k) * mode ((j : ℤ) - (k : ℤ)) t
    have entryContinuous (j k : ℕ) : Continuous (entry j k) :=
      continuous_const.mul (continuous_mode ((j : ℤ) - (k : ℤ)))
    calc
      _ = ∫ t in (0 : ℝ)..1, ∑ j ∈ range limit, ∑ k ∈ range limit, entry j k t := by
        apply intervalIntegral.integral_congr
        intro t _
        change ((‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2 : ℝ) : ℂ) = _
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        change (∑ j ∈ range limit, coefficient j * mode (j : ℤ) t) *
            star (∑ j ∈ range limit, coefficient j * mode (j : ℤ) t) = _
        rw [star_sum, sum_mul_sum]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        rw [star_mul]
        calc
          _ = coefficient j * star (coefficient k) *
              (mode (j : ℤ) t * star (mode (k : ℤ) t)) := by ac_rfl
          _ = _ := by rw [mode_mul_conj]
      _ = ∑ j ∈ range limit, ∑ k ∈ range limit, ∫ t in (0 : ℝ)..1, entry j k t := by
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          exact fun k _ => (entryContinuous j k).intervalIntegrable _ _
        · intro j _
          exact (continuous_finsetSum _ fun k _ => entryContinuous j k).intervalIntegrable _ _
      _ = _ := by
        refine sum_congr rfl fun j jMember => ?_
        rw [sum_eq_single_of_mem j jMember]
        · simp [entry, intervalIntegral.integral_const_mul, mode_integral, Complex.mul_conj']
        · intro k _ different
          have frequencyNonzero : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [entry, intervalIntegral.integral_const_mul, mode_integral, frequencyNonzero]

  have parseval_real (limit : ℕ) (coefficient : ℕ → ℂ) :
      (∫ t in (0 : ℝ)..1, ‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2) =
        ∑ j ∈ range limit, ‖coefficient j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
    exact parseval_finite_modes limit coefficient

  have divisorPower (K : ℕ) (hK : 0<K) :
      ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
    have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
    obtain ⟨E,hE⟩ := eventually_atTop.mp hl
    let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
    have hc : 1≤c := by
      dsimp [c]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
    have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
      by_cases he : e<E
      · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
        have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
        have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
        exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
      · have hs := hE (e+1) (by omega)
        simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
        rw [abs_of_nonneg (by positivity)] at hs
        have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
        have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
        have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
        exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
    let P : ℕ := 2^K
    refine ⟨c^P,one_le_pow₀ hc,?_⟩
    intro n hn
    have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
      exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
        (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
    have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
        ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
      have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      split_ifs with h
      · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
      · rw [one_mul]
        have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
          intro e; induction e with
          | zero => norm_num
          | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
        calc
          _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
          _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
    have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
      have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
      simpa using card_le_card this
    have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
      rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
    rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
    simp only [Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
        prod_le_prod₀ (fun _ _ => by positivity) hlocal
      _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)


  have divisor_envelope_at (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
      (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
    obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
    let p : ℝ := 1 / (k : ℝ)
    have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
    refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
    by_cases mPositive : 0 < m
    · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
      have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
      have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
        (show 0 ≤ p by dsimp [p]; positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
        Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
      have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
      rw [kp, Real.rpow_one] at powered
      exact powered
    · have mZero : m = 0 := by omega
      subst m
      simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
      positivity


  let F (n : ℕ) (x : ℝ) : ℕ := ⌊(n : ℝ)^x⌋₊

  let phase (t : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

  let wide (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧
    a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}

  let weight (n l r p q m : ℕ) : ℝ := ∑ a ∈ m.divisors with l<a ∧ a≤r ∧
    max (F n (1/16)) p < m/a ∧ m/a≤q, (∑ d ∈ a.divisors with F n (1/16)<d,
    ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m/a)

  let poly (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ m ∈ range (n+1), (u m : ℂ)*phase ((m:ℝ)*t)

  let J (n : ℕ) (D : Set ℝ) (u v : ℕ → ℝ) : ℂ :=
    ∫ t in (0 : ℝ)..1, D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t

  let trim (n : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
    if m ∈ Ioo (F n (63/64)) (n-F n (63/64)) then u m else 0

  let edge (n : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
    if m ∈ Ioo (F n (63/64)) (n-F n (63/64)) then 0 else u m

  have wide_measurable (n : ℕ) : MeasurableSet (wide n) := by
    let A (q a : ℕ) : Set ℝ := {t | 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
    have ha : wide n = ⋃ q : ℕ, ⋃ a : ℕ, A q a := by ext t; simp [wide, A]
    rw [ha]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    by_cases h : 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q
    · have hA : A q a = {t : ℝ | |t-(a:ℝ)/q| ≤
          (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)} := by
        ext t
        obtain ⟨h1, h2, h3, h4⟩ := h
        simp only [A, Set.mem_ofPred_eq, h1, h2, h3, true_and]
        exact and_iff_right h4
      rw [hA]
      exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    · have hA : A q a = ∅ := by
        ext t
        simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        tauto
      rw [hA]
      exact MeasurableSet.empty

  have weight_bound (n l r p q m : ℕ) (hm : m ≤ n) (hn : 0 < n) :
      |weight n l r p q m| ≤ (m.divisors.card : ℝ)^2 * Real.log n := by
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    unfold weight
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ m.divisors.filter (fun a => l < a ∧ a ≤ r ∧
            max (F n (1/16)) p < m/a ∧ m/a≤q), (m.divisors.card : ℝ)*Real.log n := by
        apply sum_le_sum
        intro a ha
        have ha' := (mem_filter.mp ha).1
        have hm0 : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha')
        have haq : 0 < m/a := Nat.div_pos (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors ha'))
          (Nat.pos_of_mem_divisors ha')
        have hMangoldt : ArithmeticFunction.vonMangoldt (m/a) ≤ Real.log n :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast haq)
            (by exact_mod_cast (Nat.div_le_self m a).trans hm))
        have hμ : ‖∑ d ∈ a.divisors with F n (1/16) < d,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)‖ ≤ (m.divisors.card : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _d ∈ a.divisors with F n (1/16)<_d, (1:ℝ) := by
              apply sum_le_sum
              intro d _
              rw [Real.norm_eq_abs]
              exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
            _ ≤ ∑ _d ∈ m.divisors, (1:ℝ) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro d hd
                have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
                exact Nat.mem_divisors.mpr ⟨hd'.trans (Nat.dvd_of_mem_divisors ha'), hm0.ne'⟩
              · intros; norm_num
            _ = _ := by simp
        rw [norm_mul, Real.norm_eq_abs (ArithmeticFunction.vonMangoldt _),
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul hμ hMangoldt ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ ≤ ∑ _a ∈ m.divisors, (m.divisors.card : ℝ)*Real.log n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hlog)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

  have eventually_weight_bound : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ l r p q m : ℕ, m ≤ n → |weight n l r p q m| ≤ C*(n:ℝ)^(1/1024:ℝ) := by
    obtain ⟨C, hc, hC⟩ := divisor_envelope_at 4096 (by decide)
    refine ⟨C^(2:ℕ), by positivity, ?_⟩
    have hlog : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ) ^ (1 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1/2048:ℝ)‖ :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2048)).bound
          (by norm_num : (0:ℝ)<1))
    filter_upwards [eventually_ge_atTop 1, hlog] with n hn hlog
    intro l r p q m hm
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlog
    refine (weight_bound n l r p q m hm (by omega)).trans ?_
    calc
      _ ≤ (C*(n:ℝ)^(1/4096:ℝ))^(2:ℕ) * (n:ℝ)^(1/2048:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hC n m hm) 2) hlog hlog0 (by positivity)
      _ = _ := by
        rw [mul_pow, pow_two ((n:ℝ)^(1/4096:ℝ)), ← Real.rpow_add (show 0 < (n:ℝ) by positivity), mul_assoc,
          ← Real.rpow_add (show 0 < (n:ℝ) by positivity)]
        norm_num

  have poly_continuous (n : ℕ) (u : ℕ → ℝ) : Continuous (poly n u) := by
    unfold poly phase
    fun_prop

  have phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re]

  have J_integrable (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v : ℕ → ℝ) :
      IntervalIntegrable (D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hc : Continuous (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) := by
      apply ((poly_continuous n u).mul (poly_continuous n v)).mul
      unfold phase
      fun_prop
    exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hD

  have J_add_right (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v w : ℕ → ℝ) :
      J n D u (v+w) = J n D u v + J n D u w := by
    unfold J
    rw [← intervalIntegral.integral_add (J_integrable n D hD u v) (J_integrable n D hD u w)]
    apply intervalIntegral.integral_congr
    intro t _
    have hs : poly n (v+w) t = poly n v t + poly n w t := by
      simp [poly, Pi.add_apply, add_mul, sum_add_distrib]
    by_cases ht : t ∈ D <;> simp [ht, hs, mul_add, add_mul]

  have J_comm (n : ℕ) (D : Set ℝ) (u v : ℕ → ℝ) : J n D u v = J n D v u := by
    simp only [J, mul_comm (poly n u _) (poly n v _)]

  have J_add_left (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v w : ℕ → ℝ) :
      J n D (u+v) w = J n D u w + J n D v w := by
    rw [J_comm n D (u+v), J_add_right n D hD, J_comm n D w u, J_comm n D w v]

  have square_integral (n : ℕ) (u : ℕ → ℝ) :
      (∫ t in (0:ℝ)..1, ‖poly n u t‖^2) = ∑ m ∈ range (n+1), |u m|^2 := by
    have eq (m : ℕ) (t : ℝ) : phase ((m:ℝ)*t) = mode (m:ℤ) t := by
      unfold phase mode frequency
      congr 1
      push_cast
      ring
    simpa only [poly, eq, Complex.norm_real, Real.norm_eq_abs] using
      (parseval_real (n+1) (fun m => (u m : ℂ)))

  have J_norm_le (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v : ℕ → ℝ)
      (a : ℝ) (ha : 0 < a) :
      ‖J n D u v‖ ≤ (a*(∑ m ∈ range (n+1), |u m|^2)+a⁻¹*(∑ m ∈ range (n+1), |v m|^2))/2 := by
    let major (t : ℝ) := (a*‖poly n u t‖^2+a⁻¹*‖poly n v t‖^2)/2
    have hmajor : Continuous major := by
      unfold major
      exact ((continuous_const.mul ((poly_continuous n u).norm.pow 2)).add
        (continuous_const.mul ((poly_continuous n v).norm.pow 2))).div_const _
    have hpoint (t : ℝ) : ‖D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t‖ ≤ major t := by
      by_cases ht : t∈D
      · rw [Set.indicator_of_mem ht, norm_mul, norm_mul, phase_norm, mul_one]
        unfold major
        have hs := sq_nonneg (a*‖poly n u t‖-‖poly n v t‖)
        have hh : 2*(‖poly n u t‖*‖poly n v t‖)*a ≤
            (a*‖poly n u t‖^2+a⁻¹*‖poly n v t‖^2)*a := by
          have hcancel : a⁻¹*‖poly n v t‖^2*a = ‖poly n v t‖^2 := by
            calc
              _ = (a⁻¹*a)*‖poly n v t‖^2 := by ring
              _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]
          rw [add_mul, hcancel]
          nlinarith only [hs]
        have hc := le_of_mul_le_mul_right hh ha
        linarith only [hc]
      · rw [Set.indicator_of_notMem ht, norm_zero]
        dsimp [major]
        positivity
    calc
      _ ≤ ∫ t in (0 : ℝ)..1,
          ‖D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, major t :=
        intervalIntegral.integral_mono_on zero_le_one (J_integrable n D hD u v).norm
          (hmajor.intervalIntegrable _ _) (fun t _ => hpoint t)
      _ = _ := by
        unfold major
        have c1 : Continuous (fun t => a*‖poly n u t‖^2) :=
          continuous_const.mul ((poly_continuous n u).norm.pow 2)
        have c2 : Continuous (fun t => a⁻¹*‖poly n v t‖^2) :=
          continuous_const.mul ((poly_continuous n v).norm.pow 2)
        have h1 := c1.intervalIntegrable (μ := volume) (0:ℝ) 1
        have h2 := c2.intervalIntegrable (μ := volume) (0:ℝ) 1
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, square_integral, square_integral]

  have sum_sq_full {n : ℕ} {C : ℝ} (v : ℕ → ℝ) (hv : ∀ m ≤ n, |v m| ≤ C) :
      (∑ m ∈ range (n+1), |v m|^2) ≤ ((n:ℝ)+1)*C^2 := by
    calc
      _ ≤ ∑ _m ∈ range (n+1), C^2 := sum_le_sum fun m hm =>
        pow_le_pow_left₀ (abs_nonneg _) (hv m (Nat.lt_succ_iff.mp (mem_range.mp hm))) 2
      _ = _ := by simp

  have sum_sq_trim {n : ℕ} {C : ℝ} (u : ℕ → ℝ) (hu : ∀ m ≤ n, |u m| ≤ C) :
      (∑ m ∈ range (n+1), |trim n u m|^2) ≤ ((n:ℝ)+1)*C^2 := by
    refine sum_sq_full _ fun m hm => ?_
    have hc := (abs_nonneg _).trans (hu m hm)
    unfold trim
    split <;> simp [hu m hm, hc]

  have sum_sq_edge {n : ℕ} {C : ℝ} (u : ℕ → ℝ) (hu : ∀ m ≤ n, |u m| ≤ C) :
      (∑ m ∈ range (n+1), |edge n u m|^2) ≤ 2*((F n (63/64):ℝ)+1)*C^2 := by
    let E := F n (63/64)
    let boundary := Icc 0 E ∪ Icc (n-E) n
    have hc : 0 ≤ C := (abs_nonneg _).trans (hu 0 (Nat.zero_le n))
    have hsub : ((range (n+1)).filter (fun m => m ∉ Ioo E (n-E))) ⊆ boundary := by
      intro m hm
      obtain ⟨hb, hs⟩ := mem_filter.mp hm
      simp only [mem_range, mem_Ioo, not_and_or, not_lt] at hb hs
      rcases hs with hs | hs
      · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.zero_le _, hs⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨hs, by omega⟩)
    have hcard : boundary.card ≤ 2*(E+1) := by
      refine (card_union_le _ _).trans ?_
      rw [Nat.card_Icc, Nat.card_Icc]
      omega
    calc
      _ = ∑ m ∈ (range (n+1)).filter (fun m => m ∉ Ioo E (n-E)), |u m|^2 := by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        change |(if m∈Ioo E (n-E) then 0 else u m)|^2 = _
        by_cases hm : m∈Ioo E (n-E) <;> simp [hm]
      _ ≤ ∑ _m ∈ (range (n+1)).filter (fun m => m ∉ Ioo E (n-E)), C^2 := by
        exact sum_le_sum fun m hm => pow_le_pow_left₀ (abs_nonneg _) (hu m (by have := mem_range.mp (mem_filter.mp hm).1; omega)) 2
      _ ≤ ∑ _m ∈ boundary, C^2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

  have trim_add_edge (n : ℕ) (u : ℕ → ℝ) : trim n u + edge n u = u := by
    ext m
    simp only [Pi.add_apply, trim, edge]
    by_cases hm : m ∈ Ioo (F n (63/64)) (n-F n (63/64)) <;> simp [hm]

  have trim_poly (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
      poly n (trim n u) t = ∑ m ∈ Ioo (F n (63/64)) (n-F n (63/64)), (u m:ℂ)*phase ((m:ℝ)*t) := by
    have hset : (range (n+1)).filter (fun m => m∈Ioo (F n (63/64)) (n-F n (63/64))) =
        Ioo (F n (63/64)) (n-F n (63/64)) := by
      ext m
      simp only [mem_filter, mem_range, mem_Ioo]
      omega
    unfold poly
    rw [← hset, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m∈Ioo (F n (63/64)) (n-F n (63/64))
    · simp only [trim, ite_eq_left hm]
    · simp only [trim, ite_eq_right hm, Complex.ofReal_zero, zero_mul]

  have weight_low_high (n l r k m : ℕ) (hkn : k ≤ n) :
      weight n l r 0 n m = weight n l r 0 k m + weight n l r k n m := by
    unfold weight
    simp only [sum_filter, ← sum_add_distrib, max_eq_left (Nat.zero_le (F n (1/16))), max_lt_iff]
    apply sum_congr rfl
    intro a ha
    by_cases h : l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ n
    · by_cases hk : m/a ≤ k
      · have hlow : l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k := by omega
        have hhi : ¬(l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n) := by omega
        simp only [if_pos h, if_pos hlow, if_neg hhi, add_zero]
      · have hlow : ¬(l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k) := by omega
        have hhi : l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n := by omega
        simp only [if_pos h, if_neg hlow, if_pos hhi, zero_add]
    · have hlow : ¬(l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k) := by omega
      have hhi : ¬(l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n) := by omega
      simp only [if_neg h, if_neg hlow, if_neg hhi, add_zero]

  have trim_add (n : ℕ) (u v : ℕ → ℝ) : trim n (u+v) = trim n u + trim n v := by
    ext m
    by_cases hm : m ∈ Ioo (F n (63/64)) (n-F n (63/64))
    · simp only [trim, Pi.add_apply, ite_eq_left hm]
    · simp only [trim, Pi.add_apply, ite_eq_right hm, zero_add]

  have F_le (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : F n x ≤ n := by
    have hnr : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hb : (n:ℝ)^x ≤ (n:ℝ) := (Real.rpow_le_rpow_of_exponent_le hnr hx).trans_eq (Real.rpow_one _)
    exact Nat.floor_le_of_le hb

  have pair_edge_bound (n : ℕ) (hn : 1 ≤ n) (D : Set ℝ) (hD : MeasurableSet D)
      (u v : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
      (hu : ∀ m ≤ n, |u m| ≤ C*(n:ℝ)^(1/1024:ℝ))
      (hv : ∀ m ≤ n, |v m| ≤ C*(n:ℝ)^(1/1024:ℝ)) :
      ‖J n D (edge n u) v‖ ≤ 3*C^2*(n:ℝ)^(1-3/512:ℝ) := by
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    let A : ℝ := (n:ℝ)^(1/128:ℝ)
    let B : ℝ := C*(n:ℝ)^(1/1024:ℝ)
    let E := F n (63/64)
    have ha : 0 < A := Real.rpow_pos_of_pos hn0 _
    have hb : 0 ≤ B := by dsimp [B]; positivity
    have hE : (E:ℝ)+1 ≤ 2*(n:ℝ)^(63/64:ℝ) := by
      have hf : (E:ℝ) ≤ (n:ℝ)^(63/64:ℝ) := Nat.floor_le (by positivity)
      have hg : (1:ℝ) ≤ (n:ℝ)^(63/64:ℝ) := Real.one_le_rpow hnr (by norm_num)
      linarith
    have hN : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith
    have hpow : (n:ℝ)^(127/128:ℝ)*((n:ℝ)^(1/1024:ℝ))^(2:ℕ) = (n:ℝ)^(1-3/512:ℝ) := by
      rw [pow_two, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num
    have hAE : A*(n:ℝ)^(63/64:ℝ) = (n:ℝ)^(127/128:ℝ) := by
      dsimp [A]
      rw [← Real.rpow_add hn0]
      norm_num
    have hAN : A⁻¹*(n:ℝ) = (n:ℝ)^(127/128:ℝ) := by
      dsimp [A]
      calc
        _ = (n:ℝ)^(-(1/128):ℝ)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_neg hn0.le, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    refine (J_norm_le n D hD (edge n u) v A ha).trans ?_
    calc
      _ ≤ (A*(2*((E:ℝ)+1)*B^2)+A⁻¹*(((n:ℝ)+1)*B^2))/2 := by
        gcongr
        · exact sum_sq_edge u hu
        · exact sum_sq_full v hv
      _ ≤ (A*(2*(2*(n:ℝ)^(63/64:ℝ))*B^2)+A⁻¹*((2*(n:ℝ))*B^2))/2 := by gcongr
      _ = 3*C^2*(n:ℝ)^(1-3/512:ℝ) := by
        calc
          _ = (2*(A*(n:ℝ)^(63/64:ℝ))+A⁻¹*(n:ℝ))*B^2 := by ring
          _ = _ := by
            rw [hAE, hAN]
            dsimp [B]
            linear_combination 3*C^(2:ℕ)*hpow

  have trim_error (l₁ r₁ l₃ r₃ : ℕ → ℕ) (D : ℕ → Set ℝ)
      (hD : ∀ n, MeasurableSet (D n)) (e : ℝ) (he : 0 < e) :
      ∀ᶠ n : ℕ in atTop,
      ‖J n (D n) (weight n (l₁ n) (r₁ n) 0 n) (weight n (l₃ n) (r₃ n) 0 n) -
        J n (D n) (trim n (weight n (l₁ n) (r₁ n) 0 n))
          (trim n (weight n (l₃ n) (r₃ n) 0 n))‖ ≤ e*(n:ℝ) := by
    obtain ⟨C, hC, hW⟩ := eventually_weight_bound
    have hs : Tendsto (fun n : ℕ => 6*C^2*(n:ℝ)^(-(3/512):ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/512)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6*C^2)
    filter_upwards [eventually_ge_atTop 1, hW, hs.eventually_le_const he] with n hn hW hs
    let u := weight n (l₁ n) (r₁ n) 0 n
    let v := weight n (l₃ n) (r₃ n) 0 n
    let d := D n
    have hu : ∀ m ≤ n, |u m| ≤ C*(n:ℝ)^(1/1024:ℝ) := fun m hm => hW _ _ _ _ m hm
    have hv : ∀ m ≤ n, |v m| ≤ C*(n:ℝ)^(1/1024:ℝ) := fun m hm => hW _ _ _ _ m hm
    have hu' : ∀ m ≤ n, |trim n u m| ≤ C*(n:ℝ)^(1/1024:ℝ) := by
      intro m hm
      by_cases hc : m∈Ioo (F n (63/64)) (n-F n (63/64))
      · simpa only [trim, ite_eq_left hc] using hu m hm
      · simp only [trim, ite_eq_right hc, abs_zero]
        positivity
    have hdecomp : J n d u v - J n d (trim n u) (trim n v) =
        J n d (edge n u) v + J n d (trim n u) (edge n v) := by
      calc
        J n d u v - J n d (trim n u) (trim n v) =
            (J n d (trim n u) v + J n d (edge n u) v) - J n d (trim n u) (trim n v) := by
          rw [← J_add_left n d (hD n), trim_add_edge]
        _ = _ := by
          have heq : J n d (trim n u) v =
              J n d (trim n u) (trim n v) + J n d (trim n u) (edge n v) := by
            rw [← J_add_right n d (hD n), trim_add_edge]
          rw [heq]
          ring
    have hr : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
    change ‖J n d u v - J n d (trim n u) (trim n v)‖ ≤ _
    rw [hdecomp]
    calc
      _ ≤ ‖J n d (edge n u) v‖ + ‖J n d (trim n u) (edge n v)‖ := norm_add_le _ _
      _ ≤ (3*C^2*(n:ℝ)^(1-3/512:ℝ))+(3*C^2*(n:ℝ)^(1-3/512:ℝ)) := by
        rw [J_comm n d (trim n u)]
        exact add_le_add (pair_edge_bound n hn d (hD n) u v C hC.le hu hv)
          (pair_edge_bound n hn d (hD n) v (trim n u) C hC.le hv hu')
      _ = (6*C^2*(n:ℝ)^(-(3/512):ℝ))*(n:ℝ) := by
        rw [show (1-3/512:ℝ) = -(3/512)+1 by norm_num, Real.rpow_add hr, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hr.le

  let rawWeight (n l r m : ℕ) : ℝ := ∑ a ∈ m.divisors with l < a ∧ a ≤ r ∧ F n (1/16) < m / a,
    (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ):ℝ)) *
      ArithmeticFunction.vonMangoldt (m/a)

  have rawWeight_eq (n l r m : ℕ) (hm : m ≤ n) : rawWeight n l r m = weight n l r 0 n m := by
    have hq (a : ℕ) : m/a ≤ n := (Nat.div_le_self m a).trans hm
    simp only [rawWeight, weight, max_eq_left (Nat.zero_le (F n (1/16))), hq, and_true]

  have rawJ_eq (n l r L R : ℕ) (D : Set ℝ) :
      J n D (rawWeight n l r) (rawWeight n L R) = J n D (weight n l r 0 n) (weight n L R 0 n) := by
    have hpoly (l r : ℕ) (t : ℝ) : poly n (rawWeight n l r) t = poly n (weight n l r 0 n) t := by
      unfold poly
      apply sum_congr rfl
      intro m hm
      rw [rawWeight_eq n l r m (Nat.lt_succ_iff.mp (mem_range.mp hm))]
    simp only [J, hpoly]

  have J_trim_split (n l r L R k : ℕ) (hk : k ≤ n) (D : Set ℝ) (hD : MeasurableSet D) :
      J n D (trim n (weight n l r 0 n)) (trim n (weight n L R 0 n)) =
        J n D (trim n (weight n l r 0 n)) (trim n (weight n L R 0 k)) +
          J n D (trim n (weight n l r 0 n)) (trim n (weight n L R k n)) := by
    rw [← J_add_right n D hD, ← trim_add]
    congr 2
    ext m
    exact weight_low_high n L R k m hk

  have sum_sq_sparse {n : ℕ} {C : ℝ} (P : Finset ℕ) (w : ℕ → ℝ)
      (hw : ∀ m ≤ n, |w m| ≤ C) (hzero : ∀ m ≤ n, m ∉ P → w m=0) :
      (∑ m ∈ range (n+1), |w m|^2) ≤ (P.card:ℝ)*C^2 := by
    calc
      _ = ∑ m ∈ (range (n+1)).filter (·∈P), |w m|^2 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro m hm
        have hmn := Nat.lt_succ_iff.mp (mem_range.mp hm)
        by_cases hp : m ∈ P
        · simp only [ite_eq_left hp]
        · simp [hp, hzero m hmn hp]
      _ ≤ ∑ _m ∈ (range (n+1)).filter (·∈P), C^2 := by
        exact sum_le_sum fun m hm => pow_le_pow_left₀ (abs_nonneg _)
          (hw m (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hm).1))) 2
      _ ≤ ∑ _m ∈ P, C^2 :=
        sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_filter.mp hm).2) (fun _ _ _ => sq_nonneg _)
      _ = _ := by rw [sum_const, nsmul_eq_mul]

  /- Replacing one original Fourier coefficient sequence on a sparse set of
  physical positions has an explicit cost on every measurable arc subset. -/
  have J_difference_sparse_le (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D)
      (u v v' : ℕ → ℝ) (P : Finset ℕ) (A B w : ℝ) (hw : 0 < w)
      (hA : ∀ m ≤ n, |u m| ≤ A) (hB : ∀ m ≤ n, |v m-v' m| ≤ B)
      (hoff : ∀ m ≤ n, m ∉ P → v m=v' m) :
      ‖J n D u v-J n D u v'‖ ≤ (w*(P.card:ℝ)*B^2+w⁻¹*((n:ℝ)+1)*A^2)/2 := by
    let diff := v-v'
    have hs : ∀ m ≤ n, |diff m| ≤ B := hB
    have hz : ∀ m ≤ n, m∉P → diff m=0 := fun m hm hp => sub_eq_zero.mpr (hoff m hm hp)
    have heq : v'+diff=v := by ext m; simp only [Pi.add_apply, Pi.sub_apply, diff]; ring
    have hJ : J n D u v-J n D u v'=J n D diff u := by
      calc
        _ = J n D u (v'+diff)-J n D u v' := by rw [heq]
        _ = _ := by rw [J_add_right n D hD, add_sub_cancel_left, J_comm n D u diff]
    rw [hJ]
    refine (J_norm_le n D hD diff u w hw).trans ?_
    calc
      _ ≤ (w*((P.card:ℝ)*B^2)+w⁻¹*(((n:ℝ)+1)*A^2))/2 := by
        gcongr
        · exact sum_sq_sparse P diff hs hz
        · exact sum_sq_full u hA
      _ = _ := by ring



  have sparse_difference_eventually (D : ℕ → Set ℝ) (hD : ∀ n, MeasurableSet (D n))
      (u v v' : ℕ→ℕ→ℝ) (P : ℕ→Finset ℕ) (L A B : ℝ)
      (hApprox : ∀ᶠ n : ℕ in atTop,
        ((P n).card : ℝ) ≤ L*(n:ℝ)^(31/32:ℝ) ∧ (∀ m≤n, |u n m| ≤ A*(n:ℝ)^(1/1024:ℝ)) ∧
        (∀ m≤n, |v n m-v' n m| ≤ B*(n:ℝ)^(1/1024:ℝ)) ∧ (∀ m≤n, m ∉ P n → v n m=v' n m))
      (e : ℝ) (he : 0 < e) :
      ∀ᶠ n : ℕ in atTop, ‖J n (D n) (u n) (v n)-J n (D n) (u n) (v' n)‖ ≤ e*(n:ℝ) := by
    let C := (L*B^2+2*A^2)/2
    have hs : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(7/512):ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/512)).comp
          (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    filter_upwards [eventually_ge_atTop 1, hApprox, hs.eventually_le_const he] with n hn hHp hsmall
    obtain ⟨hcard, hu, hv, hzero⟩ := hHp
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    let w : ℝ := (n:ℝ)^(1/64:ℝ)
    let T : ℝ := (n:ℝ)^(1/1024:ℝ)
    have hw : 0<w := Real.rpow_pos_of_pos hn0 _
    have hn2 : (n:ℝ)+1≤2*(n:ℝ) := by linarith
    have hfirst : w*(n:ℝ)^(31/32:ℝ)*T^2 = (n:ℝ)^(1-7/512:ℝ) := by
      dsimp [w,T]
      rw [pow_two, ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num
    have hsecond : w⁻¹*(n:ℝ)*T^2 = (n:ℝ)^(1-7/512:ℝ) := by
      dsimp [w,T]
      calc
        _ = (n:ℝ)^(-(1/64):ℝ)*(n:ℝ)^(1:ℝ)*((n:ℝ)^(1/1024:ℝ))^2 := by
          rw [Real.rpow_neg hn0.le, Real.rpow_one]
        _ = _ := by rw [pow_two, ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
    calc
      _ ≤ (w*(P n).card*(B*T)^2+w⁻¹*((n:ℝ)+1)*(A*T)^2)/2 :=
        J_difference_sparse_le n (D n) (hD n) (u n) (v n) (v' n) (P n) (A*T) (B*T) w hw hu hv hzero
      _ ≤ (w*(L*(n:ℝ)^(31/32:ℝ))*(B*T)^2+w⁻¹*(2*(n:ℝ))*(A*T)^2)/2 := by gcongr
      _ = C*(n:ℝ)^(1-7/512:ℝ) := by
        dsimp [C]
        linear_combination (L*B^2/2)*hfirst+(A^2)*hsecond
      _ = (C*(n:ℝ)^(-(7/512):ℝ))*(n:ℝ) := by
        rw [show (1-7/512:ℝ)=-(7/512)+1 by norm_num, Real.rpow_add hn0, Real.rpow_one, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hn0.le

  have masked_divisor_envelope : ∃ C : ℝ, 1 ≤ C ∧
      (∀ n m : ℕ, m≤n → (m.divisors.card:ℝ) ≤ C*(n:ℝ)^(1/4096:ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ m≤n, (m.divisors.card:ℝ)^2*Real.log n ≤ C^2*(n:ℝ)^(1/1024:ℝ) := by
    obtain ⟨C, hc, hC⟩ := divisor_envelope_at 4096 (by decide)
    refine ⟨C,hc,hC,?_⟩
    have hlog : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ) ^ (1 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1/2048:ℝ)‖ :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2048)).bound
          (by norm_num : (0:ℝ)<1))
    filter_upwards [eventually_ge_atTop 1, hlog] with n hn hlog
    intro m hm
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlog
    calc
      _ ≤ (C*(n:ℝ)^(1/4096:ℝ))^(2:ℕ) * (n:ℝ)^(1/2048:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hC n m hm) 2) hlog hlog0 (by positivity)
      _ = _ := by
        rw [mul_pow, pow_two ((n:ℝ)^(1/4096:ℝ)), ← Real.rpow_add (show 0 < (n:ℝ) by positivity), mul_assoc,
          ← Real.rpow_add (show 0 < (n:ℝ) by positivity)]
        norm_num

  let leftCentral (n : ℕ) := trim n (weight n (F n (1/16)) (F n (1/4)) 0 n)

  let lowCentral (n : ℕ) := trim n (quotientWeight (F n (1/16)) (F n (1/3)) (F n (2/3)) (F n (33/64)))

  let primeLowCentral (n : ℕ) := trim n
    (primeOnlyWeight n (F n (1/16)) (F n (1/3)) (F n (2/3)) (F n (33/64)))

  have low_quotient_prime_replacement (e : ℝ) (he : 0 < e) :
      ∀ᶠ n : ℕ in atTop,
        ‖J n (wide n)ᶜ (leftCentral n) (lowCentral n)-J n (wide n)ᶜ (leftCentral n) (primeLowCentral n)‖ ≤ e*(n:ℝ) := by
    obtain ⟨C,hC,hdiv,henv⟩ := masked_divisor_envelope
    let P (n : ℕ) := support n (F n (1/16)) ∪ targetDivisorSupport n (F n (1/16))
    refine sparse_difference_eventually (fun n => (wide n)ᶜ) (fun n => (wide_measurable n).compl)
      leftCentral lowCentral primeLowCentral P (8+2*C) (C^2) (2*C^2) ?_ e he
    filter_upwards [eventually_ge_atTop 1, henv] with n hn henv
    have hn0 : 0<n := by omega
    have hnR : (0:ℝ)<n := by exact_mod_cast hn0
    have hU : 1≤(n:ℝ)^(1/16:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hUpos : 0<F n (1/16) := (floor_facts hU).1
    have hroot : (n:ℝ)/(F n (1/16):ℝ) ≤ 2*(n:ℝ)^(15/16:ℝ) := by
      calc
        _ = (n:ℝ)*(1/(F n (1/16):ℝ)) := by ring
        _ ≤ (n:ℝ)*(2/(n:ℝ)^(1/16:ℝ)) := mul_le_mul_of_nonneg_left (floor_reciprocal hU) hnR.le
        _ = _ := by
          calc
            _ = 2*((n:ℝ)^(1:ℝ)/(n:ℝ)^(1/16:ℝ)) := by rw [Real.rpow_one]; ring
            _ = _ := by rw [← Real.rpow_sub hnR]; norm_num
    have hpow : (n:ℝ)^(1/4096:ℝ)*(n:ℝ)^(15/16:ℝ) ≤ (n:ℝ)^(31/32:ℝ) := by
      rw [← Real.rpow_add hnR]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    refine ⟨?_,?_,?_,?_⟩
    · have hcard : ((P n).card:ℝ) ≤ (support n (F n (1/16))).card + (targetDivisorSupport n (F n (1/16))).card := by
        exact_mod_cast card_union_le (support n (F n (1/16))) (targetDivisorSupport n (F n (1/16)))
      have hd : ((targetDivisorSupport n (F n (1/16))).card:ℝ) ≤ (2*C)*(n:ℝ)^(31/32:ℝ) := by
        calc
          _ ≤ (n.divisors.card:ℝ)*((n:ℝ)/(F n (1/16):ℝ)) := target_divisor_support_card_le n _ hUpos
          _ ≤ (C*(n:ℝ)^(1/4096:ℝ))*(2*(n:ℝ)^(15/16:ℝ)) := by gcongr; exact hdiv n n le_rfl
          _ = (2*C)*((n:ℝ)^(1/4096:ℝ)*(n:ℝ)^(15/16:ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      calc
        _ ≤ ((support n (F n (1/16))).card:ℝ) + ((targetDivisorSupport n (F n (1/16))).card:ℝ) := hcard
        _ ≤ 8*(n:ℝ)^(31/32:ℝ) + (2*C)*(n:ℝ)^(31/32:ℝ) := add_le_add (support_card_at_frozen_cut n hn) hd
        _ = _ := by ring
    · intro m hm
      by_cases htrim : m∈Ioo (F n (63/64)) (n-F n (63/64))
      · simp only [leftCentral, trim, ite_eq_left htrim]
        exact (weight_bound n _ _ _ _ m hm hn0).trans (henv m hm)
      · simp only [leftCentral, trim, ite_eq_right htrim, abs_zero]; positivity
    · intro m hm
      by_cases htrim : m∈Ioo (F n (63/64)) (n-F n (63/64))
      · simp only [lowCentral, primeLowCentral, trim, ite_eq_left htrim]
        have h := prime_weight_difference_bound n (F n (1/16)) (F n (1/3)) (F n (2/3)) (F n (33/64)) m hn0 hm
        exact h.trans (by nlinarith only [henv m hm])
      · simp only [lowCentral, primeLowCentral, trim, ite_eq_right htrim, sub_self, abs_zero]; positivity
    · intro m hm hP
      by_cases htrim : m∈Ioo (F n (63/64)) (n-F n (63/64))
      · have hm1 : 1 ≤ m := by have := (mem_Ioo.mp htrim).1; omega
        have hpp : m∉support n (F n (1/16)) := fun h => hP (mem_union_left _ h)
        have htd : m∉targetDivisorSupport n (F n (1/16)) := fun h => hP (mem_union_right _ h)
        simp only [lowCentral, primeLowCentral, trim, ite_eq_left htrim]
        exact quotient_weight_eq_of_off_support n _ _ _ _ m hn0 (mem_Icc.mpr ⟨hm1,hm⟩) hpp htd
      · simp only [lowCentral, primeLowCentral, trim, ite_eq_right htrim]

  let realSaving (f : ℕ→ℂ) : Prop :=
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → |(f n).re| ≤ e*(n:ℝ)

  have real_saving_transfer (f g : ℕ→ℂ) (hf : realSaving f)
      (hg : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, ‖g n-f n‖ ≤ e*(n:ℝ)) : realSaving g := by
    intro e he
    obtain ⟨N,hN⟩ := hf (e/2) (by positivity)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hg (e/2) (by positivity))
    refine ⟨max N M,?_⟩
    intro n hn hEven
    have hf' := hN n (by omega) hEven
    have hg' := hM n (by omega)
    have hre : |(g n).re-(f n).re| ≤ e/2*(n:ℝ) := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hg'
    calc
      _ ≤ |(g n).re-(f n).re|+|(f n).re| := by
        have h := abs_add_le ((g n).re-(f n).re) ((f n).re)
        rwa [sub_add_cancel] at h
      _ ≤ e/2*(n:ℝ)+e/2*(n:ℝ) := add_le_add hre hf'
      _ = _ := by ring
  let primeBandWeight (n : ℕ) (band : ℕ → Prop) [DecidablePred band] (m : ℕ) : ℝ :=
    ∑ a ∈ m.divisors with F n (1/3) < a ∧ a ≤ F n (2/3) ∧
      F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧ band (m / a),
      (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ArithmeticFunction.vonMangoldt (m / a)
  let B₁ (n : ℕ) := primeBandWeight n (fun b => b≤F n (111/256))
  let B₂ (n : ℕ) := primeBandWeight n (fun b => F n (111/256)<b ∧ b≤F n (1/2))
  let B₃ (n : ℕ) := primeBandWeight n (fun b => F n (111/256)<b ∧ F n (1/2)<b)
  have bandWeight_split (n : ℕ) :
      primeOnlyWeight n (F n (1/16)) (F n (1/3)) (F n (2/3)) (F n (33/64)) =
        (B₁ n+B₂ n)+B₃ n := by
    funext m
    simp only [Pi.add_apply, B₁, B₂, B₃, primeOnlyWeight, primeBandWeight,
      sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    let test := F n (1/3) < a ∧ a ≤ F n (2/3) ∧ F n (1/16) < m / a ∧
      m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n)
    have regroup (q : Prop) :
        (F n (1/3) < a ∧ a ≤ F n (2/3) ∧ F n (1/16) < m / a ∧
          m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧ q) ↔ test ∧ q := by
      refine ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2⟩, fun h =>
        ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2, h.2⟩⟩
    simp only [regroup]
    change (if test then _ else _) = _
    by_cases ht : test
    · simp only [ht, true_and, ite_true]
      rcases le_or_gt (m / a) (F n (111/256)) with h₁ | h₁
      · simp only [h₁, not_lt_of_ge h₁, false_and, ite_true, ite_false, add_zero]
      · rcases le_or_gt (m / a) (F n (1/2)) with h₂ | h₂
        · simp only [h₁, h₂, not_le_of_gt h₁, not_lt_of_ge h₂, true_and,
            ite_true, ite_false, add_zero, zero_add]
        · simp only [h₁, h₂, not_le_of_gt h₁, not_le_of_gt h₂, true_and,
            ite_true, ite_false, add_zero, zero_add]
    · simp only [ht, false_and, ite_false, add_zero]
  let Jband (B : ℕ → ℕ → ℝ) (n : ℕ) :=
    J n (wide n)ᶜ (leftCentral n) (trim n (B n))
  have Jband_split (n : ℕ) :
      J n (wide n)ᶜ (leftCentral n) (primeLowCentral n) =
        (Jband B₁ n+Jband B₂ n)+Jband B₃ n := by
    unfold primeLowCentral Jband
    rw [bandWeight_split, trim_add, trim_add,
      J_add_right n _ (wide_measurable n).compl,
      J_add_right n _ (wide_measurable n).compl]
  have saving_add (f g : ℕ → ℂ) (hf : realSaving f) (hg : realSaving g) :
      realSaving (fun n => f n+g n) := by
    intro ε hε
    obtain ⟨F₀, hF₀⟩ := hf (ε/2) (by positivity)
    obtain ⟨G₀, hG₀⟩ := hg (ε/2) (by positivity)
    refine ⟨max F₀ G₀, ?_⟩
    intro n hn he
    rw [Complex.add_re]
    exact (abs_add_le _ _).trans (by
      have hf₀ := hF₀ n (by omega) he
      have hg₀ := hG₀ n (by omega) he
      linarith only [hf₀, hg₀])
  intro h₁ h₂ h₃
  have hB₁ : realSaving (Jband B₁) := by
    simpa only [realSaving, Jband, J, leftCentral, trim_poly, wide, weight, B₁,
      primeBandWeight, F, phase] using h₁
  have hB₂ : realSaving (Jband B₂) := by
    simpa only [realSaving, Jband, J, leftCentral, trim_poly, wide, weight, B₂,
      primeBandWeight, F, phase] using h₂
  have hB₃ : realSaving (Jband B₃) := by
    simpa only [realSaving, Jband, J, leftCentral, trim_poly, wide, weight, B₃,
      primeBandWeight, F, phase] using h₃
  have hPrime : realSaving (fun n => J n (wide n)ᶜ (leftCentral n) (primeLowCentral n)) := by
    simpa only [Jband_split] using saving_add _ _ (saving_add _ _ hB₁ hB₂) hB₃
  have hLow : realSaving (fun n => J n (wide n)ᶜ (leftCentral n) (lowCentral n)) :=
    real_saving_transfer _ _ hPrime low_quotient_prime_replacement
  simpa only [realSaving, J, leftCentral, lowCentral, trim_poly, wide, weight, quotientWeight,
    F, phase, max_eq_left (Nat.zero_le _)] using hLow
