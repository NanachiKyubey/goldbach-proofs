import Mathlib

open Finset
open scoped BigOperators

-- child 1 zh: 保留原题的方向、截顶和分离，只计互素配对并证明其占比至多为 79/1000。
-- child 1 en: Keep the orientation, cap and separation, and bound the coprime pairs by 79/1000 of the sieve volume.
-- child 2 zh: 对充分大的偶数，终筛体积至少是 n 的三分之二次幂的 2000 倍。
-- child 2 en: For sufficiently large even targets the terminal sieve volume is at least 2000 times n to the two-thirds.
theorem Conjectures.Cuts.Cut68b36d1061a420f8bccb9476
    (hCoprime : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{m ∈ {x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac} | m.Coprime (x14 - m)}.card : ℝ) ≤ (79 / 1000 : ℝ) * x4 x14)
    (hVolume : let window (n : ℕ) := Finset.Icc ((n+2)/3) (2*n/3)
      let volume (n : ℕ) := ((window n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
      ∃ N : ℕ, ∀ n ≥ N, Even n → 2000 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ volume n) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac}.card : ℝ) ≤ (159 / 2000 : ℝ) * x4 x14) := by
  have largePrimeFactors_card_le_two {n cutoff : ℕ}
      (hn : 0 < n) (hcube : n < cutoff ^ 3) :
      (n.primeFactors.filter fun p => cutoff ≤ p).card ≤ 2 := by
    let factors := n.primeFactors.filter fun p => cutoff ≤ p
    change factors.card ≤ 2
    have hcutoff : 0 < cutoff := by
      by_contra! h
      simp [show cutoff = 0 by omega] at hcube
    have hprodDvd : (∏ p ∈ factors, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset factors n.primeFactors id
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    have hprod : cutoff ^ factors.card ≤ ∏ p ∈ factors, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
    by_contra! hcard
    have hpow := Nat.pow_le_pow_right hcutoff (show 3 ≤ factors.card by omega)
    exact (not_le_of_gt hcube) (hpow.trans (hprod.trans (Nat.le_of_dvd hn hprodDvd)))

  have card_large_common_factor_le {n cutoff : ℕ} {S : Finset ℕ}
      (hn : 0 < n) (hcube : n < cutoff ^ 3) (hS : S ⊆ Finset.Ioc 0 n) :
      (S.filter fun m => ¬ Nat.Coprime m (n - m) ∧
        (cutoff ≤ m.minFac ∨ cutoff ≤ (n - m).minFac)).card ≤ 2 * (n / cutoff) := by
    classical
    have hcutoff : 0 < cutoff := by
      by_contra! h
      simp [show cutoff = 0 by omega] at hcube
    let factors := n.primeFactors.filter fun p => cutoff ≤ p
    let multiples (p : ℕ) := (Finset.Ioc 0 n).filter fun m => p ∣ m
    have hsub : (S.filter fun m => ¬ Nat.Coprime m (n - m) ∧
        (cutoff ≤ m.minFac ∨ cutoff ≤ (n - m).minFac)) ⊆ factors.biUnion multiples := by
      intro m hm
      obtain ⟨hmS, hnoncoprime, hlarge⟩ := Finset.mem_filter.mp hm
      have hmBounds := Finset.mem_Ioc.mp (hS hmS)
      obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hnoncoprime
      have hpLeft := hpgcd.trans (Nat.gcd_dvd_left m (n - m))
      have hpRight := hpgcd.trans (Nat.gcd_dvd_right m (n - m))
      have hpSum := Nat.dvd_add hpLeft hpRight
      rw [Nat.add_sub_of_le hmBounds.2] at hpSum
      have hcutoff_le : cutoff ≤ p := hlarge.elim
        (fun h => h.trans (Nat.minFac_le_of_dvd hp.two_le hpLeft))
        (fun h => h.trans (Nat.minFac_le_of_dvd hp.two_le hpRight))
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpSum, hn.ne'⟩, hcutoff_le⟩,
          Finset.mem_filter.mpr ⟨hS hmS, hpLeft⟩⟩
    calc
      _ ≤ (factors.biUnion multiples).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ factors, (multiples p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ factors, n / cutoff := by
        apply Finset.sum_le_sum
        intro p hp
        rw [show (multiples p).card = n / p from Nat.Ioc_filter_dvd_card_eq_div n p]
        exact Nat.div_le_div_left (Finset.mem_filter.mp hp).2 hcutoff
      _ = factors.card * (n / cutoff) := by simp [Nat.mul_comm]
      _ ≤ 2 * (n / cutoff) := Nat.mul_le_mul_right _ (largePrimeFactors_card_le_two hn hcube)

  have card_large_common_factor_at_two_fifths {n : ℕ} {S : Finset ℕ}
      (hn : (2 : ℕ) ^ 15 ≤ n) (hS : S ⊆ Finset.Ioc 0 n) :
      let threshold := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      ((S.filter fun m => ¬ Nat.Coprime m (n - m) ∧
        (threshold < m.minFac ∨ threshold < (n - m).minFac)).card : ℝ) ≤
        (n : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only
    let x : ℝ := n
    let cutoff : ℕ := ⌊x ^ (2 / 5 : ℝ)⌋₊ + 1
    have hnpos : 0 < n := (by norm_num : 0 < (2 : ℕ) ^ 15).trans_le hn
    have hxone : 1 ≤ x := by
      change (1 : ℝ) ≤ (n : ℝ)
      exact_mod_cast Nat.succ_le_of_lt hnpos
    have hxpos : 0 < x := zero_lt_one.trans_le hxone
    have hfloor : x ^ (2 / 5 : ℝ) < (cutoff : ℝ) := by
      simpa [cutoff] using Nat.lt_floor_add_one (x ^ (2 / 5 : ℝ))
    have hcube : n < cutoff ^ 3 := by
      have hr : x < (cutoff : ℝ) ^ (3 : ℕ) := calc
        x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ x ^ ((2 / 5 : ℝ) * 3) :=
          Real.rpow_le_rpow_of_exponent_le hxone (by norm_num)
        _ = (x ^ (2 / 5 : ℝ)) ^ (3 : ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hxpos.le (2 / 5) 3
        _ < (cutoff : ℝ) ^ (3 : ℕ) := pow_lt_pow_left₀ hfloor (by positivity) (by decide)
      change (n : ℝ) < (cutoff : ℝ) ^ (3 : ℕ) at hr
      exact_mod_cast hr
    have hnat := card_large_common_factor_le hnpos hcube hS
    have hquotient : ((n / cutoff : ℕ) : ℝ) ≤ x ^ (3 / 5 : ℝ) := calc
      ((n / cutoff : ℕ) : ℝ) ≤ x / (cutoff : ℝ) := Nat.cast_div_le
      _ ≤ x / x ^ (2 / 5 : ℝ) :=
        div_le_div_of_nonneg_left hxpos.le (by positivity) hfloor.le
      _ = x ^ (1 - 2 / 5 : ℝ) := by rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ = x ^ (3 / 5 : ℝ) := by norm_num
    have htwo : (2 : ℝ) ≤ x ^ (1 / 15 : ℝ) := calc
      (2 : ℝ) = ((2 : ℝ) ^ (15 : ℕ)) ^ (1 / 15 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ x ^ (1 / 15 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (by
            change (2 : ℝ) ^ (15 : ℕ) ≤ (n : ℝ)
            exact_mod_cast hn) (by norm_num)
    have hscale : 2 * x ^ (3 / 5 : ℝ) ≤ x ^ (2 / 3 : ℝ) := calc
      2 * x ^ (3 / 5 : ℝ) ≤ x ^ (1 / 15 : ℝ) * x ^ (3 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = x ^ ((1 / 15 : ℝ) + 3 / 5) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ (2 / 3 : ℝ) := by norm_num
    have hcount :
        ((S.filter fun m => ¬ Nat.Coprime m (n - m) ∧
          (cutoff ≤ m.minFac ∨ cutoff ≤ (n - m).minFac)).card : ℝ) ≤
          2 * ((n / cutoff : ℕ) : ℝ) := by exact_mod_cast hnat
    exact hcount.trans ((mul_le_mul_of_nonneg_left hquotient (by norm_num)).trans hscale)
  intro window primes side volume cap high separated δ η hδ hδupper hη
  obtain ⟨NC, hNC⟩ := hCoprime δ η hδ hδupper hη
  obtain ⟨NV, hNV⟩ := hVolume
  refine ⟨max (2^15) (max NC NV), ?_⟩
  intro n hn hEven
  have hnLarge : (2 : ℕ)^15 ≤ n := (le_max_left _ _).trans hn
  have hnC : NC ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnV : NV ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let T := (separated n δ η).filter fun m => high n < (n - m).minFac
  let cop (m : ℕ) := m.Coprime (n - m)
  have hc : ((T.filter cop).card : ℝ) ≤ (79 / 1000 : ℝ) * volume n := by
    exact hNC n hnC hEven
  have hwindow : window n ⊆ Finset.Ioc 0 n := by
    intro m hm
    change m ∈ Finset.Icc ((n + 2) / 3) (2 * n / 3) at hm
    have hb := Finset.mem_Icc.mp hm
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsubset : T.filter (fun m => ¬ cop m) ⊆
      (window n).filter (fun m => ¬ m.Coprime (n - m) ∧
        (high n < m.minFac ∨ high n < (n - m).minFac)) := by
    intro m hm
    obtain ⟨hmT, hmNotCop⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmSep, hmHigh⟩ := Finset.mem_filter.mp hmT
    have hmSide := (Finset.mem_filter.mp hmSep).1
    have hmWindow := (Finset.mem_filter.mp hmSide).1
    exact Finset.mem_filter.mpr ⟨hmWindow, hmNotCop, Or.inr hmHigh⟩
  have hnoncop : (((T.filter (fun m => ¬ cop m)).card : ℕ) : ℝ) ≤
      (n : ℝ) ^ (2 / 3 : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans
      (card_large_common_factor_at_two_fifths hnLarge hwindow)
  have htotal : ((T.filter cop).card : ℝ) + ((T.filter (fun m => ¬ cop m)).card : ℝ)
      = (T.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) cop
  have hv : 2000 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ volume n := hNV n hnV hEven
  change (T.card : ℝ) ≤ (159 / 2000 : ℝ) * volume n
  linarith only [hc, hnoncop, htotal, hv]
