import Mathlib
import Conjectures.Cuts.Task99950cab5c8977334dbea5e5

open Finset ArithmeticFunction

-- Off the unit classes, the only possible nonzero arguments below the cutoff are
-- p, p squared, p cubed, and p to the fourth. Only the last three share a residue.
namespace PrimeSquareCorrection

private theorem sum_on_support (s t : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, i ∉ t → f i = 0) :
    (∑ i ∈ s, f i) = ∑ i ∈ t, if i ∈ s then f i else 0 := by
  classical
  rw [← sum_filter]
  exact (sum_subset (fun i hi => (mem_filter.mp hi).2)
    (fun i hi h => hf i hi (fun ht => h (mem_filter.mpr ⟨ht, hi⟩)))).symm

private theorem support (p k X : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hb : X ≤ 4*p^4)
    (hk : k < X) (hd : p ∣ k) (hn : vonMangoldt k ≠ 0) :
    k ∈ ({p, p^2, p^3, p^4} : Finset ℕ) := by
  obtain ⟨r, j, hr, hj, rfl⟩ := (isPrimePow_nat_iff k).mp (vonMangoldt_ne_zero_iff.mp hn)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)
  have h4 : j ≤ 4 := by
    by_contra! h
    have hge := Nat.pow_le_pow_right hp.pos (show 5 ≤ j by omega)
    have hpow : 4*p^4 < p^5 := by
      calc 4*p^4 < p*p^4 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos 4)
           _ = p^5 := by ring
    omega
  interval_cases j <;> simp_all

private noncomputable def corr (w : ℕ → ℝ) (X q : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 ((X-1)/q), ∑ k ∈ range (X-q*d), w k * w (k+q*d)

private theorem split_corr (p X : ℕ) :
    corr (fun k => vonMangoldt k) X (p^2) =
      corr (fun k => if p ∣ k then 0 else vonMangoldt k) X (p^2) +
      corr (fun k => if p ∣ k then vonMangoldt k else 0) X (p^2) := by
  unfold corr
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have hd : p ∣ p^2*d := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hiff : p ∣ k+p^2*d ↔ p ∣ k := (Nat.dvd_add_iff_left hd).symm
  by_cases h : p ∣ k <;> simp [hiff, h]

private theorem exceptional (p X : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hb : X ≤ 4*p^4) :
    corr (fun k => if p ∣ k then vonMangoldt k else 0) X (p^2) =
      ((if p^3 < X then (1:ℝ) else 0) + (if p^4 < X then (2:ℝ) else 0)) *
        (Real.log (p:ℝ))^2 := by
  classical
  let V (k : ℕ) : ℝ := if p ∣ k then vonMangoldt k else 0
  let A : Finset ℕ := {p, p^2, p^3, p^4}
  let K (u v : ℕ) : ℝ := if u<v ∧ Nat.mod u (p^2) = Nat.mod v (p^2) then V u * V v else 0
  have hV (k : ℕ) (hk : k ∈ range X) (h : k ∉ A) : V k = 0 := by
    by_cases hd : p ∣ k
    · have hn : vonMangoldt k = 0 := by
        by_contra bad
        exact h (support p k X hp h5 hb (mem_range.mp hk) hd bad)
      simp [V, hd, hn]
    · simp [V, hd]
  have row (k : ℕ) : (∑ v ∈ range X, K k v) = ∑ v ∈ A, if v < X then K k v else 0 := by
    simpa only [mem_range] using sum_on_support (range X) A (K k) (fun v hv ht => by
      simp [K, hV v hv ht])
  have allRows : (∑ u ∈ range X, ∑ v ∈ range X, K u v) =
      ∑ u ∈ A, if u < X then (∑ v ∈ A, if v < X then K u v else 0) else 0 := by
    have h := sum_on_support (range X) A (fun u => ∑ v ∈ range X, K u v) (by
      intro u hu ht
      apply sum_eq_zero
      intro v _
      simp [K, hV u hu ht])
    simpa only [mem_range, row] using h
  change corr V X (p^2) = _
  unfold corr
  rw [← LagSquare.positive V X (p^2) (pow_pos hp.pos _)]
  have hkernel : (∑ u ∈ range X, ∑ v ∈ (range X).filter
      (fun v => u < v ∧ Nat.mod u (p^2) = Nat.mod v (p^2)), V u * V v) =
      ∑ u ∈ range X, ∑ v ∈ range X, K u v := by simp only [sum_filter, K]
  trans (∑ u ∈ A, if u < X then (∑ v ∈ A, if v < X then K u v else 0) else 0)
  · exact hkernel.trans allRows
  have h12 : p < p^2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)
  have h23 : p^2 < p^3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  have h34 : p^3 < p^4 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  have h13 := h12.trans h23
  have h14 := h13.trans h34
  have h24 := h23.trans h34
  have hm1 : Nat.mod p (p^2) = p := Nat.mod_eq_of_lt h12
  have hm2 : Nat.mod (p^2) (p^2) = 0 := Nat.mod_self _
  have hm3 : Nat.mod (p^3) (p^2) = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (by decide : 2 ≤ 3))
  have hm4 : Nat.mod (p^4) (p^2) = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (by decide : 2 ≤ 4))
  have v1 : V p = Real.log p := by simp [V, vonMangoldt_apply_prime hp]
  have vpow (j : ℕ) (hj : j ≠ 0) : V (p^j) = Real.log p := by
    simp [V, dvd_pow_self _ hj, vonMangoldt_apply_pow hj, vonMangoldt_apply_prime hp]
  have v2 := vpow 2 (by decide)
  have v3 := vpow 3 (by decide)
  have v4 := vpow 4 (by decide)
  simp [A, K, h12.ne, h13.ne, h14.ne, h23.ne, h24.ne, h34.ne,
    h12, h13, h14, h23, h24, h34, not_lt_of_ge h12.le, not_lt_of_ge h13.le,
    not_lt_of_ge h14.le, not_lt_of_ge h23.le, not_lt_of_ge h24.le, not_lt_of_ge h34.le,
    hm1, hm2, hm3, hm4, hp.ne_zero, v1, v2, v3, v4]
  split_ifs <;> first | omega | ring

end PrimeSquareCorrection

theorem Conjectures.Cuts.Task15d7d2153e204637df433b78 : (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); ∀ (x2 x3 : ℕ), Nat.Prime x2 → (5 : ℕ) ≤ x2 → x3 ≤ (4 : ℕ) * x2 ^ (4 : ℕ) → x1 (fun (x7 : ℕ) => ArithmeticFunction.vonMangoldt x7) x3 (x2 ^ (2 : ℕ)) = x1 (fun (x7 : ℕ) => if x2 ∣ x7 then (0 : ℝ) else ArithmeticFunction.vonMangoldt x7) x3 (x2 ^ (2 : ℕ)) + ((if x2 ^ (3 : ℕ) < x3 then (1 : ℝ) else (0 : ℝ)) + if x2 ^ (4 : ℕ) < x3 then (2 : ℝ) else (0 : ℝ)) * Real.log ↑x2 ^ (2 : ℕ)) := by
  intro C p X hp h5 hb
  exact (PrimeSquareCorrection.split_corr p X).trans
    (congrArg (_ + ·) (PrimeSquareCorrection.exceptional p X hp h5 hb))
