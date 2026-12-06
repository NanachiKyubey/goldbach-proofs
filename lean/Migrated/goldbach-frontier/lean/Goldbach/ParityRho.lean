import Goldbach.ParityBin

/-!
# The divisor formula for `y² + 2x²`, part 2: the closed form

`2 ρ(n) = ∏_{q^e ‖ n} rhoFactor q e` for `n ≡ 3 (mod 8)` (`rhoFormula : RhoFormula`), from the Hecke
recursions of `ParityBin` and the multiplicativity of the product `gprod`.
-/

open Finset

namespace Goldbach.Parity

noncomputable section

open scoped Classical

/-- The product of the local factors. -/
def gprod (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors, rhoFactor q (n.factorization q)

lemma rhoFactor_zero (q : ℕ) : rhoFactor q 0 = 1 := by
  unfold rhoFactor
  split_ifs <;> first | rfl | omega

lemma gprod_pow_mul {p : ℕ} (hp : p.Prime) (j m : ℕ) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    gprod (p ^ j * m) = rhoFactor p j * gprod m := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [rhoFactor_zero]
  · have hfac : ∀ q, (p ^ j * m).factorization q = (if p = q then j else 0) + m.factorization q := by
      intro q
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_apply]
      split_ifs <;> simp
    have hpf : (p ^ j * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm,
        Nat.primeFactors_prime_pow hj.ne' hp, Finset.insert_eq]
    have hnot : p ∉ m.primeFactors := by
      intro h; exact hpm (Nat.dvd_of_mem_primeFactors h)
    unfold gprod
    rw [hpf, prod_insert hnot, hfac p, Nat.factorization_eq_zero_of_not_dvd hpm]
    simp only [if_true, add_zero]
    congr 1
    refine prod_congr rfl (fun q hq => ?_)
    have hqp : p ≠ q := fun h => hnot (h ▸ hq)
    rw [hfac q, if_neg hqp, zero_add]

lemma gprod_mul_prime_split {p : ℕ} (hp : p.Prime) (hs : p % 8 = 1 ∨ p % 8 = 3) (n : ℕ)
    (hn : n ≠ 0) :
    gprod (p * n) + (if p ∣ n then gprod (n / p) else 0) = 2 * gprod n := by
  obtain ⟨j, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rcases j with _ | j
  · have h1 : p * (p ^ 0 * m) = p ^ 1 * m := by ring
    have hnd : ¬ p ∣ p ^ 0 * m := by simpa using hpm
    rw [h1, gprod_pow_mul hp 1 m hm hpm, if_neg hnd, gprod_pow_mul hp 0 m hm hpm,
      rhoFactor_split hs, rhoFactor_split hs]
    ring
  · have h1 : p * (p ^ (j + 1) * m) = p ^ (j + 2) * m := by ring
    have hd : p ∣ p ^ (j + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero j)) m
    have h2 : p ^ (j + 1) * m / p = p ^ j * m := by
      have : p ^ (j + 1) * m = p * (p ^ j * m) := by ring
      rw [this]; exact Nat.mul_div_cancel_left _ hp.pos
    rw [h1, if_pos hd, h2, gprod_pow_mul hp (j + 2) m hm hpm, gprod_pow_mul hp j m hm hpm,
      gprod_pow_mul hp (j + 1) m hm hpm, rhoFactor_split hs, rhoFactor_split hs, rhoFactor_split hs]
    ring

lemma gprod_mul_prime_inert {p : ℕ} (hp : p.Prime) (hs : ¬ (p % 8 = 1 ∨ p % 8 = 3)) (n : ℕ)
    (hn : n ≠ 0) :
    gprod (p * n) = if p ∣ n then gprod (n / p) else 0 := by
  obtain ⟨j, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rcases j with _ | j
  · have h1 : p * (p ^ 0 * m) = p ^ 1 * m := by ring
    have hnd : ¬ p ∣ p ^ 0 * m := by simpa using hpm
    rw [h1, gprod_pow_mul hp 1 m hm hpm, if_neg hnd, rhoFactor_nonsplit hs]
    simp
  · have h1 : p * (p ^ (j + 1) * m) = p ^ (j + 2) * m := by ring
    have hd : p ∣ p ^ (j + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero j)) m
    have h2 : p ^ (j + 1) * m / p = p ^ j * m := by
      have : p ^ (j + 1) * m = p * (p ^ j * m) := by ring
      rw [this]; exact Nat.mul_div_cancel_left _ hp.pos
    rw [h1, if_pos hd, h2, gprod_pow_mul hp (j + 2) m hm hpm, gprod_pow_mul hp j m hm hpm,
      rhoFactor_nonsplit hs, rhoFactor_nonsplit hs]
    have : (j + 2) % 2 = j % 2 := by omega
    rw [this]

lemma card_sqB_one : (sqB 1).card = 2 := by
  unfold sqB box2
  decide +kernel

lemma card_Bq_one : (Bq 1).card = 2 := by
  rw [card_Bq]; exact card_sqB_one

lemma gprod_one : gprod 1 = 1 := by simp [gprod]

theorem card_Bq_odd : ∀ n : ℕ, n % 2 = 1 → (Bq n).card = 2 * gprod n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; rw [card_Bq_one, gprod_one]
    · have hn0 : n ≠ 0 := by omega
      have hp : n.minFac.Prime := Nat.minFac_prime h1
      have hp2 : n.minFac ≠ 2 := by
        intro h
        have : 2 ∣ n := h ▸ Nat.minFac_dvd n
        omega
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      generalize n.minFac = p at hp hp2 hm
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn0 hm
      have hmn : m < n := by rw [hm]; nlinarith [Nat.pos_of_ne_zero hm0, hp.two_le]
      have hmodd : m % 2 = 1 := by
        rcases Nat.even_or_odd m with he | ho
        · exfalso
          have : 2 ∣ n := by rw [hm]; exact Dvd.dvd.mul_left (even_iff_two_dvd.1 he) p
          omega
        · exact Nat.odd_iff.1 ho
      have iHm := ih m hmn hmodd
      have hW := card_Wb hp m
      have hpm : n = p * m := hm
      subst hpm
      by_cases hdvd : p ∣ m
      · obtain ⟨k, rfl⟩ := hdvd
        have hk0 : k ≠ 0 := by rintro rfl; simp at hm0
        have hkdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
        have hkn : k < p * (p * k) := by nlinarith [Nat.pos_of_ne_zero hk0, hp.two_le]
        have hkodd : k % 2 = 1 := by
          rcases Nat.even_or_odd k with he | ho
          · exfalso
            have : 2 ∣ p * k := Dvd.dvd.mul_left (even_iff_two_dvd.1 he) p
            omega
          · exact Nat.odd_iff.1 ho
        have iHk := ih k hkn hkodd
        rw [if_pos (dvd_mul_right p k), hkdiv] at hW
        by_cases hs : p % 8 = 1 ∨ p % 8 = 3
        · have := Fact.mk hp
          obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 hs
          have hsplit := card_Bq_split t (by rw [ht]) hp2 (p * k)
          have hg := gprod_mul_prime_split hp hs (p * k) hm0
          rw [if_pos (dvd_mul_right p k), hkdiv] at hg
          rw [hW, iHk, iHm] at hsplit
          omega
        · have := Fact.mk hp
          have hns : ¬ IsSquare (-2 : ZMod p) := fun h => hs ((ZMod.exists_sq_eq_neg_two_iff hp2).1 h)
          have hin := card_Bq_inert hp hns (p * k)
          have hg := gprod_mul_prime_inert hp hs (p * k) hm0
          rw [if_pos (dvd_mul_right p k), hkdiv] at hg
          rw [hin, hW, iHk, hg]
      · rw [if_neg hdvd] at hW
        by_cases hs : p % 8 = 1 ∨ p % 8 = 3
        · have := Fact.mk hp
          obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 hs
          have hsplit := card_Bq_split t (by rw [ht]) hp2 m
          have hg := gprod_mul_prime_split hp hs m hm0
          rw [if_neg hdvd] at hg
          rw [hW, iHm] at hsplit
          omega
        · have := Fact.mk hp
          have hns : ¬ IsSquare (-2 : ZMod p) := fun h => hs ((ZMod.exists_sq_eq_neg_two_iff hp2).1 h)
          have hin := card_Bq_inert hp hns m
          have hg := gprod_mul_prime_inert hp hs m hm0
          rw [if_neg hdvd] at hg
          rw [hin, hW, hg]

/-- The divisor formula for `y² + 2x²` at `n ≡ 3 (mod 8)`. -/
theorem rhoFormula : RhoFormula := by
  intro n hn
  have h1 := card_OS n
  rw [← sqB_eq_OS hn, ← card_Bq] at h1
  have h2 := card_Bq_odd n (by omega)
  unfold gprod at h2
  omega

end

end Goldbach.Parity
