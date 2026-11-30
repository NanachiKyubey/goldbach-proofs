import GBLinnikSelbergException

open Finset ArithmeticFunction OAI.Problem337.SelbergOptimal
open scoped ArithmeticFunction
namespace GBLinnikSelbergWeighted

noncomputable section

def cutoffPrimes (z : ℕ) : Finset ℕ := (range z).filter (fun p => p.Prime ∧ Odd p)
def cutoffProduct (z : ℕ) : ℕ := ∏ p ∈ cutoffPrimes z,p

private theorem cutoffProd_prime (z : ℕ) :
    (cutoffProduct z).primeFactors = cutoffPrimes z :=
  Nat.primeFactors_prod fun _ hp => (mem_filter.mp hp).2.1

private theorem cutoffProd_squarefree (z : ℕ) : Squarefree (cutoffProduct z) := by
  classical
  apply squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_filter.mp hp).2.1
      (mem_filter.mp hq).2.1).mpr hpq)
  · intro p hp
    exact (mem_filter.mp hp).2.1.prime.squarefree

private theorem cutoffProd_odd (z : ℕ) : Odd (cutoffProduct z) := by
  unfold cutoffProduct
  have h (D : Finset ℕ) (hD : D ⊆ cutoffPrimes z) : Odd (∏ p ∈ D,p) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert p D hp IH =>
      rw [prod_insert hp]
      exact ((mem_filter.mp (hD (mem_insert_self _ _))).2.2).mul
        (IH fun q hq => hD (mem_insert_of_mem hq))
  exact h _ subset_rfl

private theorem cutoffProd_all (z p : ℕ) (hp : p.Prime) (ho : Odd p) (hl : p<z) :
    p ∣ cutoffProduct z := by
  apply Nat.dvd_of_mem_primeFactors
  rw [cutoffProd_prime]
  exact mem_filter.mpr ⟨mem_range.mpr hl,hp,ho⟩

def shiftEuler (z h : ℕ) : ℝ :=
  ∏ p ∈ ((cutoffProduct z).gcd h).primeFactors, (1 + 1 / ((p:ℝ)-2))

/-- Exact Selberg finite upper bound with the same normalization as the
certification script, specialized to the actual shifted weighted prime pair.
The required external inputs are only the directed integer row and a local AP remainder. -/
theorem weighted_shifted_finite
    (I : Finset ℕ) (w : ℕ → ℝ) {z h N : ℕ} {E R C : ℝ} (scale : ℕ)
    (hz : 2 ≤ z) (hhpos : 0 < h) (hh : h ≤ 2^144) (hN : 0 < N)
    (hI : ∀ n ∈ I, n+h ≤ N) (hw : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (hscale : 0 < scale) (hrow : DirectedRows scale z)
    (hE : 0 < E) (hR : 0 ≤ R) (hC : 0 < C)
    (hAP : ∀ d, d ∣ cutoffProduct z → d.Coprime h → d ≤ (z-1)*(z-1) →
      |(∑ n ∈ I, if d ∣ n+h then Λ n * w n else 0) - E/(d.totient:ℝ)| ≤ R) :
    (∑ n ∈ I, Λ n * w n * Λ (n+h)) / (C * shiftEuler z h * E) ≤
      (Real.log N / (C * Gexact z)) *
        (1 + (((phiStarSet z).card:ℝ)^2 * R + (z:ℝ) * Real.log N * Gexact z)/E) := by
  let P := cutoffProduct z
  let bad := P.gcd h
  let Q := P / bad
  have hPsf : Squarefree P := cutoffProd_squarefree z
  have hPodd : Odd P := cutoffProd_odd z
  have hbad : bad ∣ P := Nat.gcd_dvd_left _ _
  have hbadmax : bad ≤ 2^144 := (Nat.le_of_dvd hhpos (Nat.gcd_dvd_right _ _)).trans hh
  have hQP : Q ∣ P := Nat.div_dvd_of_dvd hbad
  have hQsf : Squarefree Q := hPsf.squarefree_of_dvd hQP
  have hQodd : Odd Q := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact (Nat.not_even_iff_odd.mpr hPodd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hQP))
  have hnon (n : ℕ) : 0 ≤ Λ n * w n := mul_nonneg vonMangoldt_nonneg (hw n)
  let s := shiftedSieve I h (fun n => Λ n * w n) hnon E P hPsf hPodd
  let good := shiftedSieve I h (fun n => Λ n * w n) hnon E Q hQsf hQodd
  let Gg := normalizer good (z-1)
  let L1 := ∑ a ∈ good.prodPrimes.divisors, |optimalWeight good (z-1) a|
  have hlev : 1 ≤ z-1 := by omega
  have hpall : ∀ p, p.Prime → Odd p → p < z → p ∣ s.prodPrimes := cutoffProd_all z
  have hnu : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1) := by
    intro p hp _
    exact reciprocalTotient_prime hp
  have heq := exact_normalizer_eq s (by omega : 0 < z) hPodd hpall hnu
  have hcomp : Gexact z ≤ shiftEuler z h * Gg :=
    heq ▸ normalizer_compensated s good (z-1) hbad rfl hPodd hnu rfl
  have hL1 : Gexact z * L1^2 ≤ shiftEuler z h * ((phiStarSet z).card:ℝ)^2 :=
    weighted_L1_of_directedRows s good hz hscale hbad hbadmax rfl hPodd hpall hnu rfl (fun _ _ => rfl) hrow
  have hF : 1 ≤ shiftEuler z h := by
    apply one_le_prod₀
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hden : (0 : ℝ) ≤ (p:ℝ)-2 := by
      have h : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp'.two_le
      linarith
    have h := one_div_nonneg.mpr hden
    linarith
  have hsieve : good.siftedSum ≤ E / Gg + L1^2 * R := by
    apply weighted_L1_sq good hlev R
    intro d hd hzD
    have hD := Nat.dvd_of_mem_divisors hd
    have hc : d.Coprime h :=
      (Nat.coprime_div_gcd_of_squarefree hPsf : Q.Coprime h).coprime_dvd_left hD
    have heqR : good.rem d =
      (∑ n ∈ I, if d ∣ n+h then Λ n * w n else 0) - E/(d.totient:ℝ) := by
      unfold BoundingSieve.rem
      change good.multSum d - ((d.totient:ℝ)⁻¹)*E = _
      rw [shiftedSieve_multSum]
      ring
    rw [heqR]
    exact hAP d (hD.trans hQP) hc hzD
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hω : (Q.primeFactors.card:ℝ) ≤ z := by
    exact_mod_cast (show Q.primeFactors.card ≤ z by
      rw [← card_range z]
      apply card_le_card
      intro p hp
      have hq := (Nat.primeFactors_mono hQP hPsf.ne_zero) hp
      rw [cutoffProd_prime] at hq
      exact (mem_filter.mp hq).1)
  have hpair := prime_pair_split I w h N Q hN (Nat.pos_of_ne_zero hQsf.ne_zero) hI hw hw1
  rw [← shiftedSieve_siftedSum I h _ hnon E Q hQsf hQodd] at hpair
  apply weighted_normalized_L1 _ _ _ _ _ _ _ _ _ _ L1 hE
      (heq ▸ normalizer_pos s hlev) (normalizer_pos good hlev) hF hC hlog hR (by positivity) hcomp hL1
  exact hpair.trans (mul_le_mul_of_nonneg_left
    (add_le_add hsieve (mul_le_mul_of_nonneg_right hω hlog)) hlog)

end
end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.weighted_shifted_finite
