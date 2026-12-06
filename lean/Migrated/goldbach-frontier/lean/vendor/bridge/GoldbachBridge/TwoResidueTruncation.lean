import GoldbachBridge.TwoResidueOrthogonality
import GoldbachBridge.RoughPrimeReciprocals
import GoldbachBridge.BalancedDivisors

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Subsets whose squarefree product is at most the sieve threshold. -/
def sieveFeatureSets (S : Finset ℕ) (Q : ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter (fun s => (∏ p ∈ s, p) ≤ Q)

/-- The sum of the products of local odds over the retained subsets. -/
noncomputable def sieveFeatureMass (Y : ℕ) (S : Finset ℕ) (Q : ℕ) : ℝ :=
  ∑ s ∈ sieveFeatureSets S Q, ∏ p ∈ s, twoResidueOdds Y p

private theorem odds_nonneg_of_two_le (Y : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ twoResidueOdds Y p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold twoResidueOdds twoResidueCount
  split <;> exact div_nonneg (by norm_num) (by linarith)

private theorem share_le_two_div (Y : ℕ) {p : ℕ} (hp : 5 ≤ p) :
    twoResidueOdds Y p / (1 + twoResidueOdds Y p) ≤ 2 / (p:ℝ) := by
  let c := twoResidueCount Y p
  have hc : c ≤ 2 := by unfold c twoResidueCount; split <;> norm_num
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p:ℝ)-c := by linarith
  have hpos : 0 < (p:ℝ) := by linarith
  have hone : 1 + c/((p:ℝ)-c) = (p:ℝ)/((p:ℝ)-c) := by field_simp; ring
  change (c/((p:ℝ)-c))/(1+c/((p:ℝ)-c)) ≤ _
  rw [hone]
  calc _ = c/(p:ℝ) := by field_simp
       _ ≤ _ := div_le_div_of_nonneg_right hc hpos.le

/-- The empty subset supplies unit mass whenever the threshold is at least one. -/
theorem one_le_sieveFeatureMass (Y : ℕ) (S : Finset ℕ) (Q : ℕ) (hQ : 1 ≤ Q)
    (hS : ∀ p ∈ S, Nat.Prime p) : 1 ≤ sieveFeatureMass Y S Q := by
  have he : (∅ : Finset ℕ) ∈ sieveFeatureSets S Q := by simp [sieveFeatureSets, hQ]
  calc (1:ℝ) = ∏ p ∈ (∅ : Finset ℕ), twoResidueOdds Y p := by simp
       _ ≤ sieveFeatureMass Y S Q := single_le_sum (fun s hs =>
         prod_nonneg fun p hp => odds_nonneg_of_two_le Y
           (hS p (mem_powerset.mp (mem_filter.mp hs).1 hp)).two_le) he

/-- Distinct subsets of primes give distinct positive integers below the threshold. -/
theorem sieveFeatureSets_card_le (S : Finset ℕ) (Q : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (sieveFeatureSets S Q).card ≤ Q := by
  have primes {s : Finset ℕ} (hs : s ∈ sieveFeatureSets S Q) : ∀ p ∈ s, Nat.Prime p :=
    fun p hp => hS p (mem_powerset.mp (mem_filter.mp hs).1 hp)
  calc _ ≤ (Icc 1 Q).card := by
         apply card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
         · intro s hs
           exact mem_Icc.mpr ⟨prod_pos fun p hp => (primes hs p hp).pos,(mem_filter.mp hs).2⟩
         · intro s hs t ht h
           exact (Nat.primeFactors_prod (primes hs)).symm.trans
             ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (primes ht)))
       _ = Q := by simp

private theorem subset_first_moment (S : Finset ℕ) (u g : ℕ → ℝ) (hu : ∀ p ∈ S, 0 ≤ u p) :
    (∑ s ∈ S.powerset, (∏ p ∈ s, u p) * (∑ p ∈ s, g p)) =
      (∏ p ∈ S, (1 + u p)) * ∑ p ∈ S, u p / (1 + u p) * g p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS (q : ℕ) (hq : q ∈ S) : 0 ≤ u q := hu q (mem_insert_of_mem hq)
    have hden : 0 < 1 + u p := by linarith [hu p (mem_insert_self ..)]
    have inserted :
        (∑ s ∈ S.powerset, (∏ q ∈ insert p s, u q) * (∑ q ∈ insert p s, g q)) =
          u p*g p*(∑ s ∈ S.powerset, ∏ q ∈ s, u q) +
          u p*(∑ s ∈ S.powerset, (∏ q ∈ s, u q) * (∑ q ∈ s, g q)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      have hps : p ∉ s := fun h => hp (mem_powerset.mp hs h)
      rw [prod_insert hps, sum_insert hps]
      ring
    rw [sum_powerset_insert hp, inserted, ← prod_one_add, prod_insert hp, sum_insert hp]
    simp only [ih hS]
    field_simp
    ring

/-- At level `y^8`, at least half the full two-residue Euler mass survives truncation
by the squarefree product of each subset. -/
theorem two_residue_truncation (Y y : ℕ) (hy : 2 ≤ y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ y) :
    (∏ p ∈ S, (1 + twoResidueOdds Y p)) ≤ 2*sieveFeatureMass Y S (y^8) := by
  let u := twoResidueOdds Y
  let w (s : Finset ℕ) := ∏ p ∈ s, u p
  let F := ∏ p ∈ S, (1 + u p)
  have hu (p : ℕ) (hp : p ∈ S) : 0 ≤ u p := odds_nonneg_of_two_le Y (hS p hp).1.two_le
  have hF : 0 ≤ F := prod_nonneg fun p hp => by linarith [hu p hp]
  have hL : 0 < Real.log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have htotal : (∑ s ∈ S.powerset, w s) = F := (prod_one_add S).symm
  have hmean : (∑ p ∈ S, u p/(1+u p)*Real.log p) ≤ 4*Real.log y := by
    calc _ ≤ ∑ p ∈ S, 2*(Real.log p / p) := by
           apply sum_le_sum
           intro p hp
           calc _ ≤ (2/(p:ℝ))*Real.log p := mul_le_mul_of_nonneg_right
                  (share_le_two_div Y (hS p hp).2.1) (Real.log_natCast_nonneg p)
                _ = _ := by ring
         _ = 2 * ∑ p ∈ S, Real.log p / p := (mul_sum ..).symm
         _ ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p / p := by
           apply mul_le_mul_of_nonneg_left _ (by norm_num)
           apply sum_le_sum_of_subset_of_nonneg
           · intro p hp
             exact Nat.mem_primesLE.mpr ⟨(hS p hp).2.2,(hS p hp).1⟩
           · intro p _ _
             positivity
         _ ≤ 4*Real.log y := by linarith only [prime_log_div_sum_le y]
  have hmoment : (∑ s ∈ S.powerset, w s * (∑ p ∈ s, Real.log p)) ≤ F*(4*Real.log y) :=
    (subset_first_moment S u (fun p : ℕ => Real.log p) hu).le.trans
      (mul_le_mul_of_nonneg_left hmean hF)
  have hw (s : Finset ℕ) (hs : s ∈ S.powerset) : 0 ≤ w s :=
    prod_nonneg fun p hp => hu p (mem_powerset.mp hs hp)
  have hmarkov := sieve_mass_below_level S.powerset w (fun s => ∑ p ∈ s, Real.log p)
    (8*Real.log y) (by positivity) hw (fun s _ => sum_nonneg fun p _ => Real.log_natCast_nonneg p)
    (by rw [htotal]; linarith only [hmoment])
  calc F = ∑ s ∈ S.powerset, w s := htotal.symm
       _ ≤ _ := hmarkov
       _ ≤ 2*sieveFeatureMass Y S (y^8) := by
         apply mul_le_mul_of_nonneg_left _ (by norm_num)
         apply sum_le_sum_of_subset_of_nonneg
         · intro s hs
           obtain ⟨hs,hl⟩ := mem_filter.mp hs
           have hsS := mem_powerset.mp hs
           have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p hp => (hS p (hsS hp)).1.pos
           have heq : Real.log (↑(∏ p ∈ s, p) : ℝ) = ∑ p ∈ s, Real.log p := by
             rw [Nat.cast_prod, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hS p (hsS hp)).1.ne_zero)]
           have hlog : Real.log (↑(∏ p ∈ s, p) : ℝ) < Real.log ((y:ℝ)^8) := by
             simpa only [heq, Real.log_pow, Nat.cast_ofNat] using hl
           refine mem_filter.mpr ⟨hs,?_⟩
           exact_mod_cast ((Real.log_lt_log_iff (by exact_mod_cast hpos) (by positivity)).mp hlog).le
         · exact fun s hs _ => hw s (mem_filter.mp hs).1

end GoldbachBridge.RoughReflection
