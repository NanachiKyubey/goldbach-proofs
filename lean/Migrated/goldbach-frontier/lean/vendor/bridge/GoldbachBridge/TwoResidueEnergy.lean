import GoldbachBridge.TwoResidueTruncation
import GoldbachBridge.TwoResidueEuler

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Integers in the initial interval which avoid both prohibited residues
for each sieving prime, including the case where the two residues coincide. -/
def twoResidueSurvivors (Y N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range N).filter fun n => ∀ p ∈ S, n % p ≠ 0 ∧ n % p ≠ Y % p

/-- A finite two-residue upper sieve. The square of the sum of the centered
local tests is constant on survivors. Its off-diagonal terms have zero mean
on a full period and the remaining incomplete periods cost at most Q⁴. -/
theorem two_residue_energy_upper (Y N Q : ℕ) (S : Finset ℕ) (hQ : 1 ≤ Q)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) :
    ((twoResidueSurvivors Y N S).card : ℝ) ≤ (N:ℝ) / sieveFeatureMass Y S Q + (Q:ℝ)^4 := by
  let F := sieveFeatureSets S Q
  let G := sieveFeatureMass Y S Q
  let D (s : Finset ℕ) : ℝ := ((∏ p ∈ s, p : ℕ) : ℝ)
  let T (n : ℕ) : ℝ := ∑ s ∈ F, twoResidueTensor Y s n
  have hprime (p : ℕ) (hp : p ∈ S) := (hS p hp).1
  have hG : 1 ≤ G := one_le_sieveFeatureMass Y S Q hQ hprime
  have hGp : 0 < G := lt_of_lt_of_le zero_lt_one hG
  have sub {s : Finset ℕ} (hs : s ∈ F) : s ⊆ S :=
    mem_powerset.mp (mem_filter.mp hs).1
  have eval {n : ℕ} (hn : n ∈ twoResidueSurvivors Y N S) : T n = G := by
    apply sum_congr rfl
    intro s hs
    apply prod_congr rfl
    intro p hp
    obtain ⟨ha,hb⟩ := (mem_filter.mp hn).2 p (sub hs hp)
    simp [twoResidueTest, ha, hb]
  have hrows : ((twoResidueSurvivors Y N S).card : ℝ)*G^2 ≤ ∑ n ∈ range N, (T n)^2 := by
    calc _ = ∑ _n ∈ twoResidueSurvivors Y N S, G^2 := by simp
         _ = ∑ n ∈ twoResidueSurvivors Y N S, (T n)^2 :=
           sum_congr rfl fun _ hn => by rw [eval hn]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hsumD : ∑ s ∈ F, D s ≤ (Q:ℝ)^2 := by
    have hcard : (F.card:ℝ) ≤ Q := by exact_mod_cast sieveFeatureSets_card_le S Q hprime
    calc _ ≤ ∑ _s ∈ F, (Q:ℝ) := sum_le_sum fun s hs => Nat.cast_le.mpr (mem_filter.mp hs).2
         _ = (F.card:ℝ)*Q := by simp
         _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  have hD : 0 ≤ ∑ s ∈ F, D s := sum_nonneg fun s _ => Nat.cast_nonneg _
  have gram : ∑ n ∈ range N, (T n)^2 ≤ (N:ℝ)*G + (Q:ℝ)^4 := by
    calc _ = ∑ s ∈ F, ∑ t ∈ F, ∑ n ∈ range N, twoResidueTensor Y s n * twoResidueTensor Y t n := by
           simp only [T, pow_two, sum_mul, mul_sum]
           rw [sum_comm]
           apply sum_congr rfl
           intro s _
           rw [sum_comm]
           simp only [mul_comm]
         _ ≤ ∑ s ∈ F, ∑ t ∈ F, ((if s=t then (N:ℝ)*(∏ p ∈ s, twoResidueOdds Y p) else 0)
               + D s * D t) := by
           apply sum_le_sum
           intro s hs
           apply sum_le_sum
           intro t ht
           exact two_residue_gram_upper Y N s t (fun p hp => hS p (sub hs hp))
             (fun p hp => hS p (sub ht hp))
         _ = (N:ℝ)*G + (∑ s ∈ F, D s)^2 := by
           simp only [sum_add_distrib]
           congr 1
           · rw [show (N:ℝ)*G = ∑ s ∈ F, (N:ℝ)*∏ p ∈ s, twoResidueOdds Y p by
               change _ * (∑ s ∈ F, _) = _; rw [mul_sum]]
             apply sum_congr rfl
             intro s hs
             simp [hs]
           · simp only [pow_two, mul_sum, mul_comm]
         _ ≤ _ := by
           have hsq := pow_le_pow_left₀ hD hsumD 2
           calc (N:ℝ)*G + (∑ s ∈ F, D s)^2 ≤ N*G+((Q:ℝ)^2)^2 :=
                  add_le_add_right hsq _
                _ = _ := by ring
  have hedge := hrows.trans gram
  have hsq : 1 ≤ G^2 := one_le_pow₀ hG
  calc _ ≤ ((N:ℝ)*G+(Q:ℝ)^4)/G^2 := (le_div_iff₀ (sq_pos_of_pos hGp)).mpr hedge
       _ = N/G + (Q:ℝ)^4/G^2 := by rw [add_div]; field_simp
       _ ≤ _ := add_le_add_right (div_le_self (by positivity) hsq) _

/-- Both the modulus of the finite sieve and the target-dependent Euler
multiplier are explicit. The last term is the incomplete-period cost. -/
theorem two_residue_interval_bound (Y N y : ℕ) (hY : 0 < Y) (hy : 3 ≤ y) :
    ((twoResidueSurvivors Y N (sievingOddPrimes y)).card : ℝ) ≤
      18*oddPrimeMultiplier Y*(N:ℝ)/(Real.log y)^2 + (y:ℝ)^32 := by
  let S := sievingOddPrimes y
  let G := sieveFeatureMass Y S (y^8)
  have hs (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ 5 ≤ p ∧ p ≤ y :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2,
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
  have hQ : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hG : 0 < G := zero_lt_one.trans_le (one_le_sieveFeatureMass Y S _ hQ (fun p hp => (hs p hp).1))
  have hm := (zero_lt_one.trans_le (one_le_oddPrimeMultiplier Y)).le
  have hlog : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hprice : (Real.log y)^2 ≤ 18*oddPrimeMultiplier Y*G := by
    have he := two_residue_euler_lower hY hy
    have ht := two_residue_truncation Y y (by omega) S hs
    change _ ≤ 2*G at ht
    exact he.trans (by linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 9*oddPrimeMultiplier Y)])
  have bound := two_residue_energy_upper Y N (y^8) S hQ (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  calc _ ≤ (N:ℝ)/G + ((y^8:ℕ):ℝ)^4 := bound
       _ ≤ _ := by
         rw [Nat.cast_pow, ← pow_mul]
         apply add_le_add_left
         apply (div_le_div_iff₀ hG (sq_pos_of_pos hlog)).mpr
         nlinarith only [mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end GoldbachBridge.RoughReflection
