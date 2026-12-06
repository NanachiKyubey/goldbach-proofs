import GoldbachBridge.DoubleRoughGoldbach

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

private theorem shifted_interval_sum (f : ℕ → ℝ) (L N : ℕ) :
    (∑ n ∈ Ioc L (L+N), f n) = ∑ j ∈ range N, f (L+1+j) := by
  apply sum_nbij' (fun n => n-(L+1)) (fun j => L+1+j)
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    exact mem_range.mpr (by omega)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    omega
  · intro j _
    omega
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    congr 1
    omega

private theorem translated_period_sum (f : ℕ → ℝ) {D : ℕ}
    (hper : ∀ n, f (D+n) = f n) (A : ℕ) :
    (∑ n ∈ range D, f (A+n)) = ∑ n ∈ range D, f n := by
  induction A with
  | zero => simp
  | succ k ih =>
    have h := sum_range_succ' (fun n => f (k+n)) D
    rw [sum_range_succ] at h
    have hk : f (k+D) = f k := by simpa only [Nat.add_comm] using hper k
    simp only [Nat.add_zero, hk] at h
    calc _ = ∑ n ∈ range D, f (k+(n+1)) := by
               apply sum_congr rfl
               intro n _
               congr 1
               omega
         _ = _ := (add_right_cancel h).symm.trans ih

private theorem shifted_tensor_abs_le_one (Y n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p) :
    |twoResidueTensor Y s n| ≤ 1 := by
  rw [twoResidueTensor, abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  unfold twoResidueTest
  split
  · norm_num
  · rw [abs_of_nonneg (twoResidueOdds_nonneg Y (hs p hp))]
    exact twoResidueOdds_le_one Y (hs p hp)

private theorem finite_period_upper (f : ℕ → ℝ) {D : ℕ} (hD : 0 < D) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ n, f n ≤ 1) (hper : ∀ n, f (D+n) = f n)
    (hsum : (∑ n ∈ range D, f n) = (D : ℝ)*M) (N : ℕ) :
    (∑ n ∈ range N, f n) ≤ (N : ℝ)*M+D := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : N < D
    · have hrow : (∑ n ∈ range N, f n) ≤ (N : ℝ) := by
        have := sum_le_sum (s := range N) (fun n _ => hf n)
        simpa using this
      have hND : (N : ℝ) ≤ D := by exact_mod_cast hsmall.le
      linarith [mul_nonneg (Nat.cast_nonneg N) hm]
    · have hND : D ≤ N := le_of_not_gt hsmall
      have he : (∑ n ∈ range N, f n) = (∑ n ∈ range D, f n) + ∑ n ∈ range (N-D), f n := by
        conv_lhs => rw [show N=D+(N-D) by omega, sum_range_add]
        simp_rw [hper]
      have hrec := ih (N-D) (by omega)
      rw [Nat.cast_sub hND] at hrec
      rw [he, hsum]
      linarith

private theorem shifted_period_upper (f : ℕ → ℝ) {D : ℕ} (hD : 0 < D) {M : ℝ}
    (hm : 0 ≤ M) (hf : ∀ n, f n ≤ 1) (hper : ∀ n, f (D+n) = f n)
    (hsum : (∑ n ∈ range D, f n) = (D : ℝ)*M) (L N : ℕ) :
    (∑ n ∈ Ioc L (L+N), f n) ≤ (N : ℝ)*M+D := by
  rw [shifted_interval_sum]
  apply finite_period_upper (fun j => f (L+1+j)) hD hm (fun j => hf _)
  · intro n
    rw [show L+1+(D+n) = D+(L+1+n) by omega, hper]
  · exact (translated_period_sum f hper (L+1)).trans hsum

/-- On any translated interval the Gram sum is bounded by its diagonal mean, plus the
cost of one partial common period. The product of the two moduli bounds that cost. -/
theorem shifted_two_residue_gram_upper (Y L N : ℕ) (s t : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) (ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p) :
    (∑ n ∈ Ioc L (L+N), twoResidueTensor Y s n * twoResidueTensor Y t n) ≤
      (if s=t then (N : ℝ)*(∏ p ∈ s, twoResidueOdds Y p) else 0) +
      ((∏ p ∈ s, p : ℕ) : ℝ)*((∏ p ∈ t, p : ℕ) : ℝ) := by
  let D := ∏ p ∈ s ∪ t, p
  let M := if s=t then ∏ p ∈ s, twoResidueOdds Y p else 0
  have hu (p : ℕ) (hp : p ∈ s ∪ t) : Nat.Prime p ∧ 5 ≤ p :=
    (mem_union.mp hp).elim (hs p) (ht p)
  have hD : 0 < D := prod_pos fun p hp => (hu p hp).1.pos
  have hM : 0 ≤ M := by
    dsimp only [M]
    split
    · exact prod_nonneg fun p hp => twoResidueOdds_nonneg Y (hs p hp).2
    · exact le_rfl
  have hper (u : Finset ℕ) (hsub : u ⊆ s ∪ t) (n : ℕ) :
      twoResidueTensor Y u (D+n) = twoResidueTensor Y u n := by
    apply prod_congr rfl
    intro p hp
    have hdvd : p ∣ D := dvd_prod_of_mem (fun p : ℕ => p) (hsub hp)
    simp only [twoResidueTest, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  have hrow (n : ℕ) : twoResidueTensor Y s n * twoResidueTensor Y t n ≤ 1 := by
    have h₁ := shifted_tensor_abs_le_one Y n s fun p hp => (hs p hp).2
    have h₂ := shifted_tensor_abs_le_one Y n t fun p hp => (ht p hp).2
    calc
      _ ≤ |twoResidueTensor Y s n * twoResidueTensor Y t n| := le_abs_self _
      _ ≤ 1 := by rw [abs_mul]; simpa using mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one
  have hbound := shifted_period_upper (fun n => twoResidueTensor Y s n * twoResidueTensor Y t n)
    hD hM hrow (fun n => by rw [hper s subset_union_left n, hper t subset_union_right n])
    (two_residue_gram_period Y s t hs ht) L N
  have hI : 0 < ∏ p ∈ s ∩ t, p := prod_pos fun p hp => (hs p (mem_inter.mp hp).1).1.pos
  have hdle : D ≤ (∏ p ∈ s, p)*(∏ p ∈ t, p) :=
    (Nat.le_mul_of_pos_right D hI).trans_eq Finset.prod_union_inter
  have hdle' : (D : ℝ) ≤ ((∏ p ∈ s, p : ℕ) : ℝ)*((∏ p ∈ t, p : ℕ) : ℝ) := by
    exact_mod_cast hdle
  refine hbound.trans ?_
  by_cases he : s=t
  · simp only [M, if_pos he]
    linarith only [hdle']
  · simpa only [M, if_neg he, mul_zero, zero_add] using hdle'

/-- Integers in a translated interval which avoid both prohibited residues
for each sieving prime, including the case where the two residues coincide. -/
def shiftedTwoResidueSurvivors (Y L N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ioc L (L+N)).filter fun n => ∀ p ∈ S, n % p ≠ 0 ∧ n % p ≠ Y % p

/-- A finite two-residue upper sieve. The square of the sum of the centered
local tests is constant on survivors. Its off-diagonal terms have zero mean
on a full period and the remaining incomplete periods cost at most Q⁴. -/
theorem shifted_two_residue_energy_upper (Y L N Q : ℕ) (S : Finset ℕ) (hQ : 1 ≤ Q)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) :
    ((shiftedTwoResidueSurvivors Y L N S).card : ℝ) ≤ (N:ℝ) / sieveFeatureMass Y S Q + (Q:ℝ)^4 := by
  let F := sieveFeatureSets S Q
  let G := sieveFeatureMass Y S Q
  let D (s : Finset ℕ) : ℝ := ((∏ p ∈ s, p : ℕ) : ℝ)
  let T (n : ℕ) : ℝ := ∑ s ∈ F, twoResidueTensor Y s n
  have hprime (p : ℕ) (hp : p ∈ S) := (hS p hp).1
  have hG : 1 ≤ G := one_le_sieveFeatureMass Y S Q hQ hprime
  have hGp : 0 < G := lt_of_lt_of_le zero_lt_one hG
  have sub {s : Finset ℕ} (hs : s ∈ F) : s ⊆ S :=
    mem_powerset.mp (mem_filter.mp hs).1
  have eval {n : ℕ} (hn : n ∈ shiftedTwoResidueSurvivors Y L N S) : T n = G := by
    apply sum_congr rfl
    intro s hs
    apply prod_congr rfl
    intro p hp
    obtain ⟨ha,hb⟩ := (mem_filter.mp hn).2 p (sub hs hp)
    simp [twoResidueTest, ha, hb]
  have hrows : ((shiftedTwoResidueSurvivors Y L N S).card : ℝ)*G^2 ≤ ∑ n ∈ Ioc L (L+N), (T n)^2 := by
    calc _ = ∑ _n ∈ shiftedTwoResidueSurvivors Y L N S, G^2 := by simp
         _ = ∑ n ∈ shiftedTwoResidueSurvivors Y L N S, (T n)^2 :=
           sum_congr rfl fun _ hn => by rw [eval hn]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hsumD : ∑ s ∈ F, D s ≤ (Q:ℝ)^2 := by
    have hcard : (F.card:ℝ) ≤ Q := by exact_mod_cast sieveFeatureSets_card_le S Q hprime
    calc _ ≤ ∑ _s ∈ F, (Q:ℝ) := sum_le_sum fun s hs => Nat.cast_le.mpr (mem_filter.mp hs).2
         _ = (F.card:ℝ)*Q := by simp
         _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  have hD : 0 ≤ ∑ s ∈ F, D s := sum_nonneg fun s _ => Nat.cast_nonneg _
  have gram : ∑ n ∈ Ioc L (L+N), (T n)^2 ≤ (N:ℝ)*G + (Q:ℝ)^4 := by
    calc _ = ∑ s ∈ F, ∑ t ∈ F, ∑ n ∈ Ioc L (L+N), twoResidueTensor Y s n * twoResidueTensor Y t n := by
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
           exact shifted_two_residue_gram_upper Y L N s t (fun p hp => hS p (sub hs hp))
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
theorem shifted_two_residue_interval_bound (Y L N y : ℕ) (hY : 0 < Y) (hy : 3 ≤ y) :
    ((shiftedTwoResidueSurvivors Y L N (sievingOddPrimes y)).card : ℝ) ≤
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
  have bound := shifted_two_residue_energy_upper Y L N (y^8) S hQ (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  calc _ ≤ (N:ℝ)/G + ((y^8:ℕ):ℝ)^4 := bound
       _ ≤ _ := by
         rw [Nat.cast_pow, ← pow_mul]
         apply add_le_add_left
         apply (div_le_div_iff₀ hG (sq_pos_of_pos hlog)).mpr
         nlinarith only [mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

private theorem shifted_prime_pair_survives {Y L N y p : ℕ}
    (hI : p ∈ Ioc L (L+N)) (hp : p.Prime) (hq : (Y-p).Prime)
    (hap : y < p) (haq : y < Y-p) :
    p ∈ shiftedTwoResidueSurvivors Y L N (sievingOddPrimes y) := by
  have hpY : p ≤ Y := by omega
  refine mem_filter.mpr ⟨hI,?_⟩
  intro d hd
  obtain ⟨hdy,hdp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hd).1
  have avoid {m : ℕ} (hm : m.Prime) (hm' : y < m) : ¬ d ∣ m := by
    intro hdiv
    rcases (Nat.dvd_prime hm).mp hdiv with hd1 | hdm
    · exact hdp.ne_one hd1
    · omega
  exact ⟨fun h => avoid hp hap (Nat.dvd_of_mod_eq_zero h),
    fun h => avoid hq haq ((Nat.modEq_iff_dvd' hpY).mp h)⟩

/-- When both primes exceed the cutoff, every genuine pair survives the sieve. -/
theorem shifted_large_prime_pair_count_sieve (Y L N y : ℕ) (hY : 0 < Y) (hy : 3 ≤ y) :
    (((Ioc L (L+N)).filter fun p => p.Prime ∧ (Y-p).Prime ∧ y < p ∧ y < Y-p).card : ℝ) ≤
      18*oddPrimeMultiplier Y*(N:ℝ)/(Real.log y)^2 + (y:ℝ)^32 := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (shifted_two_residue_interval_bound Y L N y hY hy)
  intro p h
  obtain ⟨hI,hp,hq,hap,haq⟩ := mem_filter.mp h
  exact shifted_prime_pair_survives hI hp hq hap haq

/-- Pairs with one prime at most the cutoff cost at most `y` possible starts per coordinate. -/
theorem shifted_prime_pair_count_sieve (Y L N y : ℕ) (hY : 0 < Y) (hy : 3 ≤ y) :
    (((Ioc L (L+N)).filter fun p => p.Prime ∧ (Y-p).Prime).card : ℝ) ≤
      18*oddPrimeMultiplier Y*(N:ℝ)/(Real.log y)^2 + (y:ℝ)^32 + 2*y := by
  let P := (Ioc L (L+N)).filter fun p => p.Prime ∧ (Y-p).Prime
  let U := shiftedTwoResidueSurvivors Y L N (sievingOddPrimes y)
  have sub : P ⊆ (U ∪ Icc 1 y) ∪ Ico (Y-y) Y := by
    intro p hp
    obtain ⟨hI,hp,hq⟩ := mem_filter.mp hp
    by_cases ha : p ≤ y
    · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨hp.one_lt.le, ha⟩))
    by_cases hb : Y-p ≤ y
    · have := hq.pos
      exact mem_union_right _ (mem_Ico.mpr ⟨by omega, by omega⟩)
    exact mem_union_left _ (mem_union_left _ (shifted_prime_pair_survives hI hp hq
      (by omega) (by omega)))
  have hu : P.card ≤ U.card + y + y := by
    have hc := (card_le_card sub).trans (card_union_le (U ∪ Icc 1 y) (Ico (Y-y) Y))
    have h₁ := card_union_le U (Icc 1 y)
    simp only [Nat.card_Icc, Nat.card_Ico] at hc h₁
    omega
  have hs := shifted_two_residue_interval_bound Y L N y hY hy
  change (U.card : ℝ) ≤ _ at hs
  have hc : (P.card : ℝ) ≤ (U.card : ℝ) + y + y := by exact_mod_cast hu
  change (P.card : ℝ) ≤ _
  linarith

/-- A uniform upper bound for genuine ordered prime pairs in any interval of
starts, with scale set by the interval length and the local factors of the target. -/
theorem shifted_prime_pair_count_upper (Y L N : ℕ) (hY : 0 < Y) (hN : 128 ≤ Real.log N) :
    (((Ioc L (L+N)).filter fun p => p.Prime ∧ (Y-p).Prime).card : ℝ) ≤
      294960 * oddPrimeMultiplier Y * N / (Real.log N)^2 := by
  obtain ⟨y,hy,hlo,_,herr⟩ := double_rough_sifting_cutoff (Y := N) (K := 32)
    (by norm_num) (by linarith)
  let M := oddPrimeMultiplier Y
  have hM : 1 ≤ M := one_le_oddPrimeMultiplier Y
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hlog : 0 < Real.log (N:ℝ) := by linarith
  have hly : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have main : 18*M*N/(Real.log y)^2 ≤ 294912*M*N/(Real.log N)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hly) (sq_pos_of_pos hlog)).mpr
    have hs := pow_le_pow_left₀ hlog.le hlo 2
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 18*M*N)]
  have err : (y:ℝ)^32 ≤ 16*M*N/(Real.log N)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    exact herr.trans (by linarith only [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have small : (y:ℝ) ≤ (y:ℝ)^32 := by exact_mod_cast Nat.le_self_pow (by decide : 32 ≠ 0) y
  have count := shifted_prime_pair_count_sieve Y L N y hY hy
  change _ ≤ 18*M*N/(Real.log y)^2 + (y:ℝ)^32 + 2*y at count
  calc _ ≤ 294912*M*N/(Real.log N)^2 + 3*(16*M*N/(Real.log N)^2) := by linarith
       _ = _ := by dsimp only [M]; ring

end GoldbachBridge.RoughReflection
