import Mathlib
import Conjectures.QuadraticPrimes.FirstFactorEdgeBands
import Conjectures.QuadraticPrimes.NearEqualSemiprimeCount
import Conjectures.QuadraticPrimes.DisjointFirstHitPrimeExtraction

-- Reduction of L-quadratic-primes-levent-prime-values-recurrent-mass (QP-0069) via the
-- verified levent-prime-value-sieve pipeline (FirstFactorEdgeBands, NearEqualSemiprimeCount,
-- DisjointFirstHitPrimeExtraction). Informed by GitHub Discussions #3967 and #3943
-- (YouhuaLi, switched-cofactor and separated-semiprime sieve blockers on 4*k^2 + 1).
--
-- Blocker & novelty: QP-0069 currently has no live cuts; meanwhile the levent-prime-value-sieve
-- route already verified the edge bands (z0, 2*z0], (z, 2*z] and near-equal semiprimes q - p <= H
-- as O(x / (log x)^2). This cut bridges that verified sieve infrastructure to QP-0069 using three
-- compatible, closed premises whose loss ratios sum to 3/5 + 7/20 = 19/20 < 1 (vs Hardy-Littlewood
-- asymptotics ~0.397 and ~0.247):
--   1) an unconditionally provable linear-sieve lower bound R(x) >= c * x / log x at s = 2.5 > 2;
--   2) an eventual 3/5 middle first-factor budget M(x) <= (3/5) * R(x);
--   3) a recurrent 7/20 separated-semiprime budget U(x) <= (7/20) * R(x).
--
-- child 1 zh: 线性筛初筛下界：存在正常数 c，对充分大的 x，(x/2, x] 中使 4k²+1 的最小素因子大于 ⌊x^(2/5)⌋ 的 k 的个数至少为 c·x/log x。
-- child 1 en: Initial rough lower sieve: there is c > 0 such that eventually at least c*x/log x integers k in (x/2, x] have minFac(4*k^2+1) > nthRoot 5 (x^2).
-- child 2 zh: 中段首素因子预算：对充分大的 x 及满足 4x²+1 ≤ z³ 且 (z-1)³ < 4x²+1 的立方根上界 z，最小素因子落在 (2⌊x^(2/5)⌋, z] 中的计数至多占粗糙总计数 R 的 3/5。
-- child 2 en: Eventual middle first-factor budget: for large x and cube-root ceiling z of 4*x^2+1, candidates with 2*nthRoot 5 (x^2) < minFac(4*k^2+1) <= z are at most 3/5 of the rough count R.
-- child 3 zh: 分离半素数回归预算：对任意上界 N 存在 x > N 及对应立方根上界 z，使 4k²+1 分解为满足 2z < p < q 且 q-p > x/(log₂(2+x))² 的双素数之积的计数至多占粗糙总计数 R 的 7/20。
-- child 3 en: Recurrent separated-semiprime budget: for arbitrarily large x and cube-root ceiling z of 4*x^2+1, semiprimes 4*k^2+1 = p*q with 2*z < p < q and q - p > x / (Nat.log 2 (2+x))^2 are at most 7/20 of the rough count R.

theorem Conjectures.Cuts.Cutc4fac9c79a76def9a5ad34e3
    (hRough : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      c * (x : ℝ) / Real.log (x : ℝ) ≤
        (((Finset.Ioc (x / 2) x).filter
          (fun k => Nat.nthRoot 5 (x ^ 2) < (4 * k ^ 2 + 1).minFac)).card : ℝ))
    (hMid : ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → 4 * x ^ 2 + 1 ≤ z ^ 3 → (z - 1) ^ 3 < 4 * x ^ 2 + 1 →
      (((Finset.Ioc (x / 2) x).filter
        (fun k => 2 * Nat.nthRoot 5 (x ^ 2) < (4 * k ^ 2 + 1).minFac ∧
          (4 * k ^ 2 + 1).minFac ≤ z)).card : ℝ) ≤
        (3 / 5 : ℝ) * (((Finset.Ioc (x / 2) x).filter
          (fun k => Nat.nthRoot 5 (x ^ 2) < (4 * k ^ 2 + 1).minFac)).card : ℝ))
    (hSep : ∀ N : ℕ, ∃ x z : ℕ, N < x ∧ 4 * x ^ 2 + 1 ≤ z ^ 3 ∧ (z - 1) ^ 3 < 4 * x ^ 2 + 1 ∧
      (((Finset.Ioc (x / 2) x).filter
        (fun k => 2 * z < (4 * k ^ 2 + 1).minFac ∧
          (4 * k ^ 2 + 1).minFac < (4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac ∧
          ((4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac).Prime ∧
          x / (Nat.log 2 (2 + x)) ^ 2 <
            (4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac - (4 * k ^ 2 + 1).minFac)).card : ℝ) ≤
        (7 / 20 : ℝ) * (((Finset.Ioc (x / 2) x).filter
          (fun k => Nat.nthRoot 5 (x ^ 2) < (4 * k ^ 2 + 1).minFac)).card : ℝ)) :
    (let block := fun x : ℕ => Finset.Ioc x (2*x); let lam := fun x : ℕ => ∑ n ∈ block x, ArithmeticFunction.vonMangoldt (n^2+1); ∃ c : ℝ, 0<c ∧ ∀ B : ℕ, ∃ x : ℕ, B<x ∧ c*x ≤ lam x) := by
  classical
  dsimp only
  obtain ⟨c0, hc0, N0, hR0⟩ := hRough
  obtain ⟨Nmid, hM0⟩ := hMid
  obtain ⟨C1, hC1, N1, hEdge⟩ := Conjectures.QuadraticPrimes.FirstFactorEdgeBands
  obtain ⟨C2, hC2, hNear⟩ := Conjectures.QuadraticPrimes.NearEqualSemiprimeCount
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let Cerr : ℝ := 2 * C1 + 4 * C2 * (Real.log 2) ^ 2
  have hCerr_pos : 0 < Cerr := by positivity
  have hlog_tend : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Nerr, hNerr⟩ := Filter.eventually_atTop.mp
    (hlog_tend.eventually_ge_atTop (40 * Cerr / c0))
  have hsq_pow2 : ∀ k : ℕ, 5 ≤ k → k ^ 2 + 2 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) ^ 2 + 2 ≤ 2 * (k ^ 2 + 2) := by
        have h1 : 2 * k ≤ k ^ 2 := by
          have : 2 * k ≤ 5 * k := Nat.mul_le_mul_right k (by norm_num)
          have : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk
          rw [sq]
          omega
        have h2 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
  refine ⟨c0 / 20, by positivity, ?_⟩
  intro B
  let Nall : ℕ := max B (max N0 (max Nmid (max N1 (max Nerr 16))))
  obtain ⟨x, z, hxGt, hzHi, hzLo, hU⟩ := hSep Nall
  have hxB : B < x := lt_of_le_of_lt (le_max_left _ _) hxGt
  have hxN0 : N0 ≤ x := le_of_lt (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hxGt)
  have hxNmid : Nmid ≤ x := le_of_lt (lt_of_le_of_lt
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hxGt)
  have hxN1 : N1 ≤ x := le_of_lt (lt_of_le_of_lt
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hxGt)
  have hxNerr : Nerr ≤ x := le_of_lt (lt_of_le_of_lt
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hxGt)
  have hx16 : 16 ≤ x := le_of_lt (lt_of_le_of_lt
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hxGt)
  refine ⟨x, hxB, ?_⟩
  let K : Finset ℕ := Finset.Ioc (x / 2) x
  let z0 : ℕ := Nat.nthRoot 5 (x ^ 2)
  let H : ℕ := x / (Nat.log 2 (2 + x)) ^ 2
  let S_R : Finset ℕ := K.filter (fun k => z0 < (4 * k ^ 2 + 1).minFac)
  let S_E1 : Finset ℕ := K.filter (fun k => z0 < (4 * k ^ 2 + 1).minFac ∧ (4 * k ^ 2 + 1).minFac ≤ 2 * z0)
  let S_M : Finset ℕ := K.filter (fun k => 2 * z0 < (4 * k ^ 2 + 1).minFac ∧ (4 * k ^ 2 + 1).minFac ≤ z)
  let S_E2 : Finset ℕ := K.filter (fun k => z < (4 * k ^ 2 + 1).minFac ∧ (4 * k ^ 2 + 1).minFac ≤ 2 * z)
  let S_E3 : Finset ℕ := K.filter (fun k =>
    2 * z < (4 * k ^ 2 + 1).minFac ∧
    (4 * k ^ 2 + 1).minFac < (4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac ∧
    ((4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac).Prime ∧
    (4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac - (4 * k ^ 2 + 1).minFac ≤ H)
  let S_U : Finset ℕ := K.filter (fun k =>
    2 * z < (4 * k ^ 2 + 1).minFac ∧
    (4 * k ^ 2 + 1).minFac < (4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac ∧
    ((4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac).Prime ∧
    H < (4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac - (4 * k ^ 2 + 1).minFac)
  let S_P : Finset ℕ := K.filter (fun k => (4 * k ^ 2 + 1).Prime)
  have hcover : S_R ⊆ S_M ∪ S_U ∪ (S_E1 ∪ S_E2 ∪ S_E3) ∪ S_P := by
    intro k hk
    obtain ⟨hkK, hkz0⟩ := Finset.mem_filter.mp hk
    have hklo : x / 2 < k := (Finset.mem_Ioc.mp hkK).1
    have hkhi : k ≤ x := (Finset.mem_Ioc.mp hkK).2
    have hkpos : 0 < k := by omega
    set m : ℕ := 4 * k ^ 2 + 1 with hm_def
    set p : ℕ := m.minFac
    set q : ℕ := m / p
    by_cases h1 : p ≤ 2 * z0
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkK, hkz0, h1⟩))))
    · have h1' : 2 * z0 < p := Nat.lt_of_not_ge h1
      by_cases h2 : p ≤ z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkK, h1', h2⟩)))
      · have h2' : z < p := Nat.lt_of_not_ge h2
        by_cases h3 : p ≤ 2 * z
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkK, h2', h3⟩))))
        · have h3' : 2 * z < p := Nat.lt_of_not_ge h3
          have hm1 : m ≠ 1 := by
            have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hkpos
            omega
          have hpPrime : p.Prime := Nat.minFac_prime hm1
          have hpdvd : p ∣ m := Nat.minFac_dvd m
          have hmpq : p * q = m := Nat.mul_div_cancel' hpdvd
          by_cases hq1 : q = 1
          · have hmEq : 4 * k ^ 2 + 1 = p := by
              rw [← hm_def, ← hmpq, hq1, mul_one]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkK, hmEq.symm ▸ hpPrime⟩)
          · have hqpos : 0 < q := Nat.pos_of_ne_zero (fun hq0 => by
              rw [hq0, mul_zero] at hmpq
              omega)
            have hq2 : 2 ≤ q := by omega
            have hqPrime : q.Prime := by
              by_contra hqComp
              have hrPrime : q.minFac.Prime := Nat.minFac_prime (by omega)
              have hrdvd : q.minFac ∣ m := (Nat.minFac_dvd q).trans ⟨p, by rw [mul_comm, hmpq]⟩
              have hpr : p ≤ q.minFac := Nat.minFac_le_of_dvd hrPrime.two_le hrdvd
              have hr2 : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self hqpos hqComp
              have hp3 : p ^ 3 ≤ m := by
                calc p ^ 3 = p * p ^ 2 := by ring
                  _ ≤ p * q.minFac ^ 2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hpr 2)
                  _ ≤ p * q := Nat.mul_le_mul_left p hr2
                  _ = m := hmpq
              have hmle : m ≤ z ^ 3 := by
                have hk2 : k ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hkhi 2
                have : 4 * k ^ 2 + 1 ≤ 4 * x ^ 2 + 1 := by omega
                exact this.trans hzHi
              have hzlt : z < p := by omega
              have hzp3 : z ^ 3 < p ^ 3 := Nat.pow_lt_pow_left hzlt (by norm_num)
              omega
            have hpq_le : p ≤ q := Nat.minFac_le_of_dvd hqPrime.two_le ⟨p, by rw [mul_comm, hmpq]⟩
            have hpq_ne : p ≠ q := by
              intro heq
              have hsq : p * p = 4 * k ^ 2 + 1 := by rw [← heq] at hmpq; exact hmpq
              have hlt1 : 2 * k < p := by nlinarith only [hsq]
              have hlt2 : p < 2 * k + 1 := by nlinarith only [hsq, hkpos]
              omega
            have hpq : p < q := lt_of_le_of_ne hpq_le hpq_ne
            by_cases hgap : q - p ≤ H
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkK, h3', hpq, hqPrime, hgap⟩)))
            · have hgap' : H < q - p := Nat.lt_of_not_ge hgap
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkK, h3', hpq, hqPrime, hgap'⟩)))
  have hcard_cover : (S_R.card : ℝ) ≤ (S_M.card : ℝ) + (S_U.card : ℝ) +
      ((S_E1.card : ℝ) + (S_E2.card : ℝ) + (S_E3.card : ℝ)) + (S_P.card : ℝ) := by
    have hnat : S_R.card ≤ S_M.card + S_U.card + (S_E1.card + S_E2.card + S_E3.card) + S_P.card := by
      calc S_R.card ≤ (S_M ∪ S_U ∪ (S_E1 ∪ S_E2 ∪ S_E3) ∪ S_P).card := Finset.card_le_card hcover
        _ ≤ (S_M ∪ S_U ∪ (S_E1 ∪ S_E2 ∪ S_E3)).card + S_P.card := Finset.card_union_le _ _
        _ ≤ (S_M ∪ S_U).card + (S_E1 ∪ S_E2 ∪ S_E3).card + S_P.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (S_M.card + S_U.card) + ((S_E1 ∪ S_E2).card + S_E3.card) + S_P.card :=
          Nat.add_le_add_right (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)) _
        _ ≤ (S_M.card + S_U.card) + ((S_E1.card + S_E2.card) + S_E3.card) + S_P.card :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
    exact_mod_cast hnat
  have hE1_bd : (S_E1.card : ℝ) ≤ C1 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 :=
    hEdge x z0 hxN1 (Or.inl rfl)
  have hE2_bd : (S_E2.card : ℝ) ≤ C1 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 :=
    hEdge x z hxN1 (Or.inr ⟨hzHi, hzLo⟩)
  have hlog2x_ge : 2 ≤ Nat.log 2 (2 + x) := by
    rw [Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)]
    omega
  have hlog2x_pos : (0 : ℝ) < (Nat.log 2 (2 + x) : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 (2 + x))
  have hlog2x_le_x : (Nat.log 2 (2 + x)) ^ 2 ≤ x := by
    by_cases h5 : 5 ≤ Nat.log 2 (2 + x)
    · have h1 := hsq_pow2 (Nat.log 2 (2 + x)) h5
      have h2 : 2 ^ Nat.log 2 (2 + x) ≤ 2 + x := Nat.pow_log_le_self 2 (by omega)
      omega
    · have h4 : Nat.log 2 (2 + x) ≤ 4 := by omega
      have hsq4 : (Nat.log 2 (2 + x)) ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left h4 2
      omega
  have hH1 : 1 ≤ H := Nat.div_pos hlog2x_le_x (by positivity)
  have hHx : H ≤ x := Nat.div_le_self _ _
  have hE3_bd : (S_E3.card : ℝ) ≤ C2 * (H : ℝ) := by
    let T_near : Finset ℕ := (Finset.Ioc x (2 * x)).filter (fun n =>
      Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n ^ 2 + 1 = p * q ∧ q - p ≤ H)
    have himg : S_E3.image (fun k => 2 * k) ⊆ T_near := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hkK, h2z, hpq, hqPrime, hgap⟩ := Finset.mem_filter.mp hk
      obtain ⟨hklo, hkhi⟩ := Finset.mem_Ioc.mp hkK
      have h2k_mem : 2 * k ∈ Finset.Ioc x (2 * x) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hm1 : 4 * k ^ 2 + 1 ≠ 1 := by
        have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
        omega
      have hpPrime : (4 * k ^ 2 + 1).minFac.Prime := Nat.minFac_prime hm1
      have hmul : (2 * k) ^ 2 + 1 = (4 * k ^ 2 + 1).minFac * ((4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac) := by
        have h1 : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
        rw [h1, Nat.mul_div_cancel' (Nat.minFac_dvd _)]
      exact Finset.mem_filter.mpr ⟨h2k_mem, ⟨k, by omega⟩,
        (4 * k ^ 2 + 1).minFac, (4 * k ^ 2 + 1) / (4 * k ^ 2 + 1).minFac,
        hpPrime, hqPrime, hpq, hmul, hgap⟩
    have hcard_le : S_E3.card ≤ T_near.card := by
      calc S_E3.card = (S_E3.image (fun k => 2 * k)).card :=
            (Finset.card_image_of_injective _ (fun a b hab => by omega)).symm
        _ ≤ T_near.card := Finset.card_le_card himg
    have hreal : (S_E3.card : ℝ) ≤ (T_near.card : ℝ) := by exact_mod_cast hcard_le
    have hNear' : (T_near.card : ℝ) ≤ C2 * (H : ℝ) := by
      have hT := hNear x H hH1 hHx
      have hEq : T_near = @Finset.filter ℕ
          (fun n => Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n ^ 2 + 1 = p * q ∧ q - p ≤ H)
          (fun n => Classical.propDecidable _) (Finset.Ioc x (2 * x)) := by
        ext n
        simp only [T_near, Finset.mem_filter]
      rwa [hEq]
    exact hreal.trans hNear'
  have hlogx_pos : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hH_upper : (H : ℝ) ≤ 4 * (Real.log 2) ^ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    have hltpow : 2 + x < 2 ^ (Nat.log 2 (2 + x) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 + x)
    have hltR : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 (2 + x) + 1) := by
      have : x < 2 ^ (Nat.log 2 (2 + x) + 1) := by omega
      exact_mod_cast this
    have hloglt : Real.log (x : ℝ) < ((Nat.log 2 (2 + x) + 1 : ℕ) : ℝ) * Real.log 2 := by
      have htmp := Real.log_lt_log (by exact_mod_cast (by omega : 0 < x)) hltR
      rwa [Real.log_pow] at htmp
    have hlogle2 : Real.log (x : ℝ) ≤ 2 * (Nat.log 2 (2 + x) : ℝ) * Real.log 2 := by
      have h1 : ((Nat.log 2 (2 + x) + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 (2 + x) : ℝ) := by
        have : Nat.log 2 (2 + x) + 1 ≤ 2 * Nat.log 2 (2 + x) := by omega
        exact_mod_cast this
      have h2 := mul_le_mul_of_nonneg_right h1 hlog2pos.le
      linarith only [hloglt, h2]
    have hsq_log : (Real.log (x : ℝ)) ^ 2 ≤ 4 * (Real.log 2) ^ 2 * (Nat.log 2 (2 + x) : ℝ) ^ 2 := by
      have hsq0 := pow_le_pow_left₀ hlogx_pos.le hlogle2 2
      have heq : (2 * (Nat.log 2 (2 + x) : ℝ) * Real.log 2) ^ 2 =
          4 * (Real.log 2) ^ 2 * (Nat.log 2 (2 + x) : ℝ) ^ 2 := by ring
      linarith only [hsq0, heq]
    have hHcast : (H : ℝ) ≤ (x : ℝ) / (Nat.log 2 (2 + x) : ℝ) ^ 2 := by
      have hmul_le : H * (Nat.log 2 (2 + x)) ^ 2 ≤ x := Nat.div_mul_le_self x _
      have hmulR : (H : ℝ) * (Nat.log 2 (2 + x) : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast hmul_le
      exact (le_div_iff₀ (by positivity)).mpr hmulR
    have hstep : (x : ℝ) / (Nat.log 2 (2 + x) : ℝ) ^ 2 ≤
        4 * (Real.log 2) ^ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hxnn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      have hmul := mul_le_mul_of_nonneg_left hsq_log hxnn
      have heq : (x : ℝ) * (4 * (Real.log 2) ^ 2 * (Nat.log 2 (2 + x) : ℝ) ^ 2) =
          4 * (Real.log 2) ^ 2 * (x : ℝ) * (Nat.log 2 (2 + x) : ℝ) ^ 2 := by ring
      linarith only [hmul, heq]
    exact hHcast.trans hstep
  have hE_sum : (S_E1.card : ℝ) + (S_E2.card : ℝ) + (S_E3.card : ℝ) ≤
      Cerr * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    have hE3_bd2 : (S_E3.card : ℝ) ≤ (4 * C2 * (Real.log 2) ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
      calc (S_E3.card : ℝ) ≤ C2 * (H : ℝ) := hE3_bd
        _ ≤ C2 * (4 * (Real.log 2) ^ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hH_upper hC2.le
        _ = (4 * C2 * (Real.log 2) ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by ring
    have hsplit : Cerr * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 =
        C1 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 + C1 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 +
        (4 * C2 * (Real.log 2) ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
      dsimp only [Cerr]
      ring
    linarith only [hE1_bd, hE2_bd, hE3_bd2, hsplit]
  have hR_low : c0 * (x : ℝ) / Real.log (x : ℝ) ≤ (S_R.card : ℝ) := hR0 x hxN0
  have hE_frac : (S_E1.card : ℝ) + (S_E2.card : ℝ) + (S_E3.card : ℝ) ≤
      (1 / 40 : ℝ) * (S_R.card : ℝ) := by
    have hlogbig : 40 * Cerr / c0 ≤ Real.log (x : ℝ) := hNerr x hxNerr
    have hCerr_le : Cerr / Real.log (x : ℝ) ≤ c0 / 40 := by
      rw [div_le_iff₀ hlogx_pos]
      have h1 := (div_le_iff₀ hc0).mp hlogbig
      linarith only [h1]
    have hxdiv_nn : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := by positivity
    calc (S_E1.card : ℝ) + (S_E2.card : ℝ) + (S_E3.card : ℝ)
        ≤ Cerr * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := hE_sum
      _ = (Cerr / Real.log (x : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
      _ ≤ (c0 / 40) * ((x : ℝ) / Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_right hCerr_le hxdiv_nn
      _ = (1 / 40 : ℝ) * (c0 * (x : ℝ) / Real.log (x : ℝ)) := by ring
      _ ≤ (1 / 40 : ℝ) * (S_R.card : ℝ) := mul_le_mul_of_nonneg_left hR_low (by norm_num)
  have hM_frac : (S_M.card : ℝ) ≤ (3 / 5 : ℝ) * (S_R.card : ℝ) := hM0 x z hxNmid hzHi hzLo
  have hU_frac : (S_U.card : ℝ) ≤ (7 / 20 : ℝ) * (S_R.card : ℝ) := hU
  have hP_extract : (1 - (3 / 5 : ℝ) - (7 / 20 : ℝ) - (1 / 40 : ℝ)) * (S_R.card : ℝ) ≤ (S_P.card : ℝ) :=
    Conjectures.QuadraticPrimes.DisjointFirstHitPrimeExtraction
      (fun _ => (S_R.card : ℝ)) (fun _ => (S_M.card : ℝ)) (fun _ => (S_U.card : ℝ))
      (fun _ => (S_E1.card : ℝ) + (S_E2.card : ℝ) + (S_E3.card : ℝ))
      (fun _ => (S_P.card : ℝ)) (3 / 5) (7 / 20) (1 / 40)
      (by norm_num) (by norm_num) (fun _ => hcard_cover) (fun _ => hM_frac) (fun _ => hE_frac) 0 hU_frac
  have hP_low : (c0 / 40) * ((x : ℝ) / Real.log (x : ℝ)) ≤ (S_P.card : ℝ) := by
    have hcoeff : (1 - (3 / 5 : ℝ) - (7 / 20 : ℝ) - (1 / 40 : ℝ)) = 1 / 40 := by norm_num
    rw [hcoeff] at hP_extract
    calc (c0 / 40) * ((x : ℝ) / Real.log (x : ℝ))
        = (1 / 40 : ℝ) * (c0 * (x : ℝ) / Real.log (x : ℝ)) := by ring
      _ ≤ (1 / 40 : ℝ) * (S_R.card : ℝ) := mul_le_mul_of_nonneg_left hR_low (by norm_num)
      _ ≤ (S_P.card : ℝ) := hP_extract
  have hP_sub : S_P.image (fun k => 2 * k) ⊆ Finset.Ioc x (2 * x) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hklo, hkhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hlam_ge : (S_P.card : ℝ) * (2 * Real.log (x : ℝ)) ≤
      ∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := by
    have h1 : ∑ n ∈ S_P.image (fun k => 2 * k), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) ≤
        ∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 : ∑ n ∈ S_P.image (fun k => 2 * k), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) =
        ∑ k ∈ S_P, ArithmeticFunction.vonMangoldt ((2 * k) ^ 2 + 1) :=
      Finset.sum_image (fun a _ b _ hab => by omega)
    have h3 : (S_P.card : ℝ) * (2 * Real.log (x : ℝ)) ≤
        ∑ k ∈ S_P, ArithmeticFunction.vonMangoldt ((2 * k) ^ 2 + 1) := by
      calc (S_P.card : ℝ) * (2 * Real.log (x : ℝ))
          = ∑ _k ∈ S_P, (2 * Real.log (x : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S_P, ArithmeticFunction.vonMangoldt ((2 * k) ^ 2 + 1) := by
            apply Finset.sum_le_sum
            intro k hk
            obtain ⟨hkK, hkPrime⟩ := Finset.mem_filter.mp hk
            have hklo : x / 2 < k := (Finset.mem_Ioc.mp hkK).1
            have h2k_eq : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
            rw [h2k_eq, ArithmeticFunction.vonMangoldt_apply_prime hkPrime]
            have hx2_le : (x : ℝ) ^ 2 ≤ ((4 * k ^ 2 + 1 : ℕ) : ℝ) := by
              have hxk : x < 2 * k := by omega
              have hx2 : x ^ 2 ≤ 4 * k ^ 2 + 1 := by nlinarith only [hxk]
              exact_mod_cast hx2
            have hlog_sq : 2 * Real.log (x : ℝ) = Real.log ((x : ℝ) ^ 2) := by
              rw [Real.log_pow]
              norm_num
            rw [hlog_sq]
            exact Real.log_le_log (by positivity) hx2_le
    linarith only [h1, h2, h3]
  calc (c0 / 20) * (x : ℝ)
      = ((c0 / 40) * ((x : ℝ) / Real.log (x : ℝ))) * (2 * Real.log (x : ℝ)) := by
        have hne : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
        field_simp
        ring
    _ ≤ (S_P.card : ℝ) * (2 * Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hP_low (by positivity)
    _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := hlam_ge
