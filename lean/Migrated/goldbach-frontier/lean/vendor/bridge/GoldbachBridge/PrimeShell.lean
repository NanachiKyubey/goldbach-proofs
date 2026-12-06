import GoldbachBridge.Switched

namespace GoldbachBridge.RoughReflection

open ArithmeticFunction Finset

/-- At two distinct primes the clipped sum is inclusion-exclusion on four divisors. -/
theorem clipMu_two_primes (K b c : ℕ) (hb : b.Prime) (hc : c.Prime) (h : b.Coprime c) (hK : 1 ≤ K) :
    clipMu (K+1) (b*c) = 1 - (if b ≤ K then 1 else 0) -
       (if c ≤ K then 1 else 0) + (if b*c ≤ K then 1 else 0) := by
  rw [clipMu_prime_step hb h]
  unfold clipMu
  rw [hc.sum_divisors, hc.sum_divisors]
  have h0 : 1 ≤ K / b ↔ b ≤ K := by simp [Nat.le_div_iff_mul_le hb.pos]
  have h1 : c ≤ K / b ↔ b*c ≤ K := by simp [Nat.le_div_iff_mul_le hb.pos, mul_comm]
  simp only [Nat.lt_succ_iff, moebius_apply_prime hc, moebius_apply_one, h0, h1, if_pos hK]
  split_ifs <;> simp_all

def shellHit (K t v : ℕ) : ℤ := if v ≤ K ∧ K < t*v then 1 else 0

/-- Exact two-shell formula. No continuum limit or boundary convention is implicit. -/
theorem clipMu_three_shells {K t b c : ℕ} (ht : t.Prime) (hb : b.Prime) (hc : c.Prime)
    (h1 : t.Coprime (b*c)) (h2 : b.Coprime c) (hsmall : t ≤ K) (hlarge : K < b*c) :
    clipMu (K+1) (t*(b*c)) = -shellHit K t b - shellHit K t c := by
  have hK : 1 ≤ K := ht.one_lt.le.trans hsmall
  have hKt : 1 ≤ K/t := (Nat.le_div_iff_mul_le ht.pos).mpr (by simpa using hsmall)
  rw [clipMu_prime_step ht h1, clipMu_two_primes _ _ _ hb hc h2 hK,
    clipMu_two_primes _ _ _ hb hc h2 hKt]
  have hdiv := Nat.div_le_self K t
  have hpos := ht.pos
  have hbk : b ≤ K/t ↔ t*b ≤ K := by simp [Nat.le_div_iff_mul_le hpos, mul_comm]
  have hck : c ≤ K/t ↔ t*c ≤ K := by simp [Nat.le_div_iff_mul_le hpos, mul_comm]
  have hb' : b ≤ t*b := Nat.le_mul_of_pos_left _ hpos
  have hc' : c ≤ t*c := Nat.le_mul_of_pos_left _ hpos
  simp only [hbk,hck,if_neg (not_le_of_gt hlarge),
    if_neg (not_le_of_gt (lt_of_le_of_lt hdiv hlarge)), shellHit]
  split_ifs <;> omega

theorem quintic_full_cost :
    (28/10 : ℝ)*6*(113/1000)*(5/3295)*(5/3335)/(74/1000)^2 < 8/10000 := by norm_num

theorem sameCut_longPair (c : Cuts) (h : c.S = c.T) (m : ℕ) :
    longPairProbe c m = pairProbe c.z c.T m := by
  unfold longPairProbe pairProbe
  rw [h, Finset.filter_eq_self.mpr]
  intro s hs
  exact (Finset.mem_filter.mp hs).2.2.1

theorem sameCut_open (c : Cuts) (h : c.S = c.T) {m : ℕ}
    (hg : m.Coprime c.W) (hf : furtherFactors c m = true) :
    openAt c m = halfTail c.z c.T m := by
  simp [openAt, hg, hf, sameCut_longPair c h]

/-- Adjoining one prime selects exactly a multiplicative interval of divisors. -/
theorem clipMu_prime_shell {t n : ℕ} (ht : t.Prime) (hc : t.Coprime n) (K : ℕ) :
    clipMu (K+1) (t*n) = ∑ v ∈ n.divisors,
      if v ≤ K ∧ K < t*v then moebius v else 0 := by
  rw [clipMu_prime_step ht hc]
  unfold clipMu
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hd : v ≤ K/t ↔ t*v ≤ K := by simp [Nat.le_div_iff_mul_le ht.pos, mul_comm]
  have hv : v ≤ t*v := Nat.le_mul_of_pos_left _ ht.pos
  simp only [Nat.lt_succ_iff, hd]
  split_ifs <;> omega

theorem sextic_cost :
    (625/2 : ℝ)*(5/3295)*(5/3335)*(23/100)/(54/1000) +
    6*(28/10)*(5/3295)*(5/3335)*(3/10)/((79/1000)*(4/100)) < 67/10000 := by norm_num

/-- With three eligible singles, positivity is equivalent to the largest
pair being short and the triple being long, and then its value is one. -/
theorem three_positive_chamber {K a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : d.Prime)
    (hco : a.Coprime (b*d)) (hbd : b.Coprime d) (hab : a ≤ b) (hord : b ≤ d)
    (hK : d ≤ K) :
    (0 < clipMu (K+1) (a*(b*d)) ↔ b*d ≤ K ∧ K < a*(b*d)) ∧
    (0 < clipMu (K+1) (a*(b*d)) → clipMu (K+1) (a*(b*d)) = 1) := by
  have hak := hab.trans (hord.trans hK)
  have hK1 : 1 ≤ K := ha.one_lt.le.trans hak
  have hdiv : 1 ≤ K/a := (Nat.le_div_iff_mul_le ha.pos).mpr (by simpa using hak)
  rw [clipMu_prime_step ha hco, clipMu_two_primes _ _ _ hb hd hbd hK1,
    clipMu_two_primes _ _ _ hb hd hbd hdiv]
  have he (n : ℕ) : n ≤ K/a ↔ a*n ≤ K := by simp [Nat.le_div_iff_mul_le ha.pos, mul_comm]
  have h1 : a*d ≤ b*d := Nat.mul_le_mul_right _ hab
  have h2 : a*b ≤ a*d := Nat.mul_le_mul_left _ hord
  have h3 : b*d ≤ a*(b*d) := Nat.le_mul_of_pos_left _ ha.pos
  simp only [he, if_pos hK, if_pos (hord.trans hK)]
  split_ifs <;> omega

end GoldbachBridge.RoughReflection
