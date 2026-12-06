import GoldbachBridge.HalfCut

namespace GoldbachBridge.RoughReflection

open Finset

def shortTest (T : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ := ∑ d ∈ shortDivisors T m, c d

theorem shortTest_prime {T p : ℕ} (hp : p.Prime) (hT : 0 < T) (hlarge : T < p)
    (c : ℕ → ℝ) : shortTest T c p = c 1 := by
  have he := shortDivisors_large_prime (h := 1) hp (by decide) hT hlarge
  simp [shortTest, show shortDivisors T p = ({1} : Finset ℕ) by simpa using he]

theorem shortTest_companion {T p P : ℕ} (hp : p.Prime) (hP : P.Prime)
    (hsmall : p ≤ T) (hlarge : T < P) (c : ℕ → ℝ) :
    shortTest T c (P*p) = c 1 + c p := by
  simp [shortTest, shortDivisors_large_prime hP hp.pos hsmall hlarge,
    hp.divisors, hp.ne_one.symm]

theorem shortDivisors_three {T p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hpt : p ≤ T) (hqt : q ≤ T) (hlt : l ≤ T)
    (hpq : T < p*q) (hpl : T < p*l) (hql : T < q*l) :
    shortDivisors T (p*q*l) = {1,p,q,l} := by
  have ht : 1 ≤ T := hp.one_lt.le.trans hpt
  have hall : T < p*q*l := hpq.trans_le (Nat.le_mul_of_pos_right _ hl.pos)
  have hn : p*q*l ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hl.pos)
  ext d
  simp only [shortDivisors, mem_filter, Nat.mem_divisors,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, hdT⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;>
      rcases (Nat.dvd_prime hl).mp hy with rfl | rfl <;> simp_all <;> omega
  · intro h
    rcases h with h|h|h|h <;> subst d
    · exact ⟨⟨one_dvd _, hn⟩, ht⟩
    · exact ⟨⟨(dvd_mul_right p q).trans (dvd_mul_right _ _), hn⟩, hpt⟩
    · exact ⟨⟨(dvd_mul_left q p).trans (dvd_mul_right _ _), hn⟩, hqt⟩
    · exact ⟨⟨dvd_mul_left _ _, hn⟩, hlt⟩

theorem shortTest_three {T p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hpq : p < q) (hql : q < l) (hlt : l ≤ T) (hpair : T < p*q) (c : ℕ → ℝ) :
    shortTest T c (p*q*l) = c 1 + c p + c q + c l := by
  have hpl := hpq.trans hql
  have hplT := hpair.trans_le (Nat.mul_le_mul_left p hql.le)
  have hqlT := hplT.trans_le (Nat.mul_le_mul_right l hpq.le)
  rw [shortTest, shortDivisors_three hp hq hl (hpl.le.trans hlt) (hql.le.trans hlt)
    hlt hpair hplT hqlT]
  simp [hp.ne_one.symm, hq.ne_one.symm, hl.ne_one.symm, hpq.ne, hql.ne, hpl.ne]
  ring

/-- A prime and three two-factor companions force a linear relation on the
value of every short-divisor test on the corresponding three-prime product. -/
theorem shortTest_relation {T p q l P A B C : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hP : P.Prime) (hA : A.Prime) (hB : B.Prime) (hC : C.Prime)
    (hpq : p < q) (hql : q < l) (hlt : l ≤ T) (hpair : T < p*q)
    (hpT : T < P) (haT : T < A) (hbT : T < B) (hcT : T < C) (c : ℕ → ℝ) :
    shortTest T c (p*q*l) + 2 * shortTest T c P =
      shortTest T c (A*p) + shortTest T c (B*q) + shortTest T c (C*l) := by
  have hpt := (hpq.trans hql).le.trans hlt
  have hqt := hql.le.trans hlt
  rw [shortTest_three hp hq hl hpq hql hlt hpair, shortTest_prime hP
    (hp.pos.trans_le hpt) hpT, shortTest_companion hp hA hpt haT,
    shortTest_companion hq hB hqt hbT, shortTest_companion hl hC hlt hcT]
  ring

/-- The target values 0,1,0,-1,-1 disagree with the preceding relation by 4. -/
theorem shortTest_error_floor {t p a b c E : ℝ} (h : t+2*p = a+b+c)
    (ht : |t| ≤ E) (hp : |p-1| ≤ E) (ha : |a| ≤ E)
    (hb : |b+1| ≤ E) (hc : |c+1| ≤ E) : 2/3 ≤ E := by
  rcases abs_le.mp ht with ⟨htl, _⟩
  rcases abs_le.mp hp with ⟨hpl, _⟩
  rcases abs_le.mp ha with ⟨_, hau⟩
  rcases abs_le.mp hb with ⟨_, hbu⟩
  rcases abs_le.mp hc with ⟨_, hcu⟩
  linarith

/-- The first positive three-prime term has coefficient exactly four. -/
theorem halfTail_one_small_two_large {z T p q l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hl : l.Prime) (hpz : p < z) (hzq : z ≤ q)
    (hql : q < l) (hlt : l ≤ T) (hpair : T < p*q) : halfTail z T (p*q*l) = 4 := by
  have hpq := hpz.trans_le hzq
  have hpl := hpq.trans hql
  have hpt := hpl.le.trans hlt
  have hqt := hql.le.trans hlt
  have hplT := hpair.trans_le (Nat.mul_le_mul_left p hql.le)
  have hqlT := hplT.trans_le (Nat.mul_le_mul_right l hpq.le)
  have hcore : smallCore z (p*q*l) = p := by
    rw [show p*q*l = l*(q*p) by ac_rfl,
        core_large_prime hl (Nat.mul_pos hq.pos hp.pos) (hzq.trans hql.le),
        core_large_prime hq hp.pos hzq]
    have hfilter : ({p} : Finset ℕ).filter (· < z) = {p} := by
      apply Finset.filter_eq_self.mpr
      intro d hd
      simpa [Finset.mem_singleton.mp hd] using hpz
    simp [smallCore, hp.primeFactors, hfilter]
  have hclip : clipMu (T+1) (p*q*l) = -2 := by
    rw [clipMu_sum_short, shortDivisors_three hp hq hl hpt hqt hlt hpair hplT hqlT]
    simp [hp.ne_one.symm, hq.ne_one.symm, hl.ne_one.symm, hpq.ne, hql.ne, hpl.ne,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq,
      ArithmeticFunction.moebius_apply_prime hl]
  have hcoreclip : clipMu (T+1) p = 0 := by
    simp [clipMu, hp.divisors, hp.ne_one.symm, hpt,
      show 1 ≤ T by omega, ArithmeticFunction.moebius_apply_prime hp]
  have hmin := Nat.minFac_le_of_dvd hp.two_le
    ((dvd_mul_right p q).trans (dvd_mul_right (p*q) l))
  have hnot : ¬ z ≤ (p*q*l).minFac := by omega
  simp [halfTail, halfApprox, hcore, hclip, hcoreclip, signAt, primeHit, compHit, hnot]

/-- A uniform upper envelope must overpay on at least one of the three companions. -/
theorem shortTest_majorant_floor {t p a b c E : ℝ} (h : t+2*p = a+b+c)
    (ht : 0 ≤ t) (hp : 1 ≤ p) (ha : a ≤ E) (hb : b+1 ≤ E)
    (hc : c+1 ≤ E) : 4/3 ≤ E := by linarith

end GoldbachBridge.RoughReflection
