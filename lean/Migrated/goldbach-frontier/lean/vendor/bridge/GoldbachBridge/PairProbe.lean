import GoldbachBridge.FactorBlocks

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction

/-- The number x can be an arbitrary integer. The test uses only comparisons
and equality on x, including equality to one of the chosen primes. -/
def orderedPairScore (z T p q x : ℕ) : ℤ :=
  let F := ({p,q,x} : Finset ℕ).filter (· ≤ T)
  2 * (F.card : ℤ) - ((F.filter (· < z)).card : ℤ) - 1

private theorem core_prime_dvd {z m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hd : p ∣ m) : p ∣ smallCore z m ↔ p < z := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    rcases Finset.mem_filter.mp hq with ⟨hq', hqz⟩
    have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq')).mp hpq
    simpa [he] using hqz
  · intro h
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩,h⟩)

private theorem mu_on_primes (F : Finset ℕ) (h : ∀ d ∈ F, Nat.Prime d) :
    ∑ d ∈ F, moebius d = -(F.card : ℤ) := by
  calc
    _ = ∑ _d ∈ F, (-1 : ℤ) := Finset.sum_congr rfl (fun d hd => moebius_apply_prime (h d hd))
    _ = _ := by simp

private theorem score_of_short_support {z T m : ℕ} (hm : m ≠ 0)
    (hs : signAt z m = 0) (F : Finset ℕ) (hF : ∀ d ∈ F, Nat.Prime d)
    (hdiv : shortDivisors T m = insert 1 F) :
    halfTail z T m = 2 * (F.card : ℤ) - ((F.filter (· < z)).card : ℤ) - 1 := by
  have hcpos : 0 < smallCore z m := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hcdvd : smallCore z m ∣ m := (Finset.prod_dvd_prod_of_subset _ _ id
    (Finset.filter_subset _ _)).trans m.prod_primeFactors_dvd
  have hone : 1 ∉ F := fun h => (hF 1 h).ne_one rfl
  have hone' : 1 ∉ F.filter (· < z) := fun h => hone (Finset.mem_filter.mp h).1
  have less (d : ℕ) (hd : d ∈ F) : d ∣ m := by
    have h' : d ∈ shortDivisors T m := hdiv ▸ Finset.mem_insert_of_mem hd
    exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h').1
  have hc : shortDivisors T (smallCore z m) = insert 1 (F.filter (· < z)) := by
    ext d
    constructor
    · intro h
      obtain ⟨hd, hT⟩ := Finset.mem_filter.mp h
      have hdm := (Nat.dvd_of_mem_divisors hd).trans hcdvd
      have h' : d ∈ shortDivisors T m := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm,hm⟩,hT⟩
      rw [hdiv] at h'
      rcases Finset.mem_insert.mp h' with h1|hf
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hf, (core_prime_dvd hm (hF d hf) hdm).mp (Nat.dvd_of_mem_divisors hd)⟩)
    · intro h
      rcases Finset.mem_insert.mp h with h1|hsmall
      · subst d
        have h' : 1 ∈ shortDivisors T m := hdiv ▸ Finset.mem_insert_self .. 
        exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hcpos.ne', (Finset.mem_filter.mp h').2⟩
      · obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hsmall
        have h' : d ∈ shortDivisors T m := hdiv ▸ Finset.mem_insert_of_mem hf
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(core_prime_dvd hm (hF d hf) (less d hf)).mpr hz, hcpos.ne'⟩, (Finset.mem_filter.mp h').2⟩
  rw [halfTail, halfApprox, hs, clipMu_sum_short, clipMu_sum_short, hdiv, hc,
      Finset.sum_insert hone, Finset.sum_insert hone', mu_on_primes F hF,
      mu_on_primes _ (fun d hd => hF d (Finset.mem_filter.mp hd).1)]
  simp
  ring

/-- Equality for arbitrary ordered primes, with all repeated-factor cases.
Only the left side inspects the factorization of p*q*x. -/
theorem halfTail_ordered_triple {z T p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : x.Prime) (hpq : p ≤ q) (hqx : q ≤ x) (hpz : p < z)
    (hT : 1 ≤ T) (hpair : T < p*q) :
    halfTail z T (p*q*x) = orderedPairScore z T p q x := by
  let F := ({p,q,x} : Finset ℕ).filter (· ≤ T)
  have hF : ∀ d ∈ F, Nat.Prime d := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨h,_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h|h|h <;> subst d <;> assumption
  have hm : p*q*x ≠ 0 := (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hx.pos).ne'
  have hpx := hpair.trans_le (Nat.mul_le_mul_left p hqx)
  have hqx' := hpx.trans_le (Nat.mul_le_mul_right x hpq)
  have hall := hpair.trans_le (Nat.le_mul_of_pos_right _ hx.pos)
  have hdiv : shortDivisors T (p*q*x) = insert 1 F := by
    ext d
    constructor
    · intro h
      have hdT := (Finset.mem_filter.mp h).2
      have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h).1
      have hd' : d = 1 ∨ d = p ∨ d = q ∨ d = x := by
        obtain ⟨s,t,hs,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
        obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hs
        rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
          rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;>
          rcases (Nat.dvd_prime hx).mp ht with rfl | rfl <;> simp_all <;> omega
      rcases hd' with h1|hrest
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨by simpa only [Finset.mem_insert, Finset.mem_singleton] using hrest, hdT⟩)
    · intro h
      rcases Finset.mem_insert.mp h with h1|hF'
      · subst d
        exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm, hT⟩
      · obtain ⟨hd,hdT⟩ := Finset.mem_filter.mp hF'
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hm⟩,hdT⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with he|he|he <;> subst d
        · exact (dvd_mul_right p q).trans (dvd_mul_right _ _)
        · exact (dvd_mul_left q p).trans (dvd_mul_right _ _)
        · exact dvd_mul_left _ _
  have hmin := Nat.minFac_le_of_dvd hp.two_le ((dvd_mul_right p q).trans (dvd_mul_right (p*q) x))
  have hnot : ¬ z ≤ (p*q*x).minFac := by omega
  exact score_of_short_support hm (by simp [signAt, primeHit, compHit, hnot]) F hF hdiv

/-- The largest modulus required by the ordered test has exponent 2/3. -/
theorem ordered_pair_modulus {p q x : ℕ} (hpq : p ≤ q) (hqx : q ≤ x) :
    (p*q)^3 ≤ (p*q*x)^2 := by
  have h := Nat.mul_le_mul_left ((p*q)^2) (Nat.mul_le_mul (hpq.trans hqx) hqx)
  convert h using 1 <;> ring


/-- The finite test inspects divisibility by two specified primes. -/
def orderedPairs (T m : ℕ) : Finset (ℕ × ℕ) :=
  (m.primeFactors ×ˢ m.primeFactors).filter fun s =>
    s.1 ≤ s.2 ∧ T < s.1*s.2 ∧ s.1*s.2 ∣ m ∧ s.2 ≤ m/(s.1*s.2)

def pairProbe (z T m : ℕ) : ℤ :=
  ∑ s ∈ orderedPairs T m, orderedPairScore z T s.1 s.2 (m/(s.1*s.2))

private theorem sorted_factors {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) : (a*b*c).primeFactorsList = [a,b,c] := by
  apply Eq.symm
  refine List.Perm.eq_of_sortedLE ?_ (Nat.primeFactorsList_sorted _) ?_
  · rw [List.sortedLE_iff_pairwise]
    simp [hab, hbc, hab.trans hbc]
  · apply Nat.primeFactorsList_unique (by simp [Nat.mul_assoc])
    intro d hd
    simp at hd
    rcases hd with h|h|h <;> subst d <;> assumption

theorem ordered_factor_uniqueness {a b c p q x : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hp : p.Prime) (hq : q.Prime) (hx : x.Prime) (hab : a ≤ b) (hbc : b ≤ c)
    (hpq : p ≤ q) (hqx : q ≤ x) (he : a*b*c = p*q*x) : a = p ∧ b = q ∧ c = x := by
  have hcpos : 0 < c := hb.pos.trans_le hbc
  have e₁ := (Nat.perm_primeFactorsList_mul (Nat.mul_pos ha.pos hb.pos).ne' hcpos.ne').length_eq
  have e₂ := (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq
  rw [he, sorted_factors hp hq hx hpq hqx, List.length_append, e₂, List.length_append,
    Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at e₁
  have hlen : c.primeFactorsList.length = 1 := by simp at e₁; omega
  obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp hlen
  have hcd := Nat.prod_primeFactorsList hcpos.ne'
  rw [hd] at hcd
  simp at hcd
  have hc : c.Prime := Nat.prime_of_mem_primeFactorsList (n := c) (by rw [hd, hcd]; simp)
  have hl := congrArg Nat.primeFactorsList he
  rw [sorted_factors ha hb hc hab hbc, sorted_factors hp hq hx hpq hqx] at hl
  simpa only [List.cons.injEq, and_true] using hl

theorem orderedPairs_triple {T p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hx : x.Prime)
    (hpq : p ≤ q) (hqx : q ≤ x) :
    orderedPairs T (p*q*x) = if T < p*q then {(p,q)} else ∅ := by
  let m := p*q*x
  have hm : m ≠ 0 := (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hx.pos).ne'
  have hm' (s : ℕ × ℕ) (hs : s ∈ orderedPairs T m) : s = (p,q) ∧ T < p*q := by
    obtain ⟨⟨ha',hb'⟩,hab,hcut,hd,hbc⟩ := (show (s.1 ∈ m.primeFactors ∧ s.2 ∈ m.primeFactors) ∧
        s.1 ≤ s.2 ∧ T < s.1*s.2 ∧ s.1*s.2 ∣ m ∧ s.2 ≤ m/(s.1*s.2) by
      simpa only [orderedPairs, Finset.mem_filter, Finset.mem_product] using hs)
    have hu := ordered_factor_uniqueness (Nat.prime_of_mem_primeFactors ha')
      (Nat.prime_of_mem_primeFactors hb') hp hq hx hab hbc hpq hqx (Nat.mul_div_cancel' hd)
    exact ⟨Prod.ext hu.1 hu.2.1, by simpa [hu.1, hu.2.1] using hcut⟩
  have hpos := Nat.mul_pos hp.pos hq.pos
  by_cases h : T < p*q
  · rw [if_pos h]
    ext s
    constructor
    · exact fun hs => Finset.mem_singleton.mpr (hm' s hs).1
    · intro hs
      obtain rfl := Finset.mem_singleton.mp hs
      have hdp : p ∣ m := (dvd_mul_right p q).trans (dvd_mul_right _ _)
      have hdq : q ∣ m := (dvd_mul_left q p).trans (dvd_mul_right _ _)
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Nat.mem_primeFactors.mpr ⟨hp,hdp,hm⟩, Nat.mem_primeFactors.mpr ⟨hq,hdq,hm⟩⟩,
        hpq,h,dvd_mul_right _ _,by simpa [Nat.mul_div_cancel_left _ hpos] using hqx⟩
  · rw [if_neg h, Finset.eq_empty_iff_forall_notMem]
    exact fun s hs => h (hm' s hs).2

/-- On every product of three primes in the stated size range, the divisor
test computes the original residual exactly. No squarefreeness is required. -/
theorem pairProbe_eq_halfTail_triple {z T p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : x.Prime) (hpq : p ≤ q) (hqx : q ≤ x) (hpz : p < z) (hz : z ≤ T)
    (hT : 1 ≤ T) (hm : T*T < p*q*x) : pairProbe z T (p*q*x) = halfTail z T (p*q*x) := by
  rw [pairProbe, orderedPairs_triple hp hq hx hpq hqx]
  by_cases h : T < p*q
  · rw [if_pos h, Finset.sum_singleton, halfTail_ordered_triple hp hq hx hpq hqx hpz hT h]
    simp [Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
  · have hshort := le_of_not_gt h
    have hlarge : T < x := by
      by_contra! hn
      exact (not_le_of_gt hm) (Nat.mul_le_mul hshort hn)
    rw [if_neg h, Finset.sum_empty, Nat.mul_comm (p*q) x,
      halfTail_large_prime hx (Nat.mul_pos hp.pos hq.pos) hshort hlarge (hz.trans hlarge.le)]


/-- The ordered-divisor correction preserves the entire large-prime cancellation. -/
theorem pairProbe_large_prime {z T P h : ℕ} (hP : P.Prime) (hh : 0 < h)
    (hshort : h ≤ T) (hlarge : T < P) : pairProbe z T (P*h) = 0 := by
  have he : orderedPairs T (P*h) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨⟨ha',hb'⟩,hab,hcut,hd,hbc⟩ := (show
        (s.1 ∈ (P*h).primeFactors ∧ s.2 ∈ (P*h).primeFactors) ∧
        s.1 ≤ s.2 ∧ T < s.1*s.2 ∧ s.1*s.2 ∣ P*h ∧ s.2 ≤ (P*h)/(s.1*s.2) by
      simpa only [orderedPairs, Finset.mem_filter, Finset.mem_product] using hs)
    have ha := Nat.prime_of_mem_primeFactors ha'
    have hb := Nat.prime_of_mem_primeFactors hb'
    let c := (P*h)/(s.1*s.2)
    have hm : s.1*s.2*c = P*h := Nat.mul_div_cancel' hd
    by_cases hp : P ∣ s.1*s.2
    · rcases hP.dvd_mul.mp hp with hpa|hpb
      · have hp1 := (Nat.prime_dvd_prime_iff_eq hP ha).mp hpa
        rw [← hp1, Nat.mul_assoc] at hm
        have hc := Nat.eq_of_mul_eq_mul_left hP.pos hm
        have hch : c ≤ h := hc ▸ Nat.le_mul_of_pos_left c hb.pos
        change s.2 ≤ c at hbc
        omega
      · have hp2 := (Nat.prime_dvd_prime_iff_eq hP hb).mp hpb
        rw [Nat.mul_comm s.1 s.2, ← hp2, Nat.mul_assoc] at hm
        have hc := Nat.eq_of_mul_eq_mul_left hP.pos hm
        have hch : c ≤ h := hc ▸ Nat.le_mul_of_pos_left c ha.pos
        change s.2 ≤ c at hbc
        omega
    · have cop := (hP.coprime_iff_not_dvd.mpr hp).symm
      have hdh := cop.dvd_of_dvd_mul_left hd
      have hnum := Nat.le_of_dvd hh hdh
      omega
  simp [pairProbe, he]

/-- Each complementary pair contributes at most one short divisor in a four-prime
product exceeding T². The three pairs are listed without any order assumptions. -/
theorem four_factor_short_pair_count {T a b c d : ℕ} (h : T*T < a*b*c*d) :
    ((if a*b ≤ T then 1 else 0) + (if c*d ≤ T then 1 else 0) +
     (if a*c ≤ T then 1 else 0) + (if b*d ≤ T then 1 else 0) +
     (if a*d ≤ T then 1 else 0) + (if b*c ≤ T then 1 else 0) : ℕ) ≤ 3 := by
  have clash {x y : ℕ} (hx : x ≤ T) (hy : y ≤ T) (he : x*y = a*b*c*d) : False :=
    (not_le_of_gt h) (he ▸ Nat.mul_le_mul hx hy)
  have h₁ : ¬ (a*b ≤ T ∧ c*d ≤ T) := fun v => clash v.1 v.2 (by ring)
  have h₂ : ¬ (a*c ≤ T ∧ b*d ≤ T) := fun v => clash v.1 v.2 (by ring)
  have h₃ : ¬ (a*d ≤ T ∧ b*c ≤ T) := fun v => clash v.1 v.2 (by ring)
  split_ifs <;> omega

/-- Exact range once the six pair contributions and their complements are counted. -/
theorem quartic_residual_range {j : ℤ} (hlo : 0 ≤ j) (hhi : j ≤ 3) :
    let D := (3-j)-(6+j)
    D = -3-2*j ∧ -9 ≤ D ∧ D ≤ -3 := by dsimp; omega

end GoldbachBridge.RoughReflection
