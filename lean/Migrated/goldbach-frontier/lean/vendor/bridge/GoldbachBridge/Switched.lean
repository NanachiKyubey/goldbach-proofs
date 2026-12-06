import GoldbachBridge.MarkedMobius
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.Finset.NatDivisors

namespace GoldbachBridge.RoughReflection

open ArithmeticFunction Finset

noncomputable def prefixAF (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

noncomputable def tailAF (U : ℕ) (f : ArithmeticFunction ℝ) := f - prefixAF U f

theorem tailAF_zero {n U : ℕ} (h : n ≤ U) (f : ArithmeticFunction ℝ) :
    tailAF U f n = 0 := by
  change f n - (if n ≤ U then f n else 0) = 0
  simp [h]

noncomputable def muR : ArithmeticFunction ℝ := (moebius : ArithmeticFunction ℝ)
noncomputable def oneSeq : ArithmeticFunction ℝ := (zeta : ArithmeticFunction ℝ)

noncomputable def bilinearAF (U V : ℕ) : ArithmeticFunction ℝ :=
  tailAF U muR * (tailAF V vonMangoldt * oneSeq)

/-- Vaughan's exact identity with independent cutoffs, including prime powers. -/
theorem vaughan_cutoffs (U V : ℕ) :
    vonMangoldt = prefixAF U muR * log + prefixAF V vonMangoldt -
      (prefixAF U muR * prefixAF V vonMangoldt) * oneSeq + bilinearAF U V := by
  have hinv : muR * oneSeq = 1 := coe_moebius_mul_coe_zeta
  have hlog : vonMangoldt * oneSeq = log := vonMangoldt_mul_zeta
  rw [← hlog]
  unfold bilinearAF tailAF
  linear_combination (prefixAF V vonMangoldt - vonMangoldt) * hinv

/-- The grouped complementary coefficient is zero through V. -/
theorem cofactor_zero {m V : ℕ} (hm : m ≤ V) :
    (tailAF V vonMangoldt * oneSeq) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro s hs
  have hd := (Nat.mem_divisorsAntidiagonal.mp hs)
  have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2)
    (show s.1 ∣ m from ⟨s.2,hd.1.symm⟩)
  simp [tailAF_zero (hb.trans hm)]

/-- Each surviving factorization in the last convolution has two long factors. -/
theorem bilinear_support {U V d j : ℕ}
    (h : tailAF U muR d * (tailAF V vonMangoldt * oneSeq) j ≠ 0) :
    U < d ∧ V < j := by
  constructor
  · by_contra! hle
    simp [tailAF_zero hle] at h
  · by_contra! hle
    simp [cofactor_zero hle] at h

theorem switch_exponents :
    (1/4 : ℝ) + 2*(12/100) < 1/2 ∧
    (333/1000 : ℝ) + 2*(8/100) < 1/2 ∧
    (333/1000 : ℝ) + 16/100 + 664/1000 > 1 := by norm_num

/-- Exact energy of a set of distinct unit residues in the free factor.
For complex characters the inverse-value sum is the conjugate sum. -/
theorem residue_set_energy (R : Type*) [CommRing R] [IsDomain R] (D : ℕ) [NeZero D]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod D)ˣ)]
    (S : Finset (ZMod D)) (hs : ∀ a ∈ S, IsUnit a) :
    (∑ χ : DirichletCharacter R D, (∑ a ∈ S, χ a⁻¹) * (∑ b ∈ S, χ b)) =
    S.card * (D.totient : R) := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a ∈ S, ∑ b ∈ S, if a = b then (D.totient : R) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact DirichletCharacter.sum_char_inv_mul_char_eq R (hs a ha) b
    _ = _ := by simp [Finset.sum_ite_eq, nsmul_eq_mul]

/-- Exponent triangle for ordered triples near the largest possible pair modulus.
The coordinate difference is at most three times the distance from its endpoint. -/
theorem endpoint_triangle {a b h : ℝ} (hab : a ≤ b) (hx : a + 2*b ≤ 1)
    (hcut : 2/3-h ≤ a+b) :
    0 ≤ 2/3-(a+b) ∧ 2/3-(a+b) ≤ h ∧
    0 ≤ b-a ∧ b-a ≤ 3*(2/3-(a+b)) ∧
    1/3-2*h ≤ a ∧ 1/3-h/2 ≤ b := by
  constructor <;> (repeat' constructor) <;> linarith

theorem endpoint_sieve_costs :
    (512 : ℝ)*(3/4)*(1/250)^2 / ((1/3-2/250)*(1/3-1/500)) < 57/1000 ∧
    (512 : ℝ)*(5/3295)*(5/3335) < 117/100000 := by norm_num

/-- Exact contribution from the divisors of a coprime free component. -/
theorem clipMu_fibers {b a : ℕ} (hc : b.Coprime a) (T : ℕ) :
    clipMu (T+1) (b*a) =
    ∑ v ∈ b.divisors, moebius v * clipMu (T/v+1) a := by
  classical
  unfold clipMu
  rw [hc.divisors_mul, Finset.sum_map]
  change (∑ t ∈ (b.divisors ×ˢ a.divisors).attach,
    (fun w : ℕ × ℕ => if w.1*w.2 < T+1 then moebius (w.1*w.2) else 0) t.val) = _
  rw [Finset.sum_attach (b.divisors ×ˢ a.divisors) (fun w : ℕ × ℕ => if w.1*w.2 < T+1 then moebius (w.1*w.2) else 0), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hvpos := Nat.pos_of_mem_divisors hv
  have hco := (hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hv)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hu)
  have hcut : v*u < T+1 ↔ u < T/v+1 := by
    simpa only [Nat.lt_succ_iff, mul_comm v u] using (Nat.le_div_iff_mul_le hvpos).symm
  simp [hcut, isMultiplicative_moebius.map_mul_of_coprime hco, mul_ite]

/-- A surviving clipped sum forces a divisor of the other component into
the short interval just below the cutoff. The free component may be squareful. -/
theorem clipMu_gap_zero {T b a : ℕ} (hc : b.Coprime a) (ha : 1 < a)
    (hgap : ∀ v ∈ b.divisors, v ≤ T → v*a ≤ T) : clipMu (T+1) (b*a) = 0 := by
  rw [clipMu_fibers hc]
  apply Finset.sum_eq_zero
  intro v hv
  have hvpos := Nat.pos_of_mem_divisors hv
  have htotal : (∑ u ∈ a.divisors, moebius u) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega)]
  by_cases h : v ≤ T
  · have hle : a ≤ T/v := (Nat.le_div_iff_mul_le hvpos).mpr (by simpa [mul_comm] using hgap v hv h)
    have hfull : clipMu (T/v+1) a = ∑ u ∈ a.divisors, moebius u := by
      apply Finset.sum_congr rfl
      intro u hu
      have hu' := (Nat.le_of_dvd (by omega : 0 < a) (Nat.dvd_of_mem_divisors hu)).trans hle
      simp [show u < T/v+1 by omega]
    rw [hfull, htotal, mul_zero]
  · have hz : T/v = 0 := Nat.div_eq_of_lt (by omega)
    have hempty : clipMu (0+1) a = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hu' := Nat.pos_of_mem_divisors hu
      simp [show ¬u < 0+1 by omega]
    rw [hz, hempty, mul_zero]

/-- A sub-cutoff prime in a component with complete divisor fibers cancels
both parts of the original signed half-cut weight. -/
theorem halfTail_gap_zero {z T a b : ℕ} (ha : 1 < a) (hb : 0 < b)
    (hc : b.Coprime a) (hz : a.minFac < z)
    (hgap : ∀ v ∈ b.divisors, v ≤ T → v*a ≤ T) : halfTail z T (b*a) = 0 := by
  have hdiv (m : ℕ) : smallCore z m ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans m.prod_primeFactors_dvd
  have hpos (m : ℕ) : 0 < smallCore z m := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hne : smallCore z a ≠ 1 := fun h => (not_le_of_gt hz) ((smallCore_eq_one_iff ha).mp h)
  have hca : 1 < smallCore z a := by have := hpos a; omega
  have hfac : smallCore z (b*a) = smallCore z b * smallCore z a := by
    unfold smallCore
    rw [hc.primeFactors_mul, Finset.filter_union, Finset.prod_union]
    exact hc.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsmall : clipMu (T+1) (smallCore z (b*a)) = 0 := by
    rw [hfac]
    apply clipMu_gap_zero ((hc.coprime_dvd_left (hdiv b)).coprime_dvd_right (hdiv a)) hca
    intro v hv hvT
    have hvb : v ∈ b.divisors := Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors hv).trans (hdiv b), hb.ne'⟩
    exact (Nat.mul_le_mul_left v (Nat.le_of_dvd (by omega) (hdiv a))).trans (hgap v hvb hvT)
  have hmz : (b*a).minFac < z := lt_of_le_of_lt
    (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : a ≠ 1)).two_le
      ((Nat.minFac_dvd a).trans (dvd_mul_left a b))) hz
  simp [halfTail, halfApprox, clipMu_gap_zero hc ha hgap, hsmall,
    signAt, primeHit, compHit, not_le_of_gt hmz]

/-- Complementary intermediate pairs cannot both be short on a quartic.
The resulting complete half-cut weight has three possible nonnegative values. -/
theorem quartic_middle_sign {T p q u v : ℕ} (h : T*T < p*q*(u*v)) :
    (2 - (if p*v ≤ T then (1:ℤ) else 0) -
      2*(if q*u ≤ T then 1 else 0)) ∈ ({0,1,2} : Finset ℤ) := by
  have hex : ¬ (p*v ≤ T ∧ q*u ≤ T) := by
    rintro ⟨hp,hq⟩
    have hm := Nat.mul_le_mul hp hq
    have he : p*v*(q*u) = p*q*(u*v) := by ring
    omega
  split_ifs <;> simp_all

theorem quartic_rectangle_cost :
    (625 : ℝ)*(5/3295)*(5/3335)*(19/150) < 181/1000000 := by norm_num

theorem clipMu_prime_step {p x : ℕ} (hp : p.Prime) (hc : p.Coprime x) (T : ℕ) :
    clipMu (T+1) (p*x) = clipMu (T+1) x - clipMu (T/p+1) x := by
  rw [clipMu_fibers hc, hp.sum_divisors]
  simp [moebius_apply_prime hp]
  ring

/-- On a smooth squarefree cofactor the original weight descends to
two truncated divisor sums of the smaller integer x. The core and sign
hypotheses make the algebraic statement usable on other ranges too. -/
theorem halfTail_two_clips {z T p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime (q*x)) (hcq : q.Coprime x) (hx : 1 < x) (hxT : x ≤ T)
    (hpair : T < p*q) (hcore : smallCore z (p*(q*x)) = p*x)
    (hs : signAt z (p*(q*x)) = 0) :
    halfTail z T (p*(q*x)) = clipMu (T/p+1) x + 2*clipMu (T/q+1) x := by
  have hfull : clipMu (T+1) x = 0 := by
    have hh : ∀ v ∈ (1:ℕ).divisors, v ≤ T → v*x ≤ T := by simpa using (fun _ : 1 ≤ T => hxT)
    simpa using clipMu_gap_zero (Nat.coprime_one_left x) hx hh
  have hzero : clipMu 1 x = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hu' := Nat.pos_of_mem_divisors hu
    simp [show ¬u < 1 by omega]
  rw [halfTail, halfApprox, hs, hcore, clipMu_prime_step hp hc,
    clipMu_prime_step hq hcq, clipMu_prime_step hq hcq,
    clipMu_prime_step hp (hc.coprime_dvd_right (dvd_mul_left x q)),
    Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hpair, hfull]
  simp only [zero_add, hzero]
  ring

theorem quintic_rectangle_cost :
    (28/10 : ℝ)*(5/3295)*(5/3335)*(65/90)^2/(9/100) < 37/1000000 := by norm_num

end GoldbachBridge.RoughReflection
