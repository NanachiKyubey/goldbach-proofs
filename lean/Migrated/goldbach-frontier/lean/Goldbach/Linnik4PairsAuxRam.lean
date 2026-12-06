import Goldbach.Linnik4Defs
import Goldbach.GeneralModel

/-!
# Module 4P · Ramanujan sums and the class-restricted singular sums

* `sing_coprime`: `Σ_{d ≤ R, (d, n) = 1} w_d / φ(d) = sing R n` (the main term of the
  correlations `Σ_{k ≡ x (3)} Λ(k) g_R(k + h)`, through prime class sums at modulus `3d`);
* `sing_three`: `sing Q (3a) = T Q a + T (Q/3) a / 2`, `T Q a = Σ_{q ≤ Q, 3 ∤ q} (μ/φ)² c_q(a)`;
* `S3_eq`: the class-restricted quadratic form `Σ_{3 ∤ d₁ d₂} w w gterm = T R a + (5/4) T (R/3) a`
  (restricted (K1) identity).
-/

namespace Goldbach

open Finset ArithmeticFunction
open scoped Classical

noncomputable section

namespace Linnik4Pairs

open ModelCount

/-- `n ↦ n · [n ∣ a]`. -/
def dvdId (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∣ a then (n : ℝ) else 0, by simp⟩

lemma dvdId_apply (a n : ℕ) : dvdId a n = if n ∣ a then (n : ℝ) else 0 := rfl

lemma dvdId_mult (a : ℕ) : (dvdId a).IsMultiplicative := by
  refine ⟨by simp [dvdId_apply], fun {m n} hmn => ?_⟩
  simp only [dvdId_apply]
  by_cases hm : m ∣ a <;> by_cases hn : n ∣ a
  · rw [if_pos (hmn.mul_dvd_of_dvd_of_dvd hm hn), if_pos hm, if_pos hn]; push_cast; ring
  · rw [if_neg (fun h => hn ((dvd_mul_left n m).trans h)), if_neg hn]; simp
  · rw [if_neg (fun h => hm ((dvd_mul_right m n).trans h)), if_neg hm]; simp
  · rw [if_neg (fun h => hm ((dvd_mul_right m n).trans h)), if_neg hm]; simp

lemma ram_eq (q a : ℕ) :
    ram q a = (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId a) q := by
  rw [mul_apply]
  rfl

lemma ram_mult (a : ℕ) :
    (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId a).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (dvdId_mult a)

lemma ram_mul {m n : ℕ} (a : ℕ) (h : m.Coprime n) : ram (m * n) a = ram m a * ram n a := by
  simp only [ram_eq]
  exact (ram_mult a).map_mul_of_coprime h

lemma ram_one (a : ℕ) : ram 1 a = 1 := by
  rw [ram_eq]; exact (ram_mult a).map_one

lemma ram_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ram p a = (if p ∣ a then (p : ℝ) else 0) - 1 := by
  unfold ram
  rw [Nat.sum_divisorsAntidiagonal (fun i j => ((moebius i : ℤ) : ℝ) *
    (if j ∣ a then (j : ℝ) else 0)), hp.divisors, sum_pair (Ne.symm hp.ne_one)]
  simp [moebius_apply_prime hp, Nat.div_self hp.pos]
  ring

lemma ram_coprime_three {q : ℕ} (hq : q.Coprime 3) (a : ℕ) : ram q (3 * a) = ram q a := by
  unfold ram
  refine sum_congr rfl fun x hx => ?_
  have hx2 : x.2 ∣ q := ⟨x.1, by rw [mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩
  have hc : x.2.Coprime 3 := Nat.Coprime.coprime_dvd_left hx2 hq
  simp only [Nat.Coprime.dvd_mul_left hc]

lemma not_three_coprime {q : ℕ} (h : ¬ 3 ∣ q) : q.Coprime 3 :=
  ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).symm

lemma ram_three_mul {q : ℕ} (h : ¬ 3 ∣ q) (a : ℕ) : ram (3 * q) (3 * a) = 2 * ram q a := by
  rw [ram_mul _ (not_three_coprime h).symm, ram_prime Nat.prime_three,
    if_pos (dvd_mul_right 3 a), ram_coprime_three (not_three_coprime h)]
  norm_num

lemma moebius_three_mul {q : ℕ} (h : ¬ 3 ∣ q) :
    ((moebius (3 * q) : ℤ) : ℝ) = -((moebius q : ℤ) : ℝ) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (not_three_coprime h).symm,
    moebius_apply_prime Nat.prime_three]
  push_cast; ring

lemma totient_three_mul {q : ℕ} (h : ¬ 3 ∣ q) :
    ((Nat.totient (3 * q) : ℕ) : ℝ) = 2 * (Nat.totient q : ℝ) := by
  rw [Nat.totient_mul (not_three_coprime h).symm, Nat.totient_prime Nat.prime_three]
  push_cast; ring

lemma moebius_three_mul_of_dvd {q : ℕ} (h : 3 ∣ q) : moebius (3 * q) = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  rw [Nat.squarefree_mul_iff]
  rintro ⟨hc, -, -⟩
  exact Nat.prime_three.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)

/-- `T Q a = Σ_{q ≤ Q, 3 ∤ q} (μ(q)/φ(q))² c_q(a)`. -/
def T3 (Q a : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 Q).filter (fun q => ¬ 3 ∣ q),
    (((moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q a

lemma three_mul_image (Q : ℕ) :
    (Icc 1 Q).filter (fun q => 3 ∣ q) = (Icc 1 (Q / 3)).image (fun q => 3 * q) := by
  ext q
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, dvd_mul_right 3 k⟩

/-- `sing Q (3a) = T Q a + T (Q/3) a / 2`. -/
theorem sing_three (Q a : ℕ) : sing Q (3 * a) = T3 Q a + T3 (Q / 3) a / 2 := by
  rw [sing_eq, ← sum_filter_add_sum_filter_not (Icc 1 Q) (fun q => 3 ∣ q), add_comm]
  congr 1
  · refine sum_congr rfl fun q hq => ?_
    rw [ram_coprime_three (not_three_coprime (mem_filter.mp hq).2)]
  · rw [three_mul_image, sum_image (fun x _ y _ hxy => by omega), T3, sum_div,
      ← sum_filter_add_sum_filter_not (Icc 1 (Q / 3)) (fun q => 3 ∣ q)]
    have h0 : ∑ q ∈ (Icc 1 (Q / 3)).filter (fun q => 3 ∣ q),
        (((moebius (3 * q) : ℤ) : ℝ) / (Nat.totient (3 * q) : ℝ)) ^ 2 * ram (3 * q) (3 * a) = 0 :=
      sum_eq_zero fun q hq => by
        rw [moebius_three_mul_of_dvd (mem_filter.mp hq).2]; simp
    rw [h0, zero_add]
    refine sum_congr rfl fun q hq => ?_
    have h3 := (mem_filter.mp hq).2
    rw [moebius_three_mul h3, totient_three_mul h3, ram_three_mul h3]
    have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hφ : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
    field_simp

/-! ## Restricted quadratic form -/

def D3 (R : ℕ) : Finset ℕ := (Icc 1 R).filter (fun d => ¬ 3 ∣ d)

def S3 (R a : ℕ) : ℝ :=
  ∑ d1 ∈ D3 R, ∑ d2 ∈ D3 R, modelWeight R d1 * modelWeight R d2 * gterm d1 d2 a

/-- `sing_eq` for the quadratic form over an arbitrary set of indices in `[1, R]`. -/
lemma quad_eq (R a : ℕ) (D : Finset ℕ) (hD : D ⊆ Icc 1 R) :
    ∑ d1 ∈ D, ∑ d2 ∈ D, modelWeight R d1 * modelWeight R d2 * gterm d1 d2 a =
      ∑ q ∈ Icc 1 R, (∑ d ∈ D.filter (fun d => q ∣ d), modelWeight R d / (d : ℝ)) ^ 2 *
        ram q a := by
  have h1 : ∀ d1 ∈ D, ∀ d2 ∈ D,
      modelWeight R d1 * modelWeight R d2 * gterm d1 d2 a
        = ∑ q ∈ Icc 1 R, (if q ∣ d1 then modelWeight R d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight R d2 / (d2 : ℝ) else 0) * ram q a := by
    intro d1 hd1 d2 hd2
    have hd1' := mem_Icc.mp (hD hd1)
    have hg : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1'.1
    have hdiv : (Nat.gcd d1 d2).divisors = (Icc 1 R).filter (fun q => q ∣ d1 ∧ q ∣ d2) := by
      ext q
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hq1 hd1'.1, (Nat.le_of_dvd hd1'.1 hq1).trans hd1'.2⟩,
          hq1, hq2⟩
      · rintro ⟨_, hq1, hq2⟩
        exact ⟨⟨hq1, hq2⟩, hg.ne'⟩
    unfold gterm
    rw [← sum_ram_divisors a _ hg, hdiv, sum_filter, sum_div, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq1 : q ∣ d1
    · by_cases hq2 : q ∣ d2
      · rw [if_pos ⟨hq1, hq2⟩, if_pos hq1, if_pos hq2]; ring
      · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq2 h.2), if_neg hq2]; ring
    · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq1 h.1), if_neg hq1]; ring
  refine (sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => h1 d1 hd1 d2 hd2).trans ?_
  rw [sum_congr rfl fun d1 _ => sum_comm, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_filter, pow_two, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun d1 _ => ?_
  rw [sum_mul]

/-- Restricted (K1): `Σ_{d ≤ R, q ∣ d, 3 ∤ d} w_d / d = (μ(q)/φ(q)) (1 + [3q ≤ R]/2)`. -/
lemma k1_three (R q : ℕ) (hq : q ∈ Icc 1 R) :
    ∑ d ∈ (D3 R).filter (fun d => q ∣ d), modelWeight R d / (d : ℝ) =
      if 3 ∣ q then 0 else ((moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        (1 + if 3 * q ≤ R then 1 / 2 else 0) := by
  by_cases h3 : 3 ∣ q
  · rw [if_pos h3]
    refine sum_eq_zero fun d hd => ?_
    simp only [D3, mem_filter] at hd
    exact absurd (h3.trans hd.2) hd.1.2
  rw [if_neg h3]
  have hset : (D3 R).filter (fun d => q ∣ d) =
      ((Icc 1 R).filter (fun d => q ∣ d)).filter (fun d => ¬ 3 ∣ d) := by
    ext d; simp only [D3, mem_filter]; tauto
  have hset3 : ((Icc 1 R).filter (fun d => q ∣ d)).filter (fun d => 3 ∣ d) =
      (Icc 1 R).filter (fun d => 3 * q ∣ d) := by
    ext d
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hd, hqd⟩, h3d⟩
      exact ⟨hd, (not_three_coprime h3).symm.mul_dvd_of_dvd_of_dvd h3d hqd⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, (dvd_mul_left q 3).trans h⟩, (dvd_mul_right 3 q).trans h⟩
  have hsplit := sum_filter_add_sum_filter_not ((Icc 1 R).filter (fun d => q ∣ d))
    (fun d => 3 ∣ d) (fun d => modelWeight R d / (d : ℝ))
  rw [hset3, weight_key R q hq] at hsplit
  rw [hset]
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hφ : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  by_cases h3R : 3 * q ≤ R
  · rw [weight_key R (3 * q) (mem_Icc.mpr ⟨by omega, h3R⟩), moebius_three_mul h3,
      totient_three_mul h3] at hsplit
    rw [if_pos h3R]
    field_simp at hsplit ⊢
    linarith
  · have hE : (Icc 1 R).filter (fun d => 3 * q ∣ d) = ∅ := by
      refine filter_eq_empty_iff.mpr fun d hd hdv => h3R ?_
      exact (Nat.le_of_dvd (mem_Icc.mp hd).1 hdv).trans (mem_Icc.mp hd).2
    rw [hE, sum_empty, zero_add] at hsplit
    rw [if_neg h3R, hsplit]
    ring

theorem S3_eq (R a : ℕ) : S3 R a = T3 R a + 5 / 4 * T3 (R / 3) a := by
  unfold S3
  rw [quad_eq R a (D3 R) (filter_subset _ _)]
  rw [sum_congr rfl fun q hq => by rw [k1_three R q hq]]
  have hsub : (Icc 1 (R / 3)).filter (fun q => ¬ 3 ∣ q) =
      (Icc 1 R).filter (fun q => ¬ 3 ∣ q ∧ 3 * q ≤ R) := by
    ext q; simp only [mem_filter, mem_Icc]; omega
  rw [T3, T3, hsub, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases h3 : 3 ∣ q
  · simp [h3]
  · by_cases hR : 3 * q ≤ R
    · simp only [h3, hR, if_true, if_false, not_false_eq_true, and_self]
      ring
    · simp only [h3, hR, if_true, if_false, not_false_eq_true, and_false]
      ring

/-! ## The coprime sum of the weights -/

/-- `n ↦ 1/φ(n)`. -/
def invPhi : ArithmeticFunction ℝ := ⟨fun n => ((Nat.totient n : ℝ))⁻¹, by simp⟩

lemma invPhi_mult : invPhi.IsMultiplicative := by
  refine ⟨by simp [invPhi], fun {m n} hmn => ?_⟩
  simp only [invPhi, coe_mk, Nat.totient_mul hmn]
  push_cast
  rw [mul_inv]

/-- `d ↦ [(d, n) = 1] d/φ(d)`. -/
def copRatio (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime n then (d : ℝ) / (Nat.totient d : ℝ) else 0, by simp⟩

lemma copRatio_mult (n : ℕ) : (copRatio n).IsMultiplicative := by
  refine ⟨by simp [copRatio], fun {m k} hmk => ?_⟩
  simp only [copRatio, coe_mk]
  rw [Nat.totient_mul hmk]
  by_cases hm : m.Coprime n <;> by_cases hk : k.Coprime n
  · rw [if_pos (Nat.Coprime.mul_left hm hk), if_pos hm, if_pos hk]; push_cast; rw [mul_div_mul_comm]
  · rw [if_neg (fun h => hk (Nat.coprime_mul_iff_left.mp h).2), if_neg hk, mul_zero]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]

/-- `F(q) = μ(q) c_q(n) / φ(q)`. -/
def ramTerm (n : ℕ) : ArithmeticFunction ℝ :=
  ((((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).pmul
    (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId n)).pmul invPhi)

lemma ramTerm_apply (n q : ℕ) :
    ramTerm n q = ((moebius q : ℤ) : ℝ) * ram q n / (Nat.totient q : ℝ) := by
  change ((moebius q : ℤ) : ℝ) * ((((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
    dvdId n) q) * ((Nat.totient q : ℝ))⁻¹ = _
  rw [← ram_eq, div_eq_mul_inv]

lemma ramTerm_mult (n : ℕ) : (ramTerm n).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul (ram_mult n)).pmul invPhi_mult

/-- `Σ_{q ∣ d} μ(q) c_q(n) / φ(q) = [(d, n) = 1] d / φ(d)`. -/
lemma divisor_ram_sum (n d : ℕ) (hd : d ≠ 0) :
    ∑ q ∈ d.divisors, ((moebius q : ℤ) : ℝ) * ram q n / (Nat.totient q : ℝ) =
      if d.Coprime n then (d : ℝ) / (Nat.totient d : ℝ) else 0 := by
  have key : ramTerm n * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = copRatio n := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((ramTerm_mult n).mul isMultiplicative_zeta.natCast) _ (copRatio_mult n)).mpr ?_
    intro p i hp
    rcases i with _ | k
    · rw [pow_zero, ((ramTerm_mult n).mul isMultiplicative_zeta.natCast).map_one,
        (copRatio_mult n).map_one]
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ',
      sum_eq_zero (fun j _ => by
        rw [ramTerm_apply, show j + 1 + 1 = j + 2 by ring, moebius_apply_prime_pow hp (by omega),
          if_neg (by omega)]
        simp)]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    simp only [zero_add, pow_one, pow_zero, ramTerm_apply, ram_one, ram_prime hp,
      moebius_apply_prime hp, Nat.totient_prime hp, Nat.totient_one, copRatio, coe_mk,
      Nat.coprime_pow_left_iff (Nat.succ_pos k), Nat.Prime.coprime_iff_not_dvd hp,
      Nat.totient_prime_pow_succ hp, moebius_apply_one]
    have hcs : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    push_cast
    simp only [hcs]
    by_cases hpn : p ∣ n
    · simp only [hpn, if_true, not_true_eq_false, if_false]
      field_simp
      ring
    · simp only [hpn, if_false, not_false_eq_true, if_true]
      have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp
      ring
  have h := congrArg (fun F : ArithmeticFunction ℝ => F d) key
  simp only [coe_mul_zeta_apply, ramTerm_apply] at h
  rw [h]
  rfl

/-- `Σ_{d ≤ R, (d, n) = 1} w_d / φ(d) = sing R n`. -/
theorem sing_coprime (R n : ℕ) :
    sing R n = ∑ d ∈ Icc 1 R,
      if d.Coprime n then modelWeight R d / (Nat.totient d : ℝ) else 0 := by
  rw [sing_eq]
  have h1 : ∀ q ∈ Icc 1 R,
      (((moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n =
        ∑ d ∈ Icc 1 R, if q ∣ d then modelWeight R d / (d : ℝ) *
          (((moebius q : ℤ) : ℝ) * ram q n / (Nat.totient q : ℝ)) else 0 := by
    intro q hq
    rw [← sum_filter, ← sum_mul, weight_key R q hq]
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  have hset : (Icc 1 R).filter (fun q => q ∣ d) = d.divisors := by
    ext q
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hd0.ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hd0, (Nat.le_of_dvd hd0 h).trans (mem_Icc.mp hd).2⟩, h⟩
  rw [hset, ← mul_sum, divisor_ram_sum n d hd0.ne']
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  by_cases hc : d.Coprime n
  · rw [if_pos hc, if_pos hc]; field_simp
  · rw [if_neg hc, if_neg hc, mul_zero]

end Linnik4Pairs
end
end Goldbach
