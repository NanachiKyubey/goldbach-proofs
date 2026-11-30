import Mathlib
import Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33

/-! The standard divisor-count estimate follows the verified proof in
FixedModulusZeroClassSquare and its source, Eric Naslund, GradedNear/BurgessReduction.lean. -/

namespace QuarticEqualGapDivisors

noncomputable section

private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


lemma int_card (z : ℤ) : z.divisors.card = 2*z.natAbs.divisors.card := by
  unfold Int.divisors
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map, two_mul]

end
end QuarticEqualGapDivisors

/-! A divisor bound for the number of integer representations by two squares.
The bound uses only Gaussian unique factorization and the fact that a rational
prime has at most two Gaussian prime factors counted with multiplicity. -/

open Finset UniqueFactorizationMonoid

namespace GoldbachGaussianNorm

noncomputable section

local instance : StrongNormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

private def subfactors {α : Type*} [DecidableEq α] (s : Multiset α) : Finset (Multiset α) :=
  s.powerset.toFinset

private theorem mem_subfactors {α : Type*} [DecidableEq α] {a s : Multiset α} :
    a ∈ subfactors s ↔ a ≤ s := by
  simp [subfactors, Multiset.mem_powerset]

private theorem subfactors_add_card_le {α : Type*} [DecidableEq α] (s t : Multiset α) :
    (subfactors (s + t)).card ≤ (subfactors s).card * (subfactors t).card := by
  rw [← card_product]
  let split (u : Multiset α) := (u ∩ s, u - s)
  apply card_le_card_of_injOn split
  · intro u hu
    exact mem_product.mpr ⟨mem_subfactors.mpr Multiset.inter_le_right,
      mem_subfactors.mpr (Multiset.sub_le_iff_le_add'.mpr (mem_subfactors.mp hu))⟩
  · intro u _ v _ h
    simpa only [split, Multiset.sub_add_inter] using
      congrArg (fun w : Multiset α × Multiset α => w.2 + w.1) h

private theorem subfactors_single_card_le {α : Type*} [DecidableEq α] (x : α) (k : ℕ) :
    (subfactors (k • ({x} : Multiset α))).card ≤ k + 1 := by
  rw [← card_range (n := k + 1)]
  apply card_le_card_of_injOn Multiset.card
  · intro u hu
    have hcard := Multiset.card_le_card (mem_subfactors.mp hu)
    apply mem_range.mpr
    simpa using Nat.lt_succ_of_le hcard
  · intro u hu v hv h
    have support (w : Multiset α) (hw : w ∈ subfactors (k • ({x} : Multiset α))) :
        ∀ y ∈ w, x = y := by
      intro y hy
      have hh := Multiset.mem_of_le (mem_subfactors.mp hw) hy
      simpa [eq_comm] using (Multiset.mem_nsmul.mp hh).2
    ext y
    by_cases he : y = x
    · subst y
      rw [Multiset.count_eq_card.mpr (support u hu), Multiset.count_eq_card.mpr (support v hv), h]
    · rw [Multiset.count_eq_zero_of_notMem (fun hy => he (support u hu y hy).symm),
        Multiset.count_eq_zero_of_notMem (fun hy => he (support v hv y hy).symm)]

private theorem subfactors_nsmul_card_le {α : Type*} [DecidableEq α] (k : ℕ) (s : Multiset α) :
    (subfactors (k • s)).card ≤ (k + 1) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [subfactors]
  | cons a s ih =>
    rw [← Multiset.singleton_add, nsmul_add, Multiset.card_add, Multiset.card_singleton,
      Nat.add_comm 1, pow_succ']
    exact (subfactors_add_card_le _ _).trans
      (Nat.mul_le_mul (subfactors_single_card_le a k) ih)

private def natNorm : GaussianInt →* ℕ where
  toFun := fun z => z.norm.natAbs
  map_one' := by simp
  map_mul' := by
    intro a b
    simp [Int.natAbs_mul]

private theorem natNorm_natCast (p : ℕ) : natNorm (p : GaussianInt) = p^2 := by
  simp [natNorm, Int.natAbs_mul, pow_two]

private theorem natNorm_unit (u : GaussianIntˣ) : natNorm (u : GaussianInt) = 1 :=
  Zsqrtd.norm_eq_one_iff.mpr u.isUnit

private theorem prime_norm_factor_count (p : ℕ) (hp : Nat.Prime p) :
    (normalizedFactors (p : GaussianInt)).card ≤ 2 := by
  let S := normalizedFactors (p : GaussianInt)
  have hp' : (p : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hprod : (S.map natNorm).prod = p^2 := by
    obtain ⟨u, hu⟩ := prod_normalizedFactors hp'
    have h := congrArg natNorm hu
    simpa only [map_mul, natNorm_unit, mul_one, natNorm_natCast, map_multiset_prod, S] using h
  have hlarge (z : ℕ) (hz : z ∈ S.map natNorm) : p ≤ z := by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
    have hdiv : natNorm r ∣ p^2 := by
      rw [← natNorm_natCast]
      exact map_dvd natNorm (dvd_of_mem_normalizedFactors hr)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    have h0 : j ≠ 0 := by
      intro hj0
      subst j
      exact (prime_of_normalized_factor r hr).irreducible.not_isUnit
        (Zsqrtd.norm_eq_one_iff.mp (by simpa [natNorm] using hj))
    rw [hj]
    simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ j by omega))
  have hle := Multiset.pow_card_le_prod hlarge
  rw [Multiset.card_map, hprod] at hle
  by_contra! hh
  exact (not_lt_of_ge hle) (Nat.pow_lt_pow_right hp.one_lt hh)

private theorem prime_pow_factor_card (p k : ℕ) (hp : Nat.Prime p) :
    (subfactors (normalizedFactors ((p : GaussianInt)^k))).card ≤ (k + 1)^2 := by
  rw [normalizedFactors_pow]
  exact (subfactors_nsmul_card_le _ _).trans
    (Nat.pow_le_pow_right (by omega) (prime_norm_factor_count p hp))

private theorem prod_factors_card (a : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (subfactors (normalizedFactors (∏ p ∈ s, (p : GaussianInt)^(a p)))).card ≤
      (∏ p ∈ s, (a p + 1))^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subfactors]
  | insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hsp (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hleft : (p : GaussianInt)^(a p) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero)
    have hright : (∏ q ∈ s, (q : GaussianInt)^(a q)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hsp q hq).ne_zero))
    rw [prod_insert hp, prod_insert hp, normalizedFactors_mul hleft hright, mul_pow]
    exact (subfactors_add_card_le _ _).trans
      (Nat.mul_le_mul (prime_pow_factor_card p (a p) hprime) (ih hsp))

private theorem int_cast_factors_card (n : ℕ) (hn : n ≠ 0) :
    (subfactors (normalizedFactors (n : GaussianInt))).card ≤ n.divisors.card^2 := by
  have hl : (n : GaussianInt) = ∏ p ∈ n.primeFactors, (p : GaussianInt)^(n.factorization p) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : GaussianInt)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [hl, Nat.card_divisors hn]
  exact prod_factors_card n.factorization n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

private def unitBox : Finset GaussianInt :=
  (Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1).image (fun z => ⟨z.1, z.2⟩)

private theorem unitBox_card : unitBox.card ≤ 9 := by
  calc
    _ ≤ (Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1).card := card_image_le
    _ = _ := by norm_num [Int.card_Icc]

private theorem in_unitBox (z : GaussianInt) (hz : IsUnit z) : z ∈ unitBox := by
  have h := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) z).mpr hz
  have he : z.re^2 + z.im^2 = 1 := by
    rw [Zsqrtd.norm_def] at h
    nlinarith only [h]
  have interval (x : ℤ) (hx : x^2 ≤ 1) : x ∈ Icc (-1 : ℤ) 1 := by
    apply mem_Icc.mpr
    constructor
    · by_contra! hn
      have h := mul_nonneg (show 0 ≤ -x-2 by omega) (show 0 ≤ -x+2 by omega)
      nlinarith only [hx, h]
    · by_contra! hn
      have h := mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x+2 by omega)
      nlinarith only [hx, h]
  exact mem_image.mpr ⟨(z.re, z.im), mem_product.mpr
    ⟨interval _ (by nlinarith only [he, sq_nonneg z.im]),
      interval _ (by nlinarith only [he, sq_nonneg z.re])⟩, by cases z; rfl⟩

/-- A finite collection of ordered integer representations of n by two squares
has at most nine times the square of the ordinary divisor count. -/
theorem count_sums_of_two_squares (n : ℕ) (hn : n ≠ 0) (F : Finset (ℤ × ℤ))
    (hF : ∀ z ∈ F, z.1^2 + z.2^2 = (n : ℤ)) :
    F.card ≤ 9 * n.divisors.card^2 := by
  classical
  let f (z : ℤ × ℤ) : GaussianInt := ⟨z.1, z.2⟩
  let B := subfactors (normalizedFactors (n : GaussianInt))
  let expand (z : Multiset GaussianInt × GaussianInt) := z.1.prod * z.2
  have hn' : (n : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcard : F.card ≤ ((B ×ˢ unitBox).image expand).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      have he : (f z).norm = (n : ℤ) := by
        rw [← hF z hz, Zsqrtd.norm_def]
        dsimp [f]
        ring
      have h₀ : f z ≠ 0 := by
        intro hf
        rw [hf, Zsqrtd.norm_zero] at he
        exact hn (by exact_mod_cast he.symm)
      have hdiv : f z ∣ (n : GaussianInt) := by
        refine ⟨star (f z), ?_⟩
        rw [← Int.cast_natCast, ← he, Zsqrtd.norm_eq_mul_conj]
      obtain ⟨u, hu⟩ := prod_normalizedFactors h₀
      exact mem_image.mpr ⟨(normalizedFactors (f z), (u : GaussianInt)),
        mem_product.mpr ⟨mem_subfactors.mpr
          ((dvd_iff_normalizedFactors_le_normalizedFactors h₀ hn').mp hdiv),
            in_unitBox _ u.isUnit⟩, hu⟩
    · intro a _ b _ hh
      exact Prod.ext (congrArg Zsqrtd.re hh) (congrArg Zsqrtd.im hh)
  calc
    _ ≤ ((B ×ˢ unitBox).image expand).card := hcard
    _ ≤ (B ×ˢ unitBox).card := card_image_le
    _ = B.card * unitBox.card := card_product _ _
    _ ≤ n.divisors.card^2 * 9 := Nat.mul_le_mul (int_cast_factors_card n hn) unitBox_card
    _ = _ := Nat.mul_comm _ _

end

end GoldbachGaussianNorm

/-! An elementary three-moment fibre estimate for four positive indices.
The three signed contrasts of a four-tuple have a fixed sum of squares and
fixed product after the first three ordinary moments are fixed. -/

open Finset

namespace GoldbachHadamardFibres

noncomputable section

abbrev Tuple := Fin 4 → ℕ

def moment (d : ℕ) (x : Tuple) : ℤ := ∑ i, (x i : ℤ)^d

private def contrast (x : Tuple) : Fin 3 → ℤ :=
  ![(x 0 : ℤ)+x 1-x 2-x 3, (x 0 : ℤ)+x 2-x 1-x 3, (x 0 : ℤ)+x 3-x 1-x 2]

@[simp] private theorem contrast_zero (x : Tuple) :
    contrast x 0 = (x 0 : ℤ)+x 1-x 2-x 3 := rfl

@[simp] private theorem contrast_one (x : Tuple) :
    contrast x 1 = (x 0 : ℤ)+x 2-x 1-x 3 := rfl

@[simp] private theorem contrast_two (x : Tuple) :
    contrast x 2 = (x 0 : ℤ)+x 3-x 1-x 2 := rfl

private def squareSum (x : Tuple) : ℤ := ∑ i, (contrast x i)^2

private def product (x : Tuple) : ℤ := contrast x 0 * contrast x 1 * contrast x 2

private theorem square_identity (x : Tuple) :
    4*moment 2 x = moment 1 x^2 + squareSum x := by
  simp only [moment, squareSum, Fin.sum_univ_four, Fin.sum_univ_three, pow_one,
    contrast_zero, contrast_one, contrast_two]
  ring

private theorem cube_identity (x : Tuple) :
    16*moment 3 x = moment 1 x^3 + 3*moment 1 x*squareSum x + 6*product x := by
  simp only [moment, squareSum, product, Fin.sum_univ_four, Fin.sum_univ_three,
    pow_one, contrast_zero, contrast_one, contrast_two]
  ring

private theorem invariants {x y : Tuple} (h₁ : moment 1 x = moment 1 y)
    (h₂ : moment 2 x = moment 2 y) (h₃ : moment 3 x = moment 3 y) :
    squareSum x = squareSum y ∧ product x = product y := by
  have hx := square_identity x
  have hy := square_identity y
  rw [h₁,h₂] at hx
  have hq : squareSum x = squareSum y := by linarith only [hx,hy]
  have hx := cube_identity x
  have hy := cube_identity y
  rw [h₁,h₃,hq] at hx
  exact ⟨hq, by linarith only [hx,hy]⟩

private theorem eq_of_contrasts {x y : Tuple} (h₁ : moment 1 x = moment 1 y)
    (hC : contrast x = contrast y) : x = y := by
  have h₀ := congrFun hC 0
  have h₁' := congrFun hC 1
  have h₂ := congrFun hC 2
  simp only [contrast_zero, contrast_one, contrast_two] at h₀ h₁' h₂
  simp only [moment, Fin.sum_univ_four, pow_one] at h₁
  have he₀ : x 0 = y 0 := by omega
  have he₁ : x 1 = y 1 := by omega
  have he₂ : x 2 = y 2 := by omega
  have he₃ : x 3 = y 3 := by omega
  funext i
  fin_cases i <;> first | exact he₀ | exact he₁ | exact he₂ | exact he₃

private theorem nonzero_product_count (F : Finset Tuple) (s K : ℤ) (hK : K ≠ 0)
    (hF : ∀ x ∈ F, moment 1 x = s ∧ product x = K) :
    F.card ≤ K.divisors.card^2 := by
  rw [pow_two, ← card_product]
  let enc (x : Tuple) := (contrast x 0, contrast x 1)
  apply card_le_card_of_injOn enc
  · intro x hx
    have h := (hF x hx).2
    unfold product at h
    refine mem_product.mpr ⟨Int.mem_divisors.mpr ⟨?_, hK⟩, Int.mem_divisors.mpr ⟨?_, hK⟩⟩
    · refine ⟨contrast x 1 * contrast x 2, ?_⟩
      change K = contrast x 0 * _
      rw [← h]
      ring
    · refine ⟨contrast x 0 * contrast x 2, ?_⟩
      change K = contrast x 1 * _
      rw [← h]
      ring
  · intro x hx y hy h
    have h0 : contrast x 0 = contrast y 0 := congrArg Prod.fst h
    have h1 : contrast x 1 = contrast y 1 := congrArg Prod.snd h
    have hxK := (hF x hx).2
    have hyK := (hF y hy).2
    unfold product at hxK hyK
    rw [h0,h1] at hxK
    have hn : contrast y 0 * contrast y 1 ≠ 0 := by intro hz; rw [hz,zero_mul] at hyK; exact hK hyK.symm
    have h2 := mul_left_cancel₀ hn (hxK.trans hyK.symm)
    apply eq_of_contrasts ((hF x hx).1.trans (hF y hy).1.symm)
    funext i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2

private theorem square_rotate (x : Tuple) (i : Fin 3) :
    squareSum x = (contrast x i)^2 + (contrast x (i+1))^2 + (contrast x (i+2))^2 := by
  have h := Equiv.sum_comp (Equiv.addLeft i) (fun j => (contrast x j)^2)
  simpa [squareSum, Fin.sum_univ_three] using h.symm

private theorem zero_product_count (F : Finset Tuple) (s Q : ℤ)
    (hQ : 0 < Q) (hF : ∀ x ∈ F, moment 1 x = s ∧ squareSum x = Q ∧ product x = 0) :
    F.card ≤ 27*Q.natAbs.divisors.card^2 := by
  classical
  let V (i : Fin 3) := F.filter (fun x => contrast x i = 0)
  have hcover : F ⊆ (univ : Finset (Fin 3)).biUnion V := by
    intro x hx
    have h := (hF x hx).2.2
    simp only [product, mul_eq_zero] at h
    rcases h with (h | h) | h
    · exact mem_biUnion.mpr ⟨0,mem_univ _,mem_filter.mpr ⟨hx,h⟩⟩
    · exact mem_biUnion.mpr ⟨1,mem_univ _,mem_filter.mpr ⟨hx,h⟩⟩
    · exact mem_biUnion.mpr ⟨2,mem_univ _,mem_filter.mpr ⟨hx,h⟩⟩
  have hV (i : Fin 3) : (V i).card ≤ 9 * Q.natAbs.divisors.card^2 := by
    let enc (x : Tuple) := (contrast x (i+1), contrast x (i+2))
    have hi : Set.InjOn enc (V i : Set Tuple) := by
      intro x hx y hy h
      obtain ⟨hx,h0⟩ := mem_filter.mp hx
      obtain ⟨hy,h0'⟩ := mem_filter.mp hy
      have h₀ := h0.trans h0'.symm
      have h₁ : contrast x (i+1) = contrast y (i+1) := congrArg Prod.fst h
      have h₂ : contrast x (i+2) = contrast y (i+2) := congrArg Prod.snd h
      apply eq_of_contrasts ((hF x hx).1.trans (hF y hy).1.symm)
      funext j
      fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂
    rw [← card_image_of_injOn hi]
    apply GoldbachGaussianNorm.count_sums_of_two_squares _ (Int.natAbs_ne_zero.mpr hQ.ne')
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx, h₀⟩ := mem_filter.mp hx
    have hq := square_rotate x i
    rw [(hF x hx).2.1,h₀] at hq
    simpa [enc, Int.natAbs_of_nonneg hQ.le] using hq.symm
  calc
    _ ≤ ((univ : Finset (Fin 3)).biUnion V).card := card_le_card hcover
    _ ≤ ∑ i : Fin 3, (V i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 3, 9 * Q.natAbs.divisors.card^2 := sum_le_sum (fun i _ => hV i)
    _ = _ := by simp [← mul_assoc]

private theorem zero_norm_count (F : Finset Tuple) (s : ℤ)
    (hF : ∀ x ∈ F, moment 1 x = s ∧ squareSum x = 0) :
    F.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  apply eq_of_contrasts ((hF x hx).1.trans (hF y hy).1.symm)
  have equalZero (z : Tuple) (hz : z ∈ F) (i : Fin 3) : contrast z i = 0 := by
    have h := square_rotate z i
    rw [(hF z hz).2] at h
    have h' : (contrast z i)^2 = 0 := by
      nlinarith only [h,sq_nonneg (contrast z i),sq_nonneg (contrast z (i+1)),
        sq_nonneg (contrast z (i+2))]
    rw [pow_two, mul_eq_zero] at h'
    exact h'.elim id id
  funext i
  exact (equalZero x hx i).trans (equalZero y hy i).symm

private theorem contrast_bound (x : Tuple) (M : ℕ) (hx : ∀ i, x i ≤ M) (i : Fin 3) :
    |contrast x i| ≤ 2*(M : ℤ) := by
  have hz (j : Fin 4) : (0 : ℤ) ≤ x j := by positivity
  have hm (j : Fin 4) : (x j : ℤ) ≤ M := by exact_mod_cast hx j
  fin_cases i
  all_goals
    first
    | change |contrast x 0| ≤ 2*(M : ℤ)
    | change |contrast x 1| ≤ 2*(M : ℤ)
    | change |contrast x 2| ≤ 2*(M : ℤ)
  all_goals
    apply abs_le.mpr
    simp only [contrast_zero, contrast_one, contrast_two]
    constructor <;> linarith only [hz 0, hz 1, hz 2, hz 3, hm 0, hm 1, hm 2, hm 3]

private theorem norm_nonnegative (x : Tuple) : 0 ≤ squareSum x := by
  unfold squareSum
  apply sum_nonneg
  intro i _
  positivity

private theorem sizes (x : Tuple) (M : ℕ) (hM : 1 ≤ M) (hx : ∀ i, x i ≤ M) :
    (squareSum x).natAbs ≤ 12*M^3 ∧ (product x).natAbs ≤ 12*M^3 := by
  have hsq (i : Fin 3) : (contrast x i)^2 ≤ (2*(M : ℤ))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (contrast_bound x M hx i) 2
  have hsum : squareSum x ≤ (12 : ℤ)*(M : ℤ)^2 := by
    simp only [squareSum, Fin.sum_univ_three]
    nlinarith only [hsq 0,hsq 1,hsq 2]
  have hsumN : (squareSum x).natAbs ≤ 12*M^2 := by
    have h := Int.natAbs_of_nonneg (norm_nonnegative x)
    rw [← h] at hsum
    exact_mod_cast hsum
  refine ⟨hsumN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))), ?_⟩
  have habs (i : Fin 3) : (contrast x i).natAbs ≤ 2*M := by
    have h := contrast_bound x M hx i
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  simp only [product, Int.natAbs_mul]
  calc
    _ ≤ (2*M)*(2*M)*(2*M) := Nat.mul_le_mul (Nat.mul_le_mul (habs 0) (habs 1)) (habs 2)
    _ = 8*M^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem divisors_scaled (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ M n : ℕ, n ≠ 0 → n ≤ 12*M^3 →
      (n.divisors.card : ℝ)^2 ≤ D*(M : ℝ)^ε := by
  let β := ε/6
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨J,hJ,hd⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hβ
  let K := J*(12 : ℝ)^β
  refine ⟨K^2, by unfold K; positivity, ?_⟩
  intro M n hn hnM
  have hN : (n : ℝ)^β ≤ (12 : ℝ)^β*(M : ℝ)^(3*β) := by
    calc
      _ ≤ ((12 : ℝ)*(M : ℝ)^3)^β :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnM) hβ.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  have hdiv : (n.divisors.card : ℝ) ≤ K*(M : ℝ)^(3*β) := by
    exact (hd n hn).trans (by unfold K; simpa [mul_assoc] using mul_le_mul_of_nonneg_left hN hJ.le)
  have he : ((M : ℝ)^(3*β))^2 = (M : ℝ)^ε := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    unfold β
    push_cast
    ring
  calc
    _ ≤ (K*(M : ℝ)^(3*β))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
    _ = _ := by rw [mul_pow, he]

/-- A specified first, second and third moment has only Cε M^ε ordered
four-tuples in any finite set with coordinates at most M. -/
theorem uniform_three_moment_fibre (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ F : Finset Tuple, ∀ s t r : ℤ,
      (∀ x ∈ F, (∀ i, x i ≤ M) ∧ moment 1 x = s ∧ moment 2 x = t ∧ moment 3 x = r) →
      (F.card : ℝ) ≤ C*(M : ℝ)^ε := by
  classical
  obtain ⟨D,hD,hdiv⟩ := divisors_scaled ε hε
  let C : ℝ := 1+31*D
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro M hM F s t r hF
  have hMn : 0 ≤ (M : ℝ)^ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbase : (1 : ℝ) ≤ (M : ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hM) hε.le
  by_cases hf : F.Nonempty
  · obtain ⟨x,hx⟩ := hf
    obtain ⟨hxM,hxs,hxt,hxr⟩ := hF x hx
    let Q := squareSum x
    let K := product x
    have hInv (y : Tuple) (hy : y ∈ F) : moment 1 y = s ∧ squareSum y = Q ∧ product y = K := by
      obtain ⟨_,hys,hyt,hyr⟩ := hF y hy
      exact ⟨hys,invariants (hys.trans hxs.symm) (hyt.trans hxt.symm) (hyr.trans hxr.symm)⟩
    obtain ⟨hQsize,hKsize⟩ := sizes x M hM hxM
    by_cases hK : K = 0
    · by_cases hQ : Q = 0
      · have hcnt := zero_norm_count F s (fun y hy => ⟨(hInv y hy).1, (hInv y hy).2.1.trans hQ⟩)
        calc
          _ ≤ (1 : ℝ) := by exact_mod_cast hcnt
          _ ≤ (M : ℝ)^ε := hbase
          _ ≤ _ := by
            simpa using mul_le_mul_of_nonneg_right (show 1 ≤ C by unfold C; linarith) hMn
      · have hQ' : 0 < Q := lt_of_le_of_ne (norm_nonnegative x) (fun hz => hQ hz.symm)
        have hcnt := zero_product_count F s Q hQ' (fun y hy =>
          ⟨(hInv y hy).1,(hInv y hy).2.1,(hInv y hy).2.2.trans hK⟩)
        calc
          _ ≤ 27*(Q.natAbs.divisors.card : ℝ)^2 := by exact_mod_cast hcnt
          _ ≤ 27*(D*(M : ℝ)^ε) :=
            mul_le_mul_of_nonneg_left (hdiv M _ (Int.natAbs_ne_zero.mpr hQ) hQsize) (by norm_num)
          _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hMn
    · have hcnt := nonzero_product_count F s K hK (fun y hy => ⟨(hInv y hy).1,(hInv y hy).2.2⟩)
      have hcnt' : (F.card : ℝ) ≤ 4*(K.natAbs.divisors.card : ℝ)^2 := by
        rw [QuarticEqualGapDivisors.int_card, mul_pow] at hcnt
        norm_num at hcnt
        exact_mod_cast hcnt
      calc
        _ ≤ _ := hcnt'
        _ ≤ 4*(D*(M : ℝ)^ε) :=
          mul_le_mul_of_nonneg_left (hdiv M _ (Int.natAbs_ne_zero.mpr hK) hKsize) (by norm_num)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hMn
  · rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero]
    exact mul_nonneg hC.le hMn


end

end GoldbachHadamardFibres

/-! Far short intervals have only diagonal collisions in sums of polynomial
values, as long as the number of terms is at most the degree. The translates
form an integer polynomial in the left endpoint. Coefficient recovery in
that integer base gives the power sums, and Newton's identities give the
multiset. -/

open Finset Polynomial

namespace GoldbachPolynomialWindow

noncomputable section

private theorem coefficients_zero (X : ℕ) (hX : 0 < X) (P : Polynomial ℤ)
    (h : P.eval (X : ℤ) = 0) (hsmall : ∀ j, (P.coeff j).natAbs < X) : P = 0 := by
  have hcalc (Q : Polynomial ℤ) :
      (X : ℤ)*Q.divX.eval (X : ℤ) + Q.coeff 0 = Q.eval (X : ℤ) := by
    have hh := congrArg (Polynomial.eval (X : ℤ)) (X_mul_divX_add Q)
    simpa only [eval_add,eval_mul,eval_X,eval_C] using hh
  have htail (Q : Polynomial ℤ) (hQ : Q.eval (X : ℤ)=0)
      (hB : ∀ i, (Q.coeff i).natAbs < X) : Q.coeff 0=0 ∧ Q.divX.eval (X : ℤ)=0 := by
    have hC := hcalc Q
    rw [hQ] at hC
    have hdvd : (X : ℤ) ∣ Q.coeff 0 := ⟨-Q.divX.eval (X : ℤ),by linear_combination hC⟩
    have hzero : Q.coeff 0=0 := by
      by_contra hn
      have hh := Int.natAbs_le_of_dvd_ne_zero hdvd hn
      rw [Int.natAbs_natCast] at hh
      exact (not_le_of_gt (hB 0)) hh
    rw [hzero,add_zero] at hC
    exact ⟨hzero,(mul_eq_zero.mp hC).resolve_left (by exact_mod_cast hX.ne')⟩
  ext j
  rw [coeff_zero]
  induction j generalizing P with
  | zero => exact (htail P h hsmall).1
  | succ i hi =>
    have hd := (htail P h hsmall).2
    have hD (k : ℕ) : (P.divX.coeff k).natAbs < X := by rw [coeff_divX]; exact hsmall (k+1)
    rw [← coeff_divX]
    exact hi P.divX hd hD

private def coefficientAt (P : Polynomial ℤ) (r j : ℕ) : ℤ :=
  ((r+j).choose r : ℤ)*P.coeff (r+j)

private def mass (P : Polynomial ℤ) : ℕ :=
  (∑ r ∈ range (P.natDegree+1), ∑ j ∈ range (P.natDegree+1), (coefficientAt P r j).natAbs)+1

def threshold (P : Polynomial ℤ) (n : ℕ) : ℕ := mass P*(2*n)+1

theorem threshold_pos (P : Polynomial ℤ) (n : ℕ) : 0 < threshold P n := by unfold threshold; positivity

theorem threshold_four_formula (P : Polynomial ℤ) : threshold P 4 =
    8*((∑ r ∈ range (P.natDegree+1), ∑ j ∈ range (P.natDegree+1),
      (((r+j).choose r : ℤ)*P.coeff (r+j)).natAbs)+1)+1 := by
  simp only [threshold,mass,coefficientAt]
  ring

def moment {n : ℕ} (f : Fin n → ℤ) (j : ℕ) := ∑ i, (f i)^j

private def difference {n : ℕ} (P : Polynomial ℤ) (u v : Fin n → ℤ) : Polynomial ℤ :=
  (∑ i, taylor (u i) P) - ∑ i, taylor (v i) P

private theorem taylor_expansion (P : Polynomial ℤ) (x : ℤ) (r : ℕ) :
    (taylor x P).coeff r = ∑ j ∈ range (P.natDegree+1), coefficientAt P r j * x^j := by
  rw [taylor_coeff, eval_eq_sum_range' (n := P.natDegree+1)]
  · simp only [hasseDeriv_coeff,coefficientAt,add_comm]
  · apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

private theorem coefficient_difference {n : ℕ} (P : Polynomial ℤ) (u v : Fin n → ℤ) (r : ℕ) :
    (difference P u v).coeff r = ∑ j ∈ range (P.natDegree+1),
      coefficientAt P r j * (moment u j - moment v j) := by
  simp only [difference,coeff_sub,finsetSum_coeff,taylor_expansion,moment,mul_sub,
    ← Finset.sum_sub_distrib,mul_sum]
  rw [Finset.sum_comm]

private theorem moment_bound {n H : ℕ} (u : Fin n → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (H : ℤ))
    {j d : ℕ} (hj : j ≤ d) : (moment u j).natAbs ≤ n*(H+1)^d := by
  have h₀ : 0 ≤ moment u j := Finset.sum_nonneg (fun i _ => pow_nonneg (hu i).1 _)
  have h₁ : moment u j ≤ ((n*(H+1)^d : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _i : Fin n, (((H+1)^d : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        have hui : u i ≤ ((H+1 : ℕ) : ℤ) := by
          have h := (hu i).2
          push_cast
          omega
        calc
          _ ≤ ((H+1 : ℕ) : ℤ)^j := pow_le_pow_left₀ (hu i).1 hui _
          _ ≤ ((H+1 : ℕ) : ℤ)^d := pow_le_pow_right₀
            (by exact_mod_cast (show 1 ≤ H+1 by omega)) hj
          _ = _ := by push_cast; rfl
      _ = _ := by simp [Nat.cast_mul]
  have hh : ((moment u j).natAbs : ℤ) ≤ ((n*(H+1)^d : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg h₀]
    exact h₁
  exact_mod_cast hh

private theorem coefficient_bound {n H : ℕ} (P : Polynomial ℤ) (u v : Fin n → ℤ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (H : ℤ)) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ (H : ℤ))
    (r : ℕ) : ((difference P u v).coeff r).natAbs ≤ (mass P)*(2*n)*(H+1)^(P.natDegree) := by
  rw [coefficient_difference]
  by_cases hrd : r ≤ P.natDegree
  · have hcount (j : ℕ) (hj : j ∈ range (P.natDegree+1)) :
          (moment u j-moment v j).natAbs ≤ (2*n)*(H+1)^P.natDegree := by
      have h := Int.natAbs_add_le (moment u j) (-moment v j)
      rw [Int.natAbs_neg] at h
      have hju : j ≤ P.natDegree := by have hi := mem_range.mp hj; omega
      calc
        _ ≤ _ := h
        _ ≤ n*(H+1)^P.natDegree+n*(H+1)^P.natDegree :=
          Nat.add_le_add (moment_bound u hu hju) (moment_bound v hv hju)
        _ = _ := by ring
    have hrow : (∑ j ∈ range (P.natDegree+1), (coefficientAt P r j).natAbs) ≤ mass P := by
      unfold mass
      have hrmem : r ∈ range (P.natDegree+1) := mem_range.mpr (by omega)
      let row (i : ℕ) := ∑ j ∈ range (P.natDegree+1), (coefficientAt P i j).natAbs
      have h : row r ≤ ∑ i ∈ range (P.natDegree+1), row i :=
        single_le_sum (f := row) (fun i _ => Nat.zero_le _) hrmem
      exact h.trans (Nat.le_succ _)
    calc
      _ ≤ ∑ j ∈ range (P.natDegree+1), (coefficientAt P r j * (moment u j - moment v j)).natAbs :=
        Int.natAbs_sum_le _ _
      _ ≤ ∑ j ∈ range (P.natDegree+1), (coefficientAt P r j).natAbs*((2*n)*(H+1)^P.natDegree) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_left _ (hcount j hj)
      _ = (∑ j ∈ range (P.natDegree+1), (coefficientAt P r j).natAbs)*((2*n)*(H+1)^P.natDegree) :=
        (Finset.sum_mul ..).symm
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right ((2*n)*(H+1)^P.natDegree) hrow
  · have hzero (j : ℕ) : coefficientAt P r j=0 := by
      unfold coefficientAt
      rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
    simp only [hzero,zero_mul,Finset.sum_const_zero,Int.natAbs_zero,Nat.zero_le]

private theorem moments_of_zero {n : ℕ} (P : Polynomial ℤ) (hP : P ≠ 0)
    (u v : Fin n → ℤ) (he : difference P u v=0) (j : ℕ) (hj : j ≤ P.natDegree) :
    moment u j=moment v j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let r := P.natDegree-j
    have hr : r+j=P.natDegree := by unfold r; omega
    have hC : (difference P u v).coeff r = 0 := by rw [he,coeff_zero]
    rw [coefficient_difference] at hC
    have hmem : j ∈ range (P.natDegree+1) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem j hmem] at hC
    · have hcoeff : coefficientAt P r j ≠ 0 := by
        unfold coefficientAt
        rw [hr,← leadingCoeff]
        have hn : 0 < P.natDegree.choose r := Nat.choose_pos (by omega)
        exact mul_ne_zero (by exact_mod_cast hn.ne') (leadingCoeff_ne_zero.mpr hP)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left hcoeff)
    · intro k hk hkj
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · rw [ih k hlt (by omega),sub_self,mul_zero]
      · have hzero : coefficientAt P r k = 0 := by
          unfold coefficientAt
          rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
        rw [hzero,zero_mul]

private theorem translate_eval {n : ℕ} (P : Polynomial ℤ) (X : ℤ) (u v : Fin n → ℤ) :
    (difference P u v).eval X = (∑ i, P.eval (X+u i)) - ∑ i, P.eval (X+v i) := by
  simp only [difference,eval_sub,eval_finsetSum,taylor_apply,eval_comp,eval_add,eval_X,eval_C]

/-- A polynomial collision in a distant short interval forces equal ordinary
moments of the translated indices through the degree of the polynomial. -/
theorem translated_moments_at (P : Polynomial ℤ) (hP : P ≠ 0) (n : ℕ) :
    ∀ X H : ℕ, threshold P n*(H+1)^P.natDegree ≤ X → ∀ x y : Fin n → ℕ,
      (∀ i, x i ∈ Icc X (X+H) ∧ y i ∈ Icc X (X+H)) →
      (∑ i, P.eval (x i : ℤ)) = (∑ i, P.eval (y i : ℤ)) →
      ∀ j ≤ P.natDegree, moment (fun i => (x i : ℤ)-X) j = moment (fun i => (y i : ℤ)-X) j := by
  intro X H hX x y hwindow hweight
  let a (i : Fin n) := (x i : ℤ)-(X : ℤ)
  let b (i : Fin n) := (y i : ℤ)-(X : ℤ)
  have haa (i : Fin n) : (X : ℤ)+a i = (x i : ℤ) := by unfold a; ring
  have hbb (i : Fin n) : (X : ℤ)+b i = (y i : ℤ) := by unfold b; ring
  have ha (i : Fin n) : 0 ≤ a i ∧ a i ≤ (H : ℤ) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hwindow i).1
    have h₁' : (X : ℤ) ≤ x i := by exact_mod_cast h₁
    have h₂' : (x i : ℤ) ≤ (X : ℤ)+H := by exact_mod_cast h₂
    unfold a; omega
  have hb (i : Fin n) : 0 ≤ b i ∧ b i ≤ (H : ℤ) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hwindow i).2
    have h₁' : (X : ℤ) ≤ y i := by exact_mod_cast h₁
    have h₂' : (y i : ℤ) ≤ (X : ℤ)+H := by exact_mod_cast h₂
    unfold b; omega
  have hPos : 0 < (H+1)^P.natDegree := by positivity
  have hX₀ : 0 < X := (Nat.mul_pos (threshold_pos P n) hPos).trans_le hX
  have hcoeff (r : ℕ) : ((difference P a b).coeff r).natAbs < X :=
    (coefficient_bound P a b ha hb r).trans_lt ((Nat.mul_lt_mul_of_pos_right
      (Nat.lt_succ_self _) hPos).trans_le hX)
  have hE : (difference P a b).eval (X : ℤ) = 0 := by
    simp only [translate_eval, haa, hbb, hweight, sub_self]
  have hZ := coefficients_zero X hX₀ (difference P a b) hE hcoeff
  exact moments_of_zero P hP a b hZ


end

end GoldbachPolynomialWindow

open Finset

theorem Conjectures.Cuts.Task4422797eda2669b8e935f87e : (by
  classical
  exact (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℕ := ((8 : ℕ) * (∑ x10 ∈ Finset.range (4 : ℕ), ∑ x11 ∈ Finset.range (4 : ℕ), (↑((x10 + x11).choose x10) * x1.coeff (x10 + x11)).natAbs + (1 : ℕ)) + (1 : ℕ)) * (8 : ℕ) + (1 : ℕ);                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                   have x13 : ℕ := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ x13.1 (0 : Fin (4 : ℕ)) < x10 * ((Finset.univ.sup fun (x14 : Fin (4 : ℕ)) => Max.max ((x13.1 (0 : Fin (4 : ℕ))).dist (x13.1 x14)) ((x13.1 (0 : Fin (4 : ℕ))).dist (x13.2 x14))) + (1 : ℕ)) ^ (3 : ℕ) ∧ ¬∃ (x14 : Equiv.Perm (Fin (4 : ℕ))), ∀ (x15 : Fin (4 : ℕ)), x13.2 x15 = x13.1 (x14 x15)}.card;                   have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x15) x1) * ↑x14);                   ∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x14 x15‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (4 : ℕ) + ↑x13)) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,hF⟩ := GoldbachHadamardFibres.uniform_three_moment_fibre ε hε
  refine ⟨C+24,by positivity,?_⟩
  intro M hM A hA D T w far f
  let S := T.product T
  let Q := S.filter (fun z => w z.1=w z.2)
  let radius (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    (univ : Finset (Fin 4)).sup (fun i =>
      max (Nat.dist (z.1 0) (z.1 i)) (Nat.dist (z.1 0) (z.2 i)))
  let near (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := D*(radius z+1)^3 ≤ z.1 0
  let same (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := ∃ e : Equiv.Perm (Fin 4), ∀ i, z.2 i=z.1 (e i)
  let U := S.filter (fun z => w z.1=w z.2 ∧ z.1 0 < D*(radius z+1)^3 ∧ ¬same z)
  have hU : U.card=far := rfl
  have hD : D = GoldbachPolynomialWindow.threshold P 4 * 8+1 := by
    rw [GoldbachPolynomialWindow.threshold_four_formula,hP]
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  let mom := GoldbachHadamardFibres.moment
  have hMoment (x y : Fin 4 → ℕ) (hn : near (x,y)) (hw : w x=w y) :
      mom 1 x=mom 1 y ∧ mom 2 x=mom 2 y ∧ mom 3 x=mom 3 y := by
    let R := radius (x,y)
    let X := x 0-R
    let H := 2*R
    change D*(R+1)^3 ≤ x 0 at hn
    have hRpow : R+1 ≤ (R+1)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ R+1 by omega) (by decide : 1 ≤ 3)
    have hHpow : (2*R+1)^3 ≤ 8*(R+1)^3 := by
      rw [show 8=2^3 by norm_num, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have haux : GoldbachPolynomialWindow.threshold P 4*(2*R+1)^3+R ≤ x 0 := by
      calc
        _ ≤ GoldbachPolynomialWindow.threshold P 4*(8*(R+1)^3)+(R+1)^3 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hHpow) (by omega)
        _ = D*(R+1)^3 := by rw [hD]; ring
        _ ≤ _ := hn
    have hWX : GoldbachPolynomialWindow.threshold P 4*(H+1)^P.natDegree ≤ X := by
      rw [hP]
      change GoldbachPolynomialWindow.threshold P 4*(2*R+1)^3 ≤ x 0-R
      omega
    have hr (i : Fin 4) : max (Nat.dist (x 0) (x i)) (Nat.dist (x 0) (y i)) ≤ R := by
      exact Finset.le_sup (f := fun j => max (Nat.dist (x 0) (x j))
        (Nat.dist (x 0) (y j))) (mem_univ i)
    have hwindow (i : Fin 4) : x i ∈ Icc X (X+H) ∧ y i ∈ Icc X (X+H) := by
      have h₁ := (le_max_left _ _).trans (hr i)
      have h₂ := (le_max_right _ _).trans (hr i)
      unfold Nat.dist at h₁ h₂
      dsimp only [X,H]
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    have hh := GoldbachPolynomialWindow.translated_moments_at P hP0 4 X H hWX x y hwindow hw
    have h1 := hh 1 (by omega)
    have h2 := hh 2 (by omega)
    have h3 := hh 3 (by omega)
    simp only [GoldbachPolynomialWindow.moment,Fin.sum_univ_four,pow_one] at h1 h2 h3
    simp only [mom,GoldbachHadamardFibres.moment,Fin.sum_univ_four,pow_one]
    refine ⟨?_,?_,?_⟩
    · linear_combination h1
    · linear_combination h2+2*(X : ℤ)*h1
    · linear_combination h3+3*(X : ℤ)*h2+3*(X : ℤ)^2*h1
  let rows (x : Fin 4 → ℕ) := T.filter (fun y => w x=w y ∧ near (x,y))
  let pack (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Σ _ : Fin 4 → ℕ, Fin 4 → ℕ := ⟨z.1,z.2⟩
  have hnearCount : (Q.filter near).card ≤ (T.sigma rows).card := by
    apply card_le_card_of_injOn pack
    · intro z hz
      obtain ⟨hz,hn⟩ := mem_filter.mp hz
      obtain ⟨hp,he⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_sigma.mpr ⟨hx,mem_filter.mpr ⟨hy,he,hn⟩⟩
    · intro z _ y _ he
      exact Prod.ext (congrArg Sigma.fst he) (congrArg Sigma.snd he)
  have hrow (x : Fin 4 → ℕ) : ((rows x).card : ℝ) ≤ C*(M : ℝ)^ε := by
    apply hF M (by omega) (rows x) (mom 1 x) (mom 2 x) (mom 3 x)
    intro y hy
    obtain ⟨hy,hw,hn⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂,h₃⟩ := hMoment x y hn hw
    have hbound (i : Fin 4) : y i ≤ M := (mem_Icc.mp (hA (Fintype.mem_piFinset.mp hy i))).2
    exact ⟨hbound,h₁.symm,h₂.symm,h₃.symm⟩
  have hnearR : ((Q.filter near).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^4 := by
    calc
      _ ≤ ((T.sigma rows).card : ℝ) := by exact_mod_cast hnearCount
      _ = ∑ x ∈ T, ((rows x).card : ℝ) := by rw [card_sigma]; push_cast; rfl
      _ ≤ ∑ _x ∈ T, C*(M : ℝ)^ε := sum_le_sum (fun x _ => hrow x)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul]
        change ((Fintype.piFinset (fun _ : Fin 4 => A)).card : ℝ)*_ = _
        rw [Fintype.card_piFinset_const,Nat.cast_pow]
        ring
  let F : Finset (Equiv.Perm (Fin 4)) := univ
  let expand (z : (Fin 4 → ℕ) × Equiv.Perm (Fin 4)) : (Fin 4 → ℕ) × (Fin 4 → ℕ) :=
    (z.1,z.1 ∘ z.2)
  have hsameCount : (Q.filter same).card ≤ 24*A.card^4 := by
    have hs : Q.filter same ⊆ (T.product F).image expand := by
      intro z hz
      obtain ⟨hz,σ,hσ⟩ := mem_filter.mp hz
      obtain ⟨hp,_⟩ := mem_filter.mp hz
      obtain ⟨hx,_⟩ := mem_product.mp hp
      exact mem_image.mpr ⟨(z.1,σ),mem_product.mpr ⟨hx,mem_univ _⟩,
        Prod.ext rfl (funext fun i => (hσ i).symm)⟩
    calc
      _ ≤ ((T.product F).image expand).card := card_le_card hs
      _ ≤ (T.product F).card := card_image_le
      _ = T.card*F.card := card_product _ _
      _ = _ := by norm_num [T,F,Fintype.card_perm,Nat.factorial,mul_comm]
  have hsub : Q ⊆ (Q.filter near ∪ Q.filter same) ∪ U := by
    intro z hz
    by_cases hn : near z
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,hn⟩))))
    · by_cases hs : same z
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz,hs⟩))))
      · obtain ⟨hp,hw⟩ := mem_filter.mp hz
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,hw,lt_of_not_ge hn,hs⟩))
  have htotal : Q.card ≤ (Q.filter near).card + (Q.filter same).card + far := by
    calc
      _ ≤ ((Q.filter near ∪ Q.filter same) ∪ U).card := card_le_card hsub
      _ ≤ (Q.filter near ∪ Q.filter same).card + U.card := card_union_le _ _
      _ ≤ (Q.filter near).card + (Q.filter same).card + U.card :=
        Nat.add_le_add_right (card_union_le _ _) _
      _ = _ := by rw [hU]
  have hOrtho : (∫ t in (0 : ℝ)..1, ‖f t‖^8) = (Q.card : ℝ) :=
    Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33 (fun n => P.eval (n : ℤ)) A
  have hrM : (1 : ℝ) ≤ (M : ℝ)^ε := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
  have hdiagR : ((Q.filter same).card : ℝ) ≤ 24 * (M : ℝ)^ε * (A.card : ℝ)^4 := by
    calc
      _ ≤ 24*(A.card : ℝ)^4 := by exact_mod_cast hsameCount
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) hrM) (by positivity)
  rw [hOrtho]
  calc
    _ ≤ ((Q.filter near).card : ℝ) + ((Q.filter same).card : ℝ) + (far : ℝ) := by
      exact_mod_cast htotal
    _ ≤ _ := add_le_add (add_le_add hnearR hdiagR) le_rfl
    _ = _ := by ring
