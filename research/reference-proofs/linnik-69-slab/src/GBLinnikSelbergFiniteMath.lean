import GBLinnikSelbergPrimorial

open Finset
namespace GBLinnikSelbergWeighted

/-- Exact finite set underlying the directed Selberg certificate. -/
def phiStarSet (z : ℕ) : Finset ℕ :=
  (Ico 1 z).filter (fun n => Odd n ∧ Squarefree n)

def phiStarNat (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p-2)

def Gint (scale z : ℕ) : ℕ := ∑ d ∈ phiStarSet z, scale / phiStarNat d

def Aint (scale z mask : ℕ) : ℕ :=
  ∑ d ∈ (phiStarSet z).filter (Nat.Coprime mask), (scale*d+phiStarNat d-1)/phiStarNat d

noncomputable def Gexact (z : ℕ) : ℝ := ∑ d ∈ phiStarSet z, ((phiStarNat d : ℝ)⁻¹)

noncomputable def Aexact (z mask : ℕ) : ℝ :=
  ∑ d ∈ (phiStarSet z).filter (Nat.Coprime mask), (d : ℝ) / phiStarNat d

private theorem phiStar_pos_of_mem {z n : ℕ} (hn : n ∈ phiStarSet z) : 0 < phiStarNat n := by
  have hp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < p-2 := by
    have pri := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hodd := (mem_filter.mp hn).2.1
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
    have := pri.two_le
    omega
  have aux (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p-2) :
      0 < ∏ p ∈ s, (p-2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat]
      exact Nat.mul_pos (hs _ (mem_insert_self _ _)) (ih fun p hm => hs _ (mem_insert_of_mem hm))
  exact aux _ hp

theorem Gint_le_exact (scale z : ℕ) :
    ((Gint scale z : ℕ) : ℝ) ≤ (scale : ℝ) * Gexact z := by
  classical
  unfold Gint Gexact
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  have hφ : (0:ℝ) < (phiStarNat d : ℝ) := by exact_mod_cast phiStar_pos_of_mem hd
  rw [← div_eq_mul_inv, le_div_iff₀ hφ]
  exact_mod_cast Nat.div_mul_le_self scale (phiStarNat d)

theorem Aexact_le_Aint (scale z mask : ℕ) :
    (scale : ℝ) * Aexact z mask ≤ ((Aint scale z mask : ℕ) : ℝ) := by
  classical
  unfold Aint Aexact
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  have hφn := phiStar_pos_of_mem (mem_filter.mp hd).1
  have hφ : (0:ℝ) < (phiStarNat d : ℝ) := by exact_mod_cast hφn
  rw [← mul_div_assoc, div_le_iff₀ hφ]
  have h : scale * d ≤ ((scale*d+phiStarNat d-1)/phiStarNat d)*phiStarNat d := by
    let a := scale*d
    let b := phiStarNat d
    have hb : 0 < b := hφn
    change a ≤ ((a+b-1)/b)*b
    have hh : a+b-1 < ((a+b-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul, one_mul] at hh
    omega
  exact_mod_cast h

/-- A directed integer row implies the precise real inequality consumed by
the optimal L¹ normalization. No computational reflection is assumed here. -/
theorem of_directed_integer_row {scale z mask num den : ℕ} (hscale : 0 < scale) (hden : 0 < den)
    (h : num * Aint scale z mask ^ 2 ≤ den * scale * Gint scale z * (phiStarSet z).card ^ 2) :
    ((num : ℝ)/den) * Aexact z mask ^ 2 ≤ Gexact z * ((phiStarSet z).card : ℝ)^2 := by
  have hs : (0:ℝ) < (scale:ℝ) := by exact_mod_cast hscale
  have hd : (0:ℝ) < (den:ℝ) := by exact_mod_cast hden
  have hA : 0 ≤ Aexact z mask := by unfold Aexact; positivity
  have h2 : ((scale : ℝ) * Aexact z mask)^2 ≤ ((Aint scale z mask : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Aexact_le_Aint scale z mask) _
  have h3 : (num : ℝ) * ((Aint scale z mask : ℕ) : ℝ)^2 ≤
      (den : ℝ) * scale * (Gint scale z : ℝ) * ((phiStarSet z).card : ℝ)^2 := by exact_mod_cast h
  have h4 : (num : ℝ) * ((scale : ℝ) * Aexact z mask)^2 ≤
      (den : ℝ) * scale * ((scale:ℝ) * Gexact z) * ((phiStarSet z).card : ℝ)^2 := calc
    _ ≤ (num : ℝ) * ((Aint scale z mask : ℕ) : ℝ)^2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Gint_le_exact scale z) (by positivity)) (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (scale:ℝ)^2)).mp
  convert h4 using 1 <;> ring

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.of_directed_integer_row

namespace GBLinnikSelbergWeighted

/-- The finite divisor support of a one-dimensional sieve cutting at z−1
is exactly the odd squarefree set below z, provided all those primes are present. -/
theorem divisors_eq_phiStarSet {P z : ℕ} (hz : 0 < z)
    (hPsf : Squarefree P) (hPodd : Odd P)
    (hPall : ∀ p, p.Prime → Odd p → p < z → p ∣ P) :
    P.divisors.filter (· ≤ z-1) = phiStarSet z := by
  ext n
  simp only [mem_filter, Nat.mem_divisors, phiStarSet, mem_Ico]
  constructor
  · rintro ⟨⟨hnP,hP0⟩,hnz⟩
    have hn0 : 0 < n := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hnP)
    have hno : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_even_iff_odd.mpr hPodd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hnP))
    exact ⟨⟨hn0, by omega⟩, hno,hPsf.squarefree_of_dvd hnP⟩
  · rintro ⟨⟨hn0,hnz⟩,hno,hnsf⟩
    refine ⟨⟨?_,hPsf.ne_zero⟩, by omega⟩
    rw [← Nat.prod_primeFactors_of_squarefree hnsf, Nat.prod_primeFactors_dvd_iff hPsf.ne_zero]
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpo : Odd p := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_even_iff_odd.mpr hno) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hpd))
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,
        hPall p (Nat.prime_of_mem_primeFactors hp) hpo ((Nat.le_of_dvd hn0 hpd).trans_lt hnz),
        hPsf.ne_zero⟩

/-- Nat and real versions of the sieve denominator agree on odd integers. -/
theorem cast_phiStar (n : ℕ) :
    (phiStarNat n : ℝ) = ∏ p ∈ n.primeFactors, ((p:ℝ)-2) := by
  unfold phiStarNat
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  push_cast [Nat.cast_sub hp'.two_le]
  rfl

theorem exact_normalizer_eq (s : BoundingSieve) {z : ℕ} (hz : 0 < z)
    (hPodd : Odd s.prodPrimes)
    (hPall : ∀ p, p.Prime → Odd p → p < z → p ∣ s.prodPrimes)
    (hν : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1)) :
    OAI.Problem337.SelbergOptimal.normalizer s (z-1) = Gexact z := by
  rw [normalizer_phiStar s _ hPodd hν,
    divisors_eq_phiStarSet hz s.prodPrimes_squarefree hPodd hPall]
  unfold Gexact
  apply sum_congr rfl
  intro d hd
  rw [cast_phiStar d, one_div]

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.exact_normalizer_eq

namespace GBLinnikSelbergWeighted

theorem selbergTerms_eq_inv_phiStar (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes)
    (hPodd : Odd s.prodPrimes)
    (hν : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1)) :
    s.selbergTerms d = ((phiStarNat d:ℝ)⁻¹) := by
  rw [cast_phiStar d, BoundingSieve.selbergTerms_apply, ← s.prod_primeFactors_nu hd,
      ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hPodd) (even_iff_two_dvd.mpr hpd)
  have hp3 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (show 2 < p by have := hp'.two_le; omega)
  have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p:ℝ) - 2 ≠ 0 := by linarith
  rw [hν p hp' hpd]
  have he : 1 - 1 / ((p:ℝ) - 1) = ((p:ℝ)-2)/((p:ℝ)-1) := by
    field_simp; ring
  rw [he, inv_div]
  field_simp

/-- All good-prime divisors are in the mask superset, so the exact optimal
    L¹ numerator is bounded above by the masked arithmetic sum. -/
theorem good_numerator_le_Aexact (s : BoundingSieve) {z mask : ℕ} (hz : 0 < z)
    (hPodd : Odd s.prodPrimes)
    (hcop : mask.Coprime s.prodPrimes)
    (hν : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1)) :
    (∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z-1), (d : ℝ) * s.selbergTerms d)
      ≤ Aexact z mask := by
  classical
  let D := s.prodPrimes.divisors.filter (· ≤ z-1)
  have hsub : D ⊆ (phiStarSet z).filter (Nat.Coprime mask) := by
    intro d hd
    obtain ⟨hdiv, hdcut⟩ := mem_filter.mp hd
    have hdP := Nat.dvd_of_mem_divisors hdiv
    have hdodd : Odd d := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_even_iff_odd.mpr hPodd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hdP))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Nat.pos_of_mem_divisors hdiv, by omega⟩, hdodd, s.squarefree_of_dvd_prodPrimes hdP⟩,
      hcop.coprime_dvd_right hdP⟩
  calc
    _ = ∑ d ∈ D, (d : ℝ) / phiStarNat d := by
      apply sum_congr rfl
      intro d hd
      rw [selbergTerms_eq_inv_phiStar s (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hPodd hν, div_eq_mul_inv]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.good_numerator_le_Aexact

namespace GBLinnikSelbergWeighted
open OAI.Problem337.SelbergOptimal

theorem selberg_euler_compensation (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes)
    (hPodd : Odd s.prodPrimes)
    (hν : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1)) :
    s.selbergTerms d / s.nu d =
      ∏ p ∈ d.primeFactors, (1 + 1 / ((p:ℝ)-2)) := by
  rw [BoundingSieve.selbergTerms_apply,
    mul_comm, mul_div_assoc, div_self (s.nu_ne_zero hd), mul_one]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hPodd) (even_iff_two_dvd.mpr hpd)
  have hp3 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (show 2 < p by have := hp'.two_le; omega)
  have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p:ℝ) - 2 ≠ 0 := by linarith
  rw [hν p hp' hpd]
  have he : 1 - 1 / ((p:ℝ) - 1) = ((p:ℝ)-2)/((p:ℝ)-1) := by
    field_simp; ring
  rw [he, inv_div]
  field_simp
  ring

/-- Numeric charge for deleting primes has the exact Euler compensation
needed before the squared-L1 ceiling is applied. -/
theorem normalizer_compensated (s good : BoundingSieve) (z : ℕ) {bad : ℕ}
    (hbad : bad ∣ s.prodPrimes)
    (hp : good.prodPrimes = s.prodPrimes / bad)
    (hPodd : Odd s.prodPrimes)
    (hν : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1))
    (hνeq : good.nu = s.nu) :
    normalizer s z ≤
      (∏ p ∈ bad.primeFactors, (1 + 1 / ((p:ℝ)-2))) * normalizer good z := by
  have hterms : good.selbergTerms = s.selbergTerms := by
    ext n
    simp only [BoundingSieve.selbergTerms_apply, hνeq]
  simpa only [selberg_euler_compensation s hbad hPodd hν, normalizer, hp, hterms]
    using normalizer_delete_le s z hbad

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.normalizer_compensated

namespace GBLinnikSelbergWeighted
open OAI.Problem337.SelbergOptimal

def selbergMaskRows : List (ℕ × ℕ × ℕ) :=
  [(1,1,1),(3,2,1),(5,4,3),(15,8,3),(7,6,5),(21,12,5),(35,24,15),(105,48,15)]

def DirectedRows (scale z : ℕ) : Prop :=
  ∀ k ∈ selbergMaskRows,
    (2041*k.2.1) * Aint scale z k.1 ^ 2 ≤
      (1000*k.2.2) * scale * Gint scale z * (phiStarSet z).card^2

/-- From the nine-by-eight integer certificate, depending only on z, obtain
    the actual optimal L¹ budget for every bad-prime selection. -/
theorem weighted_L1_of_directedRows
    (s good : BoundingSieve) {z scale bad : ℕ} (hz : 2 ≤ z) (hscale : 0 < scale)
    (hbad : bad ∣ s.prodPrimes) (hmax : bad ≤ 2^144)
    (hp : good.prodPrimes = s.prodPrimes / bad)
    (hPodd : Odd s.prodPrimes)
    (hPall : ∀ p, p.Prime → Odd p → p < z → p ∣ s.prodPrimes)
    (hν : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1))
    (hνeq : good.nu = s.nu)
    (hνgood : ∀ d, d ∣ good.prodPrimes → good.nu d = (d.totient : ℝ)⁻¹)
    (hcert : DirectedRows scale z) :
    Gexact z * (∑ d ∈ good.prodPrimes.divisors, |optimalWeight good (z-1) d|)^2 ≤
      (∏ p ∈ bad.primeFactors, (1 + 1 / ((p:ℝ)-2))) * ((phiStarSet z).card : ℝ)^2 := by
  let F : ℝ := ∏ p ∈ bad.primeFactors, (1 + 1 / ((p:ℝ)-2))
  let Ggood := normalizer good (z-1)
  let A := ∑ d ∈ good.prodPrimes.divisors.filter (· ≤ z-1), (d : ℝ) * good.selbergTerms d
  have hz0 : 0 < z := by omega
  have hlev : 1 ≤ z-1 := by omega
  have hG := exact_normalizer_eq s hz0 hPodd hPall hν
  have hGpos : 0 < Gexact z := hG ▸ normalizer_pos s hlev
  have hgood : 0 < Ggood := normalizer_pos good hlev
  have hcomp : Gexact z ≤ F*Ggood :=
    hG ▸ normalizer_compensated s good (z-1) hbad hp hPodd hν hνeq
  have hF : 0 < F := by
    unfold F
    apply prod_pos
    intro p hpb
    have hp' := Nat.prime_of_mem_primeFactors hpb
    have hden : (0 : ℝ) ≤ (p:ℝ)-2 := by
      have h : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp'.two_le
      linarith
    have h := one_div_nonneg.mpr hden
    linarith
  have hbd : 0 < bad := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hbad)
  have odd_of_dvd {d : ℕ} (hd : d ∣ s.prodPrimes) : Odd d := by
    apply Nat.not_even_iff_odd.mp; intro he
    exact (Nat.not_even_iff_odd.mpr hPodd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hd))
  obtain ⟨k,hk,hmask,hfac⟩ := smallShift_mask_row (odd_of_dvd hbad)
  have hkm : k ∈ selbergMaskRows := hk
  have hden : 0 < 1000*k.2.2 := by
    have : ∀ k ∈ selbergMaskRows, 0 < 1000*(k : ℕ × ℕ × ℕ).2.2 := by decide
    exact this k hkm
  have hupper : F ≤ ((2041*k.2.1 : ℕ) : ℝ)/(1000*k.2.2 : ℕ) := by
    have he := all_euler_le_small_large hbd hmax
    rw [hfac] at he
    refine he.trans_eq ?_
    push_cast
    ring
  have hgoodD : good.prodPrimes ∣ s.prodPrimes := hp ▸ Nat.div_dvd_of_dvd hbad
  have hmaskCop : (k.1).Coprime good.prodPrimes := by
    rw [← hmask,hp]
    exact (coprime_complement s hbad).coprime_dvd_left (smallShiftMask_dvd bad)
  have hnuGp (p : ℕ) (hpr : p.Prime) (hpd : p ∣ good.prodPrimes) :
      good.nu p = 1 / ((p:ℝ)-1) := by
    rw [hνeq]
    exact hν p hpr (hpd.trans hgoodD)
  have hAupper : A ≤ Aexact z k.1 :=
    good_numerator_le_Aexact good hz0 (odd_of_dvd hgoodD) hmaskCop hnuGp
  have hA : 0 ≤ A := by
    apply sum_nonneg
    intro d hd
    have hh := good.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
    positivity
  rw [sum_abs_optimalWeight_totient good hlev hνgood]
  exact l1_budget_of_superset_cert _ _ _ _ _ _ _ hGpos hgood hF hA hAupper hupper hcomp
    (of_directed_integer_row hscale hden (hcert k hkm))

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.weighted_L1_of_directedRows
