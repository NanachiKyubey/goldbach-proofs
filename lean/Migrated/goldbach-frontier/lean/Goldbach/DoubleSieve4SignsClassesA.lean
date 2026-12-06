import Goldbach.DoubleSieve4SignsMain

/-! # Double sieve 4, module M2s: residue classes, part A

Units, the reduction to nonprincipal twists and the fibres of the largest prime factor, for a
subinterval `(lo, hi]` of either support (copy of `SieveRange4MeanAuxClassesA`; the interval cuts
`lo`, `hi` enter only through the prime interval of a fibre). -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

/-- The largest prime factor (zero for `1`). -/
def topPrime (u : ℕ) : ℕ := u.primeFactors.sup id

lemma le_topPrime {u q : ℕ} (hq : q ∈ u.primeFactors) : q ≤ topPrime u :=
  le_sup (f := id) hq

lemma topPrime_mem {u : ℕ} (hu : u.primeFactors.Nonempty) : topPrime u ∈ u.primeFactors := by
  obtain ⟨q, hq, he⟩ := exists_mem_eq_sup u.primeFactors hu id
  change u.primeFactors.sup id ∈ u.primeFactors
  rwa [he]

lemma topPrime_mul_prime {u q : ℕ} (hu : 0 < u) (hq : q.Prime) (hle : topPrime u ≤ q) :
    topPrime (u * q) = q := by
  unfold topPrime
  rw [Nat.primeFactors_mul hu.ne' hq.ne_zero, hq.primeFactors, sup_union, sup_singleton]
  exact sup_eq_right.mpr hle

lemma phi_of_dvd' {z u n : ℕ} (hu : u ∣ n) (hn : srPhi z n = 1) : srPhi z u = 1 := by
  obtain ⟨hn₀, hrough⟩ := phi_eq_one_iff.mp hn
  exact phi_eq_one_iff.mpr ⟨Nat.pos_of_dvd_of_pos hu hn₀, fun q hq =>
    hrough q (Nat.primeFactors_mono hu hn₀.ne' hq)⟩

lemma phi_mul_prime' {z u q : ℕ} (hu : srPhi z u = 1) (hq : q.Prime) (hzq : z ≤ q) :
    srPhi z (u * q) = 1 := by
  obtain ⟨hu₀, hrough⟩ := phi_eq_one_iff.mp hu
  refine phi_eq_one_iff.mpr ⟨Nat.mul_pos hu₀ hq.pos, ?_⟩
  rw [Nat.primeFactors_mul hu₀.ne' hq.ne_zero, hq.primeFactors]
  intro r hr
  rcases mem_union.mp hr with hr | hr
  · exact hrough r hr
  · rwa [mem_singleton.mp hr]

/-- Cofactors `u = n / P⁺(n)` of rough integers `n ≤ X`. -/
def cofactorsDs (X : ℕ) : Finset ℕ :=
  (Icc 1 (X / sr2Z X ds4Theta)).filter fun u => srPhi (sr2Z X ds4Theta) u = 1

def primeFibreLo (X lo u : ℕ) : ℕ :=
  max (lo / u) (max (sr2Z X ds4Theta - 1) (topPrime u - 1))

/-- The primes `q` with `u q ∈ (lo, hi]`, `q ≥ Z`, `q ≥ P⁺(u)`. -/
def primeFibre (X lo hi u : ℕ) : Finset ℕ :=
  (Ioc (primeFibreLo X lo u) (hi / u)).filter Nat.Prime

lemma mem_primeFibre {X lo hi u q : ℕ} (hu : 0 < u) :
    q ∈ primeFibre X lo hi u ↔
      q.Prime ∧ u * q ∈ Ioc lo hi ∧ sr2Z X ds4Theta ≤ q ∧ topPrime u ≤ q := by
  simp only [primeFibre, primeFibreLo, mem_filter, mem_Ioc, max_lt_iff,
    Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu, Nat.mul_comm q u]
  constructor
  · rintro ⟨⟨⟨hlo, hz, hl⟩, hhi⟩, hp⟩
    have hq := hp.pos
    exact ⟨hp, ⟨hlo, hhi⟩, by omega, by omega⟩
  · rintro ⟨hp, ⟨hlo, hhi⟩, hz, hl⟩
    have hq := hp.pos
    exact ⟨⟨⟨hlo, by omega, by omega⟩, hhi⟩, hp⟩

/-- Regroup the twisted weight by the cofactor after removing one largest prime. -/
lemma twist_by_largest {τ : DSTable} {plus : Bool} {X lo hi : ℕ} (hlo : 1 ≤ lo) (hhi : hi ≤ X)
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hsupport : ∀ j, ds4W τ plus X j ≠ 0 → srPhi (sr2Z X ds4Theta) j = 1) (hX : 0 < X) :
    (∑ j ∈ Ioc lo hi, dsWC (ds4W τ plus) X j * χ (j : ZMod d)) =
      ∑ u ∈ cofactorsDs X, ∑ q ∈ primeFibre X lo hi u,
        dsWC (ds4W τ plus) X (u * q) * χ (↑(u * q) : ZMod d) := by
  have hrestrict : (∑ j ∈ Ioc lo hi, dsWC (ds4W τ plus) X j * χ (j : ZMod d)) =
      ∑ j ∈ (Ioc lo hi).filter (fun j => srPhi (sr2Z X ds4Theta) j = 1),
        dsWC (ds4W τ plus) X j * χ (j : ZMod d) := by
    refine (sum_subset (filter_subset _ _) (fun j hj hn => ?_)).symm
    have hz : ds4W τ plus X j = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj, hsupport j h⟩)
    simp [dsWC, hz]
  rw [hrestrict, sum_sigma']
  have hfactor {j : ℕ} (hj : j ∈ Ioc lo hi) : topPrime j ∈ j.primeFactors := by
    have hlow := (mem_Ioc.mp hj).1
    exact topPrime_mem (Nat.nonempty_primeFactors.mpr (by omega))
  refine sum_nbij' (fun j => (⟨j / topPrime j, topPrime j⟩ : Σ _ : ℕ, ℕ))
    (fun b => b.1 * b.2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hi, hrough⟩ := mem_filter.mp hj
    have hq := hfactor hi
    have hqj := Nat.dvd_of_mem_primeFactors hq
    have hqz := (phi_eq_one_iff.mp hrough).2 _ hq
    have he := Nat.div_mul_cancel hqj
    have hu := phi_of_dvd' (Nat.div_dvd_of_dvd hqj) hrough
    have hu₀ := (phi_eq_one_iff.mp hu).1
    have hlarge : topPrime (j / topPrime j) ≤ topPrime j := by
      apply Finset.sup_le
      intro r hr
      exact le_topPrime (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqj)
        (phi_eq_one_iff.mp hrough).1.ne' hr)
    have hsize : j / topPrime j ≤ X / sr2Z X ds4Theta := by
      have hz₀ : 0 < sr2Z X ds4Theta := z_pos hX
      apply (Nat.le_div_iff_mul_le hz₀).mpr
      calc
        _ ≤ j / topPrime j * topPrime j := Nat.mul_le_mul_left _ hqz
        _ = j := he
        _ ≤ X := (mem_Ioc.mp hi).2.trans hhi
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₀, hsize⟩, hu⟩,
      (mem_primeFibre hu₀).mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, hqz, hlarge⟩⟩
    simpa only [he] using hi
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hrough := (mem_filter.mp hu).2
    obtain ⟨hp, hi, hz, _⟩ := (mem_primeFibre (phi_eq_one_iff.mp hrough).1).mp hq
    exact mem_filter.mpr ⟨hi, phi_mul_prime' hrough hp hz⟩
  · intro j hj
    exact Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).1))
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hu₀ := (mem_Icc.mp (mem_filter.mp hu).1).1
    obtain ⟨hp, _, _, hlarge⟩ := (mem_primeFibre hu₀).mp hq
    rw [topPrime_mul_prime hu₀ hp hlarge, Nat.mul_div_cancel _ hp.pos]
  · intro j hj
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).1))]

/-- The class error is controlled by the nonprincipal twists. -/
lemma class_error_of_twists {τ : DSTable} {plus : Bool} {X lo hi d b : ℕ} [NeZero d] {E : ℝ}
    (hE : 0 ≤ E)
    (hunit : ∀ j, ds4W τ plus X j ≠ 0 → j.Coprime d)
    (htwist : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ j ∈ Ioc lo hi, dsWC (ds4W τ plus) X j * χ (j : ZMod d)‖ ≤ E) :
    ‖classSum (dsWC (ds4W τ plus) X) lo hi d b -
        (dsMassIv (ds4W τ plus) X lo hi : ℂ) * dens d b‖ ≤ E := by
  by_cases hb : b.Coprime d
  · have hbu := (ZMod.isUnit_iff_coprime b d).mpr hb
    have hφ : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    let S (χ : DirichletCharacter ℂ d) := ∑ j ∈ Ioc lo hi, dsWC (ds4W τ plus) X j * χ (j : ZMod d)
    let T (χ : DirichletCharacter ℂ d) := χ ((b : ZMod d)⁻¹) * S χ
    have hclass : (∑ χ, T χ) =
        (d.totient : ℂ) * classSum (dsWC (ds4W τ plus) X) lo hi d b := by
      simp only [T, S, mul_sum]
      rw [sum_comm]
      change _ = (d.totient : ℂ) * ∑ j ∈ (Ioc lo hi).filter (fun j => j ≡ b [MOD d]),
        dsWC (ds4W τ plus) X j
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) *
            (dsWC (ds4W τ plus) X j * χ (j : ZMod d))) =
          (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) * χ (j : ZMod d)) *
            dsWC (ds4W τ plus) X j by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu]
      have hiff : (b : ZMod d) = (j : ZMod d) ↔ j ≡ b [MOD d] :=
        eq_comm.trans (ZMod.natCast_eq_natCast_iff j b d)
      by_cases hj : j ≡ b [MOD d] <;> simp [hj, hiff]
    have hSone : S 1 = (dsMassIv (ds4W τ plus) X lo hi : ℂ) := by
      unfold S dsMassIv
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : ds4W τ plus X j = 0
      · simp [dsWC, hj]
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime j d).mpr (hunit j hj)), mul_one]
        rfl
    have hTone : T 1 = (d.totient : ℂ) * ((dsMassIv (ds4W τ plus) X lo hi : ℂ) * dens d b) := by
      have hbi : IsUnit ((b : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hbu
        rw [← hu, ZMod.inv_coe_unit]
        exact Units.isUnit _
      unfold T
      rw [hSone, MulChar.one_apply hbi, one_mul, dens, if_pos hb]
      have hφ' : (d.totient : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      field_simp
    have herr : (d.totient : ℂ) * (classSum (dsWC (ds4W τ plus) X) lo hi d b -
        (dsMassIv (ds4W τ plus) X lo hi : ℂ) * dens d b) =
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ := by
      rw [mul_sub, ← hclass, ← hTone, ← sum_erase_add univ T (mem_univ 1), add_sub_cancel_right]
    have hcard : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hnorm : ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ‖ ≤ (d.totient : ℝ) * E := by
      calc
        _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), E := by
          apply (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
          change ‖χ ((b : ZMod d)⁻¹) * S χ‖ ≤ E
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
            (htwist χ (mem_erase.mp hχ).1)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hE
          rw [← hcard]
          exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    rw [← herr, norm_mul, Complex.norm_natCast] at hnorm
    exact le_of_mul_le_mul_left hnorm hφ
  · rw [dens, if_neg hb, mul_zero, sub_zero, classSum]
    have hz : (∑ j ∈ (Ioc lo hi).filter (fun j => j ≡ b [MOD d]),
        dsWC (ds4W τ plus) X j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjb := (mem_filter.mp hj).2
      have hj₀ : ds4W τ plus X j = 0 := by
        by_contra hj₀
        have hu := (ZMod.isUnit_iff_coprime j d).mpr (hunit j hj₀)
        rw [(ZMod.natCast_eq_natCast_iff j b d).mpr hjb] at hu
        exact hb ((ZMod.isUnit_iff_coprime b d).mp hu)
      simp [dsWC, hj₀]
    rwa [hz, norm_zero]

end Ds4Signs

end
end Goldbach
