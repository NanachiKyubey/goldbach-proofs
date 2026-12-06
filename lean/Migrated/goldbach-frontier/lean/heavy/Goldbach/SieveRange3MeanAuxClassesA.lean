import Goldbach.SieveRange3MeanAuxSigns

/-! Residue classes of the physical weight: units, the reduction to nonprincipal twists, and
the fibres of the largest prime factor. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRange3Mean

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

lemma topPrime_lt_of_not_mem {u q : ℕ} (hq : 0 < q) (hle : topPrime u ≤ q) :
    q ∉ u.primeFactors ↔ topPrime u < q := by
  constructor
  · intro hn
    rcases u.primeFactors.eq_empty_or_nonempty with h | h
    · simpa [topPrime, h] using hq
    · exact lt_of_le_of_ne hle (fun he => hn (he ▸ topPrime_mem h))
  · exact fun h hm => (not_le_of_gt h) (le_topPrime hm)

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

def cofactorLimit3 (X : ℕ) : ℕ := X / 2 / sr2Z X sr3Theta

def cofactors3 (X : ℕ) : Finset ℕ :=
  (Icc 1 (cofactorLimit3 X)).filter fun u => srPhi (sr2Z X sr3Theta) u = 1

def primeFiberLo3 (X u : ℕ) : ℕ :=
  max (X / 4 / u) (max (sr2Z X sr3Theta - 1) (topPrime u - 1))

def primeFiber3 (X u : ℕ) : Finset ℕ :=
  (Ioc (primeFiberLo3 X u) (X / 2 / u)).filter Nat.Prime

lemma mem_primeFiber3 {X u q : ℕ} (hu : 0 < u) :
    q ∈ primeFiber3 X u ↔
      q.Prime ∧ u * q ∈ srI X ∧ sr2Z X sr3Theta ≤ q ∧ topPrime u ≤ q := by
  simp only [primeFiber3, primeFiberLo3, mem_filter, mem_Ioc, srI, max_lt_iff,
    Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu, Nat.mul_comm q u]
  constructor
  · rintro ⟨⟨⟨hlo, hz, hl⟩, hhi⟩, hp⟩
    have hq := hp.pos
    exact ⟨hp, ⟨hlo, hhi⟩, by omega, by omega⟩
  · rintro ⟨hp, ⟨hlo, hhi⟩, hz, hl⟩
    have hq := hp.pos
    exact ⟨⟨⟨hlo, by omega, by omega⟩, hhi⟩, hp⟩

/-- Regroup the twisted weight by the cofactor after removing one largest prime. -/
lemma twist_by_largest3 {X : ℕ} (hX : 4 ≤ X) {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hsupport : ∀ j, sr3W X j ≠ 0 → srPhi (sr2Z X sr3Theta) j = 1) :
    (∑ j ∈ srI X, sr3WC sr3W X j * χ (j : ZMod d)) =
      ∑ u ∈ cofactors3 X, ∑ q ∈ primeFiber3 X u,
        sr3WC sr3W X (u * q) * χ (↑(u * q) : ZMod d) := by
  have hrestrict : (∑ j ∈ srI X, sr3WC sr3W X j * χ (j : ZMod d)) =
      ∑ j ∈ (srI X).filter (fun j => srPhi (sr2Z X sr3Theta) j = 1),
        sr3WC sr3W X j * χ (j : ZMod d) := by
    refine (sum_subset (filter_subset _ _) (fun j hj hn => ?_)).symm
    have hz : sr3W X j = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj, hsupport j h⟩)
    simp [sr3WC, hz]
  rw [hrestrict, sum_sigma']
  have hfactor {j : ℕ} (hj : j ∈ srI X) : topPrime j ∈ j.primeFactors := by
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
    have hsize : j / topPrime j ≤ cofactorLimit3 X := by
      have hz₀ : 0 < sr2Z X sr3Theta := z_pos (by omega)
      apply (Nat.le_div_iff_mul_le hz₀).mpr
      calc
        _ ≤ j / topPrime j * topPrime j := Nat.mul_le_mul_left _ hqz
        _ = j := he
        _ ≤ X / 2 := (mem_Ioc.mp hi).2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₀, hsize⟩, hu⟩,
      (mem_primeFiber3 hu₀).mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, hqz, hlarge⟩⟩
    simpa only [he] using hi
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hrough := (mem_filter.mp hu).2
    obtain ⟨hp, hi, hz, _⟩ := (mem_primeFiber3 (phi_eq_one_iff.mp hrough).1).mp hq
    exact mem_filter.mpr ⟨hi, phi_mul_prime' hrough hp hz⟩
  · intro j hj
    exact Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).1))
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hu₀ := (mem_Icc.mp (mem_filter.mp hu).1).1
    obtain ⟨hp, _, _, hlarge⟩ := (mem_primeFiber3 hu₀).mp hq
    rw [topPrime_mul_prime hu₀ hp hlarge, Nat.mul_div_cancel _ hp.pos]
  · intro j hj
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).1))]

/-- The class error is controlled by the nonprincipal twists. -/
lemma class_error_of_twists3 {X d b : ℕ} [NeZero d] {E : ℝ} (hE : 0 ≤ E)
    (hunit : ∀ j, sr3W X j ≠ 0 → j.Coprime d)
    (htwist : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ j ∈ srI X, sr3WC sr3W X j * χ (j : ZMod d)‖ ≤ E) :
    ‖classSum (sr3WC sr3W X) (X / 4) (X / 2) d b - (sr3Mass sr3W X : ℂ) * dens d b‖ ≤ E := by
  by_cases hb : b.Coprime d
  · have hbu := (ZMod.isUnit_iff_coprime b d).mpr hb
    have hφ : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    let S (χ : DirichletCharacter ℂ d) := ∑ j ∈ srI X, sr3WC sr3W X j * χ (j : ZMod d)
    let T (χ : DirichletCharacter ℂ d) := χ ((b : ZMod d)⁻¹) * S χ
    have hclass : (∑ χ, T χ) =
        (d.totient : ℂ) * classSum (sr3WC sr3W X) (X / 4) (X / 2) d b := by
      simp only [T, S, mul_sum]
      rw [sum_comm]
      change _ = (d.totient : ℂ) * ∑ j ∈ (srI X).filter (fun j => j ≡ b [MOD d]), sr3WC sr3W X j
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) *
            (sr3WC sr3W X j * χ (j : ZMod d))) =
          (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) * χ (j : ZMod d)) * sr3WC sr3W X j by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu]
      have hiff : (b : ZMod d) = (j : ZMod d) ↔ j ≡ b [MOD d] :=
        eq_comm.trans (ZMod.natCast_eq_natCast_iff j b d)
      by_cases hj : j ≡ b [MOD d] <;> simp [hj, hiff]
    have hSone : S 1 = (sr3Mass sr3W X : ℂ) := by
      unfold S sr3Mass
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : sr3W X j = 0
      · simp [sr3WC, hj]
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime j d).mpr (hunit j hj)), mul_one]
        rfl
    have hTone : T 1 = (d.totient : ℂ) * ((sr3Mass sr3W X : ℂ) * dens d b) := by
      have hbi : IsUnit ((b : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hbu
        rw [← hu, ZMod.inv_coe_unit]
        exact Units.isUnit _
      unfold T
      rw [hSone, MulChar.one_apply hbi, one_mul, dens, if_pos hb]
      have hφ' : (d.totient : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      field_simp
    have herr : (d.totient : ℂ) * (classSum (sr3WC sr3W X) (X / 4) (X / 2) d b -
        (sr3Mass sr3W X : ℂ) * dens d b) =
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
    have hz : (∑ j ∈ (Ioc (X / 4) (X / 2)).filter (fun j => j ≡ b [MOD d]),
        sr3WC sr3W X j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjb := (mem_filter.mp hj).2
      have hj₀ : sr3W X j = 0 := by
        by_contra hj₀
        have hu := (ZMod.isUnit_iff_coprime j d).mpr (hunit j hj₀)
        rw [(ZMod.natCast_eq_natCast_iff j b d).mpr hjb] at hu
        exact hb ((ZMod.isUnit_iff_coprime b d).mp hu)
      simp [sr3WC, hj₀]
    rwa [hz, norm_zero]

end SieveRange3Mean

end
end Goldbach
