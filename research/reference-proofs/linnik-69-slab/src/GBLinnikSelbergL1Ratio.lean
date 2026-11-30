import Mathlib.Analysis.Real.Sqrt
import GBLinnikSelbergFiniteBlocks

open Finset
noncomputable section
namespace GBLinnikSelbergWeighted
open OAI.Problem337.SelbergOptimal

/-- Stronger integer row, with .851 retained in the normalized L1² charge. -/
def RatioRows (scale z : ℕ) : Prop :=
  ∀ k ∈ selbergMaskRows,
    (2041*k.2.1) * Aint scale z k.1 ^ 2 ≤
      (851*k.2.2) * scale * Gint scale z * (phiStarSet z).card^2

theorem weighted_L1_of_ratioRows
    (s good : BoundingSieve) {z scale bad : ℕ} (hz : 2 ≤ z) (hscale : 0 < scale)
    (hbad : bad ∣ s.prodPrimes) (hmax : bad ≤ 2^144)
    (hp : good.prodPrimes = s.prodPrimes / bad)
    (hPodd : Odd s.prodPrimes)
    (hPall : ∀ p, p.Prime → Odd p → p < z → p ∣ s.prodPrimes)
    (hν : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = 1 / ((p:ℝ)-1))
    (hνeq : good.nu = s.nu)
    (hνgood : ∀ d, d ∣ good.prodPrimes → good.nu d = (d.totient : ℝ)⁻¹)
    (hcert : RatioRows scale z) :
    Gexact z * (∑ d ∈ good.prodPrimes.divisors, |optimalWeight good (z-1) d|)^2 ≤
      (∏ p ∈ bad.primeFactors, (1 + 1 / ((p:ℝ)-2))) * ((851/1000:ℝ)*((phiStarSet z).card : ℝ)^2) := by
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
  let n : ℝ := Real.sqrt (851/1000) * ((phiStarSet z).card : ℝ)
  have hex : n^2=(851/1000:ℝ)*((phiStarSet z).card : ℝ)^2 := by
    unfold n
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have hden' : 0 < 851*k.2.2 := by
    have : ∀ k ∈ selbergMaskRows, 0 < 851*(k : ℕ × ℕ × ℕ).2.2 := by decide
    exact this k hkm
  have hI := of_directed_integer_row hscale hden' (hcert k hkm)
  have hm := mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ)≤851/1000)
  have ha : 0 < (k.2.2:ℝ) := by exact_mod_cast (show 0<k.2.2 by omega)
  have hR : ((2041*k.2.1 : ℕ) : ℝ)/(1000*k.2.2 : ℕ) * Aexact z k.1 ^ 2 ≤
      Gexact z * n^2 := by
    rw [hex]
    convert hm using 1 <;> push_cast <;> field_simp <;> ring
  rw [sum_abs_optimalWeight_totient good hlev hνgood,← hex]
  exact l1_budget_of_superset_cert _ _ _ _ _ _ _ hGpos hgood hF hA hAupper hupper hcomp hR

end GBLinnikSelbergWeighted
#print axioms GBLinnikSelbergWeighted.weighted_L1_of_ratioRows

namespace GBLinnikSelbergFiniteReference
open GBLinnikSelbergWeighted

def RatioVector (v : Vector ℕ 10) : Prop :=
  ∀ i : Fin 8,
    let k := selbergMaskRows[i.val]?.getD (1,1,1)
    (2041*k.2.1) * v[i.val+2]^2 ≤ (851*k.2.2) * scale * v[1] * v[0]^2

theorem ratioRows_of_vector {z : ℕ} (hz : 1 ≤ z) {v : Vector ℕ 10}
    (he : batchVector 1 z = v) (hv : RatioVector v) : RatioRows scale z := by
  intro k hk
  obtain ⟨i,hi,hik⟩ := List.mem_iff_getElem.mp hk
  have hi8 : i < 8 := hi
  have hki : selbergMaskRows[i]?.getD (1,1,1) = k := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some, hik]
  subst v
  simpa only [batchVector_get hz, batch_cnt, batch_G, batch_A, hki] using hv ⟨i,hi8⟩

end GBLinnikSelbergFiniteReference
#print axioms GBLinnikSelbergFiniteReference.ratioRows_of_vector
