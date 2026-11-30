import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundHarmonics
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Prime-Set `L²`/`L¹` Bridges & `spacingCoeffFast`/`meanSquareRootsFast` Soundness

Establishes:
1. Exact odd-prime window sets `qrOddPrimes`, tapered weights `taperedWeight`, and the
   `PrimeL2Bounds` interface with `mono_weight`, `mixed_char_l2_bound`, `mixed_char_l1_bound`,
   and 2-strip Minkowski helpers `union_l1_bound` / `union_l2_bound`.
2. Coarse upper bounds on `expPosHi20`, `expPosHi18`, and `logPosHi18` for range-safety side
   conditions.
3. Soundness of `spacingCoeffFast` and `meanSquareRootsFast` (`offMode = 0, 1, 2`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Prime Windows, Tapered Weights & `PrimeL2Bounds` Bridges -/

/-- Exact set of odd primes `p` in `(e^lo, e^hi]`. -/
def qrOddPrimes (lo hi : ℝ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.floor (Real.exp hi))).filter
    (fun p => p.Prime ∧ Odd p ∧ Real.exp lo < (p : ℝ))

theorem mem_qrOddPrimes {lo hi : ℝ} {p : ℕ} :
    p ∈ qrOddPrimes lo hi ↔ p.Prime ∧ Odd p ∧ Real.exp lo < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp hi := by
  unfold qrOddPrimes
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hle⟩, hpr, hodd, hgt⟩
    exact ⟨hpr, hodd, hgt, (Nat.le_floor_iff (Real.exp_pos hi).le).mp hle⟩
  · rintro ⟨hpr, hodd, hgt, hle⟩
    exact ⟨⟨hpr.two_le, (Nat.le_floor_iff (Real.exp_pos hi).le).mpr hle⟩, hpr, hodd, hgt⟩

theorem qrOddPrimes_empty_of_ge {lo hi : ℝ} (h : hi ≤ lo) : qrOddPrimes lo hi = ∅ := by
  ext p
  simp only [mem_qrOddPrimes, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, hgt, hle⟩
  have hexp : Real.exp hi ≤ Real.exp lo := Real.exp_le_exp.mpr h
  linarith

theorem qrOddPrimes_pos {lo hi : ℝ} {p : ℕ} (hp : p ∈ qrOddPrimes lo hi) : 0 < p :=
  (mem_qrOddPrimes.mp hp).1.pos

theorem qrOddPrimes_odd {lo hi : ℝ} {p : ℕ} (hp : p ∈ qrOddPrimes lo hi) : Odd p :=
  (mem_qrOddPrimes.mp hp).2.1

theorem qrOddPrimes_prime {lo hi : ℝ} {p : ℕ} (hp : p ∈ qrOddPrimes lo hi) : p.Prime :=
  (mem_qrOddPrimes.mp hp).1

theorem qrOddPrimes_log_mem {lo hi : ℝ} {p : ℕ} (hp : p ∈ qrOddPrimes lo hi) :
    lo < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ hi := by
  obtain ⟨hpr, _, hgt, hle⟩ := mem_qrOddPrimes.mp hp
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  exact ⟨(Real.lt_log_iff_exp_lt hpR).mpr hgt, (Real.log_le_iff_le_exp hpR).mpr hle⟩

theorem qrOddPrimes_sum_inv_le_Ioc (lo hi : ℝ) :
    ∑ p ∈ qrOddPrimes lo hi, (1 : ℝ) / (p : ℝ) ≤ sumInvPrimesIoc lo hi := by
  unfold qrOddPrimes sumInvPrimesIoc
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.2⟩

theorem qrOddPrimes_split {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    qrOddPrimes a b = qrOddPrimes a c ∪ qrOddPrimes c b ∧
    Disjoint (qrOddPrimes a c) (qrOddPrimes c b) := by
  have he1 : Real.exp a ≤ Real.exp c := Real.exp_le_exp.mpr hac
  have he2 : Real.exp c ≤ Real.exp b := Real.exp_le_exp.mpr hcb
  constructor
  · ext p
    simp only [mem_qrOddPrimes, Finset.mem_union]
    constructor
    · rintro ⟨hpr, hodd, hgt, hle⟩
      by_cases hc : (p : ℝ) ≤ Real.exp c
      · exact Or.inl ⟨hpr, hodd, hgt, hc⟩
      · exact Or.inr ⟨hpr, hodd, lt_of_not_ge hc, hle⟩
    · rintro (⟨hpr, hodd, hgt, hle⟩ | ⟨hpr, hodd, hgt, hle⟩)
      · exact ⟨hpr, hodd, hgt, hle.trans he2⟩
      · exact ⟨hpr, hodd, lt_of_le_of_lt he1 hgt, hle⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_qrOddPrimes.mp hp1).2.2.2
    have h2 := (mem_qrOddPrimes.mp hp2).2.2.1
    linarith

/-- Linearly tapered prime weight on `(e^cap, e^(cap + width)]`, equal to `1` for `log p ≤ cap`. -/
def taperedWeight (cap width : ℝ) (p : ℕ) : ℝ :=
  if Real.log (p : ℝ) ≤ cap then 1
  else max 0 ((cap + width - Real.log (p : ℝ)) / width)

theorem taperedWeight_nonneg (cap width : ℝ) (p : ℕ) : 0 ≤ taperedWeight cap width p := by
  unfold taperedWeight
  split_ifs
  · exact zero_le_one
  · exact le_max_left 0 _

theorem taperedWeight_le_one {cap width : ℝ} (hw : 0 < width) (p : ℕ) :
    taperedWeight cap width p ≤ 1 := by
  unfold taperedWeight
  split_ifs with h
  · exact le_rfl
  · refine max_le zero_le_one ?_
    rw [div_le_one hw]
    linarith

theorem taperedWeight_eq_one_of_le {cap width : ℝ} {p : ℕ} (h : Real.log (p : ℝ) ≤ cap) :
    taperedWeight cap width p = 1 := by
  unfold taperedWeight; simp [h]

theorem taperedWeight_le_of_ge {cap width a : ℝ} (hw : 0 < width) {p : ℕ}
    (hca : cap ≤ a) (hap : a ≤ Real.log (p : ℝ)) (hple : Real.log (p : ℝ) ≤ cap + width) :
    taperedWeight cap width p ≤ (cap + width - a) / width := by
  unfold taperedWeight
  split_ifs with h
  · have ha_eq : a = cap := le_antisymm (hap.trans h) hca
    rw [ha_eq, show cap + width - cap = width by ring, div_self hw.ne']
  · refine max_le (div_nonneg (by linarith) hw.le) ?_
    exact div_le_div_of_nonneg_right (by linarith) hw.le

/-- Certified diagonal and `2g`-spacing off-diagonal `L²` root bounds on `(P, w)`. -/
def PrimeL2Bounds (P : Finset ℕ) (w : ℕ → ℝ) (dRoot oRoot : ℝ) : Prop :=
  0 ≤ dRoot ∧ 0 ≤ oRoot ∧
  (∑ p ∈ P, (w p) ^ 2 / (p : ℝ) ≤ dRoot ^ 2) ∧
  (∀ g : ℕ, 0 < g → Odd g →
    ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
      w p * w q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ oRoot ^ 2 / (g : ℝ))

theorem PrimeL2Bounds.mono_weight {P : Finset ℕ} {w w' : ℕ → ℝ} {dRoot oRoot : ℝ}
    (h : PrimeL2Bounds P w dRoot oRoot)
    (hw0 : ∀ p ∈ P, 0 ≤ w' p) (hwle : ∀ p ∈ P, w' p ≤ w p) :
    PrimeL2Bounds P w' dRoot oRoot := by
  rcases h with ⟨hd0, ho0, hdiag, hoff⟩
  refine ⟨hd0, ho0, ?_, ?_⟩
  · refine (Finset.sum_le_sum fun p hp => ?_).trans hdiag
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
    exact pow_le_pow_left₀ (hw0 p hp) (hwle p hp) 2
  · intro g hg hodd
    refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_).trans (hoff g hg hodd)
    have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul (hwle p hp) (hwle q hqP) (hw0 q hqP) ((hw0 p hp).trans (hwle p hp))

private lemma odd_prod_of_prime_ge3 (S : Finset ℕ)
    (hpr : ∀ ℓ ∈ S, ℓ.Prime) (h3 : ∀ ℓ ∈ S, 3 ≤ ℓ) :
    0 < ∏ ℓ ∈ S, ℓ ∧ Odd (∏ ℓ ∈ S, ℓ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨one_pos, odd_one⟩
  | @insert ℓ s hℓs ih =>
    have hℓ_pr : ℓ.Prime := hpr ℓ (Finset.mem_insert_self ℓ s)
    have hℓ3 : 3 ≤ ℓ := h3 ℓ (Finset.mem_insert_self ℓ s)
    have hℓ_odd : Odd ℓ := hℓ_pr.odd_of_ne_two (by lia)
    have ⟨hs_pos, hs_odd⟩ := ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))
      (fun r hr => h3 r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hℓs]
    exact ⟨Nat.mul_pos hℓ_pr.pos hs_pos, hℓ_odd.mul hs_odd⟩

theorem PrimeL2Bounds.mixed_char_l2_bound {P : Finset ℕ} {a : ℕ → ℝ} {dRoot oRoot : ℝ}
    (h : PrimeL2Bounds P a dRoot oRoot) (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (ha0 : ∀ p ∈ P, 0 ≤ a p) (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    let avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
    avg ≤ effDiagFactor prim U_h * dRoot ^ 2 + (effSpaceFactor prim U_h / (d_t : ℝ)) * oRoot ^ 2 ∧
    Real.sqrt avg ≤
      Real.sqrt (effDiagFactor prim U_h) * dRoot +
      Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * oRoot := by
  rcases h with ⟨hd0, ho0, hdiag, hoff⟩
  have hmain := FiniteSlabs.mixed_char_l2_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj
    P hP_pos hP_cop a ha0 (dRoot ^ 2) (oRoot ^ 2) (sq_nonneg dRoot) (sq_nonneg oRoot) hdiag
    (fun G hG => by
      have hGU : G ⊆ U_h := Finset.mem_powerset.mp hG
      have ⟨hG_pos, hG_odd⟩ := odd_prod_of_prime_ge3 G (fun ℓ hℓ => hUh_pr ℓ (hGU hℓ))
        (fun ℓ hℓ => hUh3 ℓ (hGU hℓ))
      have ⟨hD_pos, hD_odd⟩ := odd_prod_of_prime_ge3 D_t hDt_pr hDt3
      have hbound := hoff ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ))
        (Nat.mul_pos hG_pos hD_pos) (hG_odd.mul hD_odd)
      simpa [Nat.cast_mul, Nat.cast_prod] using hbound) t
  simpa only [Real.sqrt_sq hd0, Real.sqrt_sq ho0] using hmain

theorem PrimeL2Bounds.mixed_char_l1_bound {P : Finset ℕ} {a : ℕ → ℝ} {dRoot oRoot : ℝ}
    (h : PrimeL2Bounds P a dRoot oRoot) (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (ha0 : ∀ p ∈ P, 0 ≤ a p) (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤
      effInterpWeight prim 0 U_h * dRoot +
      effInterpWeight prim (1 / 2) U_h * (d_t : ℝ) ^ (-(1 / 2 : ℝ)) * oRoot := by
  rcases h with ⟨hd0, ho0, hdiag, hoff⟩
  have hmain := FiniteSlabs.mixed_char_l1_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj
    P hP_pos hP_cop a ha0 (dRoot ^ 2) (oRoot ^ 2) (sq_nonneg dRoot) (sq_nonneg oRoot) hdiag
    (fun G hG => by
      have hGU : G ⊆ U_h := Finset.mem_powerset.mp hG
      have ⟨hG_pos, hG_odd⟩ := odd_prod_of_prime_ge3 G (fun ℓ hℓ => hUh_pr ℓ (hGU hℓ))
        (fun ℓ hℓ => hUh3 ℓ (hGU hℓ))
      have ⟨hD_pos, hD_odd⟩ := odd_prod_of_prime_ge3 D_t hDt_pr hDt3
      have hbound := hoff ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ))
        (Nat.mul_pos hG_pos hD_pos) (hG_odd.mul hD_odd)
      simpa [Nat.cast_mul, Nat.cast_prod] using hbound) t
  simpa only [Real.sqrt_sq hd0, Real.sqrt_sq ho0] using hmain

private lemma primeCharSum_union {S1 S2 : Finset ℕ} (hdisj : Disjoint S1 S2) (a : ℕ → ℝ)
    {d : ℕ} (χ : DirichletCharacter ℂ d) (t : ℝ) :
    primeCharSum (S1 ∪ S2) a χ t = primeCharSum S1 a χ t + primeCharSum S2 a χ t :=
  Finset.sum_union hdisj

theorem PrimeL2Bounds.union_l1_bound {S1 S2 : Finset ℕ} {a : ℕ → ℝ} {d1 o1 d2 o2 : ℝ}
    (hdisjS : Disjoint S1 S2)
    (h1 : PrimeL2Bounds S1 a d1 o1) (h2 : PrimeL2Bounds S2 a d2 o2) (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (hS_pos : ∀ p ∈ S1 ∪ S2, 0 < p)
    (hS_cop : ∀ p ∈ S1 ∪ S2, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (ha0 : ∀ p ∈ S1 ∪ S2, 0 ≤ a p) (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum (S1 ∪ S2) a (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤
      effInterpWeight prim 0 U_h * (d1 + d2) +
      effInterpWeight prim (1 / 2) U_h * (d_t : ℝ) ^ (-(1 / 2 : ℝ)) * (o1 + o2) := by
  intro u_h d_t
  have hphi_pos : 0 < ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
    linarith
  have htri :
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum (S1 ∪ S2) a (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤
      (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum S1 a (coprimeDirichletCharMul ψ_h χ_t) t‖) +
      (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum S2 a (coprimeDirichletCharMul ψ_h χ_t) t‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ψ_h _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun χ_t _ => ?_
    rw [primeCharSum_union hdisjS]
    exact norm_add_le _ _
  have hb1 := h1.mixed_char_l1_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj
    (fun p hp => hS_pos p (Finset.mem_union_left _ hp))
    (fun p hp => hS_cop p (Finset.mem_union_left _ hp))
    (fun p hp => ha0 p (Finset.mem_union_left _ hp)) t
  have hb2 := h2.mixed_char_l1_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj
    (fun p hp => hS_pos p (Finset.mem_union_right _ hp))
    (fun p hp => hS_cop p (Finset.mem_union_right _ hp))
    (fun p hp => ha0 p (Finset.mem_union_right _ hp)) t
  have hscaled := mul_le_mul_of_nonneg_left htri (div_nonneg zero_le_one hphi_pos.le)
  rw [mul_add] at hscaled
  linarith

private lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hsf : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsg : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hrhs : 0 ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  have hcs : ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s f g
    have hprod_nn : 0 ≤ ∑ i ∈ s, f i * g i := Finset.sum_nonneg fun i hi => mul_nonneg (hf i hi) (hg i hi)
    rw [← Real.sqrt_mul hsf, ← Real.sqrt_sq hprod_nn]
    exact Real.sqrt_le_sqrt hsq
  have hexp : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, f i * g i) + (∑ i ∈ s, g i ^ 2) := by
    calc ∑ i ∈ s, (f i + g i) ^ 2
        = ∑ i ∈ s, (f i ^ 2 + 2 * (f i * g i) + g i ^ 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i ∈ s, f i ^ 2) + (∑ i ∈ s, 2 * (f i * g i)) + (∑ i ∈ s, g i ^ 2) := by
            simp [Finset.sum_add_distrib]
      _ = _ := by rw [← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hsf, Real.sq_sqrt hsg]
  linarith

theorem PrimeL2Bounds.union_l2_bound {S1 S2 : Finset ℕ} {a : ℕ → ℝ} {d1 o1 d2 o2 : ℝ}
    (hdisjS : Disjoint S1 S2)
    (h1 : PrimeL2Bounds S1 a d1 o1) (h2 : PrimeL2Bounds S2 a d2 o2) (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (hS_pos : ∀ p ∈ S1 ∪ S2, 0 < p)
    (hS_cop : ∀ p ∈ S1 ∪ S2, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (ha0 : ∀ p ∈ S1 ∪ S2, 0 ≤ a p) (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    let avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum (S1 ∪ S2) a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
    Real.sqrt avg ≤
      Real.sqrt (effDiagFactor prim U_h) * (d1 + d2) +
      Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * (o1 + o2) := by
  intro u_h d_t avg
  set c := 1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))
  have hc_nn : 0 ≤ c := by
    have h1p : 0 < ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
      linarith
    have h2p : 0 < ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
      linarith
    positivity
  set S_idx := ((Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive)) ×ˢ
    (Finset.univ : Finset (DirichletCharacter ℂ d_t))
  let f1 := fun pair : DirichletCharacter ℂ u_h × DirichletCharacter ℂ d_t =>
    ‖primeCharSum S1 a (coprimeDirichletCharMul pair.1 pair.2) t‖
  let f2 := fun pair : DirichletCharacter ℂ u_h × DirichletCharacter ℂ d_t =>
    ‖primeCharSum S2 a (coprimeDirichletCharMul pair.1 pair.2) t‖
  have hle_sum :
      ∑ pair ∈ S_idx, ‖primeCharSum (S1 ∪ S2) a (coprimeDirichletCharMul pair.1 pair.2) t‖ ^ 2 ≤
      ∑ pair ∈ S_idx, (f1 pair + f2 pair) ^ 2 := by
    refine Finset.sum_le_sum fun pair _ => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [primeCharSum_union hdisjS]
    exact norm_add_le _ _
  have havg_eq : avg = c * ∑ pair ∈ S_idx,
      ‖primeCharSum (S1 ∪ S2) a (coprimeDirichletCharMul pair.1 pair.2) t‖ ^ 2 := by
    dsimp [avg, c, S_idx]; rw [Finset.sum_product]
  have hmink : Real.sqrt avg ≤
      Real.sqrt (c * ∑ pair ∈ S_idx, f1 pair ^ 2) +
      Real.sqrt (c * ∑ pair ∈ S_idx, f2 pair ^ 2) := by
    rw [havg_eq, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg c)
    exact (Real.sqrt_le_sqrt hle_sum).trans
      (sqrt_sum_add_sq_le S_idx f1 f2 (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
  have hb1 := (h1.mixed_char_l2_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj
    (fun p hp => hS_pos p (Finset.mem_union_left _ hp))
    (fun p hp => hS_cop p (Finset.mem_union_left _ hp))
    (fun p hp => ha0 p (Finset.mem_union_left _ hp)) t).2
  have hb2 := (h2.mixed_char_l2_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj
    (fun p hp => hS_pos p (Finset.mem_union_right _ hp))
    (fun p hp => hS_cop p (Finset.mem_union_right _ hp))
    (fun p hp => ha0 p (Finset.mem_union_right _ hp)) t).2
  have heq1 : c * ∑ pair ∈ S_idx, f1 pair ^ 2 =
      c * ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum S1 a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
    dsimp [S_idx, f1]; rw [Finset.sum_product]
  have heq2 : c * ∑ pair ∈ S_idx, f2 pair ^ 2 =
      c * ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum S2 a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
    dsimp [S_idx, f2]; rw [Finset.sum_product]
  rw [heq1, heq2] at hmink
  dsimp only [c, d_t] at hmink hb1 hb2 ⊢
  linarith

/-! ## Section 2: Coarse Upper Bounds for `expPosHi20`, `expPosHi18`, `logPosHi18` -/

theorem ratQ_hsmall_of_le {a : RatQ} (ha : a.isNonneg = true) (hle : a.val ≤ 10000) :
    16 * a.num.toNat ≤ a.den * 2 ^ 64 := by
  have hwf : a.WF := RatQ.wf_of_isNonneg ha
  have hnum0 : 0 ≤ a.num := RatQ.num_nonneg_of_isNonneg ha
  have hval : (a.num.toNat : ℝ) / (a.den : ℝ) ≤ 10000 := by
    rwa [RatQ.toNat_num_div_den hnum0]
  have hnat : (a.num.toNat : ℝ) ≤ 10000 * (a.den : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hwf)).mp hval
  have hnat' : a.num.toNat ≤ 10000 * a.den := by exact_mod_cast hnat
  lia

private theorem swExpHalvings_le : ∀ (f n num den2k k : ℕ),
    n ≤ f → 16 * num ≤ den2k * 2 ^ n →
    let k' := swExpHalvings f num den2k k
    k ≤ k' ∧ k' ≤ k + n ∧ 16 * num ≤ den2k * 2 ^ (k' - k)
  | f, 0, num, den2k, k, _, hle => by
    have h16 : 16 * num ≤ den2k := by simpa using hle
    cases f with
    | zero => simp [swExpHalvings, h16]
    | succ f' =>
      simp only [swExpHalvings, Nat.ble_eq, h16, ↓reduceIte,
        Nat.add_zero, Nat.sub_self, pow_zero, mul_one]
      exact ⟨le_rfl, le_rfl, trivial⟩
  | 0, n + 1, _, _, _, hnf, _ => by lia
  | f + 1, n + 1, num, den2k, k, hnf, hle => by
    unfold swExpHalvings
    by_cases h16 : 16 * num ≤ den2k
    · simp only [Nat.ble_eq, h16, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      exact ⟨le_rfl, by lia, trivial⟩
    · simp only [Nat.ble_eq, h16, ↓reduceIte]
      have hle' : 16 * num ≤ (2 * den2k) * 2 ^ n := by
        rw [pow_succ'] at hle; linarith
      obtain ⟨h1, h2, h3⟩ := swExpHalvings_le f n num (2 * den2k) (k + 1) (by lia) hle'
      refine ⟨by lia, by lia, ?_⟩
      have hpow : 2 ^ (swExpHalvings f num (2 * den2k) (k + 1) - k) =
          2 * 2 ^ (swExpHalvings f num (2 * den2k) (k + 1) - (k + 1)) := by
        have hsub : swExpHalvings f num (2 * den2k) (k + 1) - k =
            (swExpHalvings f num (2 * den2k) (k + 1) - (k + 1)) + 1 := by lia
        rw [hsub, pow_succ']
      rw [hpow]; linarith

private theorem ceilDiv_le_add_one {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) :
    ceilDiv n d * d ≤ n + d - 1 := by
  cases n with
  | negSucc _ => lia
  | ofNat nn =>
    cases d with
    | negSucc _ => lia
    | ofNat dd =>
      cases dd with
      | zero => lia
      | succ d' =>
        simp only [ceilDiv]
        have h := Nat.div_mul_le_self (nn + d') (d' + 1)
        change (((nn + d') / (d' + 1) : ℕ) : ℤ) * ((d' + 1 : ℕ) : ℤ) ≤ (nn : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1
        lia

private theorem swDownCeil_bounds : ∀ (f : ℕ) (m e : ℤ), 0 ≤ m →
    let r := swDownCeil f m e
    0 ≤ r.1 ∧ e ≤ r.2 ∧ r.2 ≤ e + f ∧
    (r.1 : ℝ) * (10 : ℝ) ^ r.2 ≤ ((1000001 / 1000000 : ℝ) ^ f) * ((m : ℝ) * (10 : ℝ) ^ e)
  | 0, m, e, hm => by simp [swDownCeil, hm]
  | f + 1, m, e, hm => by
    unfold swDownCeil
    by_cases hbig : SW_NORM_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hbig, ↓reduceIte]
      have hm'_nn : 0 ≤ ceilDiv m 10 := ceilDiv_nonneg_int hm (by norm_num)
      obtain ⟨h1, h2, h3, h4⟩ := swDownCeil_bounds f (ceilDiv m 10) (e + 1) hm'_nn
      refine ⟨h1, by lia, by lia, h4.trans ?_⟩
      have hcd := ceilDiv_le_add_one hm (by norm_num : (0 : ℤ) < 10)
      have hcdR : (ceilDiv m 10 : ℝ) * 10 ≤ (m : ℝ) + 9 := by
        have h' : (ceilDiv m 10 : ℝ) * 10 ≤ (m : ℝ) + 10 - 1 := by exact_mod_cast hcd
        linarith
      have hbigR : (10 : ℝ) ^ (23 : ℕ) ≤ (m : ℝ) := by
        have : ((10 : ℤ) ^ 23 : ℤ) ≤ m := by exact_mod_cast hbig
        exact_mod_cast this
      have hstep : (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) ≤
          (1000001 / 1000000 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e) := by
        rw [zpow_add_one₀ (by norm_num : (10 : ℝ) ≠ 0)]
        have hmul : (ceilDiv m 10 : ℝ) * 10 ≤ (1000001 / 1000000 : ℝ) * (m : ℝ) := by
          have : (9 : ℝ) ≤ (1 / 1000000 : ℝ) * (m : ℝ) := by
            have h10 : (9000000 : ℝ) ≤ (10 : ℝ) ^ (23 : ℕ) := by norm_num
            linarith
          linarith
        calc (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * 10)
            = ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e := by ring
          _ ≤ ((1000001 / 1000000 : ℝ) * (m : ℝ)) * (10 : ℝ) ^ e :=
              mul_le_mul_of_nonneg_right hmul (zpow_nonneg (by norm_num) e)
          _ = _ := by ring
      calc (1000001 / 1000000 : ℝ) ^ f * ((ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1))
          ≤ (1000001 / 1000000 : ℝ) ^ f * ((1000001 / 1000000 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (1000001 / 1000000 : ℝ) ^ (f + 1) * ((m : ℝ) * (10 : ℝ) ^ e) := by
            rw [pow_succ]; ring
    · simp only [bleInt_eq, decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hm, le_rfl, by lia, ?_⟩
      have hge1 : (1 : ℝ) ≤ (1000001 / 1000000 : ℝ) ^ (f + 1) :=
        one_le_pow₀ (by norm_num)
      have hv_nn : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e :=
        mul_nonneg (by exact_mod_cast hm) (zpow_nonneg (by norm_num) e)
      nlinarith only [hge1, hv_nn]

private lemma pow64_drift_le : (1000001 / 1000000 : ℝ) ^ (64 : ℕ) ≤ (1001 / 1000 : ℝ) := by
  have h1 : (1000001 / 1000000 : ℝ) ^ (2 : ℕ) ≤ 1000003 / 1000000 := by norm_num
  have h2 : (1000001 / 1000000 : ℝ) ^ (4 : ℕ) ≤ 1000007 / 1000000 := by
    have : ((1000001 / 1000000 : ℝ) ^ 2) ^ 2 ≤ (1000003 / 1000000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    norm_num at this ⊢
  have h3 : (1000001 / 1000000 : ℝ) ^ (8 : ℕ) ≤ 1000015 / 1000000 := by
    have : ((1000001 / 1000000 : ℝ) ^ 4) ^ 2 ≤ (1000007 / 1000000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    norm_num at this ⊢
  have h4 : (1000001 / 1000000 : ℝ) ^ (16 : ℕ) ≤ 1000031 / 1000000 := by
    have : ((1000001 / 1000000 : ℝ) ^ 8) ^ 2 ≤ (1000015 / 1000000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    norm_num at this ⊢
  have h5 : (1000001 / 1000000 : ℝ) ^ (32 : ℕ) ≤ 1000063 / 1000000 := by
    have : ((1000001 / 1000000 : ℝ) ^ 16) ^ 2 ≤ (1000031 / 1000000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    norm_num at this ⊢
  have h6 : ((1000001 / 1000000 : ℝ) ^ 32) ^ 2 ≤ (1000063 / 1000000) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h5 2
  have hpow : ((1000001 / 1000000 : ℝ) ^ (32 : ℕ)) ^ (2 : ℕ) = (1000001 / 1000000 : ℝ) ^ (64 : ℕ) := by
    rw [← pow_mul]
  rw [hpow] at h6
  linarith [show ((1000063 / 1000000 : ℝ) ^ 2) ≤ 1001 / 1000 by norm_num]

private theorem swSquareHi_bounds : ∀ (k : ℕ) (m e : ℤ), 0 ≤ m →
    let r := swSquareHi k m e
    0 ≤ r.1 ∧ (2 : ℤ) ^ k * e ≤ r.2 ∧ r.2 ≤ (2 : ℤ) ^ k * (e + 64) ∧
    (1001 / 1000 : ℝ) * ((r.1 : ℝ) * (10 : ℝ) ^ r.2) ≤
      ((1001 / 1000 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) ^ (2 ^ k)
  | 0, m, e, hm => by simp [swSquareHi, hm]
  | k + 1, m, e, hm => by
    unfold swSquareHi
    have hdc := swDownCeil_bounds 64 (m * m) (2 * e) (mul_nonneg hm hm)
    generalize swDownCeil 64 (m * m) (2 * e) = p at hdc ⊢
    obtain ⟨hp_nn, hp_lo, hp_hi, hp_val⟩ := hdc
    obtain ⟨h1, h2, h3, h4⟩ := swSquareHi_bounds k p.1 p.2 hp_nn
    have hpow2 : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := pow_succ 2 k
    have h2k_nn : (0 : ℤ) ≤ (2 : ℤ) ^ k := pow_nonneg (by norm_num) k
    refine ⟨h1, ?_, ?_, h4.trans ?_⟩
    · rw [hpow2, mul_assoc]; exact (mul_le_mul_of_nonneg_left hp_lo h2k_nn).trans h2
    · rw [hpow2]
      have hstep : p.2 + 64 ≤ 2 * (e + 64) := by lia
      exact h3.trans (by
        have := mul_le_mul_of_nonneg_left hstep h2k_nn
        linarith)
    · have hbase : (1001 / 1000 : ℝ) * ((p.1 : ℝ) * (10 : ℝ) ^ p.2) ≤
          ((1001 / 1000 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) ^ 2 := by
        have hsq : ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by
          push_cast; rw [mul_comm (2 : ℤ) e, zpow_mul, zpow_two]; ring
        rw [hsq] at hp_val
        have hsq_nn : 0 ≤ ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := sq_nonneg _
        have h1' : (p.1 : ℝ) * (10 : ℝ) ^ p.2 ≤ (1001 / 1000 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 :=
          hp_val.trans (mul_le_mul_of_nonneg_right pow64_drift_le hsq_nn)
        nlinarith only [h1']
      have hnn : 0 ≤ (1001 / 1000 : ℝ) * ((p.1 : ℝ) * (10 : ℝ) ^ p.2) :=
        mul_nonneg (by norm_num) (mul_nonneg (by exact_mod_cast hp_nn) (zpow_nonneg (by norm_num) _))
      calc ((1001 / 1000 : ℝ) * ((p.1 : ℝ) * (10 : ℝ) ^ p.2)) ^ (2 ^ k)
          ≤ (((1001 / 1000 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) ^ 2) ^ (2 ^ k) :=
            pow_le_pow_left₀ hnn hbase (2 ^ k)
        _ = ((1001 / 1000 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) ^ (2 ^ (k + 1)) := by
            rw [← pow_mul, pow_succ']

private theorem swExpTaylorHi_potential : ∀ (f j num den2k term acc : ℕ),
    0 < den2k → 1 ≤ j → 16 * num ≤ den2k →
    let r := swExpTaylorHi f j num den2k term acc
    15 * r.2 + r.1 ≤ 15 * acc + term + 16 * f
  | 0, _, _, _, _, _, _, _, _ => by simp [swExpTaylorHi]
  | f + 1, j, num, den2k, term, acc, hden, hj, h16 => by
    unfold swExpTaylorHi
    set d := den2k * j
    have hd : 0 < d := Nat.mul_pos hden (by lia)
    have hnext : 16 * swCeilDivN (term * num) d ≤ term + 16 := by
      unfold swCeilDivN
      have hle : term * num ≤ (term / 16 + 1) * d := by
        have h1 : 16 * (term * num) ≤ term * den2k := by
          calc 16 * (term * num) = term * (16 * num) := by ring
            _ ≤ term * den2k := Nat.mul_le_mul_left term h16
        have h2 : term * den2k ≤ 16 * (term / 16 + 1) * d := by
          have ht : term ≤ 16 * (term / 16 + 1) := by lia
          have hdj : den2k ≤ d := Nat.le_mul_of_pos_right den2k (by lia)
          exact Nat.mul_le_mul ht hdj
        lia
      have hq : (term * num + d - 1) / d ≤ term / 16 + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hd]; lia
      lia
    have ih := swExpTaylorHi_potential f (j + 1) num den2k
      (swCeilDivN (term * num) d) (acc + swCeilDivN (term * num) d) hden (by lia) h16
    dsimp only at ih ⊢
    lia

theorem expPosHi20_exp_and_val_le {num den : ℕ} (hden : 0 < den)
    (hle : 16 * num ≤ den * 2 ^ 10) :
    let r := expPosHi20 num den;
    -(2 ^ 60 : ℤ) < r.2 ∧ r.2 < 2 ^ 60 ∧
    (r.1 : ℝ) * (10 : ℝ) ^ r.2 ≤ (2 : ℝ) ^ (114 : ℕ) := by
  unfold expPosHi20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hsw : ((SW_PREC : ℤ) : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [SW_PREC_eq_pow]; norm_num
    rw [hsw, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]
    norm_num
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hk_le, h16⟩ := swExpHalvings_le 64 10 num den 0 (by lia) hle
    set k := swExpHalvings 64 num den 0
    have hk10 : k ≤ 10 := by simpa [k] using hk_le
    have h16' : 16 * num ≤ den * 2 ^ k := by simpa [k] using h16
    set den2k := den * 2 ^ k
    have hden2k : 0 < den2k := Nat.mul_pos hden (pow_pos two_pos k)
    have hpot := swExpTaylorHi_potential 16 1 num den2k SW_PREC SW_PREC hden2k le_rfl h16'
    generalize swExpTaylorHi 16 1 num den2k SW_PREC SW_PREC = tpair at hpot ⊢
    rcases tpair with ⟨lastTerm, sumTerms⟩
    dsimp only at hpot ⊢
    set rem := swCeilDivN (lastTerm * num * 18) (den2k * 17 * 17)
    have hrem : 15 * rem ≤ lastTerm + 15 := by
      unfold rem swCeilDivN
      set D := den2k * 17 * 17
      have hD : 0 < D := by positivity
      have hmul : lastTerm * num * 18 ≤ (lastTerm / 15 + 1) * D := by
        have h1 : 15 * (lastTerm * num * 18) ≤ lastTerm * D := by
          have : 15 * (num * 18) ≤ 17 * (16 * num) := by lia
          calc 15 * (lastTerm * num * 18) = lastTerm * (15 * (num * 18)) := by ring
            _ ≤ lastTerm * (17 * (16 * num)) := Nat.mul_le_mul_left lastTerm this
            _ ≤ lastTerm * (17 * den2k) := Nat.mul_le_mul_left lastTerm (Nat.mul_le_mul_left 17 h16')
            _ ≤ lastTerm * D := Nat.mul_le_mul_left lastTerm (by dsimp [D]; lia)
        have h2 : lastTerm * D ≤ 15 * (lastTerm / 15 + 1) * D :=
          Nat.mul_le_mul_right D (by lia)
        lia
      have hq : (lastTerm * num * 18 + D - 1) / D ≤ lastTerm / 15 + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hD]; lia
      lia
    have hm0_le : 15 * (sumTerms + rem) ≤ 16 * SW_PREC + 271 := by lia
    have hsq := swSquareHi_bounds k ((sumTerms + rem : ℕ) : ℤ) (-22) (Nat.cast_nonneg _)
    rcases hsq with ⟨_, he_lo, he_hi, hval⟩
    have h2k_le : (2 : ℤ) ^ k ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) hk10
    refine ⟨?_, ?_, ?_⟩
    · have : -(22 : ℤ) * (2 : ℤ) ^ 10 ≤ (2 : ℤ) ^ k * (-22) := by nlinarith only [h2k_le]
      linarith
    · have : (2 : ℤ) ^ k * ((-22 : ℤ) + 64) ≤ (2 : ℤ) ^ 10 * 42 := by nlinarith only [h2k_le]
      linarith
    · have hv0 : (((sumTerms + rem : ℕ) : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ 107 / 100 := by
        have hswR : (SW_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by exact_mod_cast SW_PREC_eq_pow
        have hm0R : (15 : ℝ) * ((sumTerms + rem : ℕ) : ℝ) ≤ 16 * (SW_PREC : ℝ) + 271 := by
          exact_mod_cast hm0_le
        rw [Int.cast_natCast, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
          ← hswR, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
        have hsw_big : (100000 : ℝ) ≤ (SW_PREC : ℝ) := by rw [hswR]; norm_num
        linarith
      have hbase : (1001 / 1000 : ℝ) * ((((sumTerms + rem : ℕ) : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ)) ≤
          1072 / 1000 := by linarith
      have hpow_le : ((1001 / 1000 : ℝ) * ((((sumTerms + rem : ℕ) : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ))) ^
          (2 ^ k) ≤ (1072 / 1000 : ℝ) ^ (2 ^ 10) := by
        have h1 : ((1001 / 1000 : ℝ) * ((((sumTerms + rem : ℕ) : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ))) ^
            (2 ^ k) ≤ (1072 / 1000 : ℝ) ^ (2 ^ k) :=
          pow_le_pow_left₀ (by positivity) hbase _
        have h2 : (1072 / 1000 : ℝ) ^ (2 ^ k) ≤ (1072 / 1000 : ℝ) ^ (2 ^ 10) :=
          pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk10)
        exact h1.trans h2
      have h1072 : (1072 / 1000 : ℝ) ^ (2 ^ 10 : ℕ) ≤ (2 : ℝ) ^ (114 : ℕ) := by
        have h9 : (1072 / 1000 : ℝ) ^ (9 : ℕ) ≤ 2 := by norm_num
        have h7 : (1072 / 1000 : ℝ) ^ (7 : ℕ) ≤ 2 := by norm_num
        calc (1072 / 1000 : ℝ) ^ (2 ^ 10 : ℕ)
            = ((1072 / 1000 : ℝ) ^ (9 : ℕ)) ^ (113 : ℕ) * (1072 / 1000 : ℝ) ^ (7 : ℕ) := by
              rw [← pow_mul, ← pow_add]; norm_num
          _ ≤ (2 : ℝ) ^ (113 : ℕ) * 2 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) h9 113) h7 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (114 : ℕ) := by ring
      have hcomb := hval.trans (hpow_le.trans h1072)
      have hv_nn : 0 ≤ ((swSquareHi k ((sumTerms + rem : ℕ) : ℤ) (-22)).1 : ℝ) *
          (10 : ℝ) ^ (swSquareHi k ((sumTerms + rem : ℕ) : ℤ) (-22)).2 := by
        have hnn := (swSquareHi_bounds k ((sumTerms + rem : ℕ) : ℤ) (-22) (Nat.cast_nonneg _)).1
        exact mul_nonneg (by exact_mod_cast hnn) (zpow_nonneg (by norm_num) _)
      linarith

theorem expPosHi18_le_pow2 {num den : ℕ} (hden : 0 < den)
    (hle : 16 * num ≤ den * 2 ^ 10) :
    (expPosHi18 num den : ℝ) / (SW18 : ℝ) ≤ (2 : ℝ) ^ (115 : ℕ) := by
  unfold expPosHi18
  obtain ⟨he_lo, he_hi, hval⟩ := expPosHi20_exp_and_val_le hden hle
  have hexp := expPosHi20_sound hden (hle.trans (Nat.mul_le_mul_left den (Nat.pow_le_pow_right (by norm_num) (by lia))))
  generalize expPosHi20 num den = r at he_lo he_hi hval hexp ⊢
  rcases r with ⟨m, e⟩
  dsimp only at he_lo he_hi hval hexp ⊢
  have hm_nn : 0 ≤ m := hexp.1.le
  have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
  by_cases hs : 0 ≤ e + 18
  · simp only [bleInt_eq, decide_eq_true hs, ↓reduceIte]
    have hlt : (e + 18).toNat < 2 ^ 64 := by lia
    have hpow := swPow10Int_real hlt
    have hsh : ((e + 18).toNat : ℤ) = e + 18 := Int.toNat_of_nonneg hs
    have heq : ((m * swPow10Int (e + 18).toNat : ℤ) : ℝ) / (SW18 : ℝ) = (m : ℝ) * (10 : ℝ) ^ e := by
      push_cast; rw [hpow, SW18_real_eq_pow, ← zpow_natCast (10 : ℝ) (e + 18).toNat, hsh,
        ← zpow_natCast (10 : ℝ) 18, mul_div_assoc, ← zpow_sub₀ h10_ne]
      congr 2; lia
    rw [heq]
    exact hval.trans (by norm_num)
  · simp only [bleInt_eq, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
    have hlt : (-(e + 18)).toNat < 2 ^ 64 := by lia
    have hpow := swPow10Int_real hlt
    have hpow_pos := swPow10Int_pos hlt
    have hsh : ((-(e + 18)).toNat : ℤ) = -(e + 18) := Int.toNat_of_nonneg (by lia)
    have hcd := ceilDiv_le_add_one hm_nn hpow_pos
    have hcdR : (ceilDiv m (swPow10Int (-(e + 18)).toNat) : ℝ) ≤
        (m : ℝ) / (swPow10Int (-(e + 18)).toNat : ℝ) + 1 := by
      have hpR : (0 : ℝ) < (swPow10Int (-(e + 18)).toNat : ℝ) := by exact_mod_cast hpow_pos
      rw [← mul_le_mul_iff_left₀ hpR, add_mul, div_mul_cancel₀ _ hpR.ne', one_mul]
      have : (ceilDiv m (swPow10Int (-(e + 18)).toNat) : ℝ) * (swPow10Int (-(e + 18)).toNat : ℝ) ≤
          (m : ℝ) + (swPow10Int (-(e + 18)).toNat : ℝ) - 1 := by exact_mod_cast hcd
      linarith
    have heq : ((m : ℝ) / (swPow10Int (-(e + 18)).toNat : ℝ)) / (SW18 : ℝ) = (m : ℝ) * (10 : ℝ) ^ e := by
      rw [hpow, SW18_real_eq_pow, div_div, ← zpow_natCast (10 : ℝ) (-(e + 18)).toNat, hsh,
        ← zpow_natCast (10 : ℝ) 18, ← zpow_add₀ h10_ne, div_eq_mul_inv, ← zpow_neg]
      congr 2; lia
    calc (ceilDiv m (swPow10Int (-(e + 18)).toNat) : ℝ) / (SW18 : ℝ)
        ≤ ((m : ℝ) / (swPow10Int (-(e + 18)).toNat : ℝ) + 1) / (SW18 : ℝ) :=
          div_le_div_of_nonneg_right hcdR SW18_real_pos.le
      _ = (m : ℝ) * (10 : ℝ) ^ e + 1 / (SW18 : ℝ) := by rw [add_div, heq]
      _ ≤ (2 : ℝ) ^ (114 : ℕ) + 1 := by
          have : (1 : ℝ) / (SW18 : ℝ) ≤ 1 := by rw [div_le_one SW18_real_pos]; rw [SW18_real_eq_pow]; norm_num
          linarith
      _ ≤ (2 : ℝ) ^ (115 : ℕ) := by norm_num

private theorem swLog2Floor_snd_le : ∀ (f num d2k k : ℕ),
    (swLog2Floor f num d2k k).2 ≤ k + f
  | 0, _, _, k => by simp [swLog2Floor]
  | f + 1, num, d2k, k => by
    unfold swLog2Floor
    split_ifs
    · have ih := swLog2Floor_snd_le f num (2 * d2k) (k + 1); lia
    · lia

private theorem swAtanh2HiLoop_le : ∀ (f j u w pwr acc : ℕ),
    0 < w → u ≤ w →
    let r := swAtanh2HiLoop f j u w pwr acc
    r.1 ≤ pwr ∧ r.2 ≤ acc + f * pwr
  | 0, _, _, _, _, _, _, _ => by simp [swAtanh2HiLoop]
  | f + 1, j, u, w, pwr, acc, hw, huw => by
    unfold swAtanh2HiLoop
    have hterm : swCeilDivN pwr (2 * j + 1) ≤ pwr := by
      unfold swCeilDivN
      rw [Nat.div_le_iff_le_mul_add_pred (by lia)]
      have h1 : pwr ≤ pwr * (2 * j + 1) := Nat.le_mul_of_pos_right pwr (by lia)
      lia
    have hnext : swCeilDivN (pwr * u * u) (w * w) ≤ pwr := by
      unfold swCeilDivN
      have hww : 0 < w * w := Nat.mul_pos hw hw
      rw [Nat.div_le_iff_le_mul_add_pred hww]
      have h1 : pwr * u * u ≤ pwr * (w * w) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left pwr (Nat.mul_le_mul huw huw)
      lia
    obtain ⟨h1, h2⟩ := swAtanh2HiLoop_le f (j + 1) u w (swCeilDivN (pwr * u * u) (w * w))
      (acc + swCeilDivN pwr (2 * j + 1)) hw huw
    refine ⟨h1.trans hnext, h2.trans ?_⟩
    have hm : f * swCeilDivN (pwr * u * u) (w * w) ≤ f * pwr := Nat.mul_le_mul_left f hnext
    have hadd : (f + 1) * pwr = f * pwr + pwr := by ring
    lia

private theorem log2_hi22_le_prec : LOG2_HI22 ≤ SW_PREC := by decide +kernel

theorem logPosHi18_le_const (num den : ℕ) : logPosHi18 num den ≤ 1100 * SW18 := by
  unfold logPosHi18
  by_cases hc : (den == 0 || decide (num ≤ den)) = true
  · simp only [hc, ↓reduceIte]; exact mul_nonneg (by norm_num) SW18_pos.le
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < den := by
      by_contra h0; have : den = 0 := by lia
      exact hc (by simp [this])
    have hgt : den < num := by
      by_contra hle; have : num ≤ den := by lia
      exact hc (by simp [this])
    have hk := swLog2Floor_snd_le 1024 num den 0
    generalize swLog2Floor 1024 num den 0 = lp at hk ⊢
    rcases lp with ⟨d2k, k⟩
    dsimp only at hk ⊢
    set u := num - d2k
    set w := num + d2k
    have hw : 0 < w := by lia
    have huw : u ≤ w := by lia
    have hata : atanh2Hi22 u w ≤ 50 * SW_PREC := by
      unfold atanh2Hi22
      by_cases huz : (w == 0 || u == 0) = true
      · simp only [huz, ↓reduceIte]; exact Nat.zero_le _
      · simp only [Bool.eq_false_iff.mpr huz, Bool.false_eq_true, ↓reduceIte]
        have hp0 : swCeilDivN (2 * SW_PREC * u) w ≤ 2 * SW_PREC := by
          unfold swCeilDivN
          rw [Nat.div_le_iff_le_mul_add_pred hw]
          have : 2 * SW_PREC * u ≤ 2 * SW_PREC * w := Nat.mul_le_mul_left _ huw
          lia
        have hlp := swAtanh2HiLoop_le 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0 hw huw
        generalize swAtanh2HiLoop 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0 = ap at hlp ⊢
        rcases ap with ⟨pEnd, sumTerms⟩
        dsimp only at hlp ⊢
        have htail : swCeilDivN pEnd 40 ≤ pEnd := by
          unfold swCeilDivN; lia
        have h1 : pEnd ≤ 2 * SW_PREC := hlp.1.trans hp0
        have h2 : sumTerms ≤ 22 * (2 * SW_PREC) := by
          have := Nat.mul_le_mul_left 22 hp0; lia
        lia
    have hval22 : k * LOG2_HI22 + atanh2Hi22 u w ≤ 1074 * SW_PREC := by
      have hk1 : k * LOG2_HI22 ≤ 1024 * SW_PREC := Nat.mul_le_mul (by lia) log2_hi22_le_prec
      lia
    have hsw : SW_PREC = 10000 * SW18_NAT := by decide +kernel
    have hceil : swCeilDivN (k * LOG2_HI22 + atanh2Hi22 u w) 10000 ≤ 1100 * SW18_NAT := by
      unfold swCeilDivN
      rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
      rw [hsw] at hval22
      lia
    have hcast : ((1100 * SW18_NAT : ℕ) : ℤ) = 1100 * SW18 := by
      rw [Nat.cast_mul, SW18_NAT_eq]; norm_num
    rw [← hcast]
    exact_mod_cast hceil

/-! ## Section 3: Span Counting Bound, `spacingCoeffFast` & `meanSquareRootsFast` -/

private lemma two_mul_dvd_of_odd_sub {p q g : ℕ} (hp : Odd p) (hq : Odd q)
    (hg : Odd g) (hd : g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) :
    (2 * g : ℤ) ∣ (q : ℤ) - (p : ℤ) := by
  have h2 : (2 : ℤ) ∣ (q : ℤ) - (p : ℤ) := by
    rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
    refine ⟨(b : ℤ) - (a : ℤ), ?_⟩; lia
  have hgZ : (g : ℤ) ∣ (q : ℤ) - (p : ℤ) := by
    have h1 : (g : ℤ) ∣ (p : ℤ) - (q : ℤ) := Int.natCast_dvd.mpr hd
    simpa [neg_sub] using h1.neg_right
  have hcop : IsCoprime (2 : ℤ) (g : ℤ) := by
    have hc : Nat.Coprime 2 g := Nat.coprime_two_left.mpr hg
    exact_mod_cast hc
  simpa [Int.cast_mul] using hcop.mul_dvd h2 hgZ

/-- **Exact Span-Counting Off-Diagonal Bound** (`offMode = 0` & `offMode = 1`):
    For `P = qrOddPrimes lo hi` (`lo ≤ hi`) and odd `g > 0`:
    `∑_{p ∈ P} ∑_{q ∈ P, q ≠ p, g ∣ |p - q|} 1 / √(pq) ≤ ((e^hi - e^lo) / (2g)) * ∑_{p ∈ P} 1/p`. -/
theorem odd_prime_span_offdiag_bound {lo hi : ℝ} {g : ℕ}
    (hg : 0 < g) (hodd : Odd g) :
    let P := qrOddPrimes lo hi
    ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
        (1 : ℝ) / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
      ((Real.exp hi - Real.exp lo) / (2 * (g : ℝ))) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
  intro P
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have h2gR : (0 : ℝ) < 2 * (g : ℝ) := by positivity
  -- Step 1: Bound the companion count `S_p.card < (e^hi - e^lo) / (2g)` for each `p ∈ P`.
  have hcard : ∀ p ∈ P,
      ((P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ)))).card : ℝ) ≤
        (Real.exp hi - Real.exp lo) / (2 * (g : ℝ)) := by
    intro p hp
    obtain ⟨_, hp_odd, hp_gt, hp_le⟩ := mem_qrOddPrimes.mp hp
    set Sp := P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ)))
    set L : ℤ := Int.floor ((Real.exp lo - (p : ℝ)) / (2 * (g : ℝ)))
    set U : ℤ := Int.floor ((Real.exp hi - (p : ℝ)) / (2 * (g : ℝ)))
    have hL_neg : L < 0 := by
      have : (Real.exp lo - (p : ℝ)) / (2 * (g : ℝ)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) h2gR
      exact Int.floor_lt.mpr (by simpa using this)
    have hU_nn : 0 ≤ U :=
      Int.le_floor.mpr (by simpa using div_nonneg (by linarith) h2gR.le)
    let kFn : ℕ → ℤ := fun q => ((q : ℤ) - (p : ℤ)) / (2 * (g : ℤ))
    have hmap : ∀ q ∈ Sp, kFn q ∈ (Finset.Icc (L + 1) U).erase 0 := by
      intro q hq
      obtain ⟨hqP, hne, hd⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hq_odd, hq_gt, hq_le⟩ := mem_qrOddPrimes.mp hqP
      have h2gd : (2 * g : ℤ) ∣ (q : ℤ) - (p : ℤ) := two_mul_dvd_of_odd_sub hp_odd hq_odd hodd hd
      have hmul_eq : (2 * (g : ℤ)) * kFn q = (q : ℤ) - (p : ℤ) :=
        Int.mul_ediv_cancel' (by simpa using h2gd)
      have hne0 : kFn q ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hmul_eq; exact hne (by lia)
      have hkR : (kFn q : ℝ) = ((q : ℝ) - (p : ℝ)) / (2 * (g : ℝ)) := by
        have hR : (2 * (g : ℝ)) * (kFn q : ℝ) = (q : ℝ) - (p : ℝ) := by exact_mod_cast hmul_eq
        exact eq_div_of_mul_eq h2gR.ne' (by linarith)
      have hgtL : (L : ℝ) < (kFn q : ℝ) := by
        calc (L : ℝ) ≤ (Real.exp lo - (p : ℝ)) / (2 * (g : ℝ)) := Int.floor_le _
          _ < ((q : ℝ) - (p : ℝ)) / (2 * (g : ℝ)) := div_lt_div_of_pos_right (by linarith) h2gR
          _ = (kFn q : ℝ) := hkR.symm
      have hleU : (kFn q : ℝ) ≤ (Real.exp hi - (p : ℝ)) / (2 * (g : ℝ)) := by
        rw [hkR]; exact div_le_div_of_nonneg_right (by linarith) h2gR.le
      refine Finset.mem_erase.mpr ⟨hne0, Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hleU⟩⟩
      have : L < kFn q := by exact_mod_cast hgtL
      lia
    have hinj : Set.InjOn kFn Sp := by
      intro q1 hq1 q2 hq2 heq
      obtain ⟨hq1P, _, hd1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq1)
      obtain ⟨hq2P, _, hd2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq2)
      have hm1 : (2 * (g : ℤ)) * kFn q1 = (q1 : ℤ) - (p : ℤ) :=
        Int.mul_ediv_cancel' (by simpa using two_mul_dvd_of_odd_sub hp_odd (mem_qrOddPrimes.mp hq1P).2.1 hodd hd1)
      have hm2 : (2 * (g : ℤ)) * kFn q2 = (q2 : ℤ) - (p : ℤ) :=
        Int.mul_ediv_cancel' (by simpa using two_mul_dvd_of_odd_sub hp_odd (mem_qrOddPrimes.mp hq2P).2.1 hodd hd2)
      rw [heq] at hm1; lia
    have h0mem : (0 : ℤ) ∈ Finset.Icc (L + 1) U := Finset.mem_Icc.mpr ⟨by lia, hU_nn⟩
    have hcard_le : Sp.card ≤ ((Finset.Icc (L + 1) U).erase 0).card :=
      Finset.card_le_card_of_injOn kFn (fun q hq => hmap q hq) hinj
    have hcard_er : (((Finset.Icc (L + 1) U).erase 0).card : ℤ) = U - L - 1 := by
      rw [Finset.card_erase_of_mem h0mem, Int.card_Icc]
      have hge1 : 1 ≤ (U + 1 - (L + 1)).toNat := by lia
      rw [Nat.cast_sub hge1, Int.toNat_of_nonneg (by lia)]; lia
    have hcardZ : (Sp.card : ℤ) ≤ U - L - 1 := by
      rw [← hcard_er]; exact_mod_cast hcard_le
    have hcardR : (Sp.card : ℝ) ≤ (U : ℝ) - ((L : ℝ) + 1) := by
      have : (Sp.card : ℝ) ≤ ((U - L - 1 : ℤ) : ℝ) := by exact_mod_cast hcardZ
      push_cast at this; linarith
    have hU_le : (U : ℝ) ≤ (Real.exp hi - (p : ℝ)) / (2 * (g : ℝ)) := Int.floor_le _
    have hL_gt : (Real.exp lo - (p : ℝ)) / (2 * (g : ℝ)) < (L : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff : (Real.exp hi - (p : ℝ)) / (2 * (g : ℝ)) - (Real.exp lo - (p : ℝ)) / (2 * (g : ℝ)) =
        (Real.exp hi - Real.exp lo) / (2 * (g : ℝ)) := by ring
    linarith
  -- Step 2: AM-GM `1 / √(pq) ≤ (1/2) * (1/p + 1/q)` and symmetry of `(p, q)`.
  have hamgm : ∀ p ∈ P, ∀ q ∈ P,
      (1 : ℝ) / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ (1 / 2 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) := by
    intro p hp q hq
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hp)
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hq)
    have hsq := sq_nonneg (1 / Real.sqrt (p : ℝ) - 1 / Real.sqrt (q : ℝ))
    rw [Real.sqrt_mul hpR.le]
    have hsp : (1 / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt hpR.le]
    have hsq' : (1 / Real.sqrt (q : ℝ)) ^ 2 = 1 / (q : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt hqR.le]
    have hmul : (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (q : ℝ)) = 1 / (Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ)) := by
      ring
    nlinarith only [hsq, hsp, hsq', hmul]
  have hsym :
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))), (1 : ℝ) / (q : ℝ) =
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))), (1 : ℝ) / (p : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hiff : (p ≠ q ∧ g ∣ Int.natAbs ((q : ℤ) - (p : ℤ))) ↔
        (q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) := by
      rw [ne_comm, ← Int.natAbs_neg ((p : ℤ) - (q : ℤ)), neg_sub]
    simp only [hiff]
  calc ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          (1 : ℝ) / Real.sqrt ((p : ℝ) * (q : ℝ))
      ≤ ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          (1 / 2 : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
          hamgm p hp q (Finset.mem_filter.mp hq).1
    _ = (1 / 2 : ℝ) *
        ((∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))), (1 : ℝ) / (p : ℝ)) +
         (∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))), (1 : ℝ) / (q : ℝ))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ p ∈ P, ((P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ)))).card : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
        rw [hsym]
        have hconst : ∀ p ∈ P,
            ∑ _q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))), (1 : ℝ) / (p : ℝ) =
            ((P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ)))).card : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
          intro p _; rw [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hconst]; ring
    _ ≤ ∑ p ∈ P, ((Real.exp hi - Real.exp lo) / (2 * (g : ℝ))) * ((1 : ℝ) / (p : ℝ)) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hcard p hp) (by positivity)
    _ = ((Real.exp hi - Real.exp lo) / (2 * (g : ℝ))) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
        rw [← Finset.mul_sum]

private lemma log4_bounds :
    (LOG4_LO18 : ℝ) / (SW18 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ (LOG4_HI18 : ℝ) / (SW18 : ℝ) := by
  have hlo1 := logPosLo18_sound (num := 4) (den := 1) one_pos (by lia) (by norm_num)
  have hhi1 := logPosHi18_sound (num := 4) (den := 1) one_pos (by lia) (by norm_num)
  have hlo2 : LOG4_LO18 ≤ logPosLo18 4 1 := by
    have h := logPosLo18_4_ge; rwa [bleInt_eq, decide_eq_true_eq] at h
  have hhi2 : logPosHi18 4 1 ≤ LOG4_HI18 := by
    have h := logPosHi18_4_le; rwa [bleInt_eq, decide_eq_true_eq] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at hlo1 hhi1
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hlo2) SW18_real_pos.le).trans hlo1,
         hhi1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi2) SW18_real_pos.le)⟩

private lemma exp_half_sub_exp_mono_left {t1 t2 : ℝ} (h12 : t1 ≤ t2) (h2 : t2 ≤ -Real.log 4) :
    Real.exp (t1 / 2) - Real.exp t1 ≤ Real.exp (t2 / 2) - Real.exp t2 := by
  have hsq1 : Real.exp t1 = Real.exp (t1 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq2 : Real.exp t2 = Real.exp (t2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu : Real.exp (t1 / 2) ≤ Real.exp (t2 / 2) := Real.exp_le_exp.mpr (by linarith)
  have hu2 : Real.exp (t2 / 2) ≤ 1 / 2 := by
    have he : Real.exp ((-Real.log 4) / 2) = 1 / 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast
      rw [show -(2 * Real.log 2) / 2 = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    rw [← he]; exact Real.exp_le_exp.mpr (by linarith)
  rw [hsq1, hsq2]
  nlinarith only [hu, hu2]

private lemma exp_half_sub_exp_anti_right {t1 t2 : ℝ} (h1 : -Real.log 4 ≤ t1) (h12 : t1 ≤ t2) :
    Real.exp (t2 / 2) - Real.exp t2 ≤ Real.exp (t1 / 2) - Real.exp t1 := by
  have hsq1 : Real.exp t1 = Real.exp (t1 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq2 : Real.exp t2 = Real.exp (t2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu : Real.exp (t1 / 2) ≤ Real.exp (t2 / 2) := Real.exp_le_exp.mpr (by linarith)
  have hu1 : 1 / 2 ≤ Real.exp (t1 / 2) := by
    have he : Real.exp ((-Real.log 4) / 2) = 1 / 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast
      rw [show -(2 * Real.log 2) / 2 = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    rw [← he]; exact Real.exp_le_exp.mpr (by linarith)
  rw [hsq1, hsq2]
  nlinarith only [hu, hu1]

private lemma fac18_exp_diff_bound {d : RatQ} (hd_wf : d.WF) (hd0 : 0 ≤ d.val) (hd_le : d.val ≤ 10000) :
    let e1 := expNegHi18 d.num.toNat (2 * d.den)
    let e2 := expNegLo18 d.num.toNat d.den
    Real.exp (-d.val / 2) - Real.exp (-d.val) ≤
      ((if bleInt e2 e1 then e1 - e2 else 0 : ℤ) : ℝ) / (SW18 : ℝ) := by
  intro e1 e2
  have hnum0 : 0 ≤ d.num := by
    unfold RatQ.val at hd0
    have := (div_nonneg_iff.mp hd0).resolve_right (fun h => by
      have : (0 : ℝ) < (d.den : ℝ) := Nat.cast_pos.mpr hd_wf; linarith)
    exact_mod_cast this.1
  have hnonneg : d.isNonneg = true := RatQ.isNonneg_iff.mpr ⟨hnum0, hd_wf⟩
  have hsmall : 16 * d.num.toNat ≤ d.den * 2 ^ 64 := ratQ_hsmall_of_le hnonneg hd_le
  have he1 : Real.exp (-d.val / 2) ≤ (e1 : ℝ) / (SW18 : ℝ) := by
    have h1 := expNegHi18_sound d.num.toNat (den := 2 * d.den) (Nat.mul_pos two_pos hd_wf)
    have harg : -((d.num.toNat : ℝ) / ((2 * d.den : ℕ) : ℝ)) = -d.val / 2 := by
      rw [← RatQ.toNat_num_div_den hnum0]; push_cast; ring
    rwa [harg] at h1
  have he2 : (e2 : ℝ) / (SW18 : ℝ) ≤ Real.exp (-d.val) := by
    have h1 := (expNegLo18_sound hd_wf hsmall).2
    rwa [RatQ.toNat_num_div_den hnum0] at h1
  have hle_exp : Real.exp (-d.val) ≤ Real.exp (-d.val / 2) := Real.exp_le_exp.mpr (by linarith)
  have he21R : (e2 : ℝ) / (SW18 : ℝ) ≤ (e1 : ℝ) / (SW18 : ℝ) := he2.trans (hle_exp.trans he1)
  have he21 : e2 ≤ e1 := by
    have : (e2 : ℝ) ≤ (e1 : ℝ) := (div_le_div_iff_of_pos_right SW18_real_pos).mp he21R
    exact_mod_cast this
  simp only [bleInt_eq, decide_eq_true he21, ↓reduceIte, Int.cast_sub, sub_div]
  linarith

private theorem spacingCoeffFast_loop_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {last primeCap : RatQ} (hlast_wf : last.WF) (hcap_wf : primeCap.WF)
    (hcap_le : primeCap.val ≤ last.val) (hlast_le : last.val ≤ 6000) :
    ∀ (fuel : ℕ) (left : RatQ) (acc18 : ℤ) (base : ℝ),
      left.WF → (32 / 10 : ℝ) ≤ left.val →
      primeCap.val - left.val ≤ (fuel : ℝ) / 2 →
      0 ≤ base → base ≤ (acc18 : ℝ) / (SW18 : ℝ) →
      let peakLower := last.sub ⟨LOG4_HI18, SW18_NAT⟩
      let peakUpper := last.sub ⟨LOG4_LO18, SW18_NAT⟩
      base + ∑ p ∈ qrOddPrimes left.val primeCap.val,
          (1 / (p : ℝ)) * (Real.exp ((Real.log (p : ℝ) - last.val) / 2) -
            Real.exp (Real.log (p : ℝ) - last.val)) ≤
        (spacingCoeffFast.loop last primeCap peakLower peakUpper ⟨1, 2⟩ fuel left acc18 : ℝ) / (SW18 : ℝ)
  | 0, left, acc18, base, _, _, hspan, _, hbase => by
    have hge : primeCap.val ≤ left.val := by simp at hspan; linarith
    simp only [spacingCoeffFast.loop, qrOddPrimes_empty_of_ge hge, Finset.sum_empty, add_zero]
    exact hbase
  | f + 1, left, acc18, base, hleft_wf, hleft32, hspan, hbase0, hbase => by
    unfold spacingCoeffFast.loop
    by_cases hlt : left.val < primeCap.val
    · have hlt_b : left.lt primeCap = true := (RatQ.lt_iff hleft_wf hcap_wf).mpr hlt
      simp only [hlt_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hhalf_wf : (⟨1, 2⟩ : RatQ).WF := by simp [RatQ.WF]
      have hhalf_val : (⟨1, 2⟩ : RatQ).val = 1 / 2 := by simp [RatQ.val]
      set peakLower := last.sub ⟨LOG4_HI18, SW18_NAT⟩
      set peakUpper := last.sub ⟨LOG4_LO18, SW18_NAT⟩
      have hpl_wf : peakLower.WF := RatQ.sub_wf _ _
      have hpu_wf : peakUpper.WF := RatQ.sub_wf _ _
      have hlog4_wf : (⟨LOG4_HI18, SW18_NAT⟩ : RatQ).WF := by unfold RatQ.WF SW18_NAT; positivity
      have hlog4L_wf : (⟨LOG4_LO18, SW18_NAT⟩ : RatQ).WF := by unfold RatQ.WF SW18_NAT; positivity
      have hpl_val : peakLower.val = last.val - (LOG4_HI18 : ℝ) / (SW18 : ℝ) := by
        dsimp [peakLower]; rw [RatQ.sub_val hlast_wf hlog4_wf]; unfold RatQ.val
        rw [show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
      have hpu_val : peakUpper.val = last.val - (LOG4_LO18 : ℝ) / (SW18 : ℝ) := by
        dsimp [peakUpper]; rw [RatQ.sub_val hlast_wf hlog4L_wf]; unfold RatQ.val
        rw [show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
      set right := RatQ.min (left.add ⟨1, 2⟩) primeCap
      have hright_wf : right.WF := RatQ.min_wf _ _ (RatQ.add_wf _ _) hcap_wf
      have hright_val : right.val = min (left.val + 1 / 2) primeCap.val := by
        dsimp [right]; rw [RatQ.min_val (RatQ.add_wf _ _) hcap_wf, RatQ.add_val hleft_wf hhalf_wf, hhalf_val]
      have hlr : left.val ≤ right.val := by rw [hright_val]; exact le_min (by linarith) hlt.le
      have hrc : right.val ≤ primeCap.val := by rw [hright_val]; exact min_le_right _ _
      have hrl : right.val ≤ last.val := hrc.trans hcap_le
      -- Bound the bin factor `fac18`
      set fac18 : ℤ :=
        if right.le peakLower then
          let d := last.sub right
          let e1 := expNegHi18 d.num.toNat (2 * d.den)
          let e2 := expNegLo18 d.num.toNat d.den
          if bleInt e2 e1 then e1 - e2 else 0
        else if peakUpper.le left then
          let d := last.sub left
          let e1 := expNegHi18 d.num.toNat (2 * d.den)
          let e2 := expNegLo18 d.num.toNat d.den
          if bleInt e2 e1 then e1 - e2 else 0
        else SW18 / 4
      have hfac_bound : ∀ p ∈ qrOddPrimes left.val right.val,
          Real.exp ((Real.log (p : ℝ) - last.val) / 2) - Real.exp (Real.log (p : ℝ) - last.val) ≤
            (fac18 : ℝ) / (SW18 : ℝ) := by
        intro p hp
        obtain ⟨hlog_gt, hlog_le⟩ := qrOddPrimes_log_mem hp
        have hlog4 := log4_bounds
        dsimp only [fac18]
        by_cases h1 : right.le peakLower = true
        · simp only [h1, ↓reduceIte]
          have hrp : right.val ≤ last.val - Real.log 4 := by
            have := (RatQ.le_iff hright_wf hpl_wf).mp h1
            rw [hpl_val] at this; linarith [hlog4.2]
          have hm := exp_half_sub_exp_mono_left (t1 := Real.log (p : ℝ) - last.val)
            (t2 := -(last.val - right.val)) (by linarith) (by linarith)
          have hd_val : (last.sub right).val = last.val - right.val := RatQ.sub_val hlast_wf hright_wf
          have hf := fac18_exp_diff_bound (RatQ.sub_wf last right) (by linarith) (by linarith)
          rw [hd_val] at hf
          exact hm.trans hf
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : peakUpper.le left = true
          · simp only [h2, ↓reduceIte]
            have hpl' : last.val - Real.log 4 ≤ left.val := by
              have := (RatQ.le_iff hpu_wf hleft_wf).mp h2
              rw [hpu_val] at this; linarith [hlog4.1]
            have hm := exp_half_sub_exp_anti_right (t1 := -(last.val - left.val))
              (t2 := Real.log (p : ℝ) - last.val) (by linarith) (by linarith)
            have hd_val : (last.sub left).val = last.val - left.val := RatQ.sub_val hlast_wf hleft_wf
            have hf := fac18_exp_diff_bound (RatQ.sub_wf last left) (by linarith) (by linarith)
            rw [hd_val] at hf
            exact hm.trans hf
          · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hp)
            have hp_le : (p : ℝ) ≤ Real.exp last.val :=
              (mem_qrOddPrimes.mp hp).2.2.2.trans (Real.exp_le_exp.mpr hrl)
            have hpk := (spacing_peak_identity_and_bound hp_pos hp_le).2
            rw [Real.log_exp] at hpk
            have hq4 : ((SW18 / 4 : ℤ) : ℝ) / (SW18 : ℝ) = 1 / 4 := by norm_num [SW18]
            rwa [hq4]
      -- Bound the bin sum using `harmonicsHi18` and `mulHi18`
      set binSum := ∑ p ∈ qrOddPrimes left.val right.val,
        (1 / (p : ℝ)) * (Real.exp ((Real.log (p : ℝ) - last.val) / 2) -
          Real.exp (Real.log (p : ℝ) - last.val))
      have hbin_nn : 0 ≤ binSum := Finset.sum_nonneg fun p hp => by
        have ht : Real.log (p : ℝ) - last.val ≤ 0 := by
          have := (qrOddPrimes_log_mem hp).2; linarith
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      have hleft_pos : left.isPos = true := RatQ.isPos_iff.mpr ⟨by
        have h : (0 : ℝ) < (left.num : ℝ) / (left.den : ℝ) := by unfold RatQ.val at hleft32; linarith
        have := (div_pos_iff.mp h).resolve_right (fun hc => by
          have : (0 : ℝ) < (left.den : ℝ) := Nat.cast_pos.mpr hleft_wf; linarith)
        exact_mod_cast this.1, hleft_wf⟩
      have hright_pos : right.isPos = true := RatQ.isPos_iff.mpr ⟨by
        have h : (0 : ℝ) < (right.num : ℝ) / (right.den : ℝ) := by
          have : (32 / 10 : ℝ) ≤ right.val := hleft32.trans hlr
          unfold RatQ.val at this; linarith
        have := (div_pos_iff.mp h).resolve_right (fun hc => by
          have : (0 : ℝ) < (right.den : ℝ) := Nat.cast_pos.mpr hright_wf; linarith)
        exact_mod_cast this.1, hright_wf⟩
      have hharm : ∑ p ∈ qrOddPrimes left.val right.val, (1 : ℝ) / (p : ℝ) ≤
          (harmonicsHi18 left right : ℝ) / (SW18 : ℝ) := by
        refine (qrOddPrimes_sum_inv_le_Ioc _ _).trans
          (sum_inv_primes_Ioc_le_harmonicsHi18 hGRH hleft_pos hright_pos hleft32 hlr ?_)
        have hle_step : right.val ≤ left.val + 1 / 2 := by rw [hright_val]; exact min_le_left _ _
        have h2pow : (2 : ℝ) ≤ ((2 ^ 200 : ℕ) : ℝ) := by norm_num
        nlinarith only [hle_step, hleft32, h2pow]
      have hfac_nn : 0 ≤ (fac18 : ℝ) / (SW18 : ℝ) := by
        refine div_nonneg ?_ SW18_real_pos.le
        dsimp only [fac18]
        split_ifs with _ hb _ hb2
        · have hle := of_decide_eq_true (bleInt_eq .. ▸ hb)
          exact_mod_cast Int.sub_nonneg.mpr hle
        · simp
        · have hle := of_decide_eq_true (bleInt_eq .. ▸ hb2)
          exact_mod_cast Int.sub_nonneg.mpr hle
        · simp
        · norm_num [SW18]
      have hbin_le : binSum ≤ (mulHi18 (harmonicsHi18 left right) fac18 : ℝ) / (SW18 : ℝ) := by
        have hsum_fac : binSum ≤
            (∑ p ∈ qrOddPrimes left.val right.val, (1 : ℝ) / (p : ℝ)) * ((fac18 : ℝ) / (SW18 : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun p hp =>
            mul_le_mul_of_nonneg_left (hfac_bound p hp) (by positivity)
        have hmul_hi := mulHi18_sound (Finset.sum_nonneg fun _ _ => by positivity) hfac_nn hharm le_rfl
        exact hsum_fac.trans hmul_hi
      -- Apply IH on `[right, primeCap]`
      have hspan' : primeCap.val - right.val ≤ (f : ℝ) / 2 := by
        rw [hright_val]
        by_cases hmin : left.val + 1 / 2 ≤ primeCap.val
        · rw [min_eq_left hmin]; push_cast at hspan; linarith
        · rw [min_eq_right (le_of_not_ge hmin), sub_self]; positivity
      have ih := spacingCoeffFast_loop_sound hGRH hlast_wf hcap_wf hcap_le hlast_le
        f right (acc18 + mulHi18 (harmonicsHi18 left right) fac18) (base + binSum)
        hright_wf (hleft32.trans hlr) hspan' (add_nonneg hbase0 hbin_nn)
        (by rw [Int.cast_add, add_div]; linarith)
      obtain ⟨hsplit, hdisj⟩ := qrOddPrimes_split hlr hrc
      rw [hsplit, Finset.sum_union hdisj]
      dsimp only [binSum] at ih
      linarith
    · have hge : primeCap.val ≤ left.val := le_of_not_gt hlt
      have hlt_f : left.lt primeCap = false := by
        cases hc : left.lt primeCap with
        | false => rfl
        | true => exact absurd ((RatQ.lt_iff hleft_wf hcap_wf).mp hc) hlt
      simp only [hlt_f, Bool.not_false, ↓reduceIte, qrOddPrimes_empty_of_ge hge,
        Finset.sum_empty, add_zero]
      exact hbase

/-- **Soundness of `spacingCoeffFast`**:
    Upper-bounds `2 * ∑_{p ∈ qrOddPrimes first primeCap} (√(e^last / p) - 1)`. -/
theorem spacingCoeffFast_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {first last primeCap : RatQ}
    (hfirst_wf : first.WF) (hlast_wf : last.WF) (hcap_wf : primeCap.WF)
    (hfirst32 : (32 / 10 : ℝ) ≤ first.val)
    (hfc : first.val ≤ primeCap.val) (hcl : primeCap.val ≤ last.val)
    (hlast_le : last.val ≤ 6000) (hspan : primeCap.val - first.val ≤ 1024) :
    SwSci18.MemUpper
      (2 * ∑ p ∈ qrOddPrimes first.val primeCap.val,
        (Real.sqrt (Real.exp last.val / (p : ℝ)) - 1))
      (spacingCoeffFast first last primeCap) := by
  unfold spacingCoeffFast
  have hloop := spacingCoeffFast_loop_sound hGRH hlast_wf hcap_wf hcl hlast_le
    2048 first 0 0 hfirst_wf hfirst32 (by norm_num; linarith) le_rfl (by simp)
  rw [zero_add] at hloop
  set S := ∑ p ∈ qrOddPrimes first.val primeCap.val,
    (1 / (p : ℝ)) * (Real.exp ((Real.log (p : ℝ) - last.val) / 2) -
      Real.exp (Real.log (p : ℝ) - last.val))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p hp => by
    have ht : Real.log (p : ℝ) - last.val ≤ 0 := by
      have := (qrOddPrimes_log_mem hp).2; linarith
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hid : 2 * ∑ p ∈ qrOddPrimes first.val primeCap.val,
      (Real.sqrt (Real.exp last.val / (p : ℝ)) - 1) = Real.exp last.val * (2 * S) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hp)
    have hp_le : (p : ℝ) ≤ Real.exp last.val :=
      (mem_qrOddPrimes.mp hp).2.2.2.trans (Real.exp_le_exp.mpr hcl)
    have hpk := (spacing_peak_identity_and_bound hp_pos hp_le).1
    rw [Real.log_exp] at hpk
    rw [hpk]; ring
  rw [hid]
  have hlast_nn : last.isNonneg = true := RatQ.isNonneg_iff.mpr ⟨by
    have h : (0 : ℝ) ≤ (last.num : ℝ) / (last.den : ℝ) := by
      have : (0 : ℝ) ≤ last.val := by linarith
      exact this
    have := (div_nonneg_iff.mp h).resolve_right (fun hc => by
      have : (0 : ℝ) < (last.den : ℝ) := Nat.cast_pos.mpr hlast_wf; linarith)
    exact_mod_cast this.1, hlast_wf⟩
  have hexp_mem : SwSci18.MemUpper (Real.exp last.val) (expPosHiSci18 last.num.toNat last.den) := by
    have h := expPosHiSci18_sound hlast_wf (ratQ_hsmall_of_le hlast_nn (by linarith))
    rwa [RatQ.toNat_num_div_den (RatQ.num_nonneg_of_isNonneg hlast_nn)] at h
  have h2S_mem : SwSci18.MemUpper (2 * S)
      (SwSci18.of18 (2 * spacingCoeffFast.loop last primeCap
        (last.sub ⟨LOG4_HI18, SW18_NAT⟩) (last.sub ⟨LOG4_LO18, SW18_NAT⟩) ⟨1, 2⟩ 2048 first 0)) := by
    refine SwSci18.of18_mem ?_
    rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hloop zero_le_two
  exact SwSci18.mul_mem (Real.exp_pos _).le (by linarith) hexp_mem h2S_mem

/-- **Soundness of `meanSquareRootsFast`** for ALL `offMode : ℕ` (`0` = raw, `1` = span, `≥ 2` = spacing). -/
theorem meanSquareRootsFast_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {first last : RatQ} (hfirst_wf : first.WF) (hlast_wf : last.WF)
    (hfirst32 : (32 / 10 : ℝ) ≤ first.val) (hfl : first.val ≤ last.val)
    (hlast_le : last.val ≤ 6000) (hspan : last.val - first.val ≤ 1024) (offMode : ℕ) :
    ∃ d o,
      PrimeL2Bounds (qrOddPrimes first.val last.val) (fun _ => 1) d o ∧
      SwSci18.MemUpper d (meanSquareRootsFast first last offMode).1 ∧
      SwSci18.MemUpper o (meanSquareRootsFast first last offMode).2 := by
  set P := qrOddPrimes first.val last.val
  set M := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hfirst_pos : first.isPos = true := RatQ.isPos_iff.mpr ⟨by
    have h : (0 : ℝ) < (first.num : ℝ) / (first.den : ℝ) := by unfold RatQ.val at hfirst32; linarith
    have := (div_pos_iff.mp h).resolve_right (fun hc => by
      have : (0 : ℝ) < (first.den : ℝ) := Nat.cast_pos.mpr hfirst_wf; linarith)
    exact_mod_cast this.1, hfirst_wf⟩
  have hlast_pos : last.isPos = true := RatQ.isPos_iff.mpr ⟨by
    have h : (0 : ℝ) < (last.num : ℝ) / (last.den : ℝ) := by
      have : (32 / 10 : ℝ) ≤ last.val := hfirst32.trans hfl
      unfold RatQ.val at this; linarith
    have := (div_pos_iff.mp h).resolve_right (fun hc => by
      have : (0 : ℝ) < (last.den : ℝ) := Nat.cast_pos.mpr hlast_wf; linarith)
    exact_mod_cast this.1, hlast_wf⟩
  have hlast_nn : last.isNonneg = true := RatQ.isNonneg_iff.mpr ⟨(RatQ.num_pos_of_isPos hlast_pos).le, hlast_wf⟩
  have hmass22 : M ≤ (harmonicsHi22 first last : ℝ) / (SW22 : ℝ) := by
    refine (qrOddPrimes_sum_inv_le_Ioc _ _).trans
      (sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hfirst_pos hlast_pos hfirst32 hfl ?_)
    have h2pow : (2000 : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by norm_num
    nlinarith only [hfirst32, hlast_le, h2pow]
  have h10_22 : (10 : ℝ) ^ (-22 : ℤ) = ((SW22 : ℝ))⁻¹ := by
    rw [show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, SW22_real_eq_pow]
  have hmass_mem : SwSci18.MemUpper M (SwSci18.normPos (harmonicsHi22 first last) (-22)) :=
    SwSci18.normPos_mem _ _ (by rwa [h10_22, ← div_eq_mul_inv])
  have hdiag_mem : SwSci18.MemUpper (Real.sqrt M)
      (SwSci18.normPos (sqrtHi22 (harmonicsHi22 first last)) (-22)) :=
    SwSci18.normPos_mem _ _ (by
      rw [h10_22, ← div_eq_mul_inv]; exact sqrtHi22_sound hmass22)
  have hexp_mem : SwSci18.MemUpper (Real.exp last.val) (expPosHiSci18 last.num.toNat last.den) := by
    have h := expPosHiSci18_sound hlast_wf (ratQ_hsmall_of_le hlast_nn (by linarith))
    rwa [RatQ.toNat_num_div_den (RatQ.num_nonneg_of_isNonneg hlast_nn)] at h
  have hdiag_sum : ∑ p ∈ P, ((1 : ℝ) ^ 2) / (p : ℝ) ≤ Real.sqrt M ^ 2 := by
    rw [Real.sq_sqrt hM_nn]; simp [M]
  unfold meanSquareRootsFast
  by_cases hm0 : offMode == 0
  · simp only [hm0, ↓reduceIte]
    set B := M * Real.exp last.val / 2
    have hB_nn : 0 ≤ B := by positivity
    refine ⟨Real.sqrt M, Real.sqrt B, ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, hdiag_sum, ?_⟩,
      hdiag_mem, SwSci18.sqrt_mem ?_⟩
    · intro g hg hodd
      have hsp := odd_prime_span_offdiag_bound (lo := first.val) (hi := last.val) hg hodd
      have h1 : Real.exp last.val - Real.exp first.val ≤ Real.exp last.val := by
        linarith [Real.exp_pos first.val]
      have h2 : (Real.exp last.val - Real.exp first.val) / (2 * (g : ℝ)) * M ≤ B / (g : ℝ) := by
        have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
        dsimp [B]
        calc (Real.exp last.val - Real.exp first.val) / (2 * (g : ℝ)) * M
            ≤ Real.exp last.val / (2 * (g : ℝ)) * M :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) hM_nn
          _ = (M * Real.exp last.val / 2) / (g : ℝ) := by ring
      rw [Real.sq_sqrt hB_nn]
      simpa [P, M, one_mul] using hsp.trans h2
    · exact SwSci18.divNatCeil_mem two_pos (SwSci18.mul_mem hM_nn (Real.exp_pos _).le hmass_mem hexp_mem)
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : offMode == 1
    · simp only [hm1, ↓reduceIte]
      set B := M * Real.exp last.val * (1 - Real.exp (-(last.val - first.val))) / 2
      have h1me_nn : 0 ≤ 1 - Real.exp (-(last.val - first.val)) := by
        have : Real.exp (-(last.val - first.val)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have hB_nn : 0 ≤ B := by positivity
      refine ⟨Real.sqrt M, Real.sqrt B, ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, hdiag_sum, ?_⟩,
        hdiag_mem, SwSci18.sqrt_mem ?_⟩
      · intro g hg hodd
        have hsp := odd_prime_span_offdiag_bound (lo := first.val) (hi := last.val) hg hodd
        have hexp_id : Real.exp last.val - Real.exp first.val =
            Real.exp last.val * (1 - Real.exp (-(last.val - first.val))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [Real.sq_sqrt hB_nn]
        have heq : (Real.exp last.val - Real.exp first.val) / (2 * (g : ℝ)) * M = B / (g : ℝ) := by
          rw [hexp_id]; dsimp [B]; ring
        calc ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
              (1 : ℝ) * 1 / Real.sqrt ((p : ℝ) * (q : ℝ))
            = ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
              (1 : ℝ) / Real.sqrt ((p : ℝ) * (q : ℝ)) := by simp
          _ ≤ ((Real.exp last.val - Real.exp first.val) / (2 * (g : ℝ))) * M := hsp
          _ = B / (g : ℝ) := heq
      · set spanD := last.sub first
        have hsd_wf : spanD.WF := RatQ.sub_wf _ _
        have hsd_val : spanD.val = last.val - first.val := RatQ.sub_val hlast_wf hfirst_wf
        have h1me_mem : SwSci18.MemUpper (1 - Real.exp (-(last.val - first.val)))
            (SwSci18.of18 (if spanD.isPos then SW18 - expNegLo18 spanD.num.toNat spanD.den else 0)) := by
          refine SwSci18.of18_mem ?_
          by_cases hpos : spanD.isPos = true
          · simp only [hpos, ↓reduceIte, Int.cast_sub, sub_div, div_self SW18_real_pos.ne']
            have hsd_nn : spanD.isNonneg = true := RatQ.isNonneg_iff.mpr
              ⟨(RatQ.num_pos_of_isPos hpos).le, hsd_wf⟩
            have he := (expNegLo18_sound hsd_wf (ratQ_hsmall_of_le hsd_nn (by linarith))).2
            rw [RatQ.toNat_num_div_den (RatQ.num_nonneg_of_isNonneg hsd_nn), hsd_val] at he
            linarith
          · simp only [Bool.eq_false_iff.mpr hpos, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
            have hle0 : spanD.val ≤ 0 := by
              by_contra hgt; push Not at hgt
              have hnum : 0 < spanD.num := by
                unfold RatQ.val at hgt
                have := (div_pos_iff.mp hgt).resolve_right (fun hc => by
                  have : (0 : ℝ) < (spanD.den : ℝ) := Nat.cast_pos.mpr hsd_wf; linarith)
                exact_mod_cast this.1
              exact hpos (RatQ.isPos_iff.mpr ⟨hnum, hsd_wf⟩)
            have heq : last.val - first.val = 0 := by linarith
            rw [heq]; simp
        exact SwSci18.divNatCeil_mem two_pos
          (SwSci18.mul_mem (mul_nonneg hM_nn (Real.exp_pos _).le) h1me_nn
            (SwSci18.mul_mem hM_nn (Real.exp_pos _).le hmass_mem hexp_mem) h1me_mem)
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
      set B := 2 * ∑ p ∈ P, (Real.sqrt (Real.exp last.val / (p : ℝ)) - 1)
      have hB_nn : 0 ≤ B := mul_nonneg zero_le_two (Finset.sum_nonneg fun p hp => by
        have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (qrOddPrimes_pos hp)
        have hle : (p : ℝ) ≤ Real.exp last.val := (mem_qrOddPrimes.mp hp).2.2.2
        have h1 : 1 ≤ Real.exp last.val / (p : ℝ) := (one_le_div hpR).mpr hle
        linarith [Real.one_le_sqrt.mpr h1])
      refine ⟨Real.sqrt M, Real.sqrt B, ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, hdiag_sum, ?_⟩,
        hdiag_mem, SwSci18.sqrt_mem (spacingCoeffFast_sound hGRH hfirst_wf hlast_wf hlast_wf
          hfirst32 hfl le_rfl hlast_le hspan)⟩
      intro g hg hodd
      have hsp := odd_prime_2g_spacing_bound P (P₂ := Real.exp last.val) hg hodd
        (fun p hp => qrOddPrimes_odd hp) (fun p hp => qrOddPrimes_pos hp)
        (fun p hp => (mem_qrOddPrimes.mp hp).2.2.2) (fun _ => 1)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
      rw [Real.sq_sqrt hB_nn]
      calc ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            (1 : ℝ) * 1 / Real.sqrt ((p : ℝ) * (q : ℝ))
          ≤ (1 / (g : ℝ)) * B := hsp
        _ = B / (g : ℝ) := by ring

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
