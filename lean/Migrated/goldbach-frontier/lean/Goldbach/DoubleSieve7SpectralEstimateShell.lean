import Goldbach.DoubleSieve7SpectralEstimateStratum

namespace Goldbach.DS7

open Finset DS5Plan DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

def retainedModuli (X : ℕ) (r : ℝ) : Finset ℕ :=
  (Icc 1 (Q X)).filter (fun q => x X ^ (1 / 2 - r) < (q : ℝ))

def retainedTuples (X : ℕ) (r : ℝ) : Finset ShellDivisorTuple :=
  let S := Icc 1 ⌊x X ^ r⌋₊
  ((S ×ˢ (S ×ˢ S)) ×ˢ (S ×ˢ S)).filter fun i =>
    0 < stratumVolume i ∧ (stratumVolume i : ℝ) ≤ x X ^ r

theorem retainedTuples_card_le (X : ℕ) (r : ℝ) :
    ((retainedTuples X r).card : ℝ) ≤ (x X ^ r) ^ 5 := by
  have hc : (retainedTuples X r).card ≤ ⌊x X ^ r⌋₊ ^ 5 := by
    unfold retainedTuples
    refine (card_filter_le _ _).trans_eq ?_
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  exact (show ((retainedTuples X r).card : ℝ) ≤ (⌊x X ^ r⌋₊ : ℝ) ^ 5 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) r)) 5)

theorem smallDivisorTuples_subset_retainedTuples {X q : ℕ} {r : ℝ} (hq : 0 < q) :
    smallDivisorTuples X q r ⊆ retainedTuples X r := by
  let : NeZero q := ⟨hq.ne'⟩
  intro i hi
  obtain ⟨hprod, ht₁, ht₂, hv⟩ := mem_filter.mp hi
  obtain ⟨hd₀, hd₁, hd₂⟩ := mem_divisorTriples.mp (mem_product.mp hprod).1
  have h₀ := Nat.pos_of_dvd_of_pos hd₀ hq
  have h₁ := Nat.pos_of_dvd_of_pos hd₁ hq
  have h₂ := Nat.pos_of_dvd_of_pos hd₂ hq
  have h₃ := Nat.pos_of_dvd_of_pos ht₁ (Nat.div_pos (Nat.le_of_dvd hq hd₁) h₁)
  have h₄ := Nat.pos_of_dvd_of_pos ht₂ (Nat.div_pos (Nat.le_of_dvd hq hd₂) h₂)
  let V := stratumVolume i
  have hV : (V : ℝ) ≤ x X ^ r := by
    dsimp [V, stratumVolume, tripleProduct, shellMultiples]
    push_cast
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hv.le
  have hVp : 0 < V := by dsimp [V, stratumVolume, tripleProduct, shellMultiples]; positivity
  have hmem (d : ℕ) (hd : 0 < d) (hDiv : d ∣ V) : d ∈ Icc 1 ⌊x X ^ r⌋₊ :=
    mem_Icc.mpr ⟨hd, Nat.le_floor ((Nat.cast_le.mpr (Nat.le_of_dvd hVp hDiv)).trans hV)⟩
  have dv (d : ℕ) (h : d ∣ i.1.2.1 * i.2.1) : d ∣ V :=
    h.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have dw (d : ℕ) (h : d ∣ i.1.2.2 * i.2.2) : d ∣ V := h.trans (dvd_mul_left _ _)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hmem _ h₀
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _)), mem_product.mpr
    ⟨hmem _ h₁ (dv _ (dvd_mul_right _ _)), hmem _ h₂ (dw _ (dvd_mul_right _ _))⟩⟩,
    mem_product.mpr ⟨hmem _ h₃ (dv _ (dvd_mul_left _ _)), hmem _ h₄ (dw _ (dvd_mul_left _ _))⟩⟩, hVp, hV⟩

def retainedDyad (X : ℕ) (r : ℝ) (i : ShellDivisorTuple) (g k : ℕ) : Finset ℕ :=
  (Icc 1 (Q X)).filter fun h => g * h ∈ retainedModuli X r ∧
    i ∈ smallDivisorTuples X (g * h) r ∧ (g * h).gcd (stratumVolume i) = g ∧ h.log2 = k

/-- Move the sum over retained moduli into the fixed tuples, gcd classes
and dyadic ranges. The quotient maps these fibers to their reduced moduli. -/
theorem sum_retainedDyads_eq {M : Type*} [AddCommMonoid M] (X : ℕ) (r : ℝ)
    (F : ShellDivisorTuple → ℕ → M) :
    (∑ q ∈ retainedModuli X r, ∑ i ∈ smallDivisorTuples X q r, F i q) =
      ∑ i ∈ retainedTuples X r, ∑ g ∈ (stratumVolume i).divisors, ∑ k ∈ range ((Q X).log2 + 1),
        ∑ h ∈ retainedDyad X r i g k, F i (g * h) := by
  calc
    _ = ∑ q ∈ retainedModuli X r, ∑ i ∈ retainedTuples X r,
        if i ∈ smallDivisorTuples X q r then F i q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_filter]
      have hsub := smallDivisorTuples_subset_retainedTuples (X := X) (r := r)
        (mem_Icc.mp (mem_filter.mp hq).1).1
      exact sum_congr (by ext i; simp only [mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, And.right⟩) (fun _ _ => rfl)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, ← sum_product (f := fun p : ℕ × ℕ =>
        ∑ h ∈ retainedDyad X r i p.1 p.2, F i (p.1 * h))]
      let V := stratumVolume i
      let D := (retainedModuli X r).filter (fun q => i ∈ smallDivisorTuples X q r)
      let E (q : ℕ) := (q.gcd V, (q / q.gcd V).log2)
      have hV := (mem_filter.mp hi).2.1
      have hmap (q : ℕ) (hq : q ∈ D) : E q ∈ V.divisors ×ˢ range ((Q X).log2 + 1) := by
        have hqs := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
        have hqg := Nat.gcd_dvd_left q V
        have hg := Nat.gcd_pos_of_pos_left V hqs.1
        have hp : 0 < q / q.gcd V := Nat.div_pos (Nat.le_of_dvd hqs.1 hqg) hg
        refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hV.ne'⟩, mem_range.mpr ?_⟩
        have h := (Nat.le_log2 (by omega : Q X ≠ 0)).mpr
          ((Nat.log2_self_le hp.ne').trans ((Nat.div_le_self _ _).trans hqs.2))
        exact Nat.lt_succ_of_le h
      rw [← sum_fiberwise_of_maps_to hmap (F i)]
      refine sum_congr rfl ?_
      rintro ⟨g, k⟩ hgk
      have hg := Nat.pos_of_mem_divisors (mem_product.mp hgk).1
      have forward (q : ℕ) (hq : q ∈ D.filter (fun q => E q = (g, k))) :
          q / g ∈ retainedDyad X r i g k := by
        have hEq := (mem_filter.mp hq).2
        have hgd : q.gcd V = g := congrArg Prod.fst hEq
        have hmul : g * (q / g) = q := Nat.mul_div_cancel_left' (hgd ▸ Nat.gcd_dvd_left q V)
        obtain ⟨hqtop, hiq⟩ := mem_filter.mp (mem_filter.mp hq).1
        have hqsize := mem_Icc.mp (mem_filter.mp hqtop).1
        have hpos : 0 < q / g := by
          exact Nat.div_pos (Nat.le_of_dvd hqsize.1 (hgd ▸ Nat.gcd_dvd_left q V)) hg
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (Nat.div_le_self _ _).trans hqsize.2⟩, ?_⟩
        rw [hmul]
        exact ⟨hqtop, hiq, hgd, by simpa only [E, hgd] using congrArg Prod.snd hEq⟩
      have reverse (h : ℕ) (hh : h ∈ retainedDyad X r i g k) :
          g * h ∈ D.filter (fun q => E q = (g, k)) := by
        obtain ⟨_, hqt, hi', hgd, hk⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hqt, hi'⟩, by
          simp only [E, ← show stratumVolume i = V from rfl, hgd, Nat.mul_div_cancel_left _ hg, hk]⟩
      refine sum_nbij' (fun q => q / g) (fun h => g * h) forward reverse ?_ ?_ ?_
      · intro q hq
        have hgd : q.gcd V = g := congrArg Prod.fst (mem_filter.mp hq).2
        exact Nat.mul_div_cancel_left' (hgd ▸ Nat.gcd_dvd_left q V)
      · exact fun h _ => Nat.mul_div_cancel_left h hg
      · intro q hq
        have hgd : q.gcd V = g := congrArg Prod.fst (mem_filter.mp hq).2
        have hmul : g * (q / g) = q := Nat.mul_div_cancel_left' (hgd ▸ Nat.gcd_dvd_left q V)
        rw [hmul]

theorem retainedDyad_data {X : ℕ} {r : ℝ} {i : ShellDivisorTuple} {g k : ℕ}
    (hgV : g ∈ (stratumVolume i).divisors) {h : ℕ} (hh : h ∈ retainedDyad X r i g k) :
    let H := (2 : ℝ) ^ k
    H ≤ (h : ℝ) ∧ (h : ℝ) < 2 * H ∧ h.Coprime (stratumVolume i / g) ∧ g * h ≤ Q X ∧
      i.1.1 ∣ g ∧ x X ^ (1 / 2 - r) < ((g * h : ℕ) : ℝ) := by
  intro H
  obtain ⟨hh₁, hq, hi, hgd, hk⟩ := mem_filter.mp hh
  have hh₀ : 0 < h := (mem_Icc.mp hh₁).1
  have hg := Nat.pos_of_mem_divisors hgV
  have hq₀ : 0 < g * h := Nat.mul_pos hg hh₀
  let : NeZero (g * h) := ⟨hq₀.ne'⟩
  have hgD := (Nat.mem_divisors.mp hgV).1
  obtain ⟨h₁, h₂⟩ := (Nat.log2_eq_iff hh₀.ne').mp hk
  have hLo : H ≤ (h : ℝ) := by dsimp [H]; exact_mod_cast h₁
  have hHi : (h : ℝ) < 2 * H := by
    rw [mul_comm, ← pow_succ]
    dsimp [H] at *
    exact_mod_cast h₂
  have hc : h.Coprime (stratumVolume i / g) := by
    apply (gcd_mul_eq_left_iff hg).mp
    simpa only [Nat.mul_div_cancel_left' hgD] using hgd
  have hd := (mem_smallDivisorTuples_gcd.mp hi).1
  exact ⟨hLo, hHi, hc, (mem_Icc.mp (mem_filter.mp hq).1).2, hgd ▸ hd, (mem_filter.mp hq).2⟩

/-- The retained unit-numerator mass, with the spectrum weight at the
same offset on each modulus. -/
def retainedNumeratorMass (X : ℕ) (S : Finset ℕ) (b : TwoSmoothBox) (E : BoxEndpoints)
    (δ r η β : ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ reducedNumerators q, spectrumMajorant S η ((a : ℝ) / q + β) * ‖taperedTop X b E δ r q a β‖ ^ 2

theorem retainedNumeratorMass_le_strata (X : ℕ) (S : Finset ℕ) (b : TwoSmoothBox) (E : BoxEndpoints)
    (δ r η β : ℝ) :
    let W := smoothedAmplitude X b E δ β
    (∑ q ∈ retainedModuli X r, retainedNumeratorMass X S b E δ r η β q) ≤
      ((retainedTuples X r).card : ℝ) *
        ∑ i ∈ retainedTuples X r, ∑ g ∈ (stratumVolume i).divisors, ∑ k ∈ range ((Q X).log2 + 1),
          ∑ h ∈ retainedDyad X r i g k, ∑ v ∈ reducedNumerators (g * h),
            spectrumMajorant S η ((v : ℝ) / (g * h : ℕ) + β) *
              ‖retainedStratum X b i W (g * h) v‖ ^ 2 := by
  intro W
  let A (q a : ℕ) := spectrumMajorant S η ((a : ℝ) / q + β)
  let T (i : ShellDivisorTuple) (q a : ℕ) := retainedStratum X b i W q a
  let F (i : ShellDivisorTuple) (q : ℕ) := ∑ a ∈ reducedNumerators q, A q a * ‖T i q a‖ ^ 2
  let M : ℝ := (retainedTuples X r).card
  have hl (q : ℕ) (hq : q ∈ retainedModuli X r) (a : ℕ) (ha : a ∈ reducedNumerators q) :
      ‖taperedTop X b E δ r q a β‖ ^ 2 ≤ M * ∑ i ∈ smallDivisorTuples X q r, ‖T i q a‖ ^ 2 := by
    have hq₀ : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    let : NeZero q := ⟨hq₀.ne'⟩
    have hac := (mem_filter.mp ha).2
    have htop := (mem_filter.mp hq).2
    let I := smallDivisorTuples X q r
    let G (i : ShellDivisorTuple) := ((srMu i.2.1 : ℂ) * (srMu i.2.2 : ℂ)) * T i q a
    have he : taperedTop X b E δ r q a β = ∑ i ∈ I, G i := by
      simp only [taperedTop, onNumerator, dif_pos hq₀.ne', dif_pos hac, taperedTopUnit, if_pos htop,
        retainedPoissonChart, I, G, T, retainedStratum, W]
    rw [he]
    have hnorm (j : ℕ) : ‖(srMu j : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact SieveRangePieces.abs_mu_le_one j
    have hG (i : ShellDivisorTuple) : ‖G i‖ ≤ ‖T i q a‖ := by
      dsimp [G]
      rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_mul (hnorm _) (hnorm _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hc : (I.card : ℝ) ≤ M := Nat.cast_le.mpr (card_le_card (smallDivisorTuples_subset_retainedTuples hq₀))
    exact (norm_sum_sq_le I G).trans (mul_le_mul hc
      (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hG i) 2) (by positivity) (Nat.cast_nonneg _))
  have hmain (q : ℕ) (hq : q ∈ retainedModuli X r) :
      retainedNumeratorMass X S b E δ r η β q ≤ M * ∑ i ∈ smallDivisorTuples X q r, F i q := calc
    _ ≤ ∑ a ∈ reducedNumerators q, A q a * (M * ∑ i ∈ smallDivisorTuples X q r, ‖T i q a‖ ^ 2) :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hl q hq a ha) (spectrumMajorant_nonneg _ _ _)
    _ = _ := by
      simp only [F, mul_sum]
      rw [sum_comm (s := reducedNumerators q)]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  calc
    _ ≤ ∑ q ∈ retainedModuli X r, M * ∑ i ∈ smallDivisorTuples X q r, F i q := sum_le_sum hmain
    _ = _ := by rw [← mul_sum, sum_retainedDyads_eq]

end

end Goldbach.DS7
