import Mathlib

/-!
# Cut `L-goldbach-cut-d6173c2faca155df40367e49`

Pairwise disjointness of the polylogarithmic major arcs and the resulting finite-sum
decomposition of the integral over their union.

Method (elementary; Mathlib only):

* `nat_ne_mul`: two distinct reduced fractions `a / q ≠ b / r` satisfy `a * r ≠ b * q`
  (from coprimality, `q ∣ r` and `r ∣ q` would follow otherwise);
* `gap_of_ne`: hence `1 / (q * r) ≤ |a / q - b / r|` in `ℝ`;
* `arc_disjoint`: two arcs `Icc (a/q ± δ)` of equal half-width `δ` with
  `2 * δ < 1 / (q * r)` are disjoint (triangle inequality);
* `integral_biUnion2`: Mathlib's `integral_biUnion_finset` applied twice, giving
  `∫ over ⋃ q, ⋃ a, G q a = ∑ q, ∑ a, ∫ over G q a` for pairwise disjoint measurable `G q a`;
* `four_mul_pow_six_le_two_pow`: `4 * k ^ 6 ≤ 2 ^ k` for `k ≥ 64`, so with `N = 2 ^ k` and
  `L = log N = k * log 2 ≤ k` we get `2 * L ^ 6 < N`, which is exactly
  `2 * δ < 1 / (q * r)` for `q, r ≤ ⌊L ^ 2⌋₊` and `δ = L ^ 2 / N`.

Quantifiers: `∃ K₀, ∀ k ≥ K₀`, with the explicit witness `K₀ = 64`.
-/

open MeasureTheory Set

namespace Conjectures.Cuts.Taskd6173c2faca155df40367e49_aux

/-- The additive character `e(t) = exp(2 π i t)`. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp ((((2 : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma cont_e (a : ℝ) : Continuous (fun t : ℝ => e (a * t)) := by
  unfold e
  fun_prop

lemma continuous_finset_sum {ι} (s : Finset ι) {f : ι → ℝ → ℂ} :
    (∀ i ∈ s, Continuous (f i)) → Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simpa using continuous_const
  | @insert a s ha ih =>
      intro hf
      have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
        ext t
        rw [Finset.sum_insert ha]
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- `4 * k ^ 6 ≤ 2 ^ k` for `k ≥ 64`. -/
lemma four_mul_pow_six_le_two_pow : ∀ k : ℕ, 64 ≤ k → 4 * k ^ 6 ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rcases (by omega : 64 ≤ n ∨ n = 63) with hn | rfl
    · have ih' := ih hn
      have hstepR : ((n : ℝ) + 1) ^ 6 ≤ 2 * (n : ℝ) ^ 6 := by
        have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : (n : ℝ) + 1 ≤ n * (65 / 64) := by linarith
        have h2 : ((n : ℝ) + 1) ^ 6 ≤ (n * (65 / 64)) ^ 6 :=
          pow_le_pow_left₀ (by linarith) h1 6
        have h3 : (n * (65 / 64 : ℝ)) ^ 6 ≤ 2 * (n : ℝ) ^ 6 := by
          have h4 : (65 / 64 : ℝ) ^ 6 ≤ 2 := by norm_num
          calc (n * (65 / 64 : ℝ)) ^ 6 = (n : ℝ) ^ 6 * (65 / 64 : ℝ) ^ 6 := by ring
            _ ≤ (n : ℝ) ^ 6 * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 2 * (n : ℝ) ^ 6 := by ring
        linarith
      have hstep : (n + 1) ^ 6 ≤ 2 * n ^ 6 := by exact_mod_cast hstepR
      calc 4 * (n + 1) ^ 6 ≤ 4 * (2 * n ^ 6) := Nat.mul_le_mul_left 4 hstep
        _ = 2 * (4 * n ^ 6) := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (n + 1) := by ring
    · norm_num

/-- Distinct reduced fractions have different cross products. -/
lemma int_ne_mul {a b q r : ℕ} (hq : 1 ≤ q) (_hr : 1 ≤ r)
    (hca : Nat.Coprime a q) (hcb : Nat.Coprime b r) (hne : q ≠ r ∨ a ≠ b) :
    (a : ℤ) * (r : ℤ) ≠ (b : ℤ) * (q : ℤ) := by
  intro h
  have hnat : a * r = b * q := by
    have h' : ((a * r : ℕ) : ℤ) = ((b * q : ℕ) : ℤ) := by push_cast; exact h
    exact Int.ofNat_injective h'
  have hq_dvd : q ∣ a * r := ⟨b, by rw [hnat]; ring⟩
  have hr_dvd : r ∣ b * q := ⟨a, by rw [← hnat]; ring⟩
  have hqr : q ∣ r := hca.symm.dvd_of_dvd_mul_left hq_dvd
  have hrq : r ∣ q := hcb.symm.dvd_of_dvd_mul_left hr_dvd
  have hqreq : q = r := Nat.dvd_antisymm hqr hrq
  rcases hne with hne | hne
  · exact hne hqreq
  · have h1 : a * r = b * r := by rw [hnat, hqreq]
    have h2 : a = b := Nat.eq_of_mul_eq_mul_right (by omega) h1
    exact hne h2

/-- Farey-type spacing for two distinct reduced fractions. -/
lemma gap_of_ne {a b q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hca : Nat.Coprime a q) (hcb : Nat.Coprime b r) (hne : q ≠ r ∨ a ≠ b) :
    1 / ((q : ℝ) * (r : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)| := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hne' : (a : ℤ) * (r : ℤ) ≠ (b : ℤ) * (q : ℤ) := int_ne_mul hq hr hca hcb hne
  have hdiff : (a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) =
      ((a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)) / ((q : ℝ) * (r : ℝ)) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hqpos hrpos)]
  refine (div_le_div_iff_of_pos_right (mul_pos hqpos hrpos)).mpr ?_
  have hne'' : (a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ) ≠ 0 := by
    intro h0
    apply hne'
    have : (a : ℝ) * (r : ℝ) = (b : ℝ) * (q : ℝ) := by linarith
    exact_mod_cast this
  have habs : (1 : ℝ) ≤ |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(a : ℤ) * (r : ℤ) - (b : ℤ) * (q : ℤ)| := by
      have hpos : (0 : ℤ) < |(a : ℤ) * (r : ℤ) - (b : ℤ) * (q : ℤ)| := by
        refine abs_pos.mpr ?_
        intro h0
        apply hne'
        linarith
      omega
    have h2 : (((a : ℤ) * (r : ℤ) - (b : ℤ) * (q : ℤ) : ℤ) : ℝ) =
        (a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ) := by push_cast; ring
    rw [← h2]
    exact_mod_cast h1
  linarith

/-- Two arcs of equal half-width `δ` around distinct reduced fractions are disjoint. -/
lemma arc_disjoint {δ : ℝ} {a b q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hca : Nat.Coprime a q) (hcb : Nat.Coprime b r) (hne : q ≠ r ∨ a ≠ b)
    (hgap : 2 * δ < 1 / ((q : ℝ) * (r : ℝ))) :
    Disjoint (Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ))
      (Set.Icc ((b : ℝ) / (r : ℝ) - δ) ((b : ℝ) / (r : ℝ) + δ)) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx1 hx2
  rw [Set.mem_Icc] at hx1 hx2
  have h1 : |x - (a : ℝ) / (q : ℝ)| ≤ δ := by
    rw [abs_le]; exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
  have h2 : |x - (b : ℝ) / (r : ℝ)| ≤ δ := by
    rw [abs_le]; exact ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  have htri : |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)| ≤
      |(a : ℝ) / (q : ℝ) - x| + |x - (b : ℝ) / (r : ℝ)| :=
    abs_sub_le _ _ _
  rw [abs_sub_comm ((a : ℝ) / (q : ℝ)) x] at htri
  have hsep := gap_of_ne hq hr hca hcb hne
  linarith

/-- Integral over a doubly indexed union of pairwise disjoint measurable sets. -/
lemma integral_biUnion2 {f : ℝ → ℝ} {S : Finset ℕ} {A : ℕ → Finset ℕ} {G : ℕ → ℕ → Set ℝ}
    (hmeas : ∀ q ∈ S, ∀ a ∈ A q, MeasurableSet (G q a))
    (hdisj : ∀ q ∈ S, ∀ r ∈ S, ∀ a ∈ A q, ∀ b ∈ A r,
      (q ≠ r ∨ a ≠ b) → Disjoint (G q a) (G r b))
    (hint : ∀ q ∈ S, ∀ a ∈ A q, IntegrableOn f (G q a)) :
    ∫ x in ⋃ q ∈ S, ⋃ a ∈ A q, G q a, f x = ∑ q ∈ S, ∑ a ∈ A q, ∫ x in G q a, f x := by
  have hm2 : ∀ q ∈ S, MeasurableSet (⋃ a ∈ A q, G q a) := fun q hq =>
    Finset.measurableSet_biUnion _ (hmeas q hq)
  have hd2 : Set.Pairwise (↑S)
      (fun i j => Disjoint (⋃ a ∈ A i, G i a) (⋃ b ∈ A j, G j b)) := by
    intro q hq r hr hqr
    refine Set.disjoint_left.mpr ?_
    intro x hx1 hx2
    simp only [Set.mem_iUnion] at hx1 hx2
    obtain ⟨a, ha, hxa⟩ := hx1
    obtain ⟨b, hb, hxb⟩ := hx2
    exact Set.disjoint_left.mp (hdisj q hq r hr a ha b hb (Or.inl hqr)) hxa hxb
  rw [integral_biUnion_finset (s := fun q => ⋃ a ∈ A q, G q a) S hm2 hd2
    (fun q hq => integrableOn_finset_iUnion.mpr (hint q hq))]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hd3 : Set.Pairwise (↑(A q)) (fun i j => Disjoint (G q i) (G q j)) := by
    intro a ha b hb hab
    exact hdisj q hq q hq a ha b hb (Or.inr hab)
  rw [integral_biUnion_finset (s := G q) (A q) (hmeas q hq) hd3 (hint q hq)]

end Conjectures.Cuts.Taskd6173c2faca155df40367e49_aux

open Conjectures.Cuts.Taskd6173c2faca155df40367e49_aux

theorem Conjectures.Cuts.Taskd6173c2faca155df40367e49 :
    ∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       have x4 : ℕ := (2 : ℕ) ^ x2;       have x5 : Finset ℕ := {x5 ∈ Finset.range (x4 + (1 : ℕ)) | x4 ≤ (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 ≤ (2 : ℕ) * x4};       have x6 : ℝ → ℂ := fun (x6 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x6) * Complex.I);       have x7 : ℝ → ℂ := fun (x7 : ℝ) => ∑ x8 ∈ x5, ↑(ArithmeticFunction.vonMangoldt x8) * x6 (↑x8 * x7);       have x8 : ℕ := ⌊Real.log ↑x4 ^ (2 : ℕ)⌋₊;       have x9 : ℝ := Real.log ↑x4 ^ (2 : ℕ) / ↑x4;       have x10 : Set ℝ := ⋃ x10 ∈ Finset.Icc (1 : ℕ) x8, ⋃ x12 ∈ {x13 ∈ Finset.range (x10 + (1 : ℕ)) | x13.Coprime x10}, Set.Icc (↑x12 / ↑x10 - x9) (↑x12 / ↑x10 + x9);       ∫ (x11 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x10, (x7 x11 ^ (2 : ℕ) * x6 (-↑x4 * x11)).re = ∑ x11 ∈ Finset.Icc (1 : ℕ) x8, ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)) with x12.Coprime x11, ∫ (x13 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ Set.Icc (↑x12 / ↑x11 - x9) (↑x12 / ↑x11 + x9), (x7 x13 ^ (2 : ℕ) * x6 (-↑x4 * x13)).re := by
  refine ⟨64, fun k hk => ?_⟩
  intro N S e' Sfun Q δ arcs
  have hNk : N = (2 : ℕ) ^ k := rfl
  have hN : (N : ℝ) = (2 : ℝ) ^ k := by simp only [hNk, Nat.cast_pow, Nat.cast_ofNat]
  have hQ : Q = ⌊Real.log (N : ℝ) ^ (2 : ℕ)⌋₊ := rfl
  have hδ : δ = Real.log (N : ℝ) ^ (2 : ℕ) / (N : ℝ) := rfl
  have hL : Real.log (N : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [hN, Real.log_pow]
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2nn : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLnn : 0 ≤ Real.log (N : ℝ) := by rw [hL]; positivity
  have hLpos : 0 < Real.log (N : ℝ) := by
    rw [hL]
    have : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hLle : Real.log (N : ℝ) ≤ (k : ℝ) := by rw [hL]; nlinarith
  have hgrowth := four_mul_pow_six_le_two_pow k hk
  have hgrowthR : 4 * (k : ℝ) ^ 6 ≤ (2 : ℝ) ^ k := by exact_mod_cast hgrowth
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 6 := by positivity
  have hNbig : 2 * Real.log (N : ℝ) ^ 6 < (N : ℝ) := by
    have h1 : 2 * Real.log (N : ℝ) ^ 6 ≤ 2 * (k : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLnn hLle 6) (by norm_num)
    have h2 : 2 * (k : ℝ) ^ 6 < (2 : ℝ) ^ k := by linarith [hgrowthR]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_eq h2 hN.symm)
  -- continuity of the integrand
  have he : e' = e := rfl
  have hSfun : Continuous Sfun := by
    show Continuous (fun t : ℝ => ∑ n ∈ S, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      e' ((n : ℝ) * t))
    rw [he]
    exact continuous_finset_sum S fun n _ => continuous_const.mul (cont_e _)
  have hf : Continuous (fun t : ℝ => (Sfun t ^ (2 : ℕ) * e' (-(N : ℝ) * t)).re) := by
    have h1 : Continuous (fun t : ℝ => Sfun t ^ (2 : ℕ) * e' (-(N : ℝ) * t)) :=
      (hSfun.pow 2).mul (by rw [he]; exact cont_e _)
    exact Complex.continuous_re.comp h1
  -- the index finsets
  let A : ℕ → Finset ℕ := fun q => (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  let G : ℕ → ℕ → Set ℝ := fun q a =>
    Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)
  have harcs : arcs = ⋃ q ∈ Finset.Icc (1 : ℕ) Q, ⋃ a ∈ A q,
      Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) := rfl
  have hset : Set.Ioc (0 : ℝ) 1 ∩ arcs = ⋃ q ∈ Finset.Icc (1 : ℕ) Q, ⋃ a ∈ A q, G q a := by
    rw [harcs]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, G]
    constructor
    · rintro ⟨h1, q, hq, a, ha, h2⟩
      exact ⟨q, hq, a, ha, h1, h2⟩
    · rintro ⟨q, hq, a, ha, h1, h2⟩
      exact ⟨h1, q, hq, a, ha, h2⟩
  have hmeas : ∀ q ∈ Finset.Icc (1 : ℕ) Q, ∀ a ∈ A q, MeasurableSet (G q a) :=
    fun _ _ _ _ => measurableSet_Ioc.inter measurableSet_Icc
  have hint : ∀ q ∈ Finset.Icc (1 : ℕ) Q, ∀ a ∈ A q,
      IntegrableOn (fun t : ℝ => (Sfun t ^ (2 : ℕ) * e' (-(N : ℝ) * t)).re) (G q a) := by
    intro q _ a _
    have hsub : G q a ⊆ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) :=
      fun _ hx => hx.2
    exact hf.continuousOn.integrableOn_Icc.mono_set hsub
  have hdisj : ∀ q ∈ Finset.Icc (1 : ℕ) Q, ∀ r ∈ Finset.Icc (1 : ℕ) Q,
      ∀ a ∈ A q, ∀ b ∈ A r, (q ≠ r ∨ a ≠ b) → Disjoint (G q a) (G r b) := by
    intro q hq r hr a ha b hb hne
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
    have hca : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have hcb : Nat.Coprime b r := (Finset.mem_filter.mp hb).2
    have hQle : (Q : ℝ) ≤ Real.log (N : ℝ) ^ (2 : ℕ) := by
      rw [hQ]; exact Nat.floor_le (by positivity)
    have hqr_le : (q : ℝ) * (r : ℝ) ≤ (Real.log (N : ℝ) ^ (2 : ℕ)) ^ 2 := by
      have h1 : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have h2 : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have h3 : (0 : ℝ) ≤ (q : ℝ) := by positivity
      have h4 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      have h5 : (0 : ℝ) ≤ Real.log (N : ℝ) ^ (2 : ℕ) := by positivity
      nlinarith
    have hL4pos : (0 : ℝ) < (Real.log (N : ℝ) ^ (2 : ℕ)) ^ 2 := by positivity
    have hinv : 1 / (Real.log (N : ℝ) ^ (2 : ℕ)) ^ 2 ≤ 1 / ((q : ℝ) * (r : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hqr_le
    have h2δ : 2 * δ < 1 / (Real.log (N : ℝ) ^ (2 : ℕ)) ^ 2 := by
      have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
      have hrew : 2 * (Real.log (N : ℝ) ^ (2 : ℕ) / (N : ℝ)) *
          (Real.log (N : ℝ) ^ (2 : ℕ)) ^ 2 = 2 * Real.log (N : ℝ) ^ 6 / (N : ℝ) := by ring
      rw [hδ, lt_div_iff₀ hL4pos, hrew, div_lt_iff₀ hNpos]
      linarith [hNbig]
    have hgap : 2 * δ < 1 / ((q : ℝ) * (r : ℝ)) := lt_of_lt_of_le h2δ hinv
    refine Disjoint.mono ?_ ?_ (arc_disjoint hq1 hr1 hca hcb hne hgap)
    · exact fun _ hx => hx.2
    · exact fun _ hx => hx.2
  rw [hset]
  exact integral_biUnion2 hmeas hdisj hint
