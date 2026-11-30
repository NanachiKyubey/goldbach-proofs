import Mathlib

open scoped BigOperators

namespace Conjectures.Cuts.Task5a863f2476d73dcdaf23e331_aux

lemma sum_Icc_eq_sum_range' (f : ℕ → ℝ) (lo hi : ℕ) :
    ∑ t ∈ Finset.Icc lo hi, f t = ∑ i ∈ Finset.range (hi + 1 - lo), f (i + lo) := by
  refine Finset.sum_bij (fun t _ => t - lo) ?_ ?_ ?_ ?_
  · intro t ht
    have htl := Finset.mem_Icc.mp ht
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb h
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  · intro i hi_mem
    have : i < hi + 1 - lo := Finset.mem_range.mp hi_mem
    refine ⟨i + lo, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t ht
    have htl := Finset.mem_Icc.mp ht
    have : t - lo + lo = t := by omega
    rw [this]

lemma sin_lower (q B : ℕ) (hq : 2 ≤ q) (hnd : ¬ q ∣ B) :
    2 / (q : ℝ) ≤ |Real.sin (Real.pi * (B : ℝ) / (q : ℝ))| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  set r := B % q with hr_def
  have hr0 : r ≠ 0 := by
    intro h
    exact hnd (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  have hr2 : r < q := by rw [hr_def]; exact Nat.mod_lt B (by omega)
  have hB : (B : ℝ) = (q : ℝ) * ((B / q : ℕ) : ℝ) + (r : ℝ) := by
    have h := Nat.div_add_mod B q
    rw [← hr_def] at h
    have h' : (B : ℝ) = ((q * (B / q) + r : ℕ) : ℝ) := by exact_mod_cast h.symm
    rw [h']
    push_cast
    ring
  have hsplit : Real.pi * (B : ℝ) / (q : ℝ) = Real.pi * (r : ℝ) / (q : ℝ) + ((B / q : ℕ) : ℝ) * Real.pi := by
    rw [hB]
    field_simp
    ring
  rw [hsplit, Real.sin_add_nat_mul_pi]
  have hnonneg : 0 ≤ Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have h3 : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr2.le
      calc Real.pi * (r : ℝ) / (q : ℝ) ≤ Real.pi * (q : ℝ) / (q : ℝ) := by gcongr
        _ = Real.pi := by field_simp
  have habs : |(-1 : ℝ) ^ (B / q)| = 1 := by simp
  rw [abs_mul, habs, one_mul, abs_of_nonneg hnonneg]
  have hbase : 2 / (q : ℝ) ≤ Real.sin (Real.pi / (q : ℝ)) := by
    have hx0 : (0:ℝ) ≤ 2 / (q:ℝ) := by positivity
    have hx1 : (2:ℝ) / (q:ℝ) ≤ 1 := by
      rw [div_le_one hqpos]
      have h4 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have h2 := Real.le_sin_mul hx0 hx1
    have h3 : Real.pi / 2 * (2 / (q : ℝ)) = Real.pi / (q : ℝ) := by ring
    rw [← h3]
    exact h2
  have hqsub : ((q - r : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ q / 2 →
      Real.sin (Real.pi / (q : ℝ)) ≤ Real.sin (Real.pi * (s : ℝ) / (q : ℝ)) := by
    intro s hs1 hs2
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : (0:ℝ) ≤ Real.pi / (q:ℝ) := by positivity
      linarith [Real.pi_pos]
    · have hs2' : (s : ℝ) ≤ (q : ℝ) / 2 := by
        have h5 : (s : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hs2
        have h6 : ((q / 2 : ℕ) : ℝ) * 2 ≤ (q : ℝ) := by exact_mod_cast Nat.div_mul_le_self q 2
        linarith
      calc Real.pi * (s : ℝ) / (q : ℝ) ≤ Real.pi * ((q : ℝ) / 2) / (q : ℝ) := by gcongr
        _ = Real.pi / 2 := by field_simp
    · have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      calc Real.pi / (q : ℝ) = Real.pi * 1 / (q : ℝ) := by ring
        _ ≤ Real.pi * (s : ℝ) / (q : ℝ) := by gcongr
  rcases le_or_gt r (q - r) with h | h
  · have hs1 : 1 ≤ r := hr1
    have hs2 : r ≤ q / 2 := by omega
    have hle := hstep r hs1 hs2
    linarith
  · have hs1 : 1 ≤ q - r := by omega
    have hs2 : q - r ≤ q / 2 := by omega
    have heq : Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) = Real.sin (Real.pi * ((q - r : ℕ) : ℝ) / (q : ℝ)) := by
      rw [hqsub]
      have h7 : Real.pi * ((q : ℝ) - (r : ℝ)) / (q : ℝ) = Real.pi - Real.pi * (r : ℝ) / (q : ℝ) := by
        field_simp
      rw [h7]
      exact (Real.sin_pi_sub _).symm
    rw [heq]
    have hle := hstep (q - r) hs1 hs2
    linarith

lemma cos_sum_bound (q B : ℕ) (hq : 2 ≤ q) (hnd : ¬ q ∣ B) (lo hi : ℕ) :
    |∑ t ∈ Finset.Icc lo hi, Real.cos (2 * Real.pi * (((B * t : ℕ) : ℝ) / (q : ℝ)))| ≤ (q : ℝ) := by
  set a : ℝ := 2 * Real.pi * (B : ℝ) / (q : ℝ)
  have hrew : ∀ t : ℕ, (2 : ℝ) * Real.pi * (((B * t : ℕ) : ℝ) / (q : ℝ)) = a * (t : ℝ) := by
    intro t
    simp only [a, Nat.cast_mul]
    ring
  simp_rw [hrew]
  rw [sum_Icc_eq_sum_range']
  have hne : ∀ k : ℤ, a ≠ k * (2 * Real.pi) := by
    intro k hk
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have : (B : ℝ) = (q : ℝ) * (k : ℝ) := by
      have := hk
      simp only [a] at this
      field_simp at this
      linarith
    have hz : (B : ℤ) = (q : ℤ) * k := by exact_mod_cast this
    have hd : (q : ℤ) ∣ (B : ℤ) := ⟨k, hz⟩
    exact hnd (Int.natCast_dvd.mp hd)
  have hshift : (∑ i ∈ Finset.range (hi + 1 - lo), Real.cos (a * ((i + lo : ℕ) : ℝ)))
      = ∑ i ∈ Finset.range (hi + 1 - lo), Real.cos (a * (i : ℝ) + a * (lo : ℝ)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring_nf
  rw [hshift, Real.sum_cos (hi + 1 - lo) hne (a * (lo : ℝ))]
  have hsin : 2 / (q : ℝ) ≤ |Real.sin (a / 2)| := by
    have : a / 2 = Real.pi * (B : ℝ) / (q : ℝ) := by simp only [a]; ring
    rw [this]
    exact sin_lower q B hq hnd
  have hpos : (0:ℝ) < |Real.sin (a / 2)| := by
    have : (0:ℝ) < 2 / (q:ℝ) := by
      have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
      positivity
    linarith
  have hb : |Real.sin ((hi + 1 - lo : ℕ) * a / 2) * Real.cos (((hi + 1 - lo : ℕ) - 1) * a / 2 + a * (lo : ℝ))|
      ≤ 1 := by
    rw [abs_mul]
    calc |Real.sin ((hi + 1 - lo : ℕ) * a / 2)| * |Real.cos (((hi + 1 - lo : ℕ) - 1) * a / 2 + a * (lo : ℝ))|
        ≤ 1 * |Real.cos (((hi + 1 - lo : ℕ) - 1) * a / 2 + a * (lo : ℝ))| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) zero_le_one
      _ = 1 := one_mul 1
  have hdiv : |Real.sin ((hi + 1 - lo : ℕ) * a / 2) * Real.cos (((hi + 1 - lo : ℕ) - 1) * a / 2 + a * (lo : ℝ))| / |Real.sin (a / 2)|
      ≤ 1 / |Real.sin (a / 2)| := div_le_div_of_nonneg_right hb hpos.le
  have h2 : 1 / |Real.sin (a / 2)| ≤ (q : ℝ) / 2 := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    have := mul_le_mul_of_nonneg_left hsin (by positivity : (0:ℝ) ≤ (q:ℝ))
    have hq1 : (q:ℝ) * (2 / (q:ℝ)) = 2 := by field_simp
    linarith
  rw [abs_div]
  calc |Real.sin ((hi + 1 - lo : ℕ) * a / 2) * Real.cos (((hi + 1 - lo : ℕ) - 1) * a / 2 + a * (lo : ℝ))| / |Real.sin (a / 2)|
      ≤ 1 / |Real.sin (a / 2)| := hdiv
    _ ≤ (q : ℝ) / 2 := h2
    _ ≤ (q : ℝ) := by linarith

/-! ### Powerset expansion -/

lemma sum_powerset_prod (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ s.powerset, ∏ q ∈ d, f q = ∏ q ∈ s, (1 + f q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hins : ∀ d ∈ s.powerset, ∏ q ∈ insert a d, f q = f a * ∏ q ∈ d, f q := by
      intro d hd
      have had : a ∉ d := fun h => ha (Finset.mem_of_subset (Finset.mem_powerset.mp hd) h)
      rw [Finset.prod_insert had]
    rw [Finset.sum_powerset_insert ha, Finset.sum_congr rfl hins, ← Finset.mul_sum, ih,
      Finset.prod_insert ha]
    ring

/-! ### Reindexing multiples -/

lemma sum_filter_dvd (f : ℕ → ℝ) (M u v : ℕ) (hM : 0 < M) :
    ∑ m ∈ (Finset.Icc u v).filter (fun m => M ∣ m), f m
      = ∑ t ∈ Finset.Icc ((u + M - 1) / M) (v / M), f (M * t) := by
  refine Finset.sum_bij (fun m _ => m / M) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
    obtain ⟨hu, hv⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨k, hk⟩ := hdm
    have hk' : m = k * M := by rw [hk, mul_comm]
    have hkM : m / M = k := by rw [hk', Nat.mul_div_cancel k hM]
    rw [hkM]
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · rw [Nat.div_le_iff_le_mul hM]
      omega
    · rw [Nat.le_div_iff_mul_le hM]
      omega
  · intro a ha b hb h
    obtain ⟨haI, hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hdb⟩ := Finset.mem_filter.mp hb
    calc a = a / M * M := (Nat.div_mul_cancel hda).symm
      _ = b / M * M := by rw [h]
      _ = b := Nat.div_mul_cancel hdb
  · intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    refine ⟨M * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right M t⟩, ?_⟩
    · have h1 : u + M - 1 ≤ t * M + M - 1 := (Nat.div_le_iff_le_mul hM).mp ht1
      have h2 : M * t = t * M := mul_comm M t
      omega
    · have h1 : t * M ≤ v := (Nat.le_div_iff_mul_le hM).mp ht2
      have h2 : M * t = t * M := mul_comm M t
      omega
    · exact Nat.mul_div_cancel_left t hM
  · intro m hm
    obtain ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
    have h1 : M * (m / M) = m := by rw [mul_comm]; exact Nat.div_mul_cancel hdm
    rw [h1]

lemma prod_rpow_neg (d : Finset ℕ) (σ : ℝ) :
    ∏ q ∈ d, ((q : ℝ) ^ (-σ)) = ((∏ q ∈ d, (q : ℝ))) ^ (-σ) := by
  induction d using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      ← Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg (fun q _ => Nat.cast_nonneg q))]

lemma prod_dvd_of_subset_primeFactors (d : Finset ℕ) (hd : ∀ q ∈ d, q.Prime) (m : ℕ) (hm : m ≠ 0)
    (hsub : d ⊆ m.primeFactors) : (∏ q ∈ d, q) ∣ m := by
  have hsq : Squarefree (∏ q ∈ d, q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hd i hi) (hd j hj)).mpr hij)
    · intro i hi
      exact (hd i hi).squarefree
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact (Nat.prod_primeFactors_dvd_iff hm).mpr (by rwa [Nat.primeFactors_prod hd])

lemma subset_P_iff (p L m : ℕ) (hm : 0 < m) (d : Finset ℕ)
    (hdQ : d ⊆ ((Finset.Icc 3 L).filter Nat.Prime).erase p) :
    d ⊆ (m.primeFactors.erase 2).erase p ↔ (∏ q ∈ d, q) ∣ m := by
  have hdprime : ∀ q ∈ d, q.Prime := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_of_subset (Finset.erase_subset _ _) (hdQ hq))).2
  have hdne2 : ∀ q ∈ d, q ≠ 2 := by
    intro q hq
    have hqI := Finset.mem_of_subset (Finset.erase_subset _ _) (hdQ hq)
    have h1 := (Finset.mem_filter.mp hqI).1
    have : 3 ≤ q := (Finset.mem_Icc.mp h1).1
    omega
  have hdnep : ∀ q ∈ d, q ≠ p := fun q hq => Finset.ne_of_mem_erase (hdQ hq)
  have hm0 : m ≠ 0 := by omega
  constructor
  · intro hsub
    apply prod_dvd_of_subset_primeFactors d hdprime m hm0
    intro q hq
    exact Finset.mem_of_subset (Finset.erase_subset _ _)
      (Finset.mem_of_subset (Finset.erase_subset _ _) (hsub hq))
  · intro hdiv q hq
    have hmono : (∏ x ∈ d, x).primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdiv hm0
    have hpf : (∏ x ∈ d, x).primeFactors = d := Nat.primeFactors_prod hdprime
    have hqm : q ∈ m.primeFactors := hmono (by rw [hpf]; exact hq)
    exact Finset.mem_erase.mpr ⟨hdnep q hq, Finset.mem_erase.mpr ⟨hdne2 q hq, hqm⟩⟩

/-! ### Telescoping bound -/

lemma rpow_neg_one_add_le (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ)) ^ (-1 - σ) ≤ (((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) / σ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  set u : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ)
  have hu0 : 0 < u := by
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [hn1]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact div_pos hpos hnpos
  have hu1 : u ≤ 1 := by
    rw [div_le_one hnpos]
    linarith [hn1]
  have hbern : 1 + (1 - u) * σ ≤ u ^ (-σ) := by
    have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    have hexp : -σ * Real.log u + 1 ≤ Real.exp (-σ * Real.log u) := Real.add_one_le_exp _
    have hrw : u ^ (-σ) = Real.exp (-σ * Real.log u) := by
      rw [Real.rpow_def_of_pos hu0]
      ring
    rw [hrw]
    have hmul : σ * (1 - u) ≤ -σ * Real.log u := by
      have : (1 - u) ≤ -Real.log u := by linarith
      nlinarith
    linarith
  have hkey : σ * (n : ℝ) ^ (-1 - σ) ≤ ((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ) := by
    have hmul : ((n - 1 : ℕ) : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) * u ^ (-σ) := by
      have hu : ((n - 1 : ℕ) : ℝ) = (n : ℝ) * u := by
        change ((n - 1 : ℕ) : ℝ) = (n : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ))
        rw [mul_div_cancel₀ _ (ne_of_gt hnpos)]
      rw [hu, Real.mul_rpow (Nat.cast_nonneg n) hu0.le]
    have h1u : 1 - u = 1 / (n : ℝ) := by
      simp only [u]
      rw [hn1]
      field_simp
      ring
    have hpow : (n : ℝ) ^ (-σ) * (1 / (n : ℝ)) = (n : ℝ) ^ (-1 - σ) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hnpos]
      congr 1
      ring
    rw [hmul]
    have hrew : σ * (n : ℝ) ^ (-1 - σ) = (n : ℝ) ^ (-σ) * (σ * (1 - u)) := by
      rw [h1u]
      calc σ * (n : ℝ) ^ (-1 - σ) = σ * ((n : ℝ) ^ (-σ) * (1 / (n : ℝ))) := by rw [hpow]
        _ = (n : ℝ) ^ (-σ) * (σ * (1 / (n : ℝ))) := by ring
    rw [hrew]
    calc (n : ℝ) ^ (-σ) * (σ * (1 - u)) ≤ (n : ℝ) ^ (-σ) * (u ^ (-σ) - 1) := by
          have : σ * (1 - u) ≤ u ^ (-σ) - 1 := by linarith
          exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (n : ℝ) ^ (-σ) * u ^ (-σ) - (n : ℝ) ^ (-σ) := by ring
  rw [le_div_iff₀ hσ]
  linarith

lemma sum_Icc_rpow_le (σ : ℝ) (hσ : 0 < σ) (L : ℕ) :
    ∑ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - σ) ≤ 2 ^ (-σ) / σ := by
  by_cases hL : 3 ≤ L
  · have hpt : ∀ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - σ) ≤
        (((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) / σ := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      exact rpow_neg_one_add_le σ hσ n hn2
    have h1 : ∑ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - σ) ≤
        ∑ n ∈ Finset.Icc 3 L, (((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) / σ :=
      Finset.sum_le_sum hpt
    have h2 : ∑ n ∈ Finset.Icc 3 L, (((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ))
        = (2 : ℝ) ^ (-σ) - (L : ℝ) ^ (-σ) := by
      set g : ℕ → ℝ := fun n => ((n : ℝ)) ^ (-σ)
      have h3 : ∀ n : ℕ, ((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ) = g (n - 1) - g n := fun _ => rfl
      simp_rw [h3]
      rw [sum_Icc_eq_sum_range']
      have h4 : L + 1 - 3 = L - 2 := by omega
      rw [h4]
      have h5 : ∀ i : ℕ, g (i + 3 - 1) - g (i + 3) = g (i + 2) - g (i + 2 + 1) := by
        intro i
        have : i + 3 - 1 = i + 2 := by omega
        rw [this]
      simp_rw [h5]
      rw [Finset.sum_range_sub' (fun j => g (j + 2)) (L - 2)]
      have h6 : (0 : ℕ) + 2 = 2 := rfl
      have h7 : (L - 2) + 2 = L := by omega
      rw [h6, h7]
      simp only [g]
      push_cast
      rfl
    calc ∑ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - σ)
        ≤ ∑ n ∈ Finset.Icc 3 L, (((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) / σ := h1
      _ = (∑ n ∈ Finset.Icc 3 L, (((n - 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ))) / σ := by
          rw [← Finset.sum_div]
      _ = ((2 : ℝ) ^ (-σ) - (L : ℝ) ^ (-σ)) / σ := by rw [h2]
      _ ≤ 2 ^ (-σ) / σ := by
          have : (0 : ℝ) ≤ (L : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg L) _
          have h8 : (2 : ℝ) ^ (-σ) - (L : ℝ) ^ (-σ) ≤ 2 ^ (-σ) := by linarith
          exact div_le_div_of_nonneg_right h8 hσ.le
  · have hempty : Finset.Icc 3 L = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

lemma inner_bound (p a N L M : ℕ) (hp : 2 ≤ p) (hM : 0 < M) (hnd : ¬ p ∣ a * M)
    (hML : ∀ t ∈ Finset.Icc ((p + M - 1) / M) (L / M), M * t ∈ Finset.Icc p L)
    (hN : ∀ m ∈ Finset.Icc p L, p * m ≤ N) :
    |∑ t ∈ Finset.Icc ((p + M - 1) / M) (L / M),
        ((N - p * (M * t) : ℕ) : ℝ) *
          Real.cos (2 * Real.pi * (((a * (M * t) : ℕ) : ℝ) / (p : ℝ)))| ≤ (N : ℝ) * p := by
  set I : Finset ℕ := Finset.Icc ((p + M - 1) / M) (L / M)
  set cc : ℕ → ℝ := fun t => Real.cos (2 * Real.pi * (((a * (M * t) : ℕ) : ℝ) / (p : ℝ)))
  have hbound : ∀ t ∈ I, p * (M * t) ≤ N := fun t ht => hN (M * t) (hML t ht)
  have hcount : ∀ t ∈ I,
      ((N - p * (M * t) : ℕ) : ℝ) = ∑ k ∈ Finset.range N, if p * (M * t) ≤ k then (1 : ℝ) else 0 := by
    intro t ht
    rw [Finset.sum_boole]
    have hset : (Finset.range N).filter (fun k => p * (M * t) ≤ k) = Finset.Ico (p * (M * t)) N := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
  have hstep : (∑ t ∈ I, ((N - p * (M * t) : ℕ) : ℝ) * cc t) =
      ∑ t ∈ I, ∑ k ∈ Finset.range N, (if p * (M * t) ≤ k then cc t else 0) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [hcount t ht, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : p * (M * t) ≤ k <;> simp [hk]
  have hmain : (∑ t ∈ I, ((N - p * (M * t) : ℕ) : ℝ) * cc t) =
      ∑ k ∈ Finset.range N, ∑ t ∈ I, (if p * (M * t) ≤ k then cc t else 0) := by
    rw [hstep, Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range N,
      |∑ t ∈ I, (if p * (M * t) ≤ k then cc t else 0)| ≤ (p : ℝ) := by
    intro k _
    rw [← Finset.sum_filter]
    have hpM : 0 < p * M := by positivity
    have hset : I.filter (fun t => p * (M * t) ≤ k) =
        Finset.Icc ((p + M - 1) / M) (min (L / M) (k / (p * M))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff, I]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, ?_⟩
        have h4 : t * (p * M) ≤ k := by
          have : t * (p * M) = p * (M * t) := by ring
          omega
        exact (Nat.le_div_iff_mul_le hpM).mpr h4
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        have h4 := (Nat.le_div_iff_mul_le hpM).mp h3
        have : t * (p * M) = p * (M * t) := by ring
        omega
    rw [hset]
    have hcos : (∑ t ∈ Finset.Icc ((p + M - 1) / M) (min (L / M) (k / (p * M))), cc t) =
        ∑ t ∈ Finset.Icc ((p + M - 1) / M) (min (L / M) (k / (p * M))),
          Real.cos (2 * Real.pi * ((((a * M) * t : ℕ) : ℝ) / (p : ℝ))) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hmul : a * (M * t) = (a * M) * t := by ring
      simp only [cc]
      rw [hmul]
    rw [hcos]
    exact cos_sum_bound p (a * M) hp hnd ((p + M - 1) / M) (min (L / M) (k / (p * M)))
  change |∑ t ∈ I, ((N - p * (M * t) : ℕ) : ℝ) * cc t| ≤ (N : ℝ) * p
  rw [hmain]
  calc |∑ k ∈ Finset.range N, ∑ t ∈ I, (if p * (M * t) ≤ k then cc t else 0)|
      ≤ ∑ k ∈ Finset.range N, |∑ t ∈ I, (if p * (M * t) ≤ k then cc t else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (p : ℝ) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * p := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp

lemma inner2 (p a N L : ℕ) (hp : Nat.Prime p) (hne2 : p ≠ 2) (ha1 : 0 < a) (ha2 : a < p)
    (d : Finset ℕ) (hdQ : d ⊆ ((Finset.Icc 3 L).filter Nat.Prime).erase p)
    (hN : ∀ m ∈ Finset.Icc p L, p * m ≤ N) :
    |∑ m ∈ ((Finset.Icc p L).filter Even).filter (fun m => d ⊆ (m.primeFactors.erase 2).erase p),
        ((N - p * m : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((a : ℝ) * (m : ℝ) / (p : ℝ)))| ≤ (N : ℝ) * p ∧
      (¬ (∏ q ∈ d, q) ≤ L →
        (∑ m ∈ ((Finset.Icc p L).filter Even).filter (fun m => d ⊆ (m.primeFactors.erase 2).erase p),
          ((N - p * m : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((a : ℝ) * (m : ℝ) / (p : ℝ)))) = 0) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hdQ' : ∀ q ∈ d, q.Prime ∧ 3 ≤ q ∧ q ≠ p := by
    intro q hq
    have h1 := hdQ hq
    have h2 := Finset.mem_of_subset (Finset.erase_subset _ _) h1
    have h3 := Finset.mem_filter.mp h2
    exact ⟨h3.2, (Finset.mem_Icc.mp h3.1).1, Finset.ne_of_mem_erase h1⟩
  have hodd_of : ∀ (e : Finset ℕ), e ⊆ d → Odd (∏ q ∈ e, q) := by
    intro e he
    induction e using Finset.induction_on with
    | empty => exact odd_one
    | @insert b s hb ih =>
      rw [Finset.prod_insert hb]
      have hbq := hdQ' b (he (Finset.mem_insert_self b s))
      have hbo : Odd b := hbq.1.odd_of_ne_two (by omega)
      exact hbo.mul (ih (fun q hq => he (Finset.mem_insert_of_mem hq)))
  have hnoddtwo : ¬ 2 ∣ ∏ q ∈ d, q := by
    intro h
    have h0 : (∏ q ∈ d, q) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
    have ho := hodd_of d (Finset.Subset.refl d)
    rw [Nat.odd_iff] at ho
    omega
  have hnp_of : ∀ (e : Finset ℕ), e ⊆ d → ¬ p ∣ ∏ q ∈ e, q := by
    intro e he
    induction e using Finset.induction_on with
    | empty =>
      intro h
      have h1 : (∏ q ∈ (∅ : Finset ℕ), q) = 1 := by simp
      rw [h1] at h
      have := Nat.le_of_dvd (by norm_num) h
      have := hp.two_le
      omega
    | @insert b s hb ih =>
      rw [Finset.prod_insert hb]
      intro h
      rcases hp.dvd_mul.mp h with h1 | h1
      · have hbq := hdQ' b (he (Finset.mem_insert_self b s))
        have : b = p := (hbq.1.dvd_iff_eq (by omega : p ≠ 1)).mp h1
        exact hbq.2.2 this
      · exact ih (fun q hq => he (Finset.mem_insert_of_mem hq)) h1
  have hfilt : ∀ m ∈ Finset.Icc p L,
      (Even m ∧ d ⊆ (m.primeFactors.erase 2).erase p) ↔ 2 * (∏ q ∈ d, q) ∣ m := by
    intro m hm
    have hmpos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hsub := subset_P_iff p L m hmpos d hdQ
    constructor
    · rintro ⟨he, hs⟩
      have hn : (∏ q ∈ d, q) ∣ m := hsub.mp hs
      have h2 : 2 ∣ m := even_iff_two_dvd.mp he
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnoddtwo) h2 hn
    · intro hdiv
      have h2 : 2 ∣ m := Nat.dvd_trans (dvd_mul_right 2 _) hdiv
      have hn : (∏ q ∈ d, q) ∣ m := Nat.dvd_trans (dvd_mul_left _ _) hdiv
      exact ⟨even_iff_two_dvd.mpr h2, hsub.mpr hn⟩
  have hfs : ((Finset.Icc p L).filter Even).filter (fun m => d ⊆ (m.primeFactors.erase 2).erase p) =
      (Finset.Icc p L).filter (fun m => 2 * (∏ q ∈ d, q) ∣ m) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, he⟩, hs⟩; exact ⟨hm, (hfilt m hm).mp ⟨he, hs⟩⟩
    · rintro ⟨hm, hdiv⟩
      have h := (hfilt m hm).mpr hdiv
      exact ⟨⟨hm, h.1⟩, h.2⟩
  have hM : 0 < 2 * ∏ q ∈ d, q :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos (fun q hq => by have := (hdQ' q hq).2.1; omega))
  have hre := sum_filter_dvd
    (fun m => ((N - p * m : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((a : ℝ) * (m : ℝ) / (p : ℝ))))
    (2 * ∏ q ∈ d, q) p L hM
  constructor
  · rw [hfs, hre]
    have hcos : ∀ t : ℕ,
        Real.cos (2 * Real.pi * ((a : ℝ) * (((2 * ∏ q ∈ d, q) * t : ℕ) : ℝ) / (p : ℝ))) =
        Real.cos (2 * Real.pi * (((a * ((2 * ∏ q ∈ d, q) * t) : ℕ) : ℝ) / (p : ℝ))) := by
      intro t
      congr 1
      push_cast
      ring
    simp_rw [hcos]
    refine inner_bound p a N L (2 * ∏ q ∈ d, q) (by omega) hM ?_ ?_ ?_
    · intro hdiv
      rcases hp.dvd_mul.mp hdiv with h | h
      · have := Nat.le_of_dvd ha1 h; omega
      · rcases hp.dvd_mul.mp h with h | h
        · have := Nat.le_of_dvd (by norm_num) h
          have := hp.two_le
          omega
        · exact hnp_of d (Finset.Subset.refl d) h
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hh := (Nat.div_le_iff_le_mul hM).mp h1
        have hcomm : (2 * ∏ q ∈ d, q) * t = t * (2 * ∏ q ∈ d, q) := mul_comm _ _
        omega
      · have hh := (Nat.le_div_iff_mul_le hM).mp h2
        have hcomm : (2 * ∏ q ∈ d, q) * t = t * (2 * ∏ q ∈ d, q) := mul_comm _ _
        omega
    · exact hN
  · intro hlt
    rw [hfs, hre]
    have hL0 : L / (2 * ∏ q ∈ d, q) = 0 := Nat.div_eq_of_lt (by omega)
    have hlo1 : 1 ≤ (p + 2 * ∏ q ∈ d, q - 1) / (2 * ∏ q ∈ d, q) := by
      have hle : 2 * ∏ q ∈ d, q ≤ p + 2 * ∏ q ∈ d, q - 1 := by have := hp3; omega
      exact Nat.div_pos hle hM
    have hempty : Finset.Icc ((p + 2 * ∏ q ∈ d, q - 1) / (2 * ∏ q ∈ d, q)) (L / (2 * ∏ q ∈ d, q)) = ∅ := by
      rw [hL0]
      exact Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]

end Conjectures.Cuts.Task5a863f2476d73dcdaf23e331_aux

open Conjectures.Cuts.Task5a863f2476d73dcdaf23e331_aux

theorem Conjectures.Cuts.Task5a863f2476d73dcdaf23e331 :
    have x1 : ℝ → ℕ → ℕ → ℝ := fun (x1 : ℝ) (x2 x3 : ℕ) => (2 : ℝ) * x1 * (↑x2 - (1 : ℝ)) / (↑x2 - (2 : ℝ)) * if Even x3 then ∏ x4 ∈ (x3.primeFactors.erase (2 : ℕ)).erase x2, ((1 : ℝ) + (1 : ℝ) / (↑x4 - (2 : ℝ))) else (0 : ℝ); ∀ (x2 : ℝ), (0 : ℝ) ≤ x2 → x2 ≤ (1 : ℝ) → ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (2 : ℕ) ≤ x8 → Nat.Prime x9 → x9 ≠ (2 : ℕ) → (x9 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x8 → x8 ≤ (4 : ℕ) * (x9 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x16 ≤ x8, ∀ (x18 : ℕ), (0 : ℕ) < x18 → x18 < x9 → ∑ x21 ∈ Finset.Icc x9 ((x16 - (1 : ℕ)) / x9), ↑(x16 - x9 * x21) * x1 x2 x9 x21 * Real.cos ((2 : ℝ) * Real.pi * (↑x18 * ↑x21 / ↑x9)) ≤ ↑x8 ^ ((5 / 4 : ℝ) + x5) := by
  intro x1 x2 hx2a hx2b x5 hx5
  have hx5ne : x5 ≠ 0 := ne_of_gt hx5
  set R : ℝ := 4 * Real.exp (3 / x5)
  have hRpos : 0 < R := by positivity
  refine ⟨Nat.ceil (4 * R ^ (4 / x5)), ?_⟩
  intro x8 x9 hx7 hx8 hp hne hlo hhi x16 hx16 x18 ha1 ha2
  have hpow4 : (x9 ^ 2) ^ 2 = x9 ^ 4 := by ring
  rw [hpow4] at hlo hhi
  have hp3 : 3 ≤ x9 := by have := hp.two_le; omega
  have hx9p : (0 : ℝ) < (x9 : ℝ) := by exact_mod_cast (by omega : 0 < x9)
  have hx8nn : (0 : ℝ) ≤ (x8 : ℝ) := Nat.cast_nonneg x8
  have hx8p : (0 : ℝ) < (x8 : ℝ) := by
    have h1 : (x9 : ℝ) ^ 4 ≤ (x8 : ℝ) := by exact_mod_cast hlo
    have h2 : (0 : ℝ) < (x9 : ℝ) ^ 4 := by positivity
    linarith
  set c : ℝ := 2 * x2 * ((x9 : ℝ) - 1) / ((x9 : ℝ) - 2)
  have hden : (0 : ℝ) < (x9 : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (x9 : ℝ) := by exact_mod_cast hp3
    linarith
  have hc' : c = (2 * x2) * (((x9 : ℝ) - 1) / ((x9 : ℝ) - 2)) := by
    simp only [c]
    rw [mul_div_assoc]
  have hx9m1 : (0 : ℝ) ≤ (x9 : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (x9 : ℝ) := by exact_mod_cast hp3
    linarith
  have hc0 : 0 ≤ c := by
    rw [hc']
    exact mul_nonneg (by linarith) (div_nonneg hx9m1 hden.le)
  have hc4 : c ≤ 4 := by
    rw [hc']
    have h1 : (2 : ℝ) * x2 ≤ 2 := by linarith
    have h2 : ((x9 : ℝ) - 1) / ((x9 : ℝ) - 2) ≤ 2 := by
      rw [div_le_iff₀ hden]
      have : (3 : ℝ) ≤ (x9 : ℝ) := by exact_mod_cast hp3
      linarith
    calc (2 * x2) * (((x9 : ℝ) - 1) / ((x9 : ℝ) - 2)) ≤ 2 * 2 :=
        mul_le_mul h1 h2 (div_nonneg hx9m1 hden.le) (by norm_num)
      _ = 4 := by norm_num
  set L : ℕ := (x16 - 1) / x9
  set I : Finset ℕ := Finset.Icc x9 L
  set w : ℕ → ℝ := fun m => ((x16 - x9 * m : ℕ) : ℝ)
  set cs : ℕ → ℝ := fun m => Real.cos (2 * Real.pi * ((x18 : ℝ) * (m : ℝ) / (x9 : ℝ)))
  set P : ℕ → Finset ℕ := fun m => (m.primeFactors.erase 2).erase x9
  set G : ℕ → ℝ := fun m => ∏ q ∈ P m, (1 + 1 / ((q : ℝ) - 2))
  set g : Finset ℕ → ℝ := fun d => ∏ q ∈ d, (1 : ℝ) / ((q : ℝ) - 2)
  set Q : Finset ℕ := ((Finset.Icc 3 L).filter Nat.Prime).erase x9
  set nf : Finset ℕ → ℕ := fun d => ∏ q ∈ d, q
  have hQ3 : ∀ q ∈ Q, 3 ≤ q := fun q hq =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_of_subset (Finset.erase_subset _ _) hq)).1).1
  have hQsub : Q ⊆ Finset.Icc 3 L := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_of_subset (Finset.erase_subset _ _) hq)).1
  have hN : ∀ m ∈ Finset.Icc x9 L, x9 * m ≤ x16 := by
    intro m hm
    have hmL : m ≤ (x16 - 1) / x9 := (Finset.mem_Icc.mp hm).2
    have h1 : m * x9 ≤ x16 - 1 := (Nat.le_div_iff_mul_le (by omega : 0 < x9)).mp hmL
    have hcomm : x9 * m = m * x9 := mul_comm x9 m
    omega
  have hg : ∀ d ∈ Q.powerset, 0 ≤ g d := by
    intro d hd
    refine Finset.prod_nonneg (fun q hq => ?_)
    have hq3 : 3 ≤ q := hQ3 q (Finset.mem_powerset.mp hd hq)
    have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    positivity
  have hsub1 : ∀ m ∈ I.filter Even, ∀ d ∈ (P m).powerset, d ⊆ Q := by
    intro m hm d hd q hq
    have hqP : q ∈ (m.primeFactors.erase 2).erase x9 := Finset.mem_powerset.mp hd hq
    have hqm : q ∈ m.primeFactors :=
      Finset.mem_of_subset (Finset.erase_subset _ _) (Finset.mem_of_subset (Finset.erase_subset _ _) hqP)
    have hqprime : q.Prime := (Nat.mem_primeFactors.mp hqm).1
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqne2 : q ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_subset (Finset.erase_subset _ _) hqP)
    have hqnep : q ≠ x9 := Finset.ne_of_mem_erase hqP
    have hmI : m ∈ Finset.Icc x9 L := (Finset.mem_filter.mp hm).1
    have hmL : m ≤ L := (Finset.mem_Icc.mp hmI).2
    have hm3 : 3 ≤ m := by have := (Finset.mem_Icc.mp hmI).1; omega
    have hqmle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hqm).2.1
    exact Finset.mem_erase.mpr ⟨hqnep, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hqprime⟩⟩
  have hS : (∑ m ∈ I, w m * x1 x2 x9 m * cs m) = c * ∑ m ∈ I.filter Even, w m * G m * cs m := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hx1m : x1 x2 x9 m = c * (if Even m then G m else 0) := by
      simp only [x1, c, G, P]
    rw [hx1m]
    by_cases he : Even m
    · simp only [he, ite_true]; ring
    · simp only [he, ite_false]; ring
  have hT : (∑ m ∈ I.filter Even, w m * G m * cs m) =
      ∑ d ∈ Q.powerset, g d * ∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m := by
    have hA : ∀ m ∈ I.filter Even, G m = ∑ d ∈ (P m).powerset, g d := by
      intro m hm
      have hG : G m = ∏ q ∈ P m, (1 + (1 : ℝ) / ((q : ℝ) - 2)) := rfl
      rw [hG, ← sum_powerset_prod]
    have hB : ∀ m ∈ I.filter Even, ∑ d ∈ (P m).powerset, g d =
        ∑ d ∈ Q.powerset, (if d ⊆ P m then g d else 0) := by
      intro m hm
      rw [← Finset.sum_filter]
      have hset : (Q.powerset).filter (fun d => d ⊆ P m) = (P m).powerset := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨h1, h2⟩; exact h2
        · intro h; exact ⟨hsub1 m hm d (Finset.mem_powerset.mpr h), h⟩
      rw [hset]
    have h1 : (∑ m ∈ I.filter Even, w m * G m * cs m) =
        ∑ m ∈ I.filter Even, ∑ d ∈ (P m).powerset, g d * (w m * cs m) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hrew : w m * G m * cs m = G m * (w m * cs m) := by ring
      rw [hrew, hA m hm, Finset.sum_mul]
    have h2 : (∑ m ∈ I.filter Even, ∑ d ∈ (P m).powerset, g d * (w m * cs m)) =
        ∑ m ∈ I.filter Even, ∑ d ∈ Q.powerset, (if d ⊆ P m then g d * (w m * cs m) else 0) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hB' := hB m hm
      calc (∑ d ∈ (P m).powerset, g d * (w m * cs m))
          = (∑ d ∈ (P m).powerset, g d) * (w m * cs m) := (Finset.sum_mul _ _ _).symm
        _ = (∑ d ∈ Q.powerset, (if d ⊆ P m then g d else 0)) * (w m * cs m) := by rw [hB']
        _ = ∑ d ∈ Q.powerset, (if d ⊆ P m then g d * (w m * cs m) else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d hd => ?_)
            by_cases h : d ⊆ P m <;> simp [h]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hL2 : (∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m) =
        ∑ m ∈ I.filter Even, (if d ⊆ P m then w m * cs m else 0) :=
      Finset.sum_filter (fun m => d ⊆ P m) (fun m => w m * cs m)
    rw [hL2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    by_cases h : d ⊆ P m
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      ring
  have hrank' : ∑ d ∈ Q.powerset, g d * ((L : ℝ) / (nf d : ℝ)) ^ x5 ≤
      (L : ℝ) ^ x5 * Real.exp (3 / x5) := by
    have h1 : ∀ d ∈ Q.powerset, g d * ((L : ℝ) / (nf d : ℝ)) ^ x5 =
        (L : ℝ) ^ x5 * ∏ q ∈ d, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)) := by
      intro d hd
      rw [Real.div_rpow (Nat.cast_nonneg L) (Nat.cast_nonneg _), div_eq_mul_inv,
        ← Real.rpow_neg (Nat.cast_nonneg _)]
      have hn : ((nf d : ℝ)) ^ (-x5) = ∏ q ∈ d, ((q : ℝ) ^ (-x5)) := by
        simp only [nf, Nat.cast_prod]
        exact (prod_rpow_neg d x5).symm
      have hg' : g d = ∏ q ∈ d, (1 : ℝ) / ((q : ℝ) - 2) := rfl
      rw [hn, hg']
      rw [show (∏ q ∈ d, (1 : ℝ) / ((q : ℝ) - 2)) * ((L : ℝ) ^ x5 * ∏ q ∈ d, ((q : ℝ) ^ (-x5))) =
          (L : ℝ) ^ x5 * ((∏ q ∈ d, (1 : ℝ) / ((q : ℝ) - 2)) * ∏ q ∈ d, ((q : ℝ) ^ (-x5))) by ring]
      rw [← Finset.prod_mul_distrib]
    have h2 : ∑ d ∈ Q.powerset, (L : ℝ) ^ x5 * ∏ q ∈ d, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)) =
        (L : ℝ) ^ x5 * ∏ q ∈ Q, (1 + ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5))) := by
      rw [← Finset.mul_sum, sum_powerset_prod]
    have h3 : ∏ q ∈ Q, (1 + ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5))) ≤
        Real.exp (∑ q ∈ Q, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5))) := by
      set y : ℕ → ℝ := fun q => (1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)
      have hy : ∀ q ∈ Q, 0 ≤ y q := by
        intro q hq
        have hq3 := hQ3 q hq
        have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
          linarith
        positivity
      have hstep : ∀ (s : Finset ℕ), (∀ q ∈ s, 0 ≤ y q) →
          ∏ q ∈ s, (1 + y q) ≤ ∏ q ∈ s, Real.exp (y q) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          have ha0 : 0 ≤ y a := hs a (Finset.mem_insert_self a s)
          have hs' : ∀ q ∈ s, 0 ≤ y q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 : 1 + y a ≤ Real.exp (y a) := by
            have := Real.add_one_le_exp (y a); linarith
          have h2 := ih hs'
          have h3 : 0 ≤ ∏ q ∈ s, (1 + y q) :=
            Finset.prod_nonneg (fun q hq => by
              have := hs q (Finset.mem_insert_of_mem hq); linarith)
          exact mul_le_mul h1 h2 h3 (by positivity)
      calc ∏ q ∈ Q, (1 + y q) ≤ ∏ q ∈ Q, Real.exp (y q) := hstep Q hy
        _ = Real.exp (∑ q ∈ Q, y q) := (Real.exp_sum Q y).symm
    have hqle : ∀ q ∈ Q, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)) ≤ 3 * ((q : ℝ)) ^ (-1 - x5) := by
      intro q hq
      have hq3 : 3 ≤ q := hQ3 q hq
      have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have h1 : (1 : ℝ) / ((q : ℝ) - 2) ≤ 3 / (q : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hqpos]
        linarith
      have h2 : (0 : ℝ) ≤ (q : ℝ) ^ (-x5) := Real.rpow_nonneg (Nat.cast_nonneg q) _
      have h3 : (3 / (q : ℝ)) * (q : ℝ) ^ (-x5) = 3 * ((q : ℝ)) ^ (-1 - x5) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        have hre : (3 : ℝ) * (q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ (-x5) =
            3 * ((q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ (-x5)) := by ring
        rw [hre, ← Real.rpow_add hqpos]
        congr 1
      calc ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)) ≤ (3 / (q : ℝ)) * (q : ℝ) ^ (-x5) :=
          mul_le_mul_of_nonneg_right h1 h2
        _ = 3 * ((q : ℝ)) ^ (-1 - x5) := h3
    have h4 : ∑ q ∈ Q, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)) ≤
        3 * ∑ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - x5) := by
      calc ∑ q ∈ Q, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5))
          ≤ ∑ q ∈ Q, 3 * ((q : ℝ)) ^ (-1 - x5) := Finset.sum_le_sum hqle
        _ = 3 * ∑ q ∈ Q, ((q : ℝ)) ^ (-1 - x5) := by rw [← Finset.mul_sum]
        _ ≤ 3 * ∑ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - x5) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg hQsub
              (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h5 : ∑ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - x5) ≤ 2 ^ (-x5) / x5 := sum_Icc_rpow_le x5 hx5 L
    have h6 : (2 : ℝ) ^ (-x5) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h6' : (2 : ℝ) ^ (-x5) / x5 ≤ 1 / x5 := div_le_div_of_nonneg_right h6 hx5.le
    have h7 : (3 : ℝ) * (2 ^ (-x5) / x5) ≤ 3 / x5 := by
      have : (3 : ℝ) * (2 ^ (-x5) / x5) ≤ 3 * (1 / x5) := mul_le_mul_of_nonneg_left h6' (by norm_num)
      linarith [show (3 : ℝ) * (1 / x5) = 3 / x5 by ring]
    have h8 : ∑ q ∈ Q, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)) ≤ 3 / x5 := by
      have : (3 : ℝ) * ∑ n ∈ Finset.Icc 3 L, ((n : ℝ)) ^ (-1 - x5) ≤ 3 * (2 ^ (-x5) / x5) :=
        mul_le_mul_of_nonneg_left h5 (by norm_num)
      linarith
    calc ∑ d ∈ Q.powerset, g d * ((L : ℝ) / (nf d : ℝ)) ^ x5
        = ∑ d ∈ Q.powerset, (L : ℝ) ^ x5 * ∏ q ∈ d, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5)) :=
          Finset.sum_congr rfl h1
      _ = (L : ℝ) ^ x5 * ∏ q ∈ Q, (1 + ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5))) := h2
      _ ≤ (L : ℝ) ^ x5 * Real.exp (∑ q ∈ Q, ((1 : ℝ) / ((q : ℝ) - 2) * (q : ℝ) ^ (-x5))) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (Nat.cast_nonneg L) _)
      _ ≤ (L : ℝ) ^ x5 * Real.exp (3 / x5) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h8) (Real.rpow_nonneg (Nat.cast_nonneg L) _)
  have hT_bound : |∑ m ∈ I.filter Even, w m * G m * cs m| ≤
      ((x16 : ℝ) * (x9 : ℝ)) * ((L : ℝ) ^ x5 * Real.exp (3 / x5)) := by
    rw [hT]
    have hper : ∀ d ∈ Q.powerset, g d * |∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m| ≤
        ((x16 : ℝ) * (x9 : ℝ)) * (g d * ((L : ℝ) / (nf d : ℝ)) ^ x5) := by
      intro d hd
      have hdQ : d ⊆ Q := Finset.mem_powerset.mp hd
      have h2 := inner2 x9 x18 x16 L hp hne ha1 ha2 d hdQ hN
      by_cases hlt : (∏ q ∈ d, q) ≤ L
      · have h1 : |∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m| ≤
            (x16 : ℝ) * (x9 : ℝ) := h2.1
        have hnf1 : 1 ≤ nf d := Finset.one_le_prod (fun q hq => by
          have := hQ3 q (hdQ hq); omega)
        have hLnn : (1 : ℝ) ≤ (L : ℝ) / (nf d : ℝ) := by
          have hA : (nf d : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlt
          have hB : (0 : ℝ) < (nf d : ℝ) := by exact_mod_cast (by omega : 0 < nf d)
          rw [le_div_iff₀ hB]
          linarith
        have h3 : 1 ≤ ((L : ℝ) / (nf d : ℝ)) ^ x5 := Real.one_le_rpow hLnn hx5.le
        calc g d * |∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m|
            ≤ g d * ((x16 : ℝ) * (x9 : ℝ)) := mul_le_mul_of_nonneg_left h1 (hg d hd)
          _ = ((x16 : ℝ) * (x9 : ℝ)) * g d := by ring
          _ = ((x16 : ℝ) * (x9 : ℝ)) * (g d * 1) := by ring
          _ ≤ ((x16 : ℝ) * (x9 : ℝ)) * (g d * ((L : ℝ) / (nf d : ℝ)) ^ x5) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hg d hd)) (by positivity)
      · have h0 : (∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m) = 0 := h2.2 hlt
        rw [h0, abs_zero, mul_zero]
        have hp1 : 0 ≤ (x16 : ℝ) * (x9 : ℝ) := by positivity
        have hp2 : 0 ≤ (L : ℝ) / (nf d : ℝ) := by positivity
        exact mul_nonneg hp1 (mul_nonneg (hg d hd) (Real.rpow_nonneg hp2 _))
    calc |∑ d ∈ Q.powerset, g d * ∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m|
        ≤ ∑ d ∈ Q.powerset, |g d * ∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ Q.powerset, g d * |∑ m ∈ (I.filter Even).filter (fun m => d ⊆ P m), w m * cs m| := by
          refine Finset.sum_congr rfl (fun d hd => ?_)
          rw [abs_mul, abs_of_nonneg (hg d hd)]
      _ ≤ ∑ d ∈ Q.powerset, ((x16 : ℝ) * (x9 : ℝ)) * (g d * ((L : ℝ) / (nf d : ℝ)) ^ x5) :=
          Finset.sum_le_sum hper
      _ = ((x16 : ℝ) * (x9 : ℝ)) * ∑ d ∈ Q.powerset, g d * ((L : ℝ) / (nf d : ℝ)) ^ x5 := by
          rw [← Finset.mul_sum]
      _ ≤ ((x16 : ℝ) * (x9 : ℝ)) * ((L : ℝ) ^ x5 * Real.exp (3 / x5)) :=
          mul_le_mul_of_nonneg_left hrank' (by positivity)
  have hx16r : (x16 : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast hx16
  have hLle : (L : ℝ) ≤ (x8 : ℝ) / (x9 : ℝ) := by
    have h1 : (L : ℝ) ≤ ((x16 - 1 : ℕ) : ℝ) / (x9 : ℝ) := Nat.cast_div_le
    have h2 : ((x16 - 1 : ℕ) : ℝ) ≤ (x16 : ℝ) := by exact_mod_cast Nat.sub_le x16 1
    have h5 : ((x16 - 1 : ℕ) : ℝ) / (x9 : ℝ) ≤ (x8 : ℝ) / (x9 : ℝ) :=
      div_le_div_of_nonneg_right (h2.trans hx16r) hx9p.le
    exact h1.trans h5
  have hLpow : (L : ℝ) ^ x5 ≤ (x8 : ℝ) ^ x5 / (x9 : ℝ) ^ x5 := by
    rw [← Real.div_rpow (Nat.cast_nonneg x8) (Nat.cast_nonneg x9)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg L) hLle hx5.le
  have hRle : R ≤ (x9 : ℝ) ^ x5 := by
    have hx7r : 4 * R ^ (4 / x5) ≤ ((Nat.ceil (4 * R ^ (4 / x5)) : ℕ) : ℝ) := Nat.le_ceil _
    have hx7x8 : ((Nat.ceil (4 * R ^ (4 / x5)) : ℕ) : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast hx7
    have h1 : 4 * R ^ (4 / x5) ≤ (x8 : ℝ) := le_trans hx7r hx7x8
    have h2 : R ^ (4 / x5) ≤ (x8 : ℝ) / 4 := by linarith
    have h3 : (x8 : ℝ) / 4 ≤ (x9 : ℝ) ^ 4 := by
      have hh : (x8 : ℝ) ≤ 4 * (x9 : ℝ) ^ 4 := by exact_mod_cast hhi
      linarith
    have h4 : R ^ (4 / x5) ≤ (x9 : ℝ) ^ 4 := le_trans h2 h3
    have h5 : (R ^ (4 / x5)) ^ (x5 / 4) ≤ ((x9 : ℝ) ^ 4) ^ (x5 / 4) :=
      Real.rpow_le_rpow (by positivity) h4 (by positivity)
    have h6 : (R ^ (4 / x5)) ^ (x5 / 4) = R := by
      rw [← Real.rpow_mul hRpos.le]
      have hmul : (4 / x5) * (x5 / 4) = (1 : ℝ) := by field_simp
      rw [hmul, Real.rpow_one]
    have h7 : ((x9 : ℝ) ^ 4) ^ (x5 / 4) = (x9 : ℝ) ^ x5 := by
      have hnpow : ((x9 : ℝ) ^ 4) = (x9 : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast (x9 : ℝ) 4).symm
      rw [hnpow, ← Real.rpow_mul (by positivity)]
      have hmul : (4 : ℝ) * (x5 / 4) = x5 := by field_simp
      rw [hmul]
    linarith
  have hx9q : (x9 : ℝ) ≤ (x8 : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (x9 : ℝ) ^ 4 ≤ (x8 : ℝ) := by exact_mod_cast hlo
    have h2 : ((x9 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (x8 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((x9 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = (x9 : ℝ) := by
      have hnpow : ((x9 : ℝ) ^ 4) = (x9 : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast (x9 : ℝ) 4).symm
      rw [hnpow, ← Real.rpow_mul (by positivity)]
      have hmul : (4 : ℝ) * (1 / 4) = 1 := by norm_num
      rw [hmul, Real.rpow_one]
    linarith
  have hfinal : (∑ m ∈ I, w m * x1 x2 x9 m * cs m) ≤ (x8 : ℝ) ^ (5 / 4 + x5) := by
    rw [hS]
    have hE : 0 ≤ Real.exp (3 / x5) := by positivity
    calc c * (∑ m ∈ I.filter Even, w m * G m * cs m)
        ≤ c * |∑ m ∈ I.filter Even, w m * G m * cs m| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hc0
      _ ≤ 4 * |∑ m ∈ I.filter Even, w m * G m * cs m| :=
          mul_le_mul hc4 (le_refl _) (abs_nonneg _) (by norm_num)
      _ ≤ 4 * (((x16 : ℝ) * (x9 : ℝ)) * ((L : ℝ) ^ x5 * Real.exp (3 / x5))) :=
          mul_le_mul_of_nonneg_left hT_bound (by norm_num)
      _ ≤ 4 * (((x8 : ℝ) * (x9 : ℝ)) * (((x8 : ℝ) ^ x5 / (x9 : ℝ) ^ x5) * Real.exp (3 / x5))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc (x16 : ℝ) * (x9 : ℝ) * ((L : ℝ) ^ x5 * Real.exp (3 / x5))
              ≤ (x8 : ℝ) * (x9 : ℝ) * ((L : ℝ) ^ x5 * Real.exp (3 / x5)) := by gcongr
            _ ≤ (x8 : ℝ) * (x9 : ℝ) * (((x8 : ℝ) ^ x5 / (x9 : ℝ) ^ x5) * Real.exp (3 / x5)) := by
                gcongr
      _ = (x8 : ℝ) * (x9 : ℝ) * (x8 : ℝ) ^ x5 * (4 * Real.exp (3 / x5) / (x9 : ℝ) ^ x5) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (x8 : ℝ) * (x9 : ℝ) * (x8 : ℝ) ^ x5 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]
          exact hRle
      _ = (x8 : ℝ) * (x9 : ℝ) * (x8 : ℝ) ^ x5 := by ring
      _ ≤ (x8 : ℝ) * (x8 : ℝ) ^ (1 / 4 : ℝ) * (x8 : ℝ) ^ x5 := by
          have : (x8 : ℝ) * (x9 : ℝ) * (x8 : ℝ) ^ x5 ≤ (x8 : ℝ) * (x8 : ℝ) ^ (1 / 4 : ℝ) * (x8 : ℝ) ^ x5 := by
            gcongr
          exact this
      _ = (x8 : ℝ) ^ (5 / 4 + x5) := by
          calc (x8 : ℝ) * (x8 : ℝ) ^ (1 / 4 : ℝ) * (x8 : ℝ) ^ x5
              = (x8 : ℝ) ^ (1 : ℝ) * (x8 : ℝ) ^ (1 / 4 : ℝ) * (x8 : ℝ) ^ x5 := by rw [Real.rpow_one]
            _ = (x8 : ℝ) ^ ((1 : ℝ) + 1 / 4) * (x8 : ℝ) ^ x5 := by rw [← Real.rpow_add hx8p]
            _ = (x8 : ℝ) ^ ((1 : ℝ) + 1 / 4 + x5) := by rw [← Real.rpow_add hx8p]
            _ = (x8 : ℝ) ^ (5 / 4 + x5) := by congr 1; ring
  exact hfinal
