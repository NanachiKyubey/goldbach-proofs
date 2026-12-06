import Goldbach.DoubleSieve5ProfilesAuxRegular
import Goldbach.DoubleSieve5PiecesFactors
import Goldbach.DoubleSieve5PiecesNorm
import Goldbach.DoubleSieve5Chambers

/-! The relative exponent vector at a rough output and the exact divisor cover. -/

namespace Goldbach.DS5Profile

open Finset DS5Plan DS5Pieces
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

def relativePrimeVector (n : ℕ) (i : PrimeLabel n) : ℝ :=
  Real.log (labelPrime n i : ℝ) / Real.log (n : ℝ)

theorem relativePrimeVector_group (n : ℕ) (S : Finset (PrimeLabel n)) :
    (∑ i ∈ S, relativePrimeVector n i) = Real.log (labelProduct n S : ℝ) / Real.log (n : ℝ) := by
  unfold relativePrimeVector
  rw [← sum_div]
  unfold labelProduct
  rw [Nat.cast_prod, Real.log_prod]
  exact fun i _ => Nat.cast_ne_zero.mpr (labelPrime_prime n i).ne_zero

private theorem proper_labelProduct {n : ℕ} (hn : Squarefree n) {S : Finset (PrimeLabel n)}
    (hS : S ∈ properGroups) : 1 < labelProduct n S ∧ labelProduct n S < n ∧ labelProduct n S ∣ n := by
  obtain ⟨hne, hproper⟩ := DS5Chambers.proper_iff.mp hS
  have hd : labelProduct n S ∣ n := by
    have he : labelProduct n S ∣ labelProduct n univ := prod_dvd_prod_of_subset _ _ _ (subset_univ S)
    rwa [labelProduct_univ hn] at he
  refine ⟨lt_of_le_of_ne (labelProduct_pos n S) ?_,
    lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) hd) ?_, hd⟩
  · intro h
    exact hne.ne_empty ((labelProduct_eq_one_iff hn _).mp h.symm)
  · intro h
    exact hproper (labelProduct_injective hn (h.trans (labelProduct_univ hn).symm))

theorem relativePrimeVector_openType {g : Layout} {X n : ℕ} (hH : 0 < g.H) (ht : 0 < g.cutoff)
    (hn : 1 < n) (hnY : n ≤ Y X) (hsf : Squarefree n)
    (hφ : srPhi (sr2Z (Y X) g.cutoff) n = 1) : openType g (relativePrimeVector n) := by
  have hn₀ : 0 < n := by omega
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hsum : (∑ i, relativePrimeVector n i) = 1 := by
    rw [relativePrimeVector_group, labelProduct_univ hsf, div_self hlog.ne']
  have hcut (i : PrimeLabel n) : g.cutoff ≤ relativePrimeVector n i := by
    have hp := labelPrime_prime n i
    have hmem : labelPrime n i ∈ n.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.get_mem _ _)
    have hZ : x (Y X) ^ g.cutoff ≤ (labelPrime n i : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((phi_eq_one_iff.mp hφ).2 _ hmem))
    have hY : 0 < x (Y X) := Nat.cast_pos.mpr (hn₀.trans_le hnY)
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hY _) hZ
    rw [Real.log_rpow hY] at hl
    have hnl := Real.log_le_log (Nat.cast_pos.mpr hn₀) (Nat.cast_le.mpr hnY)
    apply (le_div_iff₀ hlog).mpr
    exact (mul_le_mul_of_nonneg_left hnl ht.le).trans hl
  refine ⟨hsum, hcut, ?_⟩
  intro S hS hwall
  let d := labelProduct n S
  let b := groupFloor g (relativePrimeVector n) S
  have hd := proper_labelProduct hsf hS
  have hl : 0 < Real.log (d : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hd.1)
  change (b : ℝ) = (g.H : ℝ) * ∑ i ∈ S, relativePrimeVector n i at hwall
  rw [relativePrimeVector_group] at hwall
  have hb : 0 < b := by
    have hw : 0 < (b : ℝ) := by rw [hwall]; exact mul_pos (Nat.cast_pos.mpr hH) (div_pos hl hlog)
    exact Nat.cast_pos.mp hw
  have hpowR : (d : ℝ) ^ g.H = (n : ℝ) ^ b := by
    have hdl : (d : ℝ) ^ g.H ∈ Set.Ioi 0 := Set.mem_Ioi.mpr
      (pow_pos (show (0 : ℝ) < d from Nat.cast_pos.mpr (labelProduct_pos n S)) _)
    have hnl : (n : ℝ) ^ b ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (pow_pos (Nat.cast_pos.mpr hn₀) _)
    apply Real.log_injOn_pos hdl hnl
    rw [Real.log_pow, Real.log_pow]
    have h := congrArg (fun a : ℝ => a * Real.log (n : ℝ)) hwall
    rw [mul_assoc, div_mul_cancel₀ _ hlog.ne'] at h
    exact h.symm
  have hpow : d ^ g.H = n ^ b := by exact_mod_cast hpowR
  have hT := DS5Chambers.proper_compl hS
  obtain ⟨i, hi⟩ := (DS5Chambers.proper_iff.mp hT).1
  have hp := labelPrime_prime n i
  have hip : labelPrime n i ∣ n := Nat.dvd_of_mem_primeFactorsList (List.get_mem _ _)
  have hid : labelPrime n i ∣ d := hp.dvd_of_dvd_pow (n := g.H) (by
    rw [hpow]
    exact dvd_trans hip (dvd_pow_self n hb.ne'))
  have himem : labelPrime n i ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hid, (labelProduct_pos _ _).ne'⟩
  rw [labelProduct_primeFactors hsf] at himem
  obtain ⟨j, hj, hEq⟩ := mem_map.mp himem
  have hji := (labelEmbedding hsf).injective hEq
  exact (mem_sdiff.mp hi).2 (hji ▸ hj)

/-- A strip witness on the normalized labels gives the exact physical cover charge.
The smaller of a divisor and its complement is the one counted by the frozen predicate. -/
theorem properCover_ge_of_strip {X n : ℕ} (hI : n ∈ leftExtended X) (hn : 1 < n)
    (hsf : Squarefree n) (hφ : srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1)
    {S : Finset (PrimeLabel n)} (hS : S ∈ properGroups) {b : ℕ} (hb : b ∈ Icc 0 leftLayout.H)
    (hstrip : |(∑ i ∈ S, relativePrimeVector n i) - (b : ℝ) / leftLayout.H| ≤ 256 / (mesh : ℝ)) :
    10 ^ 5 * Real.log (x X) ≤ properCover X n := by
  let g := leftLayout
  let z := relativePrimeVector n
  have hH : 0 < (g.H : ℝ) := by norm_num [g, leftLayout]
  have hsum : (∑ i, z i) = 1 := by
    unfold z
    rw [relativePrimeVector_group, labelProduct_univ hsf, div_self (Real.log_pos (Nat.one_lt_cast.mpr hn)).ne']
  have hwidth : (mesh : ℝ) = 10 ^ 36 := by norm_num [mesh]
  let d := labelProduct n S
  let T := (univ : Finset (PrimeLabel n)) \ S
  let e := labelProduct n T
  have hT := DS5Chambers.proper_compl hS
  have hp : e * d = n := by
    exact (prod_sdiff (f := labelPrime n) (subset_univ S)).trans (labelProduct_univ hsf)
  have hpair : ∃ U : Finset (PrimeLabel n), U ∈ properGroups ∧ (labelProduct n U) ^ 2 ≤ n ∧
      ∃ a ∈ Icc 0 leftLayout.H,
        |(∑ i ∈ U, z i) - (a : ℝ) / leftLayout.H| ≤ 256 / (mesh : ℝ) := by
    by_cases h : d ^ 2 ≤ n
    · exact ⟨S, hS, h, b, hb, hstrip⟩
    · refine ⟨T, hT, ?_, g.H - b, mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩, ?_⟩
      · have hed : e ≤ d := by
          by_contra! he
          have hle := Nat.mul_le_mul_right d he.le
          rw [hp, ← pow_two] at hle
          exact h hle
        rw [pow_two]
        exact (Nat.mul_le_mul_left e hed).trans_eq hp
      · have hbc : b ≤ g.H := (mem_Icc.mp hb).2
        have heq : (∑ i ∈ T, z i) = 1 - ∑ i ∈ S, z i := by
          have h := sum_sdiff (f := z) (subset_univ S)
          rw [hsum] at h
          exact eq_sub_of_add_eq h
        have hc : ((g.H - b : ℕ) : ℝ) / g.H = 1 - (b : ℝ) / g.H := by
          rw [Nat.cast_sub hbc]
          field_simp [hH.ne']
        change |(∑ i ∈ T, z i) - ((g.H - b : ℕ) : ℝ) / g.H| ≤ _
        rw [heq, hc, show 1 - (∑ i ∈ S, z i) - (1 - (b : ℝ) / g.H) =
          -((∑ i ∈ S, z i) - (b : ℝ) / g.H) by ring, abs_neg]
        exact hstrip
  obtain ⟨U, hU, hUsq, a, ha, hUa⟩ := hpair
  obtain ⟨hlo, hhi, hdvd⟩ := proper_labelProduct hsf hU
  have hD : labelProduct n U ∈ n.divisors.filter (fun d : ℕ => 1 < d ∧ d < n ∧ d ^ 2 ≤ n ∧
      ∃ b ∈ Icc 0 leftLayout.H,
        |Real.log d / Real.log n - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36) := by
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hsf.ne_zero⟩, hlo, hhi, hUsq, a, ha, ?_⟩
    unfold z at hUa
    rwa [relativePrimeVector_group, hwidth] at hUa
  unfold properCover
  rw [if_pos ⟨hI, hn, hsf, hφ⟩]
  have hpos := card_pos.mpr ⟨_, hD⟩
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (by exact_mod_cast hpos)

theorem score_prime {g : Layout} (hg : ¬ g.admit g.H) (τ : Table) {p : ℕ} (hp : p.Prime) :
    score g τ (relativePrimeVector p) = (τ.constant : ℝ) / 10 ^ 8 := by
  have hlen : p.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hp]
  have hgroups : (properGroups : Finset (Finset (PrimeLabel p))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hne, hneq⟩ := DS5Chambers.proper_iff.mp hS
    have hcard : S.card = Fintype.card (PrimeLabel p) := by
      have h₁ := card_pos.mpr hne
      have h₂ := card_le_card (subset_univ S)
      simp only [card_univ, Fintype.card_fin, hlen] at h₂ ⊢
      omega
    exact hneq (eq_univ_of_card S hcard)
  have hrel (i : PrimeLabel p) : relativePrimeVector p i = 1 := by
    have hm : labelPrime p i ∈ p.primeFactorsList := List.get_mem _ _
    rw [Nat.primeFactorsList_prime hp, List.mem_singleton] at hm
    rw [relativePrimeVector, hm, div_self (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)).ne']
  have hmarked : ((univ : Finset (PrimeLabel p)).filter fun i => g.admit (g.floor (relativePrimeVector p i))) = ∅ := by
    ext i
    simp [hrel, Layout.floor, hg]
  unfold score
  dsimp only
  rw [hmarked, hgroups]
  simp

theorem properCover_nonneg (X n : ℕ) : 0 ≤ properCover X n := by
  unfold properCover
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem primeFactorsList_length_ge_two_of_not_prime {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) :
    2 ≤ n.primeFactorsList.length := by
  have hne := (Nat.primeFactorsList_ne_nil n).mpr hn
  cases h : n.primeFactorsList with
  | nil => exact (hne h).elim
  | cons q l =>
    cases l with
    | nil =>
      have hprod := Nat.prod_primeFactorsList (n := n) (by omega)
      rw [h, List.prod_cons, List.prod_nil, mul_one] at hprod
      have hq : q ∈ n.primeFactorsList := by simp [h]
      exact (hp (hprod ▸ Nat.prime_of_mem_primeFactorsList hq)).elim
    | cons p l => simp

theorem augmented_nonneg {M Wp Qp : Table} {c : ℝ} (hcert : Certificate M Wp Qp c)
    {X : ℕ} (hX : 3 ≤ X) (n : ℕ) : 0 ≤ augmented Qp X n := by
  unfold augmented
  refine add_nonneg ?_ (properCover_nonneg X n)
  unfold weight supportedScore
  split_ifs with hI hgate
  · obtain ⟨hn, hs, hφ⟩ := hgate
    have hY := (mem_Icc.mp (mem_filter.mp hI).1).2
    have hscore : 0 ≤ score leftLayout Qp (relativePrimeVector n) := by
      by_cases hp : n.Prime
      · rw [score_prime (by norm_num [Layout.admit, leftLayout]) Qp hp]
        exact div_nonneg (by exact_mod_cast hcert.layout.2.2.2.2.2) (by norm_num)
      · have hlen := primeFactorsList_length_ge_two_of_not_prime hn hp
        have hdegree := rough_length_le_seven hX (by omega : 0 < n) hY
          (by norm_num [Layout.cutoff, leftLayout] : 1 / 8 < leftLayout.cutoff) hφ
        exact (hcert.signs _ _ hlen hdegree
          (relativePrimeVector_openType (by norm_num [leftLayout]) (by norm_num [Layout.cutoff, leftLayout]) hn hY hs hφ)).1
    exact mul_nonneg (Real.log_natCast_nonneg _) hscore
  · exact le_rfl
  · exact le_rfl

theorem relative_abs_log_close {X n p : ℕ} (hX : 3 ≤ X) (hn : 1 < n)
    (hn₀ : x X / 16 ≤ n) (hn₁ : n ≤ Y X) (hp₀ : 1 ≤ p) (hp₁ : p ≤ n) :
    |Real.log (p : ℝ) / Real.log (n : ℝ) - Real.log (p : ℝ) / Real.log (x X)| ≤ 4 / Real.log (x X) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hn₂ : (n : ℝ) ≤ 2 * x X := (Nat.cast_le.mpr hn₁).trans_eq (by simp [Y, x])
  let y := Real.log (p : ℝ) / Real.log (n : ℝ)
  have h₀ : 0 ≤ y := div_nonneg (Real.log_natCast_nonneg _) hlog.le
  have h₁ : y ≤ 1 := (div_le_one hlog).mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hp₁))
  have he : y - Real.log (p : ℝ) / Real.log (x X) = y * (1 - Real.log (n : ℝ) / Real.log (x X)) := by
    dsimp [y]
    field_simp [hlog.ne']
  change |y - _| ≤ _
  rw [he, abs_mul, abs_of_nonneg h₀, abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (log_scaled_close (by omega) hn₀ hn₂)

end

end Goldbach.DS5Profile
