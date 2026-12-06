import Goldbach.SieveRange3MeanAuxSquare

/-! The marked main term and the limit of the normalized physical mass. -/

namespace Goldbach

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace SieveRange3Mean

open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)

lemma pe_le_boxTop {X : ℕ} (hX : 1 < X) : ∀ l : List ℕ, (∀ p ∈ l, 0 < p) →
    primeExponent X l.prod ≤ (boxTop (l.map (sr3Cell X)) : ℝ) / 960
  | [], _ => by simp [primeExponent, boxTop]
  | p :: l, h => by
    have hp := h p List.mem_cons_self
    have hl : ∀ q ∈ l, 0 < q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hprod : 0 < l.prod := List.prod_pos hl
    rw [List.prod_cons, primeExponent_mul hp hprod, List.map_cons, boxTop_cons]
    have ih := pe_le_boxTop hX l hl
    have hcell := ((cell_eq_iff hX hp).mp rfl).2
    push_cast
    linarith

lemma small_of_marked {X d : ℕ} (hX : 1 < X) (hd : 0 < d)
    (hmem : d.primeFactorsList.map (sr3Cell X) ∈ sr3MarkBoxes) : (d : ℝ) ≤ x X ^ sr3Level := by
  have h := pe_le_boxTop hX d.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  rw [Nat.prod_primeFactorsList hd.ne'] at h
  obtain ⟨-, -, -, htop, -⟩ := markBoxes_props hmem
  have htop' : (boxTop (d.primeFactorsList.map (sr3Cell X)) : ℝ) ≤ 549 := by
    unfold boxTop
    exact_mod_cast htop
  have hx : 1 < x X := by unfold x; exact_mod_cast hX
  apply (primeExponent_le_iff hx hd).mp
  rw [level_eq]
  linarith

lemma level_eventually : ∀ᶠ X : ℕ in atTop, x X ^ sr3Level ≤ ((X / 2 : ℕ) : ℝ) := by
  have hpow : Tendsto (fun X : ℕ => x X ^ (1 - sr3Level)) atTop atTop :=
    (tendsto_rpow_atTop (by rw [level_eq]; norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hpow.eventually_ge_atTop 4, eventually_ge_atTop 2] with X hX hX2
  have hx2 : (2 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX2
  have hx0 : 0 < x X := by linarith
  have hsplit : x X = x X ^ (1 - sr3Level) * x X ^ sr3Level := by
    rw [← Real.rpow_add hx0]
    simp
  have hh : 0 < x X ^ sr3Level := Real.rpow_pos_of_pos hx0 _
  have h1 : x X ^ sr3Level ≤ x X / 4 := by nlinarith
  have h2 : (X : ℝ) ≤ 2 * ((X / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : X ≤ 2 * (X / 2) + 1)
  unfold x at h1 hx2 ⊢
  linarith

lemma sr3Num_ne_of_div {l : List ℕ} (h : (sr3Num l : ℝ) / 10000 ≠ 0) : sr3Num l ≠ 0 := by
  intro h0
  apply h
  simp [h0]

lemma term_bound {A Φ sl f C' d : ℝ} (hd : 0 < d) (hΦ : Φ = 0 ∨ Φ = 1)
    (h : A ≠ 0 → Φ = 1 → |d * sl - f| ≤ C') :
    |A * Φ * sl - A * Φ * (f / d)| ≤ C' * (|A| * Φ * (1 / d)) := by
  rcases hΦ with rfl | rfl
  · simp
  · by_cases hA : A = 0
    · simp [hA]
    · have hb := h hA rfl
      have heq : A * 1 * sl - A * 1 * (f / d) = A * ((d * sl - f) / d) := by
        field_simp
      rw [heq, abs_mul, abs_div, abs_of_pos hd]
      calc |A| * (|d * sl - f| / d) ≤ |A| * (C' / d) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hd.le) (abs_nonneg _)
        _ = C' * (|A| * 1 * (1 / d)) := by ring

lemma phi_cases (z n : ℕ) : srPhi z n = 0 ∨ srPhi z n = 1 := by
  unfold srPhi
  split_ifs <;> simp

/-- The main mark term relative to `X`. -/
def markX (X : ℕ) : ℝ := (1 / 10000) * (Real.log (x X) / (x X / 4)) *
  ∑ n ∈ srI X, srPhi (sr2Z X sr3Theta) n * numSum X n

lemma markX_eq (X : ℕ) : markX X = ∑ d ∈ (Icc 1 (X / 2)).filter Squarefree,
    ((sr3Num (d.primeFactorsList.map (sr3Cell X)) : ℝ) / 10000) * srPhi (sr2Z X sr3Theta) d *
      slice X d := by
  unfold markX numSum
  rw [divisor_swap X Squarefree (fun d => (sr3Num (d.primeFactorsList.map (sr3Cell X)) : ℝ)),
    mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold slice
  ring

/-- The limit of the main mark term. -/
lemma markX_tendsto {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) (hdelay : sr3_delay) :
    Tendsto markX atTop (𝓝 ((sr3MarkBoxes.map fun b =>
      (sr3Num b : ℝ) / (10000 * (sr3Sym b : ℝ)) * sr3IntBox sr3F b 1).sum)) := by
  set H : List ℕ → ℝ := fun l => (sr3Num l : ℝ) / 10000 with hH
  set Ha : List ℕ → ℝ := fun l => |(sr3Num l : ℝ) / 10000| with hHa
  have hHsupp : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → H l ≠ 0 → l ∈ sr3MarkBoxes :=
    fun l hl h => mem_markBoxes_of_sr3Num hl (sr3Num_ne_of_div h)
  have hHasupp : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → Ha l ≠ 0 → l ∈ sr3MarkBoxes :=
    fun l hl h => mem_markBoxes_of_sr3Num hl (sr3Num_ne_of_div (abs_ne_zero.mp h))
  let main (X : ℕ) : ℝ := (sr3MarkBoxes.map fun b =>
    H b / sr3Sym b * sr3PrimeBox X sr3F b [] 1).sum
  let bound (X : ℕ) : ℝ := (sr3MarkBoxes.map fun b =>
    Ha b / sr3Sym b * sr3PrimeBox X (fun _ => 1) b [] 1).sum
  have hmain : Tendsto main atTop (𝓝 ((sr3MarkBoxes.map fun b =>
      H b / sr3Sym b * sr3IntBox sr3F b 1).sum)) :=
    tendsto_list_sum _ fun b hb' =>
      (sr3_prime_harmonic_of.1 b hb' sr3F (density_continuous hdelay)).const_mul _
  have hbound : Tendsto bound atTop (𝓝 ((sr3MarkBoxes.map fun b =>
      Ha b / sr3Sym b * sr3IntBox (fun _ => 1) b 1).sum)) :=
    tendsto_list_sum _ fun b hb' =>
      (sr3_prime_harmonic_of.1 b hb' (fun _ => 1) continuousOn_const).const_mul _
  have herr : Tendsto (fun X : ℕ => C / L X * bound X) atTop (𝓝 0) := by
    simpa using (tendsto_C_div_L C).mul hbound
  have hsplit : ∀ᶠ X : ℕ in atTop, |markX X - main X| ≤ C / L X * bound X := by
    filter_upwards [level_eventually, eventually_ge_atTop X₀] with X hlevel hX
    have hX1 : 1 < X := by have := hb.two_le; omega
    have hcellM := cell_identity hX1 hlevel H hHsupp
      (fun m => sr3F (1 - primeExponent X m) / m)
    have hcellB := cell_identity hX1 hlevel Ha hHasupp (fun m => 1 / (m : ℝ))
    have hPBf : ∀ b, sr3PrimeBox X sr3F b [] 1 =
        tupleBox X (fun m => sr3F (1 - primeExponent X m) / m) b [] 1 :=
      fun b => primeBox_eq_tupleBox_one X sr3F b
    have hPB1 : ∀ b, sr3PrimeBox X (fun _ => 1) b [] 1 = tupleBox X (fun m => 1 / (m : ℝ)) b [] 1 :=
      fun b => primeBox_eq_tupleBox_one X (fun _ => 1) b
    have hmainX : main X = ∑ d ∈ (Icc 1 (X / 2)).filter Squarefree,
        H (d.primeFactorsList.map (sr3Cell X)) * srPhi (sr2Z X sr3Theta) d *
          (sr3F (1 - primeExponent X d) / d) := by
      rw [hcellM]
      simp only [main, hPBf]
    have hboundX : bound X = ∑ d ∈ (Icc 1 (X / 2)).filter Squarefree,
        Ha (d.primeFactorsList.map (sr3Cell X)) * srPhi (sr2Z X sr3Theta) d * (1 / (d : ℝ)) := by
      rw [hcellB]
      simp only [bound, hPB1]
    rw [markX_eq, hmainX, hboundX, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
    refine term_bound hd0' (phi_cases _ _) fun hA hphi => ?_
    have hmem := hHsupp _ (cells_sorted hX1 d) hA
    exact hb.est X hX d hd0 (small_of_marked hX1 hd0 hmem)
  have hdiff : Tendsto (fun X => markX X - main X) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hsplit) herr
  have hlim := hdiff.add hmain
  rw [zero_add] at hlim
  have hcongr : (sr3MarkBoxes.map fun b => H b / sr3Sym b * sr3IntBox sr3F b 1) =
      (sr3MarkBoxes.map fun b => (sr3Num b : ℝ) / (10000 * (sr3Sym b : ℝ)) *
        sr3IntBox sr3F b 1) := by
    apply List.map_congr_left
    intro b _
    simp only [hH]
    rw [div_div]
  rw [hcongr] at hlim
  exact hlim.congr fun X => by ring

end SieveRange3Mean

end
end Goldbach
