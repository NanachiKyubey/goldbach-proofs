import Goldbach.DoubleSieveMeanAuxDset

/-! # Double sieve, module M2: the cell identity

Parameterized copy of `SieveRange4MeanAuxCells`: a squarefree divisor sum grouped by sorted cells
equals the mark-box sum of ordered prime tuples divided by the symmetry factor. The divisors range
over `Icc 1 X` (every divisor of an integer in `(x/4, x]`), so no level condition is needed: a mark
box has `Σ (b+1) ≤ 172` and every product of its primes is below `x`. -/

namespace Goldbach.DsM2

open Finset
open SieveRange2Mean (primeExponent)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

lemma cellPrimes_lt_pow {X b q : ℕ} (hX : 1 < X) (hq : q ∈ cellPrimes X b) :
    (q : ℝ) < x X ^ (((b : ℝ) + 1) / 300) :=
  ((cell_eq_iff_pow hX (prime_of_mem_cellPrimes hq).pos).mp (mem_filter.mp hq).2.2).2

/-- Every product of mark-box primes lies below `x`. -/
lemma le_of_lt_pow {X P : ℕ} (hX : 1 < X) {e : ℝ} (he : e ≤ 1) (hP : (P : ℝ) < x X ^ e) :
    P ≤ X := by
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast hX.le
  have h : (P : ℝ) < x X :=
    hP.trans_le ((Real.rpow_le_rpow_of_exponent_le hx he).trans_eq (Real.rpow_one _))
  have h' : (P : ℝ) < (X : ℝ) := h
  exact_mod_cast h'.le

lemma sym_pos (b : List ℕ) : (0 : ℝ) < sr3Sym b := by
  unfold sr3Sym
  split <;> (try split_ifs) <;> norm_num

lemma dsum_eq {X : ℕ} (hX : 1 < X)
    {b : List ℕ} (hb : b ∈ dsMarkBoxes) (G : ℕ → ℝ) :
    ∑ d ∈ dset X b, G d = tupleBox X G b [] 1 / sr3Sym b := by
  obtain ⟨h1, h3, -, htop, hpw⟩ := markBoxes_props hb
  have hx0 : 0 < x X := by unfold x; exact_mod_cast (zero_lt_one.trans hX)
  rw [eq_div_iff (sym_pos b).ne']
  match b, h1, h3, htop, hpw with
  | [], h1, _, _, _ => simp at h1
  | [b₁], _, _, htop, _ =>
    rw [tupleBox_eq_one, dsum_one]
    · ring
    · intro q hq
      refine le_of_lt_pow hX (e := ((b₁ : ℝ) + 1) / 300) ?_ (cellPrimes_lt_pow hX hq)
      have : (b₁ + 1 : ℝ) ≤ 172 := by
        have : b₁ + 1 ≤ 172 := by simpa [boxTop] using htop
        exact_mod_cast this
      linarith
  | [b₁, b₂], _, _, htop, hpw =>
    have hb12 : b₁ ≤ b₂ := by simpa using hpw
    rw [tupleBox_eq_two hX hb12, dsum_two]
    · ring
    · intro q₁ hq₁ q₂ hq₂
      have hsum : ((b₁ : ℝ) + 1) / 300 + ((b₂ : ℝ) + 1) / 300 ≤ 1 := by
        have : b₁ + 1 + (b₂ + 1) ≤ 172 := by simpa [boxTop] using htop
        have : (b₁ : ℝ) + 1 + (b₂ + 1) ≤ 172 := by exact_mod_cast this
        linarith
      refine le_of_lt_pow hX hsum ?_
      rw [Real.rpow_add hx0, Nat.cast_mul]
      exact mul_lt_mul'' (cellPrimes_lt_pow hX hq₁) (cellPrimes_lt_pow hX hq₂)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | [b₁, b₂, b₃], _, _, htop, hpw =>
    have hb12 : b₁ ≤ b₂ := List.rel_of_pairwise_cons hpw List.mem_cons_self
    have hb23 : b₂ ≤ b₃ := List.rel_of_pairwise_cons (List.Pairwise.of_cons hpw) List.mem_cons_self
    rw [tupleBox_eq_three hX hb12 hb23, dsum_three]
    · ring
    · intro q₁ hq₁ q₂ hq₂ q₃ hq₃
      have hsum : ((b₁ : ℝ) + 1) / 300 + ((b₂ : ℝ) + 1) / 300 + ((b₃ : ℝ) + 1) / 300 ≤
          1 := by
        have : b₁ + 1 + (b₂ + 1 + (b₃ + 1)) ≤ 172 := by simpa [boxTop] using htop
        have : (b₁ : ℝ) + 1 + (b₂ + 1 + (b₃ + 1)) ≤ 172 := by exact_mod_cast this
        linarith
      refine le_of_lt_pow hX hsum ?_
      rw [Real.rpow_add hx0, Real.rpow_add hx0, Nat.cast_mul, Nat.cast_mul]
      exact mul_lt_mul'' (mul_lt_mul'' (cellPrimes_lt_pow hX hq₁) (cellPrimes_lt_pow hX hq₂)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (cellPrimes_lt_pow hX hq₃)
        (by positivity) (Nat.cast_nonneg _)
  | _ :: _ :: _ :: _ :: _, _, h3, _, _ =>
    simp only [List.length_cons] at h3
    omega

lemma phi_eq_zero_of_ne {z n : ℕ} (h : srPhi z n ≠ 1) : srPhi z n = 0 := by
  unfold srPhi at *
  split_ifs at h ⊢ <;> simp_all

lemma cells_sorted {X : ℕ} (hX : 1 < X) (d : ℕ) :
    (d.primeFactorsList.map (dsCell X)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact (List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted d)).imp_of_mem
    fun ha _ hab => DsM1.cell_mono X (Nat.prime_of_mem_primeFactorsList ha).pos hab hX

/-- The cell identity. -/
lemma cell_identity {X : ℕ} (hX : 1 < X)
    (H : List ℕ → ℝ) (hH : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → H l ≠ 0 → l ∈ dsMarkBoxes)
    (G : ℕ → ℝ) :
    ∑ d ∈ (Icc 1 (X)).filter Squarefree,
        H (d.primeFactorsList.map (dsCell X)) * srPhi (sr2Z X dsTheta) d * G d =
      (dsMarkBoxes.map fun b => H b / sr3Sym b * tupleBox X G b [] 1).sum := by
  have hstep1 : ∑ d ∈ (Icc 1 (X)).filter Squarefree,
        H (d.primeFactorsList.map (dsCell X)) * srPhi (sr2Z X dsTheta) d * G d =
      ∑ d ∈ ((Icc 1 (X)).filter Squarefree).filter (fun d =>
          srPhi (sr2Z X dsTheta) d = 1 ∧ d.primeFactorsList.map (dsCell X) ∈ dsMarkBoxes),
        H (d.primeFactorsList.map (dsCell X)) * G d := by
    rw [Finset.sum_filter (fun d => srPhi (sr2Z X dsTheta) d = 1 ∧
      d.primeFactorsList.map (dsCell X) ∈ dsMarkBoxes)]
    refine sum_congr rfl fun d _ => ?_
    by_cases hphi : srPhi (sr2Z X dsTheta) d = 1
    · by_cases hmem : d.primeFactorsList.map (dsCell X) ∈ dsMarkBoxes
      · simp [hphi, hmem]
      · have : H (d.primeFactorsList.map (dsCell X)) = 0 := by
          by_contra hne
          exact hmem (hH _ (cells_sorted hX d) hne)
        simp [this]
    · simp [phi_eq_zero_of_ne hphi]
  rw [hstep1, ← sum_fiberwise_of_maps_to (g := fun d => d.primeFactorsList.map (dsCell X))
    (t := dsMarkBoxes.toFinset) (fun d hd => List.mem_toFinset.mpr (mem_filter.mp hd).2.2),
    ← List.sum_toFinset _ markBoxes_nodup]
  refine sum_congr rfl fun b hb => ?_
  have hb' := List.mem_toFinset.mp hb
  have hset : (((Icc 1 (X)).filter Squarefree).filter (fun d =>
      srPhi (sr2Z X dsTheta) d = 1 ∧ d.primeFactorsList.map (dsCell X) ∈ dsMarkBoxes)).filter
      (fun d => d.primeFactorsList.map (dsCell X) = b) = dset X b := by
    ext d
    simp only [dset, mem_filter]
    constructor
    · rintro ⟨⟨⟨hI, hsq⟩, hphi, -⟩, hcb⟩
      exact ⟨hI, hsq, hphi, hcb⟩
    · rintro ⟨hI, hsq, hphi, hcb⟩
      exact ⟨⟨⟨hI, hsq⟩, hphi, hcb ▸ hb'⟩, hcb⟩
  rw [hset]
  have hconst : ∀ d ∈ dset X b, H (d.primeFactorsList.map (dsCell X)) * G d = H b * G d :=
    fun d hd => by rw [(mem_filter.mp hd).2.2.2]
  rw [sum_congr rfl hconst, ← mul_sum, dsum_eq hX hb' G]
  ring

end
end Goldbach.DsM2
