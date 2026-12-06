import Goldbach.DoubleSieve6PiecesWeights
import Goldbach.DoubleSieve6PiecesSums
import Goldbach.DoubleSieve5PiecesExpansion

/-! The actual multiplier interval family for the rough constant and every
Type I key, including the optional aggregate bin. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open scoped Classical

noncomputable section

abbrev Entry (D : Table) := Fin D.entries.length

private theorem sum_entries (D : Table) (F : Key × ℤ → ℝ) :
    (∑ i : Entry D, F (D.entries.get i)) = (D.entries.map F).sum := by
  rw [← List.sum_ofFn]
  have he : List.ofFn (fun i : Entry D => F (D.entries.get i)) = D.entries.map F := by
    change List.ofFn (F ∘ D.entries.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he]

theorem singleColumn_eq_entries (g : Grid) (D : Table) (n d : ℕ) :
    singleColumn g D n d = ∑ i : Entry D,
      if singleTest g (D.entries.get i).1 n d then ((D.entries.get i).2 : ℝ) else 0 := by
  rw [sum_entries D (fun entry => if singleTest g entry.1 n d then (entry.2 : ℝ) else 0)]
  simp only [singleColumn, typeIMark]
  split_ifs with hd hproper hgate
  · simp only [Table.coeff, Int.cast_list_sum, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    rintro ⟨key, c⟩ _
    cases key <;> simp [singleTest, hd]
  · simp only [Table.coeff, Int.cast_list_sum, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    rintro ⟨key, c⟩ _
    rcases hproper with ⟨dh, hn⟩
    cases key <;> simp [singleTest, hd, dh, hn, hgate, and_comm, eq_comm]
  · simp only [Int.cast_zero]
    symm
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨⟨key, c⟩, _, rfl⟩ := List.mem_map.mp hv
    cases key <;> simp [singleTest, hd, hgate]
  · simp only [Int.cast_zero]
    symm
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨⟨key, c⟩, _, rfl⟩ := List.mem_map.mp hv
    rcases not_and_or.mp hproper with hlo | hhi
    · cases key <;> simp [singleTest, hd, hlo]
    · cases key <;> simp [singleTest, hd, hhi]

theorem entry_abs_le (D : Table) (i : Entry D) :
    |((D.entries.get i).2 : ℝ)| ≤ coefficientBudget D := by
  have hbudget : coefficientBudget D = 1 + ∑ j : Entry D, |((D.entries.get j).2 : ℝ)| := by
    rw [coefficientBudget, sum_entries D (fun entry => |(entry.2 : ℝ)|)]
  rw [hbudget]
  exact (single_le_sum (f := fun j : Entry D => |((D.entries.get j).2 : ℝ)|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

def cutoff (p : RangeParams) (X : ℕ) : ℕ := sr2Z (Y X) p.t

def singleLevel (p : RangeParams) : ℝ := (1 + p.t) / 2 + 2 * p.r

private theorem typeI_size_cap (p : RangeParams) {g : Grid} {t : ℚ} (hV : g.Valid t)
    (ht : (t : ℝ) = p.t) :
    sr2Eventually fun X => ∀ n k d : ℕ, 1 < n → n ≤ Y X → d ∈ k.divisors →
      ((k / d : ℕ) : ℝ) < x X ^ p.r →
      ∀ key, singleTest g key n d → (k : ℝ) ≤ x X ^ singleLevel p := by
  let u := (1 + p.t) / 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith [p.eighth_lt]
  have hgate : knotExponent g g.typeILimit ≤ u := by
    have h : ((g.typeILimit : ℝ) / g.denominator) ≤ (1 + (t : ℝ)) / 2 := by
      simpa only [Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one] using
        (Rat.cast_le (K := ℝ)).mpr hV.typeI
    simpa only [knotExponent, ht, u] using h
  obtain ⟨X₀, hX₀, h⟩ := eventually_scaled_rpow_le ((2 : ℝ) ^ u)
    (show u + p.r < singleLevel p by unfold singleLevel; dsimp only [u]; linarith [p.r_pos])
  refine ⟨X₀, hX₀, fun X hX n k d hn hnY hdk hsmall key hkey => ?_⟩
  have hx := SieveRangePieces.one_lt_x (hX₀.trans hX)
  have hx0 := zero_lt_one.trans hx
  have hYn : (n : ℝ) ≤ 2 * x X := by simpa [x, Y] using (Nat.cast_le.mpr hnY : (n : ℝ) ≤ Y X)
  have hd : (d : ℝ) ≤ (2 * x X) ^ u := by
    cases key with
    | constant =>
      change d = 1 at hkey
      rw [hkey, Nat.cast_one]
      exact Real.one_le_rpow (by linarith) hu
    | typeI cells agg =>
      obtain ⟨hd1, _, hbelow, _, _⟩ := hkey
      have hlt := (below_iff g hV.denominator_pos (by exact_mod_cast hn) (by omega)).mp hbelow
      exact hlt.le.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) hgate).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hYn hu))
    | full _ | split _ _ _ => exact hkey.elim
  have hmul : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdk)).symm
  calc
    _ ≤ (2 * x X) ^ u * x X ^ p.r := by
      rw [hmul]
      exact mul_le_mul hd hsmall.le (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ u * x X ^ (u + p.r) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le, mul_assoc, ← Real.rpow_add hx0]
    _ ≤ _ := h X hX

private def prefixTest (p : RangeParams) (X k d : ℕ) : Prop :=
  smallPrimes (cutoff p X) (k / d) ∧ ((k / d : ℕ) : ℝ) < x X ^ p.r

def singleUnstoppedCoeff (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (X k j : ℕ) : ℝ :=
  let n := j * k
  if outputTest (I X) n then
    (Real.log (x X) / D.scale) *
      ∑ d ∈ k.divisors, if prefixTest p X k d then
        singleColumn g D n d * srPhi (cutoff p X) d * srMu (k / d)
      else 0
  else 0

def singleUnstopped (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ) : DSWeight :=
  fun X n => ∑ k ∈ n.divisors, singleUnstoppedCoeff g D p I X k (n / k)

def singleStopped (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ) : DSWeight :=
  fun X n => if outputTest (I X) n then
    (Real.log (x X) / D.scale) *
      ∑ s ∈ n.divisors.filter (firstCrossing (cutoff p X) (x X ^ p.r)), srMu s *
        ∑ d ∈ (n / s).divisors, singleColumn g D n d * srPhi (cutoff p X) d * srPhi s.minFac (n / s / d)
  else 0

theorem single_prefix_expansion (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    {X n : ℕ} (hX : 3 ≤ X) :
    undeletedSingle g D p.t I X n =
      singleUnstopped g D p I X n + singleStopped g D p I X n := by
  unfold undeletedSingle singleUnstopped singleStopped
  by_cases hI : outputTest (I X) n
  · have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans hI.1)
    have hD := Real.one_lt_rpow (SieveRangePieces.one_lt_x hX) p.r_pos
    simp only [if_pos hI]
    change Real.log (x X) / D.scale *
      (∑ d ∈ n.divisors, singleColumn g D n d * (srPhi (cutoff p X) d * srPhi (cutoff p X) (n / d))) = _
    have hEq : ∀ k ∈ n.divisors,
        singleUnstoppedCoeff g D p I X k (n / k) =
          (Real.log (x X) / D.scale) * (∑ d ∈ k.divisors, if prefixTest p X k d then
            singleColumn g D n d * srPhi (cutoff p X) d * srMu (k / d) else 0) := by
      intro k hk
      have he : (n / k) * k = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hk)
      simp only [singleUnstoppedCoeff, he, if_pos hI]
    rw [sum_congr rfl hEq, ← mul_sum, ← mul_add]
    congr 1
    simpa only [mul_assoc, prefixTest] using
      one_cofactor_expansion hn (cutoff p X) hD
        (fun d => singleColumn g D n d * srPhi (cutoff p X) d)
  · have hEq : ∀ k ∈ n.divisors, singleUnstoppedCoeff g D p I X k (n / k) = 0 := by
      intro k hk
      simp only [singleUnstoppedCoeff, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hk), if_neg hI]
    simp only [if_neg hI, sum_eq_zero hEq, zero_add]

private def ordinaryTuples (D : Table) (p : RangeParams) (X k : ℕ) :
    Finset (ℕ × Entry D) :=
  if (k : ℝ) ≤ x X ^ singleLevel p then k.divisors ×ˢ univ else ∅

private def ordinaryData (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (X k : ℕ) (q : ℕ × Entry D) : TypeIInterval :=
  let e₀ := D.entries.get q.2
  let h := single_interval g e₀.1 (I X) (Y := Y X) (k := k) q.1
  ⟨h.choose, h.choose_spec.choose,
    if prefixTest p X k q.1 then
      ((((Real.log (x X) / D.scale) * srPhi (cutoff p X) q.1 * srMu (k / q.1) * e₀.2) : ℝ) : ℂ)
    else 0⟩

private theorem ordinary_data_budget (g : Grid) (D : Table) (hD : D.Valid)
    (p : RangeParams) (I : ℕ → ℝ × ℝ) :
    ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ Icc 1 (Y X),
        (∑ q ∈ ordinaryTuples D p X k, ‖(ordinaryData g D p I X k q).weight‖) ≤ x X ^ ε ∧
        (x X ^ singleLevel p < (k : ℝ) → ordinaryTuples D p X k = ∅) := by
  intro ε hε
  let C := coefficientBudget D
  have hC : 0 < C := coefficientBudget_pos D
  let B := C * (D.entries.length + 1 : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨X₀, hX₀, hb⟩ := divisor_log_subpower hB hε 1
  refine ⟨X₀, hX₀, fun X hX k hk => ⟨?_, fun h => if_neg (not_le_of_gt h)⟩⟩
  have hX3 := hX₀.trans hX
  have hl : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX3).le
  have hscale : (1 : ℝ) ≤ D.scale := by exact_mod_cast (show 1 ≤ D.scale from hD)
  have hw (q : ℕ × Entry D) : ‖(ordinaryData g D p I X k q).weight‖ ≤ C * L X := by
    dsimp only [ordinaryData]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg hl (Nat.cast_nonneg _))]
      have hlog := (div_le_self hl hscale).trans (SieveRangePieces.log_x_le_L hX3)
      have hL := (SieveRangePieces.one_le_L hX3).trans' zero_le_one
      calc
        _ ≤ L X * 1 * 1 * C := by
          gcongr
          · exact phi_abs_le _ _
          · exact SieveRangePieces.abs_mu_le_one _
          · exact entry_abs_le D _
        _ = _ := by ring
    · simpa using mul_nonneg hC.le ((SieveRangePieces.one_le_L hX3).trans' zero_le_one)
  have hcard : (ordinaryTuples D p X k).card ≤ k.divisors.card * D.entries.length := by
    unfold ordinaryTuples
    split_ifs
    · simp
    · simp
  calc
    _ ≤ ((ordinaryTuples D p X k).card : ℝ) * (C * L X) := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun q _ => hw q)
    _ ≤ ((k.divisors.card : ℝ) * D.entries.length) * (C * L X) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity [SieveRangePieces.one_le_L hX3])
    _ ≤ B * L X * (k.divisors.card : ℝ) ^ 1 := by
      dsimp only [B]
      rw [pow_one]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.divisors.card)
        (mul_nonneg hC.le ((SieveRangePieces.one_le_L hX3).trans' zero_le_one))]
    _ ≤ _ := hb X hX k hk

private theorem ordinary_coefficient_eq (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) {t : ℚ} (hV : g.Valid t) (ht : (t : ℝ) = p.t) :
    sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X), ∀ j ∈ Icc 1 (Y X), k * j ≤ Y X →
      (singleUnstoppedCoeff g D p I X k j : ℂ) = ∑ i ∈ ordinaryTuples D p X k,
        if (ordinaryData g D p I X k i).lo < j ∧ j ≤ (ordinaryData g D p I X k i).hi then
          (ordinaryData g D p I X k i).weight else 0 := by
  obtain ⟨X₀, hX₀, hcap⟩ := typeI_size_cap p hV ht
  refine ⟨X₀, hX₀, fun X hX k _ j hj hkj => ?_⟩
  let n := j * k
  have hn : n ≤ Y X := by simpa [n, mul_comm] using hkj
  have hI (q : ℕ × Entry D) :
      (ordinaryData g D p I X k q).lo < j ∧ j ≤ (ordinaryData g D p I X k q).hi ↔
        outputTest (I X) n ∧ singleTest g (D.entries.get q.2).1 n q.1 :=
    ((single_interval g (D.entries.get q.2).1 (I X) (Y := Y X) (k := k) q.1).choose_spec.choose_spec.2.2
      j hj).symm
  by_cases hK : (k : ℝ) ≤ x X ^ singleLevel p
  · rw [ordinaryTuples, if_pos hK, sum_product]
    simp only [hI]
    by_cases hOut : outputTest (I X) n
    · simp only [singleUnstoppedCoeff, n, if_pos hOut, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [singleColumn_eq_entries]
      by_cases hPr : prefixTest p X k d
      · simp only [if_pos hPr, Complex.ofReal_mul, Complex.ofReal_sum, apply_ite,
          Complex.ofReal_zero, sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [ordinaryData]
        have hOut' : outputTest (I X) (j * k : ℕ) := hOut
        by_cases h : singleTest g (D.entries.get i).1 (j * k : ℕ) d
        · simp only [n, h, hOut', hPr, true_and, if_true, Complex.ofReal_mul, Complex.ofReal_div]
          push_cast
          ring
        · simp only [n, h, hOut', true_and, if_false, mul_zero, zero_mul]
      · simp [ordinaryData, hPr]
    · simp [singleUnstoppedCoeff, ← show n = j * k from rfl, hOut]
  · rw [ordinaryTuples, if_neg hK, sum_empty]
    dsimp only [singleUnstoppedCoeff]
    split_ifs with hOut
    · have hn1 : 1 < n := by exact_mod_cast hOut.1
      have he : (∑ d ∈ k.divisors, if prefixTest p X k d then
          singleColumn g D n d * srPhi (cutoff p X) d * srMu (k / d) else 0) = 0 := by
        apply sum_eq_zero
        intro d hd
        by_cases hPr : prefixTest p X k d
        · have hb (i : Entry D) : ¬ singleTest g (D.entries.get i).1 n d :=
            fun hh => hK (hcap X hX n k d hn1 hn hd hPr.2 _ hh)
          rw [singleColumn_eq_entries]
          simp only [hPr, hb, if_true, if_false, sum_const_zero, zero_mul]
        · exact if_neg hPr
      simp [← show n = j * k from rfl, he]
    · exact Complex.ofReal_zero

theorem thin_singleUnstopped (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) {t : ℚ} (hV : g.Valid t) (ht : (t : ℝ) = p.t)
    (hr : 64 * p.r ≤ p.a - p.t) : Thin (dsWhat (singleUnstopped g D p I)) p := by
  have hlevel : 2 * singleLevel p < 1 + p.a := by unfold singleLevel; linarith [p.r_pos]
  have hlevel' : singleLevel p ≤ 1 := by linarith [p.a_lt]
  obtain ⟨δ, C, hδ, hC, X₁, hX₁, hthin⟩ :=
    thin_of_typeI_intervals p hlevel' hlevel (ordinaryTuples D p) (ordinaryData g D p I)
      (ordinary_data_budget g D hD p I)
  obtain ⟨X₂, _, hcoeff⟩ := ordinary_coefficient_eq g D p I hV ht
  refine ⟨δ, C, hδ, hC, max X₁ X₂, by omega, fun X hX A hA => ?_⟩
  have he : dsWhat (singleUnstopped g D p I) X =
      typeIPolynomial (ordinaryTuples D p) (ordinaryData g D p I) X :=
    funext (polynomial_eq_of_intervals _ _ _ X (hcoeff X (by omega)))
  rw [he]
  exact hthin X (by omega) A hA

end

end Goldbach.DS6.Pieces
