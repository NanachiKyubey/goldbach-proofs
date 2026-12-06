import Goldbach.DoubleSieve6ProfilesScore
import Goldbach.DoubleSieve6ProfilesPrime
import Goldbach.DoubleSieve6PiecesWeights
import Batteries.Tactic.OpenPrivate

/-! Exact signed class estimates for the DS6 sharp rows via the largest-prime fibres. -/

namespace Goldbach.DS6

open Finset DS5Mean DS5Pieces
open Ds3Signs (topPrime le_topPrime topPrime_mem pfl_mul_top not_dvd_of_top phi_mul_prime')
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

open private variation variation_of_tags variation_filter variation_bit_of_convex
  fibreLog fibreCoordinates fibre_sum fibre_nonneg fibre_group_mono cofactor_degree
  from Goldbach.DoubleSieve5MeanAuxFibre

/-- The signed score before applying the common trapezoid. -/
def sharpScore (s : Slot) (t : ℝ) (f : RoughType → ℝ) : DSWeight := fun X n =>
  if n ∈ s.support X ∧ 1 < n ∧ Squarefree n ∧ srPhi (sr2Z (Y X) t) n = 1 then
    Real.log (x X) * f (Pieces.arithmeticType n) else 0

theorem support_iff_ends (s : Slot) (X n : ℕ) :
    n ∈ s.support X ↔ (s.ends X).1 < (n : ℝ) ∧ (n : ℝ) ≤ (s.ends X).2 := by
  have h₁ : (X : ℝ) / 4 < (n : ℝ) ↔ X < 4 * n := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact_mod_cast Iff.rfl
  have h₂ : (X : ℝ) / 2 < (n : ℝ) ↔ X < 2 * n := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast Iff.rfl
  have h₃ : (n : ℝ) ≤ (X : ℝ) / 2 ↔ 2 * n ≤ X := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast Iff.rfl
  cases s
  · simp only [Slot.support, dsIv, dsLo, dsHi, Bool.false_eq_true, if_false, mem_Ioc]
    change _ ↔ (X : ℝ) / 4 < n ∧ (n : ℝ) ≤ (X : ℝ) / 2
    rw [h₁, h₃]
    omega
  · simp only [Slot.support, dsIv, dsLo, dsHi, if_true, mem_Ioc]
    change _ ↔ (X : ℝ) / 2 < n ∧ (n : ℝ) ≤ (X : ℝ)
    rw [h₂, Nat.cast_le]
    omega

theorem sharpScore_eq_table (g : Grid) (D : Table) (s : Slot) (t : ℝ) :
    sharpScore s t (D.score g) = Pieces.sharpWeight g D t s.ends := by
  funext X n
  by_cases h : n ∈ s.support X ∧ 1 < n ∧ Squarefree n
  · have hI : Pieces.outputTest (s.ends X) n := ⟨by exact_mod_cast h.2.1,
      (support_iff_ends s X n).mp h.1⟩
    simp only [sharpScore, h.1, h.2.1, h.2.2, Pieces.sharpWeight, hI, true_and]
    by_cases hr : 0 < n ∧ ∀ q ∈ n.primeFactors, sr2Z (Y X) t ≤ q <;> simp [srPhi, hr]
  · have hI : ¬ (Pieces.outputTest (s.ends X) n ∧ Squarefree n) :=
      fun hi => h ⟨(support_iff_ends s X n).mpr hi.1.2, by exact_mod_cast hi.1.1, hi.2⟩
    have hN : ¬ (n ∈ s.support X ∧ 1 < n ∧ Squarefree n ∧ srPhi (sr2Z (Y X) t) n = 1) :=
      fun hn => h ⟨hn.1, hn.2.1, hn.2.2.1⟩
    simp [sharpScore, Pieces.sharpWeight, hI, hN]

private def fibreScore (f : RoughType → ℝ) (u q : ℕ) : ℝ :=
  if u = 1 then f .prime else f (.composite (u.primeFactorsList.length + 1) (fibreCoordinates u q))

private theorem arithmeticType_mul_largest {u q : ℕ} (hu : 0 < u) (hq : q.Prime) (hTop : topPrime u < q)
    (f : RoughType → ℝ) : f (Pieces.arithmeticType (u * q)) = fibreScore f u q := by
  by_cases hu₁ : u = 1
  · simp [hu₁, Pieces.arithmeticType, hq, fibreScore]
  have hnp : ¬(u * q).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp (dvd_mul_left q u) with h₁ | he
    · exact hq.ne_one h₁
    · have hq₀ := hq.pos
      nlinarith only [he, mul_pos (show 0 < (u : ℤ) - 1 by omega) (show 0 < (q : ℤ) by exact_mod_cast hq₀)]
  have hlist := pfl_mul_top hu hq (fun p hp => (le_topPrime hp).trans_lt hTop)
  have hlog : Real.log ((u * q : ℕ) : ℝ) = Real.log u + fibreLog q := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hu.ne') (by exact_mod_cast hq.ne_zero)]
    simp [fibreLog, max_eq_right hq.two_le]
  simp only [fibreScore, hu₁, if_false, Pieces.arithmeticType, hnp, Pieces.relative, labelPrime, hlog]
  let den := Real.log u + fibreLog q
  let S (l : List ℕ) := f (.composite l.length (fun i : Fin l.length => Real.log (l.get i) / den))
  change S (u * q).primeFactorsList = _
  rw [hlist]
  let l := u.primeFactorsList ++ [q]
  have hlen : u.primeFactorsList.length + 1 = l.length := by simp [l]
  have hcast (m : ℕ) (hm : m = l.length) :
      f (.composite m (fun i => Real.log (l.get (i.cast hm)) / den)) = S l := by
    subst m
    rfl
  change S l = _
  rw [← hcast _ hlen]
  have hcoord : (fun i : Fin (u.primeFactorsList.length + 1) => Real.log (l.get (i.cast hlen)) / den) =
      fibreCoordinates u q := by
    funext i
    induction i using Fin.lastCases
    · simp [l, den, fibreCoordinates, fibreLog, max_eq_right hq.two_le,
        List.get_eq_getElem, List.getElem_append_right]
    · simp [l, den, fibreCoordinates, List.get_eq_getElem, List.getElem_append_left]
  rw [hcoord]

private theorem fibreScore_variation {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f)
    {B : ℝ} (hB : 0 ≤ B)
    (hCap : ∀ k ≤ 7, ∀ u : Fin k → ℝ, |f (.composite k u)| ≤ B)
    {u : ℕ} (hu : u ≠ 0) (hDeg : u.primeFactorsList.length + 1 ≤ 7) {a b : ℕ} (hab : a ≤ b) :
    variation a b (fibreScore f u) ≤ 2 * B * 128 * g.denominator := by
  by_cases hu₁ : u = 1
  · simp [fibreScore, hu₁, variation]
    positivity
  let k := u.primeFactorsList.length + 1
  let tag (S : Finset (Fin k)) (q : ℕ) := ⌊(g.denominator : ℝ) * ∑ i ∈ S, fibreCoordinates u q i⌋₊
  have htag (S : Finset (Fin k)) (q : ℕ) : tag S q ≤ g.denominator := by
    have hsum : (∑ i ∈ S, fibreCoordinates u q i) ≤ 1 := by
      rw [← fibre_sum hu q]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => fibre_nonneg u q i)
    have h := Nat.floor_mono (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) g.denominator))
    simpa [tag] using h
  have hmono (S : Finset (Fin k)) : Monotone (tag S) ∨ Antitone (tag S) := by
    rcases fibre_group_mono hu S with hm | hm
    · exact Or.inl fun q r h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hm h) (Nat.cast_nonneg _))
    · exact Or.inr fun q r h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hm h) (Nat.cast_nonneg _))
  have he (q r : ℕ) (h : ∀ S, tag S q = tag S r) : fibreScore f u q = fibreScore f u r := by
    simp only [fibreScore, hu₁, if_false]
    apply hf
    funext p
    unfold Grid.chamberTag
    congr 1
    apply propext
    have hne (l : ℕ) : 0 ≤ (g.denominator : ℝ) * ∑ i ∈ p.val.1, fibreCoordinates u l i :=
      mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => fibre_nonneg u l i)
    rw [← Nat.floor_lt (hne q), ← Nat.floor_lt (hne r)]
    exact iff_of_eq (congrArg (· < p.val.2) (h p.val.1))
  have hvar := variation_of_tags hab hB
    (fun q => by simpa [fibreScore, hu₁] using hCap k hDeg (fibreCoordinates u q)) htag hmono he
  have hcard : Fintype.card (Finset (Fin k)) ≤ 128 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    exact pow_le_pow_right₀ (by norm_num) hDeg
  exact hvar.trans (by gcongr; exact_mod_cast hcard)

private theorem sharpScore_fibre_regular {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f)
    (s : Slot) {t : ℝ} (ht : 1 / 8 < t) :
    FibreRegular (sharpScore s t f) t := by
  obtain ⟨B, hB, hPrime, hCap⟩ := hf.bounded
  let C := 1 + B + (2 * B * 128 * g.denominator + B * 2)
  refine ⟨C, by dsimp [C]; positivity, 3, le_rfl, ?_⟩
  intro X hX lo hi u hhi hu
  dsimp only
  intro hab
  let z := sr2Z (Y X) t
  let a := primeFibreLo z lo u
  let b := hi / u
  have hu0 : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have huRough : srPhi z u = 1 := (mem_filter.mp hu).2
  have hdeg := cofactor_degree hX ht hu
  by_cases hsf : Squarefree u
  · let P (q : ℕ) := topPrime u < q ∧ u * q ∈ s.support X
    let F (q : ℕ) := fibreScore f u q
    let G (q : ℕ) := if P q then F q else 0
    refine ⟨fun q => Real.log (x X) * G q, ?_, ?_⟩
    · intro q hq
      obtain ⟨hp, _, hzq, htop⟩ := (mem_primeFibre hu0).mp hq
      by_cases hlt : topPrime u < q
      · have hcop := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
          (not_dvd_of_top hu0 hp hlt)))
        have hsf' := Nat.squarefree_mul_iff.mpr ⟨hcop, hsf, hp.squarefree⟩
        have hrough : srPhi (sr2Z (Y X) t) (u * q) = 1 := phi_mul_prime' huRough hp hzq
        have hn : 1 < u * q := by have := hp.two_le; nlinarith
        by_cases hqI : u * q ∈ s.support X
        · simp only [G, P, hlt, hqI, F, sharpScore, hsf', hrough, hn, and_self, if_true]
          rw [arithmeticType_mul_largest hu0 hp hlt f]
        · simp [G, P, hqI, sharpScore]
      · have heq : q = topPrime u := by omega
        have hdiv : q ∣ u := by
          have hne : u.primeFactors.Nonempty := by
            by_contra h0
            have : topPrime u = 0 := by simp [topPrime, not_nonempty_iff_eq_empty.mp h0]
            exact hp.ne_zero (heq.trans this)
          exact Nat.dvd_of_mem_primeFactors (heq ▸ topPrime_mem hne)
        have hnsf : ¬ Squarefree (u * q) := fun hsf' =>
          ((Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.squarefree_mul_iff.mp hsf').1.symm) hdiv
        simp [G, P, hlt, sharpScore, hnsf]
    · have hconv : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → P i → P k → P j :=
        fun _ _ _ hij hjk hi hk => ⟨hi.1.trans_le hij,
          slot_interval_support s X (Nat.mul_le_mul_left u hij) (Nat.mul_le_mul_left u hjk) hi.2 hk.2⟩
      have hF (q : ℕ) : |F q| ≤ B := by
        dsimp [F, fibreScore]
        split_ifs
        · exact hPrime
        · exact hCap _ hdeg _
      have hG (q : ℕ) : |G q| ≤ B := by simp only [G]; split_ifs <;> first | exact hF q | simpa
      have hvar := (variation_filter (a := a) (b := b) hB hF (P := P)).trans
        (add_le_add (fibreScore_variation hf hB hCap hu0.ne' hdeg hab)
          (mul_le_mul_of_nonneg_left (variation_bit_of_convex hab hconv) hB))
      have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
      have hlogL := SieveRangeGap.log_X_le_L (X := X) (by omega)
      have he : |Real.log (x X) * G b| + ∑ q ∈ Ico a b,
          |Real.log (x X) * G (q + 1) - Real.log (x X) * G q| =
          Real.log (x X) * (|G b| + variation a b G) := by
        rw [mul_add, abs_mul, abs_of_nonneg hlog, variation, mul_sum]
        congr 1
        exact sum_congr rfl fun q _ => by rw [← mul_sub, abs_mul, abs_of_nonneg hlog]
      change _ ≤ C * L X
      rw [he]
      calc
        _ ≤ Real.log (x X) * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith [hG b]) hlog
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlogL (by dsimp [C]; positivity)
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro q _
      have hnsf : ¬ Squarefree (u * q) := fun h => hsf (Nat.squarefree_mul_iff.mp h).2.1
      simp [sharpScore, hnsf]
    · simp only [abs_zero, sub_zero, sum_const_zero, add_zero]
      exact mul_nonneg (by dsimp [C]; positivity) (zero_le_one.trans (PowerSavingGap.one_le_L X))

theorem sharpScore_classEstimate {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f)
    (s : Slot) {t : ℝ} (ht : 1 / 8 < t) : DS5Plan.classEstimate (sharpScore s t f) t :=
  classEstimate_of_fibre ((by norm_num : (1 / 30 : ℝ) < 1 / 8).trans ht)
    (fun X n hn => by
      unfold sharpScore at hn
      split_ifs at hn with h
      · exact ⟨h.2.1, h.2.2.2⟩
      · exact (hn rfl).elim)
    (sharpScore_fibre_regular hf s ht)

theorem sharpWeight_classEstimate {g : Grid} {t : ℚ} (hg : g.Valid t) (ht : 1 / 8 < (t : ℝ))
    (D : Table) (s : Slot) : DS5Plan.classEstimate (Pieces.sharpWeight g D t s.ends) t := by
  rw [← sharpScore_eq_table]
  exact sharpScore_classEstimate (table_chamberScore hg D) s ht

end

end Goldbach.DS6
