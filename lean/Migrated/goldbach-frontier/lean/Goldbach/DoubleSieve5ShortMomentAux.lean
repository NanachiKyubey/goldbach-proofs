import Goldbach.DoubleSieve5Defs
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.GroupTheory.Index

/-! The common-denominator congruence and the count of its short lifts. -/

namespace Goldbach.DoubleSieve5ShortMoment

open Finset DS5Plan
open scoped Classical

noncomputable section

def denominatorTuples (q : ℕ) (F : ℝ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ => shortDenominators q F

def numeratorTuples (K : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => shortNumerators K

def commonDenominator (n : Fin 4 → ℕ) : ℕ := univ.lcm n

def frequency {q : ℕ} (n : Fin 4 → ℕ) (j : Fin 4 → ℤ) : ZMod q :=
  ∑ i, (j i : ZMod q) * invResidue (n i)

def solutions (q K : ℕ) (n : Fin 4 → ℕ) : Finset (Fin 4 → ℤ) :=
  (numeratorTuples K).filter fun j => frequency (q := q) n j = 0

lemma mem_shortDenominators {q n : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    n ∈ shortDenominators q F ↔ F ≤ (n : ℝ) ∧ (n : ℝ) ≤ 8 * F ∧ n.Coprime q := by
  simp only [shortDenominators, mem_filter, mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (by positivity : 0 ≤ 8 * F), and_assoc]

lemma commonDenominator_pos {n : Fin 4 → ℕ} (hn : ∀ i, 0 < n i) :
    0 < commonDenominator n := by
  apply Nat.pos_of_ne_zero
  simpa [commonDenominator, Finset.lcm_eq_zero_iff] using fun i => (hn i).ne'

private lemma dvd_commonDenominator (n : Fin 4 → ℕ) (i : Fin 4) :
    n i ∣ commonDenominator n :=
  Finset.dvd_lcm (mem_univ i)

private def numerator (n : Fin 4 → ℕ) (j : Fin 4 → ℤ) : ℤ :=
  ∑ i, j i * (commonDenominator n / n i : ℕ)

private lemma frequency_eq_zero_iff {q : ℕ} {n : Fin 4 → ℕ} (j : Fin 4 → ℤ)
    (hc : ∀ i, (n i).Coprime q) :
    frequency (q := q) n j = 0 ↔ (q : ℤ) ∣ numerator n j := by
  have hcop := (Nat.coprime_fintype_prod_left_iff.mpr hc).of_dvd_left
    (univ.lcm_dvd_prod n)
  have hcast : (numerator n j : ZMod q) = (commonDenominator n : ZMod q) * frequency n j := by
    simp only [numerator, frequency, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hn : ((n i : ℕ) : ZMod q) * invResidue (n i) = 1 :=
      ZMod.coe_mul_inv_eq_one _ (hc i)
    have hdiv : ((commonDenominator n / n i : ℕ) : ZMod q) =
        (commonDenominator n : ZMod q) * invResidue (n i) := by
      rw [← mul_one (((commonDenominator n / n i : ℕ) : ZMod q)), ← hn, ← mul_assoc,
        ← Nat.cast_mul, Nat.div_mul_cancel (dvd_commonDenominator n i)]
    rw [hdiv]
    ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    have h' := congrArg (fun z : ZMod q => invResidue (commonDenominator n) * z) h
    simpa only [mul_zero, ← mul_assoc,
      mul_comm (invResidue (commonDenominator n)) (commonDenominator n : ZMod q),
      show (commonDenominator n : ZMod q) * invResidue (commonDenominator n) = 1
        from ZMod.coe_mul_inv_eq_one _ hcop, one_mul] using h'

/-- Multiplication by the exact quotient (L/d) embeds residues modulo (d) into
the additive group of residues modulo (L). -/
private def scaleResidue {d L : ℕ} (hd : d ∣ L) : ZMod d →+ ZMod L :=
  ZMod.lift d ⟨(AddMonoidHom.mulLeft ((L / d : ℕ) : ZMod L)).comp
    (Int.castAddHom (ZMod L)), by
      change ((L / d : ℕ) : ZMod L) * ((d : ℤ) : ZMod L) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, Nat.div_mul_cancel hd, ZMod.natCast_self]⟩

@[simp] private lemma scaleResidue_intCast {d L : ℕ} (hd : d ∣ L) (a : ℤ) :
    scaleResidue hd (a : ZMod d) = ((L / d : ℕ) : ZMod L) * (a : ZMod L) := by
  simp [scaleResidue]

private lemma scaleResidue_injective {d L : ℕ} (hd : d ∣ L) (hL : 0 < L) :
    Function.Injective (scaleResidue hd) := by
  unfold scaleResidue
  rw [ZMod.lift_injective]
  intro a ha
  have he : L / d * d = L := Nat.div_mul_cancel hd
  have hne : L / d ≠ 0 := by
    intro h
    simp only [h, zero_mul] at he
    exact hL.ne' he.symm
  change ((L / d : ℕ) : ZMod L) * (a : ZMod L) = 0 at ha
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
  have hmul : ((L / d : ℕ) : ℤ) * (d : ℤ) = (L : ℤ) := by exact_mod_cast he
  have hdiv : ((L / d : ℕ) : ℤ) * (d : ℤ) ∣ ((L / d : ℕ) : ℤ) * a := hmul ▸ ha
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a _).2
    ((mul_dvd_mul_iff_left (by exact_mod_cast hne)).mp hdiv)

private def sumResidues (n : Fin 4 → ℕ) : (∀ i, ZMod (n i)) →+ ZMod (commonDenominator n) where
  toFun a := ∑ i, scaleResidue (dvd_commonDenominator n i) (a i)
  map_zero' := by simp
  map_add' a b := by simp [sum_add_distrib]

private lemma sumResidues_surjective {n : Fin 4 → ℕ} (hn : ∀ i, 0 < n i) :
    Function.Surjective (sumResidues n) := by
  let _ : ∀ i, NeZero (n i) := fun i => ⟨(hn i).ne'⟩
  have hL := commonDenominator_pos hn
  let _ : NeZero (commonDenominator n) := ⟨hL.ne'⟩
  let f := sumResidues n
  have hdiv (i : Fin 4) : n i ∣ Nat.card f.range := by
    let g := scaleResidue (dvd_commonDenominator n i)
    let e : ZMod (n i) →+ f.range := g.codRestrict f.range fun a => by
      let b : ∀ j, ZMod (n j) := Pi.single i a
      refine ⟨b, ?_⟩
      change (∑ j, scaleResidue (dvd_commonDenominator n j) (b j)) = g a
      rw [sum_eq_single i]
      · simp [g, b]
      · intro j _ hj
        dsimp only [b]
        rw [Pi.single_eq_of_ne hj, map_zero]
      · simp
    have he : Function.Injective e :=
      fun _ _ h => scaleResidue_injective (dvd_commonDenominator n i) hL (congrArg Subtype.val h)
    simpa [Nat.card_eq_fintype_card, ZMod.card] using AddSubgroup.card_dvd_of_injective e he
  have hle : commonDenominator n ≤ Nat.card f.range := Nat.le_of_dvd (Nat.card_pos (α := f.range))
    (Finset.lcm_dvd fun i _ => hdiv i)
  have hcard : Nat.card (ZMod (commonDenominator n)) ≤ Nat.card f.range := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card] using hle
  apply AddMonoidHom.range_eq_top.mp
  apply SetLike.ext'
  rw [AddSubgroup.coe_top]
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
    rwa [Set.ncard_univ, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe])

private def residueTuple {n : Fin 4 → ℕ} (j : Fin 4 → ℤ) (i : Fin 4) : ZMod (n i) :=
  j i

private lemma sumResidues_residueTuple (n : Fin 4 → ℕ) (j : Fin 4 → ℤ) :
    sumResidues n (residueTuple j) = (numerator n j : ZMod (commonDenominator n)) := by
  change (∑ i, scaleResidue (dvd_commonDenominator n i) (j i : ZMod (n i))) = _
  simp only [scaleResidue_intCast, numerator, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    mul_comm ((commonDenominator n / n _ : ℕ) : ZMod (commonDenominator n))]

private lemma card_residue_fiber {n : Fin 4 → ℕ} (hn : ∀ i, 0 < n i) (J : ℤ) :
    letI : ∀ i, NeZero (n i) := fun i => ⟨(hn i).ne'⟩
    ((univ.filter (fun a => sumResidues n a = (J : ZMod (commonDenominator n)))).card : ℝ) =
      (∏ i, (n i : ℝ)) / commonDenominator n := by
  let _ : ∀ i, NeZero (n i) := fun i => ⟨(hn i).ne'⟩
  have hL := commonDenominator_pos hn
  let _ : NeZero (commonDenominator n) := ⟨hL.ne'⟩
  let f := sumResidues n
  let fiber (z : ZMod (commonDenominator n)) := (univ.filter fun a => f a = z).card
  have hsurj := sumResidues_surjective hn
  have hcard : (commonDenominator n) * fiber (J : ZMod (commonDenominator n)) = ∏ i, n i := by
    calc
      _ = ∑ z, fiber (J : ZMod (commonDenominator n)) := by simp [ZMod.card]
      _ = ∑ z, fiber z := sum_congr rfl fun z _ =>
        AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj _) (hsurj z)
      _ = (univ : Finset (∀ i, ZMod (n i))).card :=
        (card_eq_sum_card_fiberwise (fun _ _ => mem_univ (f _))).symm
      _ = ∏ i, n i := by simp [ZMod.card]
  change (fiber (J : ZMod (commonDenominator n)) : ℝ) = _
  exact (eq_div_iff (by positivity)).2 (by exact_mod_cast (mul_comm _ _).trans hcard)

private lemma shortNumerator_shift {K : ℕ} {j : ℤ} (hj : j ∈ shortNumerators K) :
    (((j + (K : ℤ)).toNat : ℕ) : ℤ) = j + K ∧ (j + (K : ℤ)).toNat ≤ 2 * K := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
  constructor
  · exact Int.toNat_of_nonneg (by omega)
  · omega

/-- A lift of a residue tuple is specified by the quotients of the shifted
numerators upon division by the corresponding denominators. -/
private lemma card_fixed_numerator_le {F : ℝ} (hF : 0 < F) {n : Fin 4 → ℕ}
    (hn : ∀ i, F ≤ (n i : ℝ)) (K : ℕ) (J : ℤ) :
    (((numeratorTuples K).filter fun j => numerator n j = J).card : ℝ) ≤
      (1 + 2 * K / F) ^ 4 * (∏ i, (n i : ℝ)) / commonDenominator n := by
  have hn0 (i : Fin 4) : 0 < n i := Nat.cast_pos.mp (hF.trans_le (hn i))
  let _ : ∀ i, NeZero (n i) := fun i => ⟨(hn0 i).ne'⟩
  let fiber := univ.filter fun a => sumResidues n a = (J : ZMod (commonDenominator n))
  let slots := range (⌊2 * (K : ℝ) / F⌋₊ + 1)
  let liftSlot (j : Fin 4 → ℤ) (i : Fin 4) := (j i + (K : ℤ)).toNat / n i
  let encode (j : Fin 4 → ℤ) := (residueTuple (n := n) j, liftSlot j)
  have hcard : ((numeratorTuples K).filter fun j => numerator n j = J).card ≤
      (fiber ×ˢ Fintype.piFinset (fun _ : Fin 4 => slots)).card := by
    apply card_le_card_of_injOn encode
    · intro j hj
      obtain ⟨hj, hJ⟩ := mem_filter.mp (mem_coe.mp hj)
      rw [mem_coe, mem_product]
      constructor
      · simp [fiber, encode, sumResidues_residueTuple, hJ]
      · apply Fintype.mem_piFinset.mpr
        intro i
        have hshift := (shortNumerator_shift (Fintype.mem_piFinset.mp hj i)).2
        have hquot : (liftSlot j i : ℝ) ≤ 2 * K / F :=
          Nat.cast_div_le.trans <| calc
            _ ≤ (↑(2 * K : ℕ) : ℝ) / n i := by gcongr
            _ ≤ _ := by
              push_cast
              exact div_le_div_of_nonneg_left (by positivity) hF (hn i)
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hquot))
    · intro a ha b hb hab
      funext i
      have ha' := shortNumerator_shift (Fintype.mem_piFinset.mp (mem_filter.mp (mem_coe.mp ha)).1 i)
      have hb' := shortNumerator_shift (Fintype.mem_piFinset.mp (mem_filter.mp (mem_coe.mp hb)).1 i)
      have hres : (a i : ZMod (n i)) = (b i : ZMod (n i)) :=
        congrFun (congrArg Prod.fst hab) i
      have hquot : liftSlot a i = liftSlot b i := congrFun (congrArg Prod.snd hab) i
      let a' := (a i + (K : ℤ)).toNat
      let b' := (b i + (K : ℤ)).toNat
      have cast_shift (u : ℤ) (hu : ((u + (K : ℤ)).toNat : ℤ) = u + K) :
          ((u + (K : ℤ)).toNat : ZMod (n i)) = (u : ZMod (n i)) + K := by
        rw [← Int.cast_natCast, hu, Int.cast_add, Int.cast_natCast]
      have hmod : a' % n i = b' % n i := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by
        exact (cast_shift _ ha'.1).trans ((congrArg (· + (K : ZMod (n i))) hres).trans
          (cast_shift _ hb'.1).symm))
      have he : a' = b' := by
        rw [← Nat.mod_add_div a' (n i), ← Nat.mod_add_div b' (n i), hmod,
          show a' / n i = b' / n i from hquot]
      have hcast := congrArg (fun u : ℕ => (u : ℤ)) he
      change (↑(a i + (K : ℤ)).toNat : ℤ) = ↑(b i + (K : ℤ)).toNat at hcast
      exact add_right_cancel (ha'.1.symm.trans (hcast.trans hb'.1))
  have hslots : (slots.card : ℝ) ≤ 1 + 2 * K / F := by
    simp only [slots, card_range, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ 2 * (K : ℝ) / F by positivity)]
  calc
    _ ≤ (((fiber ×ˢ Fintype.piFinset (fun _ : Fin 4 => slots)).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ = (fiber.card : ℝ) * (slots.card : ℝ) ^ 4 := by
      simp
    _ ≤ (fiber.card : ℝ) * (1 + 2 * K / F) ^ 4 := by
      gcongr
    _ = _ := by rw [card_residue_fiber hn0 J]; ring

private lemma abs_numerator_le {F : ℝ} (hF : 0 < F) {n : Fin 4 → ℕ}
    (hn : ∀ i, F ≤ (n i : ℝ)) {K : ℕ} {j : Fin 4 → ℤ} (hj : j ∈ numeratorTuples K) :
    |(numerator n j : ℝ)| ≤ 4 * K * commonDenominator n / F := by
  have hK (i : Fin 4) : |(j i : ℝ)| ≤ K := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hj i)
    exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  simp only [numerator, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  calc
    _ ≤ ∑ i, |(j i : ℝ) * ((commonDenominator n / n i : ℕ) : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4, (K : ℝ) * ((commonDenominator n : ℝ) / F) := by
      refine sum_le_sum fun i _ => ?_
      have hnonneg : 0 ≤ ((commonDenominator n / n i : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hnonneg]
      have hdiv : ((commonDenominator n / n i : ℕ) : ℝ) ≤ (commonDenominator n : ℝ) / F :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hF (hn i))
      exact mul_le_mul (hK i) hdiv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

private lemma card_int_interval_le {B : ℝ} (hB : 0 ≤ B) :
    ((Icc (-(⌊B⌋₊ : ℤ)) (⌊B⌋₊ : ℤ)).card : ℝ) ≤ 1 + 2 * B := by
  have hcard : (Icc (-(⌊B⌋₊ : ℤ)) (⌊B⌋₊ : ℤ)).card = 1 + 2 * ⌊B⌋₊ := by
    rw [Int.card_Icc]
    omega
  rw [hcard]
  push_cast
  linarith only [Nat.floor_le hB]

/-- The exact common denominator controls the number of short numerator
quadruples whose four fractions sum to zero modulo a positive modulus. -/
lemma card_solutions_le {q : ℕ} (hq : 0 < q) {F : ℝ} (hF : 0 < F)
    {n : Fin 4 → ℕ} (hn : ∀ i, F ≤ (n i : ℝ)) (hc : ∀ i, (n i).Coprime q) (K : ℕ) :
    ((solutions q K n).card : ℝ) ≤
      (1 + 2 * K / F) ^ 4 * ((∏ i, (n i : ℝ)) / commonDenominator n +
        (8 * K / F) * (∏ i, (n i : ℝ)) / q) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hL : (0 : ℝ) < commonDenominator n :=
    Nat.cast_pos.mpr (commonDenominator_pos fun i => Nat.cast_pos.mp (hF.trans_le (hn i)))
  let B := 4 * (K : ℝ) * commonDenominator n / (F * q)
  let multiples := (Icc (-(⌊B⌋₊ : ℤ)) (⌊B⌋₊ : ℤ)).image (fun a => (q : ℤ) * a)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmaps : ∀ j ∈ solutions q K n, numerator n j ∈ multiples := by
    intro j hj
    obtain ⟨hj, hzero⟩ := mem_filter.mp hj
    obtain ⟨a, ha⟩ := (frequency_eq_zero_iff j hc).mp hzero
    have habs := abs_numerator_le hF hn hj
    rw [ha, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg hqR.le] at habs
    have haB : |(a : ℝ)| ≤ B := by
      apply (le_div_iff₀ (mul_pos hF hqR)).mpr
      calc
        _ = ((q : ℝ) * |(a : ℝ)|) * F := by ring
        _ ≤ (4 * (K : ℝ) * commonDenominator n / F) * F :=
          mul_le_mul_of_nonneg_right habs hF.le
        _ = _ := div_mul_cancel₀ _ hF.ne'
    have hfloor : a.natAbs ≤ ⌊B⌋₊ := Nat.le_floor (by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using haB)
    refine mem_image.mpr ⟨a, mem_Icc.mpr ?_, ha.symm⟩
    rw [← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast hfloor
  have hcount : (multiples.card : ℝ) ≤ 1 + 2 * B :=
    (by exact_mod_cast card_image_le : (multiples.card : ℝ) ≤
      ((Icc (-(⌊B⌋₊ : ℤ)) (⌊B⌋₊ : ℤ)).card : ℝ)).trans (card_int_interval_le hB)
  have hcard := card_eq_sum_card_fiberwise hmaps
  calc
    _ = ∑ J ∈ multiples, (((solutions q K n).filter fun j => numerator n j = J).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _J ∈ multiples, (1 + 2 * K / F) ^ 4 *
        (∏ i, (n i : ℝ)) / commonDenominator n := by
      apply sum_le_sum
      intro J _
      refine le_trans ?_ (card_fixed_numerator_le hF hn K J)
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    _ = (multiples.card : ℝ) * ((1 + 2 * K / F) ^ 4 *
        (∏ i, (n i : ℝ)) / commonDenominator n) := by simp [nsmul_eq_mul]
    _ ≤ (1 + 2 * B) * ((1 + 2 * K / F) ^ 4 *
        (∏ i, (n i : ℝ)) / commonDenominator n) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      dsimp [B]
      field_simp; ring

end
end Goldbach.DoubleSieve5ShortMoment
