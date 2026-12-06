import Goldbach.ProgressionAuxCongruence
import Goldbach.ProgressionAuxSingular

namespace Goldbach.Progression

open Finset
open scoped Classical

def goodResidue (d n : ℕ) (z : ZMod d) : Prop :=
  IsUnit z ∧ IsUnit (z + (n : ZMod d))

noncomputable def goodResidueCount (d n : ℕ) : ℕ :=
  Nat.card {z : ZMod d // goodResidue d n z}

lemma good_residue_enumerate (d n : ℕ) [NeZero d] (e : ZMod d ≃ ZMod d) :
    ((range d).filter (fun b : ℕ => goodResidue d n (e (b : ZMod d)))).card =
      goodResidueCount d n := by
  let F := (range d).filter (fun b : ℕ => goodResidue d n (e (b : ZMod d)))
  rw [← Nat.card_eq_finsetCard F]
  apply Nat.card_congr
  refine ⟨fun b => ⟨e (b.val : ZMod d), (mem_filter.mp b.property).2⟩,
    fun z => ⟨(e.symm z.val).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩⟩,
    ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
    exact z.property
  · intro b
    apply Subtype.ext
    change (e.symm (e (b.val : ZMod d))).val = b.val
    rw [e.symm_apply_apply, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp b.property).1)]
  · intro z
    apply Subtype.ext
    change e ((e.symm z.val).val : ZMod d) = z.val
    rw [ZMod.natCast_zmod_val, e.apply_symm_apply]

lemma good_residue_mul {a b : ℕ} (hab : a.Coprime b) (n : ℕ) :
    goodResidueCount (a * b) n = goodResidueCount a n * goodResidueCount b n := by
  let e := ZMod.chineseRemainder hab
  have he (z : ZMod (a * b)) :
      goodResidue (a * b) n z ↔ goodResidue a n (e z).1 ∧ goodResidue b n (e z).2 := by
    have h (x : ZMod (a * b)) : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 :=
      (MulEquiv.isUnit_map (x := x) e).symm.trans Prod.isUnit_iff
    unfold goodResidue
    rw [h z, h (z + (n : ZMod (a * b))), map_add, map_natCast]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast]
    tauto
  unfold goodResidueCount
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.subtypeEquiv e.toEquiv he).trans Equiv.subtypeProdEquivProd)

private lemma class_card_of_dvd {p v u : ℕ} (hp : 0 < p) (hv : v < p) (hu : p ∣ u) :
    ((range u).filter (fun t => t ≡ v [MOD p])).card = u / p := by
  rw [card_eq_sum_ones, sum_residue_class hp hv, class_length_full hp hv hu, sum_const, card_range]
  simp

lemma good_residue_prime_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    goodResidueCount (p ^ (k + 1)) n = p ^ k * (p - if p ∣ n then 1 else 2) := by
  let m := p ^ (k + 1)
  let : NeZero m := ⟨(pow_pos hp.pos _).ne'⟩
  let v := residueOffset p 1 n 0
  let A := (range m).filter (fun t => t ≡ 0 [MOD p])
  let B := (range m).filter (fun t => t ≡ v [MOD p])
  have hshift (t : ℕ) : p ∣ t + n ↔ t ≡ v [MOD p] := by
    simpa only [one_mul, Nat.add_comm t n] using (linear_dvd hp.pos (Nat.coprime_one_left p) n t)
  have hG :
      ((range m).filter (fun b : ℕ => goodResidue m n (b : ZMod m))) =
        (range m) \ (A ∪ B) := by
    ext t
    rw [mem_filter, mem_sdiff, mem_union, goodResidue, ← Nat.cast_add,
      ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    have hprime (x : ℕ) : x.Coprime p ↔ ¬ p ∣ x :=
      Nat.coprime_comm.trans (hp.coprime_iff_not_dvd)
    simp only [m, Nat.coprime_pow_right_iff (Nat.succ_pos k), hprime]
    rw [hshift, ← Nat.modEq_zero_iff_dvd]
    simp only [A, B, mem_filter]
    tauto
  have hcount : goodResidueCount m n = ((range m) \ (A ∪ B)).card := by
    have h := good_residue_enumerate m n (Equiv.refl _)
    rw [← h]
    exact congrArg card hG
  have hA : A.card = p ^ k := by
    dsimp [A]
    rw [class_card_of_dvd hp.pos hp.pos (dvd_pow_self p (by omega : k + 1 ≠ 0)),
      pow_succ p k, Nat.mul_div_cancel _ hp.pos]
  have hB : B.card = p ^ k := by
    dsimp [B]
    rw [class_card_of_dvd hp.pos (residueOffset_lt hp.pos 1 n 0)
      (dvd_pow_self p (by omega : k + 1 ≠ 0)),
      pow_succ p k, Nat.mul_div_cancel _ hp.pos]
  have hsub : A ∪ B ⊆ range m := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [hcount, card_sdiff_of_subset hsub, card_range]
  have hzero : 0 ≡ v [MOD p] ↔ p ∣ n := by simpa using (hshift 0).symm
  have hm : m = p ^ k * p := pow_succ p k
  by_cases hpn : p ∣ n
  · have he : A = B := by
      apply filter_congr
      intro t _
      exact ⟨fun h => h.trans (hzero.mpr hpn), fun h => h.trans (hzero.mpr hpn).symm⟩
    rw [he, union_idempotent, hB, if_pos hpn, hm, Nat.mul_sub_left_distrib, Nat.mul_one]
  · have hdis : Disjoint A B := by
      refine disjoint_left.mpr fun t h₁ h₂ => hpn (hzero.mp ?_)
      exact (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    rw [card_union_of_disjoint hdis, hA, hB, if_neg hpn, hm, Nat.mul_sub_left_distrib,
      Nat.mul_two]

private noncomputable def localLoss (n p : ℕ) : ℝ :=
  if p ∣ n then 0 else (((p.totient : ℝ)) ^ 2)⁻¹

private lemma localLoss_nonneg (n p : ℕ) : 0 ≤ localLoss n p := by
  unfold localLoss
  split_ifs <;> positivity

private lemma localLoss_le_one (n : ℕ) {p : ℕ} (hp : p.Prime) : localLoss n p ≤ 1 := by
  unfold localLoss
  split_ifs
  · norm_num
  · have hφ : (1 : ℝ) ≤ p.totient := by
      exact_mod_cast (Nat.totient_pos.mpr hp.pos : 1 ≤ p.totient)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hφ)

private noncomputable def unitRatio (d n : ℕ) : ℝ :=
  (d : ℝ) * goodResidueCount d n / (d.totient : ℝ) ^ 2

private lemma unit_ratio_nonneg (d n : ℕ) : 0 ≤ unitRatio d n := by unfold unitRatio; positivity

private lemma unit_ratio_mul {a b : ℕ} (hab : a.Coprime b) (n : ℕ) :
    unitRatio (a * b) n = unitRatio a n * unitRatio b n := by
  unfold unitRatio
  rw [good_residue_mul hab, Nat.totient_mul hab]
  push_cast
  ring

private lemma unit_ratio_prime_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    1 - localLoss n p ≤ unitRatio (p ^ (k + 1)) n := by
  unfold unitRatio localLoss
  rw [good_residue_prime_power hp, Nat.totient_prime_pow_succ hp k, Nat.totient_prime hp]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hP0 : (p : ℝ) ^ k ≠ 0 := by positivity
  have hφ : 0 < (p : ℝ) - 1 := by linarith
  by_cases h : p ∣ n
  · simp only [if_pos h, sub_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [le_div_iff₀ (by positivity)]
    rw [show ((p : ℝ) ^ (k + 1)) = (p : ℝ) ^ k * p from pow_succ _ _]
    have hnon := mul_nonneg (sq_nonneg ((p : ℝ) ^ k)) hφ.le
    nlinarith only [hnon]
  · simp only [if_neg h, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.two_le,
      Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_ofNat]
    rw [show ((p : ℝ) ^ (k + 1)) = (p : ℝ) ^ k * p from pow_succ _ _]
    have he : (p : ℝ) ^ k * (p : ℝ) * ((p : ℝ) ^ k * ((p : ℝ) - 2)) /
        (((p : ℝ) ^ k * ((p : ℝ) - 1)) ^ 2) = 1 - (((p : ℝ) - 1) ^ 2)⁻¹ := by
      field_simp
      ring
    rw [he]

private lemma unit_ratio_prod (d n : ℕ) (hd : 0 < d) :
    ∏ p ∈ d.primeFactors, (1 - localLoss n p) ≤ unitRatio d n := by
  revert hd
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ d
  · intro p k hp hk _
    rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact unit_ratio_prime_power hp k' n
  · simp
  · intro _
    have h : goodResidueCount 1 n = 1 := by
      rw [← good_residue_enumerate 1 n (Equiv.refl _)]
      have he : (range 1).filter (fun b : ℕ => goodResidue 1 n ((Equiv.refl _) (b : ZMod 1))) =
          range 1 := filter_eq_self.mpr fun b _ => by
        constructor
        · convert (isUnit_one : IsUnit (1 : ZMod 1)) using 1
          exact Subsingleton.elim _ _
        · convert (isUnit_one : IsUnit (1 : ZMod 1)) using 1
          exact Subsingleton.elim _ _
      rw [he, card_range]
    simp [unitRatio, h]
  · intro a b ha hb hab hA hB _
    rw [hab.primeFactors_mul, prod_union hab.disjoint_primeFactors, unit_ratio_mul hab]
    exact mul_le_mul (hA (by omega)) (hB (by omega))
      (prod_nonneg fun p hp => sub_nonneg.mpr (localLoss_le_one n (Nat.prime_of_mem_primeFactors hp)))
      (unit_ratio_nonneg _ _)

private lemma one_sub_sum_le_prod {ι : Type*} (P : Finset ι) (f : ι → ℝ)
    (h₀ : ∀ i ∈ P, 0 ≤ f i) (h₁ : ∀ i ∈ P, f i ≤ 1) :
    1 - ∑ i ∈ P, f i ≤ ∏ i ∈ P, (1 - f i) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hf := h₀ i (mem_insert_self _ _)
    have hfi := sub_nonneg.mpr (h₁ i (mem_insert_self _ _))
    have hS : 0 ≤ ∑ j ∈ S, f j := sum_nonneg fun j hj => h₀ j (mem_insert_of_mem hj)
    have hprod := mul_le_mul_of_nonneg_left
      (ih (fun j hj => h₀ j (mem_insert_of_mem hj)) (fun j hj => h₁ j (mem_insert_of_mem hj))) hfi
    exact (by nlinarith only [mul_nonneg hf hS] :
      1 - (f i + ∑ j ∈ S, f j) ≤ (1 - f i) * (1 - ∑ j ∈ S, f j)).trans hprod

private lemma sum_localLoss_le_half {d n : ℕ} (hd : 0 < d) (hn : Even n) :
    ∑ p ∈ d.primeFactors, localLoss n p ≤ 1 / 2 := by
  let S := (Icc 1 d).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r)
  let P := d.primeFactors.filter (fun p => ¬ p ∣ n)
  let f := fun p : ℕ => (((p.totient : ℝ)) ^ 2)⁻¹
  have hS : 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hd⟩, squarefree_one, by decide⟩
  have hP : P ⊆ S.erase 1 := by
    intro p hp
    obtain ⟨hp', hpn⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have hpd := Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hp')
    have hp2 : ¬ 2 ∣ p := by
      intro h
      have hp₂ : p = 2 := (hpr.eq_one_or_self_of_dvd 2 h).resolve_left (by decide) |>.symm
      exact hpn (hp₂ ▸ even_iff_two_dvd.mp hn)
    exact mem_erase.mpr ⟨hpr.ne_one, mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_lt.le, hpd⟩,
      hpr.squarefree, hp2⟩⟩
  have hsum : ∑ p ∈ P, f p = ∑ p ∈ d.primeFactors, localLoss n p := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold localLoss
    by_cases h : p ∣ n <;> simp [f, h]
  rw [← hsum]
  refine (sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by dsimp [f]; positivity)).trans ?_
  have he := sum_erase_add S f hS
  have hb : ∑ r ∈ S, f r ≤ 3 / 2 := ModelCount.sum_inv_totient_sq_odd_le d
  have hf : f 1 = 1 := by simp [f]
  linarith only [he, hb, hf]

/-- The weighted number of pairs of reduced classes is at least half the step for every
even target. This includes the local factor at 2. -/
theorem good_residue_lower {d n : ℕ} (hd : 0 < d) (hn : Even n) :
    (d : ℝ) / 2 ≤ rowScale d ^ 2 * (goodResidueCount d n : ℝ) := by
  have h₀ : (1 : ℝ) / 2 ≤ unitRatio d n := by
    have h := sum_localLoss_le_half hd hn
    exact (show (1 : ℝ) / 2 ≤ 1 - ∑ p ∈ d.primeFactors, localLoss n p by linarith).trans
      ((one_sub_sum_le_prod _ _ (fun p _ => localLoss_nonneg n p)
        (fun p hp => localLoss_le_one n (Nat.prime_of_mem_primeFactors hp))).trans
          (unit_ratio_prod d n hd))
  have h := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) d)
  unfold unitRatio at h
  unfold rowScale
  convert h using 1 <;> first | rfl | ring

end Goldbach.Progression
