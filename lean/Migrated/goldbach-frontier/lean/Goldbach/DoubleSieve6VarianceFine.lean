import Goldbach.DoubleSieve6ProfilesBox
import Goldbach.DoubleSieve6VarianceTransfer
import Goldbach.DoubleSieve5VarianceAuxWindows
import Batteries.Tactic.OpenPrivate

/-! Additive character windows for an arbitrary fixed composite box. -/

namespace Goldbach.DS6

open Finset DS5Plan DS5Profile DS5Variance DSBox DsV Filter
open scoped Classical Topology

noncomputable section

open private tupleProd tupleIn atomHalf_ofFn primeTuple_two_mul_le_prod
  from Goldbach.DoubleSieve5VarianceAuxAtomic
open private sum_cont_differences from Goldbach.DoubleSieve5VarianceAuxWindows

def fineAtom {J k : ℕ} (g : Layout) (X n : ℕ) (j : FineCell J k) : ℕ :=
  ((univ : Finset (Fin k → Fin (Y X + 1))).filter fun p =>
    (∏ i, (p i).val) = n ∧ ∀ i, (p i).val.Prime ∧ sr2Z (Y X) g.cutoff ≤ (p i).val ∧
      Real.log ((p i).val : ℝ) / Real.log (x X) ∈ Set.Ico (fineLo J (j i)) (fineHi J (j i))).card

def fineRawWeight {J k : ℕ} (s : Slot) (g : Layout) (j : FineCell J k) : DSWeight :=
  fun X n => (Real.log (x X) * commonCutoff s X n) * (fineAtom g X n j : ℝ)

def fineWeight {J k : ℕ} (s : Slot) (g : Layout) (j : FineCell J k) : DSWeight :=
  fun X n => if Squarefree n then fineRawWeight s g j X n else 0

private theorem mem_fineContinuous_iff {J k X : ℕ} {g : Layout} (hX : 1 < X)
    (j : FineCell J k) (i : Fin k) {p : ℕ} (hp : p.Prime) :
    p ∈ primesHalfIn (x X ^ max (fineLo J (j i)) (movingCutoff g X))
      (x X ^ max (fineHi J (j i)) (movingCutoff g X)) ↔
      sr2Z (Y X) g.cutoff ≤ p ∧
        Real.log (p : ℝ) / Real.log (x X) ∈ Set.Ico (fineLo J (j i)) (fineHi J (j i)) := by
  rw [mem_primesHalfIn, and_iff_right hp]
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hx₀ : 0 < x X := zero_lt_one.trans hx
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hy : 1 < x (Y X) := Nat.one_lt_cast.mpr (by unfold Y; omega)
  have hz : (0 : ℝ) < sr2Z (Y X) g.cutoff :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hy) _).trans_le (Nat.le_ceil _)
  have hl (v : ℝ) : x X ^ v ≤ p ↔ v ≤ Real.log (p : ℝ) / Real.log (x X) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx₀ _) hp₀, Real.log_rpow hx₀,
      le_div_iff₀ (Real.log_pos hx)]
  have hh (v : ℝ) : (p : ℝ) < x X ^ v ↔ Real.log (p : ℝ) / Real.log (x X) < v := by
    rw [← not_le, hl, not_le]
  have hc : movingCutoff g X ≤ Real.log (p : ℝ) / Real.log (x X) ↔ sr2Z (Y X) g.cutoff ≤ p := by
    rw [movingCutoff, div_le_div_iff_of_pos_right (Real.log_pos hx), Real.log_le_log_iff hz hp₀, Nat.cast_le]
  rw [hl, hh, max_le_iff, hc]
  change (_ ∧ _ ) ∧ _ ↔ _ ∧ _ ∧ _
  constructor
  · rintro ⟨⟨hlo, hcut⟩, hhi⟩
    have hcut' := hc.mpr hcut
    exact ⟨hcut, hlo, (lt_max_iff.mp hhi).resolve_right (not_lt_of_ge hcut')⟩
  · rintro ⟨hcut, hlo, hhi⟩
    exact ⟨⟨hlo, hcut⟩, hhi.trans_le (le_max_left ..)⟩

theorem fine_atomHalf_interval {d J k X u v : ℕ} (χ : DirichletCharacter ℂ d) {g : Layout}
    (hX : 1 < X) (hk : 2 ≤ k) (huv : u ≤ v) (hv : v ≤ 4 * X) (j : FineCell J k) :
    atomHalf χ (fineContinuous g X j) v - atomHalf χ (fineContinuous g X j) u =
      ∑ n ∈ Ioc u v, (fineAtom g X n j : ℂ) * χ (n : ZMod d) := by
  let e (i : Fin k) := (x X ^ max (fineLo J (j i)) (movingCutoff g X),
    x X ^ max (fineHi J (j i)) (movingCutoff g X))
  have he : fineContinuous g X j = List.ofFn e := by simp [fineContinuous, physicalBox, fineExponents, e, Function.comp_def]
  rw [he, atomHalf_ofFn χ e (T := 4 * X) (Nat.cast_le.mpr hv),
    atomHalf_ofFn χ e (T := 4 * X) (Nat.cast_le.mpr (huv.trans hv)), ← sum_sub_distrib]
  let good (p : Fin k → Fin (4 * X + 1)) := tupleIn e p
  let S (n : ℕ) := (univ : Finset (Fin k → Fin (4 * X + 1))).filter
      fun p => tupleProd p = n ∧ good p
  have hcard (n : ℕ) (hn : n ≤ 4 * X) : (S n).card = fineAtom g X n j := by
    unfold fineAtom
    let F (p : Fin k → Fin (Y X + 1)) : Fin k → Fin (4 * X + 1) := fun i =>
      ⟨(p i).val, (p i).isLt.trans_le (by unfold Y; omega)⟩
    symm
    apply card_bij (fun p _ => F p)
    · intro p hp
      obtain ⟨_, hprod, hc⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_univ _, hprod, ?_⟩
      intro i
      exact (mem_fineContinuous_iff hX j i (hc i).1).mpr (hc i).2
    · intro p _ q _ hEq
      exact funext fun i => Fin.ext (congrArg (fun r : Fin (4 * X + 1) => r.val) (congrFun hEq i))
    · intro q hq
      obtain ⟨_, hprod, hq⟩ := mem_filter.mp hq
      have hpr (i : Fin k) := (mem_primesHalfIn.mp (hq i)).1
      have hbound (i : Fin k) : (q i).val ≤ Y X := by
        have hh := primeTuple_two_mul_le_prod hk hpr i
        rw [hprod] at hh
        unfold Y
        omega
      let p (i : Fin k) : Fin (Y X + 1) := ⟨(q i).val, by have := hbound i; omega⟩
      refine ⟨p, mem_filter.mpr ⟨mem_univ _, hprod, fun i => ⟨hpr i, ?_⟩⟩, rfl⟩
      exact (mem_fineContinuous_iff hX j i (hpr i)).mp (hq i)
  have hsum (n : ℕ) (hn : n ∈ Ioc u v) :
      (fineAtom g X n j : ℂ) * χ (n : ZMod d) =
        ∑ p : Fin k → Fin (4 * X + 1), if tupleProd p = n ∧ good p then χ (n : ZMod d) else 0 := by
    rw [← hcard n ((mem_Ioc.mp hn).2.trans hv), ← sum_filter]
    simp [sum_const, nsmul_eq_mul, S]
  rw [sum_congr rfl hsum, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hg : tupleIn e p
  · simp only [hg, good, and_true, Nat.cast_le]
    rw [sum_ite_eq]
    by_cases hl : u < tupleProd p
    · by_cases hh : tupleProd p ≤ v <;> simp [mem_Ioc, hl, hl.not_ge, hh]
    · simp [mem_Ioc, if_pos ((not_lt.mp hl).trans huv), not_lt.mp hl, hl]
  · simp [hg, good]

private theorem fineContinuous_range {J k X : ℕ} (hJ : 0 < J)
    {g : Layout} (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7)
    (hX : 256 ≤ X) (hlog : 1 ≤ Real.log (x X)) (j : FineCell J k) :
    ∀ e ∈ fineContinuous g X j, max 2 (x X ^ g.cutoff) < e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ x X ^ 2 := by
  have hX' : 1 < X := by omega
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX'
  have hx₀ := zero_lt_one.trans hx
  have hc := movingCutoff_close hX' (by linarith : 0 < g.cutoff)
  have hcut : movingCutoff g X ≤ 2 := by
    have he : (g.cutoff + 1) / Real.log (x X) ≤ g.cutoff + 1 :=
      (div_le_iff₀ (Real.log_pos hx)).mpr (le_mul_of_one_le_right (by linarith) hlog)
    linarith [hc.2]
  have hY : x (Y X) = 2 * x X := by simp [Y, x]
  have hz : x X ^ g.cutoff < (sr2Z (Y X) g.cutoff : ℝ) :=
    (Real.rpow_lt_rpow hx₀.le (by linarith [hY]) (by linarith)).trans_le (Nat.le_ceil _)
  have hz₂ : (2 : ℝ) ≤ x X ^ g.cutoff := by
    have h : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h]
    exact (Real.rpow_le_rpow (by norm_num) (Nat.cast_le.mpr hX) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hx.le ht.le)
  have hcval : x X ^ movingCutoff g X = (sr2Z (Y X) g.cutoff : ℝ) := by
    rw [Real.rpow_def_of_pos hx₀, movingCutoff, mul_comm (Real.log (x X)), div_mul_cancel₀ _ (Real.log_pos hx).ne',
      Real.exp_log ((by norm_num : (0 : ℝ) < 2).trans_le (hz₂.trans hz.le))]
  intro e he
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp he
  have hBounds := fineExponents_bounded hJ (ht.le.trans hc.1) hcut j ab hab
  constructor
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hab
    dsimp only
    rw [max_eq_right hz₂]
    exact hz.trans_le (hcval ▸ Real.rpow_le_rpow_of_exponent_le hx.le (le_max_right ..))
  · exact ⟨Real.rpow_le_rpow_of_exponent_le hx.le hBounds.2.1,
      (Real.rpow_le_rpow_of_exponent_le hx.le hBounds.2.2).trans_eq (Real.rpow_two _)⟩

private def fineDiscrepancy {d J k : ℕ} (χ : DirichletCharacter ℂ d) (g : Layout) (X : ℕ)
    (j : FineCell J k) (n : ℕ) : ℂ :=
  (fineAtom g X n j : ℂ) * χ (n : ZMod d) -
    if χ = 1 then ((cont (fineContinuous g X j) n -
      cont (fineContinuous g X j) (↑(n - 1 : ℕ)) : ℝ) : ℂ) else 0

private theorem fineDiscrepancy_window {d J k X u v : ℕ} (χ : DirichletCharacter ℂ d) {g : Layout}
    (hX : 1 < X) (hk : 2 ≤ k) (huv : u ≤ v) (hv : v ≤ 4 * X) (j : FineCell J k) :
    (∑ n ∈ Ioc u v, fineDiscrepancy χ g X j n) =
      (atomHalf χ (fineContinuous g X j) v - atomHalf χ (fineContinuous g X j) u) -
        (if χ = 1 then ((cont (fineContinuous g X j) v - cont (fineContinuous g X j) u : ℝ) : ℂ) else 0) := by
  simp only [fineDiscrepancy, sum_sub_distrib, ← fine_atomHalf_interval χ hX hk huv hv]
  by_cases hχ : χ = 1
  · simp only [hχ, if_true, ← Complex.ofReal_sum, sum_cont_differences _ huv]
  · simp [hχ]

theorem fine_characterWindows (H : DirichletLZerosOnLine) {J k : ℕ} (hJ : 0 < J)
    (hk : 2 ≤ k) (hk' : k ≤ 7) (s : Slot) {g : Layout} (ht : 1 / 8 < g.cutoff)
    (ht' : g.cutoff < 1 / 7) (j : FineCell J k) :
    CharacterWindows (fineRawWeight s g j) (fineProfile s g j) g.cutoff := by
  obtain ⟨C, K, hC, hB⟩ := prime_box_window_halfOpen H ht ht'
  refine ⟨(2 + 2 * 524288 ^ 2) * C, K, by positivity, max 256 ⌈Real.exp 1⌉₊, by omega, ?_⟩
  intro X hX d h _ hd hh hhX χ
  have h256 : 256 ≤ X := (le_max_left ..).trans hX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hlog : 1 ≤ Real.log (x X) := (Real.le_log_iff_exp_le hx).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hX)))
  let ν : ℝ := if χ = 1 then x X / x X ^ g.cutoff else 0
  have hν : 0 ≤ ν := by dsimp [ν]; split_ifs <;> positivity
  have hwin (m : ℕ) (hm : 1 ≤ m) (hmh : m ≤ h) :
      (∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), fineDiscrepancy χ g X j n‖ ^ 2) ≤
        C * L X ^ K * (x X * m + ν * (m : ℝ) ^ 2) := by
    have h := hB X d m χ (fineContinuous g X j) (by omega) hd hm (hmh.trans hhX)
      (by simpa [fineContinuous, physicalBox, fineExponents] using hk)
      (by simpa [fineContinuous, physicalBox, fineExponents] using hk') (fineContinuous_range hJ ht ht' h256 hlog j)
    refine le_trans (le_of_eq (sum_congr rfl fun u hu => ?_)) (h.trans_eq ?_)
    · rw [fineDiscrepancy_window χ (by omega) hk (by omega) (by have := (mem_Icc.mp hu).2; omega)]
      push_cast
      rfl
    · dsimp [ν]
      split_ifs <;> ring
  have hr := ramp_character_window (by omega) hh hhX (commonCutoff s X) (fineDiscrepancy χ g X j)
    (fun n => (abs_of_nonneg (cutoff_nonneg s X n)).trans_le (cutoff_le_one s X n))
    (fun n => (cutoff_succ_bound s (by omega) n).trans
      (div_le_div_of_nonneg_right (by norm_num) hx.le))
    (fun n hn => by
      obtain ⟨hl, hu⟩ := cutoff_window_support s (by omega : 0 < X) hn
      exact ⟨hl, hu.trans (by unfold Y; omega)⟩) hC.le hν hwin
  have he (n : ℕ) :
      (fineRawWeight s g j X n : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then (fineProfile s g j X n : ℂ) else 0) =
        (↑(Real.log (x X) * commonCutoff s X n) : ℂ) * fineDiscrepancy χ g X j n := by
    by_cases hχ : χ = 1 <;>
      simp only [fineRawWeight, fineProfile, fineUnitMass, fineDiscrepancy, hχ, if_true, if_false,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast] <;> ring
  simp_rw [he]
  refine hr.trans_eq ?_
  dsimp [ν]
  split_ifs <;> ring

private def fineTuples {J k : ℕ} (g : Layout) (X n : ℕ) (j : FineCell J k) : Finset (Fin k → Fin (Y X + 1)) :=
  univ.filter fun p =>
    tupleProd p = n ∧ ∀ i, (p i).val.Prime ∧ sr2Z (Y X) g.cutoff ≤ (p i).val ∧
      Real.log ((p i).val : ℝ) / Real.log (x X) ∈ Set.Ico (fineLo J (j i)) (fineHi J (j i))

private theorem fineTuples_perm {J k X n : ℕ} {g : Layout} {j : FineCell J k}
    {p : Fin k → Fin (Y X + 1)} (hp : p ∈ fineTuples g X n j) :
    (List.ofFn fun i => (p i).val).Perm n.primeFactorsList := by
  refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact (mem_filter.mp hp).2.1) ?_
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact ((mem_filter.mp hp).2.2 i).1

theorem fineAtom_bound {J k : ℕ} (g : Layout) (X n : ℕ) (j : FineCell J k) :
    fineAtom g X n j ≤ k.factorial := by
  let S := fineTuples g X n j
  change S.card ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hlen := (fineTuples_perm hp).length_eq.symm.trans List.length_ofFn
    have hLe : S.card ≤ n.primeFactorsList.permutations.toFinset.card := by
      apply card_le_card_of_injOn (fun p : Fin k → Fin (Y X + 1) => List.ofFn fun i => (p i).val)
      · intro q hq
        exact List.mem_toFinset.mpr (List.mem_permutations.mpr (fineTuples_perm hq))
      · intro p _ q _ he
        exact funext fun i => Fin.ext (congrFun (List.ofFn_injective he) i)
    exact hLe.trans ((List.toFinset_card_le _).trans_eq (by rw [List.length_permutations, hlen]))
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
    exact Nat.zero_le _

theorem fineRawWeight_bound {J k : ℕ} (hk' : k ≤ 7) (s : Slot) (g : Layout) (j : FineCell J k)
    {X : ℕ} (hX : 1 ≤ X) (n : ℕ) : |fineRawWeight s g j X n| ≤ 5040 * L X := by
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg _
  have ha : (fineAtom g X n j : ℝ) ≤ 5040 := by
    have hb := (fineAtom_bound g X n j).trans (Nat.factorial_le hk')
    exact_mod_cast hb
  rw [fineRawWeight, abs_of_nonneg (by positivity [cutoff_nonneg s X n])]
  calc
    _ ≤ (Real.log (x X) * 1) * 5040 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (cutoff_le_one s X n) hlog) ha (Nat.cast_nonneg _) (by positivity)
    _ ≤ 5040 * L X := by linarith [SieveRangeGap.log_X_le_L hX]

theorem fineRawWeight_rough {J k : ℕ} (s : Slot) {g : Layout} (ht : 0 ≤ g.cutoff) (j : FineCell J k)
    {X n : ℕ} (hX : 0 < X) (hn : fineRawWeight s g j X n ≠ 0) :
    0 < n ∧ n ≤ Y X ∧ ∀ p : ℕ, p.Prime → p ∣ n → x X ^ g.cutoff ≤ (p : ℝ) := by
  have hw : commonCutoff s X n ≠ 0 := by
    intro h
    exact hn (by simp [fineRawWeight, h])
  obtain ⟨hlo, hhi⟩ := cutoff_window_support s hX hw
  have hn₀ : 0 < n := (Nat.zero_le _).trans_lt hlo
  have hn₁ : n ≤ Y X := hhi.trans (by unfold Y; omega)
  refine ⟨hn₀, hn₁, fun p hp hpn => ?_⟩
  have hAtom : 0 < fineAtom g X n j := by
    by_contra! hz
    have he := Nat.eq_zero_of_le_zero hz
    exact hn (by simp [fineRawWeight, he])
  change 0 < (fineTuples g X n j).card at hAtom
  obtain ⟨u, hu⟩ := card_pos.mp hAtom
  have hpFac := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn₀.ne'⟩
  have hpu := (fineTuples_perm hu).mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hpFac)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpu
  have hXY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
  exact (Real.rpow_le_rpow (Nat.cast_nonneg X) hXY ht).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((mem_filter.mp hu).2.2 i).2.1))

theorem fine_stepVariance (H : DirichletLZerosOnLine) {J k : ℕ} (hJ : 0 < J)
    (hk : 2 ≤ k) (hk' : k ≤ 7) (s : Slot) {g : Layout} (ht : 1 / 8 < g.cutoff)
    (ht' : g.cutoff < 1 / 7) (j : FineCell J k) :
    StepVariance (DS5Plan.step (fineWeight s g j) (fineProfile s g j)) g.cutoff := by
  have hRough (X : ℕ) (hX : 3 ≤ X) (n : ℕ) (hn : fineRawWeight s g j X n ≠ 0) :=
    fineRawWeight_rough s (by linarith : 0 ≤ g.cutoff) j (by omega) hn
  have hAtom (X : ℕ) (hX : 3 ≤ X) (n : ℕ) := fineRawWeight_bound hk' s g j (by omega : 1 ≤ X) n
  have hV := stepVariance_of_common_windows (B := 5040) (by norm_num) (by linarith : g.cutoff ≤ 1)
    (fine_characterWindows H hJ hk hk' s ht ht' j) (fineProfile_regular hJ hk hk' s ht ht' j)
    ⟨3, le_rfl, fun X hX => ⟨hAtom X hX, hRough X hX, fun n hn => ?_⟩⟩
  · exact squarefree_stepVariance (B := 5040) (by norm_num)
      ⟨3, le_rfl, fun X hX => ⟨fun n _ => hAtom X hX n, fun n _ hn => (hRough X hX n hn).2.2⟩⟩ hV
  · have hz : commonCutoff s X n = 0 := by
      by_contra h
      obtain ⟨hl, hh⟩ := cutoff_window_support s (by omega : 0 < X) h
      exact hn (mem_Icc.mpr ⟨by omega, hh.trans (by unfold Y; omega)⟩)
    simp [fineProfile, hz]

end

end Goldbach.DS6
