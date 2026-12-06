import Goldbach.ProgressionAuxResidues
import Goldbach.ProgressionAuxReduction

namespace Goldbach.Progression

open Finset
open scoped Classical

private lemma sum_units_filter {m : ℕ} [NeZero m] {M : Type*}
    [AddCommMonoid M] (f : ZMod m → M) :
    ∑ u : (ZMod m)ˣ, f u = ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, f z := by
  refine sum_bij (fun (u : (ZMod m)ˣ) _ => (u : ZMod m)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ u.val, u.isUnit⟩
  · intro _ _ _ _ e
    exact Units.ext e
  · intro z hz
    obtain ⟨u, rfl⟩ := (mem_filter.mp hz).2
    exact ⟨u, mem_univ u, rfl⟩
  · intros
    rfl

private lemma sum_char_units {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∑ z : (ZMod m)ˣ, χ z = if χ = 1 then (m.totient : ℂ) else 0 := by
  rw [sum_units_filter (fun z : ZMod m => χ z)]
  have h : ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, χ z = ∑ z : ZMod m, χ z := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun z _ => by
      by_cases hz : IsUnit z
      · simp [hz]
      · simp [hz, MulChar.map_nonunit χ hz]
  rw [h]
  split_ifs with hc
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one hc

lemma residue_error_parseval {m : ℕ} [NeZero m] (W : Finset ℕ) (h : ℕ) :
    (m.totient : ℝ) * ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, (residueError m W h z) ^ 2 =
      ∑ χ : DirichletCharacter ℂ m,
        ‖(∑ n ∈ W, vM n * χ (n : ZMod m)) - (if χ = 1 then (h : ℂ) else 0)‖ ^ 2 := by
  let F := fun z => (residueError m W h z : ℂ)
  have hP := sum_norm_sq_gcoef F
  have hreal (z : (ZMod m)ˣ) : ‖F (z : ZMod m)‖ ^ 2 = (residueError m W h z) ^ 2 := by
    simp [F, Complex.norm_real, sq_abs]
  rw [sum_congr rfl (fun z _ => hreal z), sum_units_filter (fun z => (residueError m W h z) ^ 2)] at hP
  rw [← hP]
  refine sum_congr rfl fun χ _ => ?_
  have hχ : (starRingEnd ℂ) (gcoef F χ) =
      (∑ n ∈ W, vM n * χ (n : ZMod m)) - (if χ = 1 then (h : ℂ) else 0) := by
    rw [conj_gcoef]
    have hterm (z : (ZMod m)ˣ) :
        χ z * (starRingEnd ℂ) (F z) =
          χ z * (residueMass m W z : ℂ) -
            χ z * ((h : ℂ) / (m.totient : ℂ)) := by
      simp [F, residueError, z.isUnit, Complex.ofReal_sub, Complex.ofReal_div, mul_sub]
    rw [sum_congr rfl (fun z _ => hterm z), sum_sub_distrib, ← sum_mul, sum_char_units]
    congr 1
    · have hfull : ∑ z : (ZMod m)ˣ, χ z * (residueMass m W z : ℂ) =
          ∑ z : ZMod m, χ z * (residueMass m W z : ℂ) := by
        rw [sum_units_filter (fun z => χ z * (residueMass m W z : ℂ)), sum_filter]
        exact sum_congr rfl fun z _ => by
          by_cases hz : IsUnit z
          · simp [hz]
          · simp [hz, MulChar.map_nonunit χ hz]
      rw [hfull, ← sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod m))
        (t := univ) (fun n _ => mem_univ (n : ZMod m))]
      refine sum_congr rfl fun z _ => ?_
      unfold residueMass
      rw [Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [(mem_filter.mp hn).2, mul_comm, vM]
    · split_ifs
      · have ht : (m.totient : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
        field_simp
      · simp
  rw [← hχ, Complex.norm_conj]

private lemma nonunit_mass_bound {m X s h : ℕ} [NeZero m]
    (hX : 3 ≤ X) (hm : m ≤ X) (hs : s ≤ 3 * X) (hh : h ≤ X) :
    ∑ z ∈ (univ : Finset (ZMod m)).filter (fun z => ¬ IsUnit z),
      (residueError m (Ioc s (s + h)) h z) ^ 2 ≤ 16 * Real.log (2 * (X : ℝ)) ^ 4 := by
  let W := Ioc s (s + h)
  let U := (univ : Finset (ZMod m)).filter (fun z => ¬ IsUnit z)
  let L := Real.log (2 * (X : ℝ))
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hsum :
      ∑ z ∈ U, residueMass m W z = ∑ n ∈ W.filter (fun n => ¬ n.Coprime m),
        ArithmeticFunction.vonMangoldt n := by
    unfold residueMass
    rw [sum_fiberwise_eq_sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp [U, ZMod.isUnit_iff_coprime]
  have hmass : ∑ z ∈ U, residueMass m W z ≤ 4 * L ^ 2 := by
    rw [hsum]
    have hsubset : W.filter (fun n => ¬ n.Coprime m) ⊆
        (Icc 1 (4 * X)).filter (fun n => ¬ n.Coprime m) := by
      intro n hn
      obtain ⟨hw, hn'⟩ := mem_filter.mp hn
      obtain ⟨ha, hb⟩ := mem_Ioc.mp hw
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hn'⟩
    have hbound := vonMangoldt_noncoprime_le m (4 * X) (NeZero.pos m)
    have hlogm : Real.log (m : ℝ) ≤ L := Real.log_le_log
      (Nat.cast_pos.mpr (NeZero.pos m)) (by exact_mod_cast (show m ≤ 2 * X by omega))
    have hlog4 : Real.log (4 * (X : ℝ)) ≤ 2 * L := by
      have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (show 2 ≤ 2 * X by omega))
      rw [show 4 * (X : ℝ) = 2 * (2 * (X : ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hlognat := natLog_two_mul_log_two_le (4 * X) (by omega)
    have hlogtwo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlognat' : (Nat.log 2 (4 * X) : ℝ) ≤ 4 * L := by
      have hm := mul_le_mul_of_nonneg_left hlogtwo (Nat.cast_nonneg (Nat.log 2 (4 * X)))
      push_cast at hlognat
      linarith
    calc
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ _ := hbound
      _ ≤ (4 * L) * L := mul_le_mul hlognat' hlogm (Real.log_natCast_nonneg _) (by positivity)
      _ = _ := by ring
  change ∑ z ∈ U, (residueError m W h z) ^ 2 ≤ _
  have herr (z : ZMod m) (hz : z ∈ U) : residueError m W h z = residueMass m W z := by
    have hz' := (mem_filter.mp hz).2
    simp [residueError, hz']
  rw [sum_congr rfl (fun z hz => congrArg (fun r : ℝ => r ^ 2) (herr z hz))]
  calc
    _ ≤ (∑ z ∈ U, residueMass m W z) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun z _ =>
      sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (4 * L ^ 2) ^ 2 := pow_le_pow_left₀
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) hmass _
    _ = _ := by ring

/-- The moving-window estimate expressed as a mean-square bound over all residue classes. -/
theorem residue_variance_of (hV : MovingWindowBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X m h : ℕ) [NeZero m],
    3 ≤ X → m ≤ X → h ≤ X →
    ∑ s ∈ Icc (X / 8) (3 * X), ∑ z : ZMod m, (residueError m (Ioc s (s + h)) h z) ^ 2 ≤
      C * (X : ℝ) * h * Real.log (2 * (X : ℝ)) ^ B := by
  obtain ⟨C, B, hC, hV⟩ := hV
  refine ⟨C + 64, B + 4, by positivity, ?_⟩
  intro X m h hm0 hX hm hh
  rcases Nat.eq_zero_or_pos h with rfl | hh0
  · simp [residueError, residueMass]
  let S := Icc (X / 8) (3 * X)
  let L := Real.log (2 * (X : ℝ))
  let U := (univ : Finset (ZMod m)).filter IsUnit
  let V := (univ : Finset (ZMod m)).filter (fun z => ¬ IsUnit z)
  let E := fun s z => (residueError m (Ioc s (s + h)) h z) ^ 2
  have hL : 1 ≤ L := log_scale_ge_one hX
  have htot : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  have hcharcard : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hunit : ∑ s ∈ S, ∑ z ∈ U, E s z ≤ C * (X : ℝ) * h * L ^ B := by
    apply le_of_mul_le_mul_left _ htot
    rw [mul_sum]
    simp_rw [E, U, residue_error_parseval]
    rw [sum_comm]
    have hm' : m ≤ 4 * X ^ 2 := hm.trans (by nlinarith)
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ m, C * (X : ℝ) * h * L ^ B := by
        exact sum_le_sum fun χ _ => hV X m h χ hX hm' hh0 hh
      _ = _ := by rw [sum_const, card_univ, hcharcard, nsmul_eq_mul]
  have hnon : ∑ s ∈ S, ∑ z ∈ V, E s z ≤ 64 * (X : ℝ) * L ^ 4 := by
    have hcard : S.card ≤ 4 * X := by
      dsimp [S]
      rw [Nat.card_Icc]
      omega
    calc
      _ ≤ ∑ _s ∈ S, 16 * L ^ 4 := sum_le_sum fun s hs =>
        nonunit_mass_bound hX hm (mem_Icc.mp hs).2 hh
      _ ≤ ((4 * X : ℕ) : ℝ) * (16 * L ^ 4) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = _ := by push_cast; ring
  have hs : ∀ s, ∑ z : ZMod m, E s z = (∑ z ∈ U, E s z) + ∑ z ∈ V, E s z :=
    fun s => (sum_filter_add_sum_filter_not _ _ (E s)).symm
  change ∑ s ∈ S, ∑ z : ZMod m, E s z ≤ _
  simp_rw [hs]
  rw [sum_add_distrib]
  have hpowB : L ^ B ≤ L ^ (B + 4) := pow_le_pow_right₀ hL (by omega)
  have hpow4 : L ^ 4 ≤ L ^ (B + 4) := pow_le_pow_right₀ hL (by omega)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh0
  have hu := mul_le_mul_of_nonneg_left hpowB
    (by positivity : 0 ≤ C * (X : ℝ) * h)
  have hn := mul_le_mul_of_nonneg_left hpow4
    (by positivity : 0 ≤ 64 * (X : ℝ))
  have hh' : 64 * (X : ℝ) * L ^ (B + 4) ≤ 64 * X * h * L ^ (B + 4) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_right (by positivity) hh1
  exact (add_le_add (hunit.trans hu) (hnon.trans (hn.trans hh'))).trans_eq (by
    change _ = (C + 64) * (X : ℝ) * h * L ^ (B + 4)
    ring)

lemma rational_prefix_bound {X d q a u : ℕ} (S : Finset ℕ) (hd : 0 < d) (hq : 0 < q)
    (hS : S ⊆ Icc (X / 8) (3 * X)) :
    ∑ i ∈ S ×ˢ range d,
      ‖rowSum (fun t => vM (point i.1 d i.2 t)) u ((a : ℝ) / q) -
        (u : ℂ) * rationalMain d q a (i.1 + 1 + i.2)‖ ^ 2 ≤
      (q : ℝ) * ∑ s ∈ Icc (X / 8) (3 * X),
        letI : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
        ∑ z : ZMod (d * q), (residueError (d * q) (Ioc s (s + d * u)) (d * u) z) ^ 2 := by
  let : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
  rw [sum_product, mul_sum]
  refine (sum_le_sum (s := S) (fun s _ => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg hS (fun s _ _ => by positivity))
  ·
    rw [← sum_residue_rows s d q hd hq, mul_sum]
    refine sum_le_sum fun b hb => ?_
    rw [rational_prefix_identity hd hq (mem_range.mp hb)]
    refine (norm_sum_mul_sq_le (range q)
      (fun r => (residueError (d * q) (Ioc s (s + d * u)) (d * u)
        (point s d b r : ZMod (d * q)) : ℂ)) _).trans_eq ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_e, one_pow, sum_const,
      card_range, nsmul_eq_mul, mul_one, mul_comm]

end Goldbach.Progression
