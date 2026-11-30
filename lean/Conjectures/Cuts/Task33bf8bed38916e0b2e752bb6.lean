import Mathlib
import Conjectures.Goldbach.B13InnerLowFarDiagonalAndEdgesSaving

open Finset

private theorem typeII_sum_inverse_square_tail (Q W : ℕ) (hW : 0 < W) :
    (∑ s ∈ Ioc W Q, (1 : ℝ) / (s : ℝ) ^ (2 : ℕ)) ≤ 1 / (W : ℝ) := by
  by_cases hWQ : W ≤ Q
  · have telescope :
        (∑ s ∈ Ioc W Q, ((1 : ℝ) / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ))) =
          1 / (W : ℝ) - 1 / (Q : ℝ) := by
      induction Q, hWQ using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        have hInsert : Ioc W (N + 1) = insert (N + 1) (Ioc W N) := by
          ext s
          simp only [mem_Ioc, mem_insert]
          omega
        rw [hInsert, sum_insert (by simp), Nat.add_sub_cancel, ih]
        ring
    calc
      _ ≤ ∑ s ∈ Ioc W Q, ((1 : ℝ) / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) := by
        apply sum_le_sum
        intro s hs
        have hWlt := (mem_Ioc.mp hs).1
        have hs0 : 0 < (s : ℝ) := by exact_mod_cast hW.trans hWlt
        have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
        rw [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
        have hsSub : 0 < (s : ℝ) - 1 := by linarith
        calc
          _ ≤ 1 / ((s : ℝ) * ((s : ℝ) - 1)) := by
            apply one_div_le_one_div_of_le (mul_pos hs0 hsSub)
            nlinarith
          _ = _ := by
            field_simp [hs0.ne', hsSub.ne']
            ring
      _ = 1 / (W : ℝ) - 1 / (Q : ℝ) := telescope
      _ ≤ 1 / (W : ℝ) := sub_le_self _ (by positivity)
  · have hEmpty : Ioc W Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      have := mem_Ioc.mp hs
      omega
    rw [hEmpty, sum_empty]
    positivity

private theorem typeII_largeSquare_card (Q W : ℕ) (hW : 0 < W) :
    (((Ioc 0 Q).filter (fun q => ∃ s ∈ Ioc W Q, s ^ (2 : ℕ) ∣ q)).card : ℝ) ≤
      (Q : ℝ) / (W : ℝ) := by
  let divisible (s : ℕ) := (Ioc 0 Q).filter (fun q => s ^ (2 : ℕ) ∣ q)
  let tail := (Ioc 0 Q).filter (fun q => ∃ s ∈ Ioc W Q, s ^ (2 : ℕ) ∣ q)
  have cover : tail ⊆ (Ioc W Q).biUnion divisible := by
    intro q hq
    obtain ⟨hqIoc, s, hs, hdiv⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨hqIoc, hdiv⟩⟩
  have card_divisible (s : ℕ) : (divisible s).card = Q / s ^ (2 : ℕ) := by
    have hfilter : divisible s = (range (Q + 1)).filter
        (fun q => q ≠ 0 ∧ s ^ (2 : ℕ) ∣ q) := by
      ext q
      simp [divisible, Nat.pos_iff_ne_zero, and_assoc, and_left_comm, and_comm]
    rw [hfilter, Nat.card_multiples']
  have count : tail.card ≤ ∑ s ∈ Ioc W Q, Q / s ^ (2 : ℕ) := by
    calc
      _ ≤ ((Ioc W Q).biUnion divisible).card := card_le_card cover
      _ ≤ ∑ s ∈ Ioc W Q, (divisible s).card := card_biUnion_le
      _ = _ := sum_congr rfl (fun s _ => card_divisible s)
  calc
    (tail.card : ℝ) ≤ ∑ s ∈ Ioc W Q, ((Q / s ^ (2 : ℕ) : ℕ) : ℝ) := by exact_mod_cast count
    _ ≤ ∑ s ∈ Ioc W Q, (Q : ℝ) * (1 / (s : ℝ) ^ (2 : ℕ)) := by
      apply sum_le_sum
      intro s _
      simpa only [Nat.cast_pow, div_eq_mul_inv, one_mul] using
        (Nat.cast_div_le : ((Q / s ^ (2 : ℕ) : ℕ) : ℝ) ≤ (Q : ℝ) / ((s ^ (2 : ℕ) : ℕ) : ℝ))
    _ = (Q : ℝ) * (∑ s ∈ Ioc W Q, (1 : ℝ) / (s : ℝ) ^ (2 : ℕ)) := by rw [mul_sum]
    _ ≤ (Q : ℝ) * (1 / (W : ℝ)) :=
      mul_le_mul_of_nonneg_left (typeII_sum_inverse_square_tail Q W hW) (Nat.cast_nonneg Q)
    _ = _ := by ring

open Finset ArithmeticFunction Filter Asymptotics

private theorem typeII_long_weight_bound (T V n : ℕ) (hn : 0 < n) :
    let cut (H : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun j => if j ≤ H then f j else 0, (ite_eq_left (Nat.zero_le H)).trans f.map_zero⟩
    let m : ArithmeticFunction ℝ := moebius
    let f := (m - cut T m) * ((vonMangoldt - cut V vonMangoldt) * (zeta : ArithmeticFunction ℝ))
    |f n| ≤ (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
  intro cut m f
  have cut_apply (H : ℕ) (g : ArithmeticFunction ℝ) (j : ℕ) :
      cut H g j = if j ≤ H then g j else 0 := rfl
  have mu_bound (j : ℕ) : |(m - cut T m) j| ≤ 1 := by
    rw [sub_apply, cut_apply]
    split_ifs
    · simp
    · simp only [sub_zero]
      change |(↑(moebius j) : ℝ)| ≤ 1
      exact_mod_cast (abs_moebius_le_one (n := j))
  let L : ArithmeticFunction ℝ := vonMangoldt - cut V vonMangoldt
  let B := L * (zeta : ArithmeticFunction ℝ)
  have mangoldt_bounds (j : ℕ) : 0 ≤ L j ∧ L j ≤ vonMangoldt j := by
    simp only [L, sub_apply, cut_apply]
    split_ifs
    · simp [vonMangoldt_nonneg]
    · simp [vonMangoldt_nonneg]
  have B_bounds (j : ℕ) : 0 ≤ B j ∧ B j ≤ Real.log (j : ℝ) := by
    rw [show B j = (L * (zeta : ArithmeticFunction ℝ)) j by rfl, coe_mul_zeta_apply]
    constructor
    · exact sum_nonneg fun d _ => (mangoldt_bounds d).1
    · rw [← vonMangoldt_sum]
      exact sum_le_sum fun d _ => (mangoldt_bounds d).2
  change |((m - cut T m) * B) n| ≤ _
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d e => (m - cut T m) d * B e)]
  calc
    _ ≤ ∑ d ∈ n.divisors, |(m - cut T m) d * B (n / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, Real.log (n : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hnd : n / d ∣ n := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hpos : 0 < n / d := Nat.pos_of_dvd_of_pos hnd hn
      have hlog : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos)
          (by exact_mod_cast (Nat.le_of_dvd hn hnd))
      rw [abs_mul, abs_of_nonneg (B_bounds (n / d)).1]
      calc
        _ ≤ 1 * B (n / d) := mul_le_mul_of_nonneg_right (mu_bound d) (B_bounds (n / d)).1
        _ = B (n / d) := one_mul _
        _ ≤ _ := (B_bounds (n / d)).2.trans hlog
    _ = _ := by rw [sum_const, nsmul_eq_mul]


private theorem typeII_centered_for_bounded (X q a : ℕ) (hq : 0 < q)
    (w : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ n ∈ Ioc 0 X, |w n| ≤ M) :
    |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n a), w n) -
      (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), w n) / (q.totient : ℝ)| ≤
        4 * M * ((X : ℝ) / (q : ℝ) + 1) := by
  let residue := (Ioc 0 X).filter (fun n => Nat.ModEq q n a)
  let units := (Ioc 0 X).filter (fun n => n.Coprime q)
  let K := (X + 1) / q + 1
  have class_card : residue.card ≤ K := by
    let cover := (range (X + 1)).filter (fun n => Nat.ModEq q n a)
    have sub_cover : residue ⊆ cover := by
      intro n hn
      obtain ⟨hinterval, hclasses⟩ := mem_filter.mp hn
      exact mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hinterval).2), hclasses⟩
    refine (card_le_card sub_cover).trans ?_
    rw [show cover = _ from rfl, ← Nat.count_eq_card_filter_range,
      Nat.count_modEq_card (X + 1) hq a]
    dsimp only [K]
    split_ifs <;> omega
  have unit_card : units.card ≤ q.totient * K := by
    have shift_interval : Ioc 0 X = Ico 1 (1 + X) := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    have first : units.card ≤ q.totient * (X / q + 1) := by
      simpa only [units, shift_interval, Nat.coprime_comm] using
        (Nat.Ico_filter_coprime_le (a := q) 1 X hq.ne')
    refine first.trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_succ X)) 1
  have mass (s : Finset ℕ) (hs : s ⊆ Ioc 0 X) (N : ℕ) (hcard : s.card ≤ N) :
      |∑ n ∈ s, w n| ≤ (N : ℝ) * M := by
    calc
      _ ≤ ∑ n ∈ s, |w n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ s, M := sum_le_sum fun n hn => hw n (hs hn)
      _ = (s.card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
  have hr := mass residue (filter_subset _ _) K class_card
  have hp := mass units (filter_subset _ _) (q.totient * K) unit_card
  have hphi : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hu : |(∑ n ∈ units, w n) / (q.totient : ℝ)| ≤ (K : ℝ) * M := by
    rw [abs_div, abs_of_pos hphi]
    apply (div_le_iff₀ hphi).mpr
    calc
      _ ≤ ((q.totient * K : ℕ) : ℝ) * M := hp
      _ = _ := by push_cast; ring
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hdiv : ((X : ℝ) + 1) / (q : ℝ) ≤ (X : ℝ) / (q : ℝ) + 1 := by
    rw [add_div]
    exact add_le_add (le_refl _) ((div_le_one hqR).2 hq1)
  have hK : (K : ℝ) ≤ 2 * ((X : ℝ) / (q : ℝ) + 1) := by
    dsimp only [K]
    rw [Nat.cast_add, Nat.cast_one]
    have h := (Nat.cast_div_le (m := X + 1) (n := q) (α := ℝ))
    rw [Nat.cast_add, Nat.cast_one] at h
    have hdiv₀ : 0 ≤ (X : ℝ) / (q : ℝ) := by positivity
    linarith [h.trans hdiv]
  change |(∑ n ∈ residue, w n) - (∑ n ∈ units, w n) / (q.totient : ℝ)| ≤ _
  calc
    _ ≤ |∑ n ∈ residue, w n| + |(∑ n ∈ units, w n) / (q.totient : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∑ n ∈ residue, w n) (-((∑ n ∈ units, w n) / (q.totient : ℝ)))
    _ ≤ (K : ℝ) * M + (K : ℝ) * M := add_le_add hr hu
    _ ≤ (2 * ((X : ℝ) / (q : ℝ) + 1)) * M +
        (2 * ((X : ℝ) / (q : ℝ) + 1)) * M := by
      exact add_le_add (mul_le_mul_of_nonneg_right hK hM) (mul_le_mul_of_nonneg_right hK hM)
    _ = _ := by ring

private theorem typeII_long_centered_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (X q a T V : ℕ), 0 < q →
    let cut (H : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun j => if j ≤ H then f j else 0, (ite_eq_left (Nat.zero_le H)).trans f.map_zero⟩
    let m : ArithmeticFunction ℝ := moebius
    let f := (m - cut T m) * ((vonMangoldt - cut V vonMangoldt) * (zeta : ArithmeticFunction ℝ))
    |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n a), f n) -
      (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)| ≤
      C * (X : ℝ) ^ (1 / 64 : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (q : ℝ) + 1) := by
  obtain ⟨C, hC, hpower⟩ := B13InnerLowFarDiagonalAndEdgesSavingProof.GoldbachTypeII13.DyadicMixedB4DivisorGrowth.divisorPower 64 (by decide)
  let alpha : ℝ := 1 / 64
  have hAlpha : 0 ≤ alpha := by dsimp [alpha]; positivity
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hCpow : 1 ≤ C ^ alpha := Real.one_le_rpow hC hAlpha
  refine ⟨4 * C ^ alpha, by linarith, ?_⟩
  intro X q a T V hq cut m f
  let M := C ^ alpha * (X : ℝ) ^ alpha * Real.log (X : ℝ)
  have hM : 0 ≤ M := by
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hC₀ _) (Real.rpow_nonneg (Nat.cast_nonneg X) _))
      (Real.log_natCast_nonneg _)
  have hf (n : ℕ) (hn : n ∈ Ioc 0 X) : |f n| ≤ M := by
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
    have hD : (n.divisors.card : ℝ) ≤ C ^ alpha * (X : ℝ) ^ alpha := by
      have hN := (hpower n hn0).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hnX : (n : ℝ) ≤ X) hC₀)
      have hP := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n.divisors.card) _) hN hAlpha
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n.divisors.card),
        Real.mul_rpow hC₀ (Nat.cast_nonneg X)] at hP
      norm_num [alpha] at hP
      exact hP
    calc
      _ ≤ (n.divisors.card : ℝ) * Real.log (n : ℝ) := typeII_long_weight_bound T V n hn0
      _ ≤ M := mul_le_mul hD (Real.log_le_log
          (by exact_mod_cast hn0) (by exact_mod_cast hnX))
        (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg hC₀ _)
          (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  calc
    _ ≤ 4 * M * ((X : ℝ) / (q : ℝ) + 1) := typeII_centered_for_bounded X q a hq f M hM hf
    _ = _ := by dsimp only [M, alpha]; ring

open Filter
open scoped Topology

private theorem typeII_squareEnvelope (A B C : ℝ) (hB : 0 < B) (hC : 0 < C) :
    ∃ N : ℕ, ∀ X ≥ N,
      let x : ℝ := X
      let L := Real.log x
      let hi := ⌊x ^ (1 / 2 : ℝ)⌋₊
      let W := ⌊x ^ (1 / 32 : ℝ)⌋₊
      1 ≤ x ∧ 1 ≤ L ∧ 0 < W ∧
        (hi : ℝ) / (W : ℝ) *
          (C * x ^ (1 / 64 : ℝ) * L * (x ^ (1 / 2 : ℝ) * L ^ B + 1)) ≤ 4 * C * x / L ^ A := by
  have small : ∀ᶠ x : ℝ in atTop, Real.log x ^ ((B + 1) + A) ≤ x ^ (1 / 64 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop ((B + 1) + A)
      (by norm_num : (0 : ℝ) < 1 / 64)).bound (by norm_num : (0 : ℝ) < 1),
      eventually_ge_atTop (1 : ℝ)] with x h hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using h
  have two_large : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (1 / 32 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).eventually (eventually_ge_atTop 2)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (small.and two_large)
  refine ⟨max 1 ⌈max Y (Real.exp 1)⌉₊, ?_⟩
  intro X hX x L hi W
  have hx1 : 1 ≤ x := by
    change 1 ≤ (X : ℝ)
    exact_mod_cast (le_max_left 1 ⌈max Y (Real.exp 1)⌉₊).trans hX
  have hx : 0 < x := by linarith
  have hmax : max Y (Real.exp 1) ≤ x := by
    change max Y (Real.exp 1) ≤ (X : ℝ)
    apply (Nat.le_ceil _).trans
    exact_mod_cast (le_max_right 1 ⌈max Y (Real.exp 1)⌉₊).trans hX
  have hL1 : 1 ≤ L := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hmax)
  have hL : 0 < L := by linarith
  obtain ⟨hlogPower, htwo⟩ := hY x ((le_max_left _ _).trans hmax)
  let p := x ^ (1 / 2 : ℝ)
  let s := x ^ (1 / 32 : ℝ)
  let g := x ^ (1 / 64 : ℝ)
  have hf : s < (W : ℝ) + 1 := Nat.lt_floor_add_one s
  have hfloor : s / 2 ≤ (W : ℝ) := by linarith
  have hwreal : 0 < (W : ℝ) := by linarith
  have hhi : (hi : ℝ) ≤ p := Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hiDiv : (hi : ℝ) / (W : ℝ) ≤ p * (2 / s) := by
    calc
      _ ≤ p / (W : ℝ) := div_le_div_of_nonneg_right hhi hwreal.le
      _ = p * (1 / (W : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hwreal (by positivity : 0 < s)).mpr
        (by linarith)) (by positivity)
  have hp1 : 1 ≤ p := Real.one_le_rpow hx1 (by norm_num)
  have hlpow1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
  have hplus : p * L ^ B + 1 ≤ p * L ^ B + p * L ^ B := by
    linarith [one_le_mul_of_one_le_of_one_le hp1 hlpow1]
  have hprod : p * p * g / s = x ^ (63 / 64 : ℝ) := by
    dsimp only [p, g, s]
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_sub hx]
    norm_num
  refine ⟨hx1, hL1, by exact_mod_cast hwreal, ?_⟩
  change (hi : ℝ) / (W : ℝ) * (C * g * L * (p * L ^ B + 1)) ≤ _
  have big : x ^ (63 / 64 : ℝ) * L ^ (B + 1) ≤ x / L ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
    calc
      _ = x ^ (63 / 64 : ℝ) * L ^ ((B + 1) + A) := by rw [Real.rpow_add hL (B + 1) A]; ring
      _ ≤ x ^ (63 / 64 : ℝ) * x ^ (1 / 64 : ℝ) :=
        mul_le_mul_of_nonneg_left hlogPower (by positivity)
      _ = x := by rw [← Real.rpow_add hx]; norm_num
  calc
    _ ≤ (p * (2 / s)) * (C * g * L * (p * L ^ B + p * L ^ B)) := by
      exact mul_le_mul hiDiv (mul_le_mul_of_nonneg_left hplus (by positivity))
        (by positivity) (by positivity)
    _ = (4 * C) * ((p * p * g / s) * (L ^ B * L)) := by ring
    _ = (4 * C) * (x ^ (63 / 64 : ℝ) * L ^ (B + 1)) := by
      rw [hprod, Real.rpow_add_one (ne_of_gt hL)]
    _ ≤ (4 * C) * (x / L ^ A) := mul_le_mul_of_nonneg_left big (by positivity)
    _ = _ := by ring

private theorem typeII_square_collar_ratio (X q : ℕ) (B : ℝ)
    (hx : 0 < (X : ℝ)) (hL : 0 < Real.log (X : ℝ))
    (hq : ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ < q) :
    (X : ℝ) / q ≤ (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) ^ B := by
  let p := (X : ℝ) ^ (1 / 2 : ℝ)
  let L := Real.log (X : ℝ)
  have ht : p / L ^ B < (q : ℝ) := (Nat.lt_floor_add_one _).trans_le (by
    exact_mod_cast Nat.succ_le_of_lt hq)
  have hqp : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hq
  have hlow : p ≤ (q : ℝ) * L ^ B := (div_lt_iff₀ (Real.rpow_pos_of_pos hL _)).mp ht |>.le
  have hp : p * p = (X : ℝ) := by dsimp only [p]; rw [← Real.rpow_add hx]; norm_num
  change (X : ℝ) / q ≤ p * L ^ B
  apply (div_le_iff₀ hqp).mpr
  calc
    _ = p * p := hp.symm
    _ ≤ p * ((q : ℝ) * L ^ B) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 700000 in
private theorem typeII_square_completed (A B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let hi := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
      let W := ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊
      let T := ⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ hi).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let S := Q.filter (fun q => ∃ d ∈ Ioc W hi, d ^ (2 : ℕ) ∣ q)
      let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let f := (m - cut T m) * ((vonMangoldt - cut W vonMangoldt) * (zeta : ArithmeticFunction ℝ))
      ∃ E : ℕ → ℝ,
        (∀ q ∈ S, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) /
              (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ S, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨C, hC, hpoint⟩ := typeII_long_centered_bound
  have hCp : 0 < C := by linarith
  obtain ⟨N, hN⟩ := typeII_squareEnvelope A B C hB hCp
  refine ⟨4 * C, by positivity, N, ?_⟩
  intro X hX hi W T Q S cut m f
  let x : ℝ := X
  let L := Real.log x
  let budget := C * x ^ (1 / 64 : ℝ) * L
  let E (q : ℕ) := budget * (x / (q : ℝ) + 1)
  obtain ⟨hx1, hL1, hW, hsum⟩ := hN X hX
  have hx : 0 < x := by linarith
  have hL : 0 < L := by linarith
  have hbudget : 0 ≤ budget := by dsimp only [budget]; positivity
  refine ⟨E, ?_, ?_⟩
  · intro q hq
    have hqlow := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have hqpos : 0 < q := (Nat.zero_le _).trans_lt hqlow
    refine ⟨by dsimp only [E]; positivity, ?_⟩
    intro r _ _
    exact hpoint X q r T W hqpos
  · let large := (Ioc 0 hi).filter (fun q => ∃ d ∈ Ioc W hi, d ^ (2 : ℕ) ∣ q)
    have hsub : S ⊆ large := by
      intro q hq
      obtain ⟨hqQ, hbad⟩ := mem_filter.mp hq
      have hband := mem_Ioc.mp (mem_filter.mp hqQ).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hband.1, hband.2⟩, hbad⟩
    have hcard₀ : (S.card : ℝ) ≤ (large.card : ℝ) := by exact_mod_cast card_le_card hsub
    have hcard := hcard₀.trans (typeII_largeSquare_card hi W hW)
    let maximum := budget * (x ^ (1 / 2 : ℝ) * L ^ B + 1)
    have hmax : 0 ≤ maximum := by dsimp only [maximum]; positivity
    calc
      (∑ q ∈ S, E q) ≤ ∑ _q ∈ S, maximum := by
        refine sum_le_sum fun q hq => ?_
        have hqlow := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        have hratio := typeII_square_collar_ratio X q B hx hL hqlow
        exact mul_le_mul_of_nonneg_left (add_le_add hratio (le_refl _)) hbudget
      _ = (S.card : ℝ) * maximum := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (hi : ℝ) / (W : ℝ) * maximum := mul_le_mul_of_nonneg_right hcard hmax
      _ ≤ 4 * C * x / L ^ A := hsum

theorem Conjectures.Cuts.Task33bf8bed38916e0b2e752bb6 : (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : Finset ℕ := {x9 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊ | ∀ x10 ∈ x9.primeFactors, x10 ^ (4 : ℕ) ≤ x7};               have x10 : Finset ℕ := {x10 ∈ x9 | ∃ x11 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 32 : ℝ)⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊, x11 ^ (2 : ℕ) ∣ x10};               have x11 : ℕ → ArithmeticFunction ℝ → ArithmeticFunction ℝ := fun (x11 : ℕ) (x12 : ArithmeticFunction ℝ) => { toFun := fun (x13 : ℕ) => if x13 ≤ x11 then (x12 : ℕ → ℝ) x13 else (0 : ℝ), map_zero' := Eq.trans (ite_eq_left (Nat.zero_le x11)) ArithmeticFunction.map_zero : ZeroHom ℕ ℝ };               have x12 : ArithmeticFunction ℝ := (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ);               have x13 : ℕ → ℕ → ArithmeticFunction ℝ := fun (x13 x14 : ℕ) => (x12 - x11 x13 x12) * ((ArithmeticFunction.vonMangoldt - x11 x14 ArithmeticFunction.vonMangoldt) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ));               have x14 : ArithmeticFunction ℝ := x13 ⌊(↑x7 : ℝ) ^ (7 / 16 : ℝ)⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 32 : ℝ)⌋₊;               ∃ (x15 : ℕ → ℝ), (∀ x16 ∈ x10, (0 : ℝ) ≤ x15 x16 ∧ ∀ x18 < x16, x18.Coprime x16 → |∑ x21 ∈ Finset.Ioc (0 : ℕ) x7 with x21 ≡ x18 [MOD x16], (x14 : ℕ → ℝ) x21 - (∑ x21 ∈ Finset.Ioc (0 : ℕ) x7 with x21.Coprime x16, (x14 : ℕ → ℝ) x21) / (↑x16.totient : ℝ)| ≤ x15 x16) ∧ ∑ x16 ∈ x10, x15 x16 ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro A B _ hB
  exact typeII_square_completed A B hB
