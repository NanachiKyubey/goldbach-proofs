import Goldbach.DoubleSieve4MeanAuxMass

/-! # Double sieve 4, module M2m: the vanishing parts of the normalized mass

Parameterized copy of `DoubleSieveMeanAuxError` (cells `83..361`, `|τ| ≤ 5`) for the interval
`(⌊βx⌋, ⌊γx⌋]` and the double-sieve weights: replacing the cells relative to `n` by the cells
relative to `X` (a changed numerator forces a prime of `n` into a moving cell boundary window
`(x/4)^{c/641} ≤ q ≤ x^{c/641}`, `84 ≤ c ≤ 362`), the root deductions (primes with a power in
`(X/4, X]`, exponents `2..7`) and the square deductions. -/

namespace Goldbach.Ds4M2m

open Finset Filter
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Topology

noncomputable section

/-- A prime in the window of a cell boundary `c / 641`, `84 ≤ c ≤ 362`: the eligible marks have
cells in `[83, 361]`. -/
def badPrime (X q : ℕ) : Prop := ∃ c : ℕ, c ∈ Icc 84 362 ∧ q ∈ windowSet X ((c : ℝ) / 641)

lemma cell_ge_self {X q : ℕ} (hX : 1 < X) (hq : sr2Z X ds4Theta ≤ q) : 83 ≤ ds4Cell X q :=
  cell_ge hX le_rfl hq

lemma bad_of_ne {τ : DSTable} (I : Iv) {X n d : ℕ} (hX : 16 ≤ X) (hn : n ∈ I.J X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) (hd : d ∈ n.divisors)
    (hne : ds4Num τ (d.primeFactorsList.map (ds4Cell n)) ≠
      ds4Num τ (d.primeFactorsList.map (ds4Cell X))) :
    ∃ q ∈ n.primeFactors, badPrime X q := by
  have hn1 : 1 < n := I.gt_one (by omega) hn
  have hn0 : n ≠ 0 := by omega
  have hnX : n ≤ X := I.le_nat hn
  have hX1 : 1 < X := by omega
  have hcne : d.primeFactorsList.map (ds4Cell n) ≠ d.primeFactorsList.map (ds4Cell X) :=
    fun h => hne (by rw [h])
  obtain ⟨q, hq, hqne⟩ : ∃ q ∈ d.primeFactorsList, ds4Cell n q ≠ ds4Cell X q := by
    by_contra! hall
    exact hcne (List.map_congr_left hall)
  have hdn := Nat.dvd_of_mem_divisors hd
  have hqp := Nat.prime_of_mem_primeFactorsList hq
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, (Nat.dvd_of_mem_primeFactorsList hq).trans hdn, hn0⟩
  have hZ := DsM1.rough_prime_ge hrough hqn
  have hle := cell_le_of_le hn1 hnX hqp.pos
  have hlt : ds4Cell X q < ds4Cell n q := lt_of_le_of_ne hle (Ne.symm hqne)
  have h40 := cell_ge_self hX1 hZ
  have h169 : ds4Cell X q ≤ 361 := by
    by_cases h0 : ds4Num τ (d.primeFactorsList.map (ds4Cell X)) = 0
    · have hn' : ds4Num τ (d.primeFactorsList.map (ds4Cell n)) ≠ 0 := by rwa [h0] at hne
      have := (eligible_entry_le (cells_sorted hn1 d) hn' (ds4Cell n q)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
      omega
    · exact (eligible_entry_le (cells_sorted hX1 d) h0 (ds4Cell X q)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
  refine ⟨q, hqn, ds4Cell X q + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  set c := ds4Cell X q + 1 with hc
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have hn1r : (1 : ℝ) < n := by exact_mod_cast hn1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1r
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hx1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
  have hqle : q ≤ n := Nat.le_of_dvd (by omega)
    ((Nat.dvd_of_mem_primeFactorsList hq).trans hdn)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.pos, by unfold Y; omega⟩, hqp, ?_, ?_⟩
  · -- lower end
    have hcn : c ≤ ds4Cell n q := hlt
    have hval : (c : ℝ) ≤ 641 * Real.log q / Real.log n :=
      (Nat.le_floor_iff (by positivity)).mp hcn
    have hlog : (c : ℝ) / 641 * Real.log n ≤ Real.log q := by
      rw [le_div_iff₀ hlogn] at hval
      linarith
    have hn4 : x X / 4 ≤ (n : ℝ) := (I.quarter_lt hn).le
    have hx4 : 0 < x X / 4 := by unfold x; positivity
    calc (x X / 4) ^ ((c : ℝ) / 641) ≤ (n : ℝ) ^ ((c : ℝ) / 641) :=
          Real.rpow_le_rpow hx4.le hn4 (by positivity)
      _ ≤ q := by
          rw [← Real.exp_log (Real.rpow_pos_of_pos (by linarith) _), ← Real.exp_log hq0,
            Real.log_rpow (by linarith)]
          exact Real.exp_le_exp.mpr hlog
  · -- upper end
    have hcX : ds4Cell X q < c := by omega
    have hval : 641 * Real.log q / Real.log X < (c : ℝ) :=
      (Nat.floor_lt (by positivity)).mp hcX
    have hlog : Real.log q < (c : ℝ) / 641 * Real.log X := by
      rw [div_lt_iff₀ hlogX] at hval
      linarith
    have : (q : ℝ) < x X ^ ((c : ℝ) / 641) := by
      unfold x
      rw [← Real.exp_log (Real.rpow_pos_of_pos hx0 _), ← Real.exp_log hq0, Real.log_rpow hx0]
      exact Real.exp_lt_exp.mpr hlog
    exact this.le

/-- The number of boundary primes of `n`. -/
def badCount (X n : ℕ) : ℝ := ((n.divisors.filter fun q => q.Prime ∧ badPrime X q).card : ℝ)

lemma numSum_diff_le {τ : DSTable} (hτ : ds4TableOK τ) (I : Iv) {X n : ℕ} (hX : 16 ≤ X)
    (hn : n ∈ I.J X) (hrough : srPhi (sr2Z X ds4Theta) n = 1) :
    |numSum τ n n - numSum τ X n| ≤ 2 ^ 37 * badCount X n := by
  have hn1 : 1 < n := I.gt_one (by omega) hn
  have hn0 : n ≠ 0 := by omega
  have hbad0 : 0 ≤ badCount X n := Nat.cast_nonneg _
  have hterm : ∀ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
      |(ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ) -
        (ds4Num τ (d.primeFactorsList.map (ds4Cell X)) : ℝ)| ≤ 1000000000 * badCount X n := by
    intro d hd
    by_cases heq : ds4Num τ (d.primeFactorsList.map (ds4Cell n)) =
        ds4Num τ (d.primeFactorsList.map (ds4Cell X))
    · rw [heq, sub_self, abs_zero]
      positivity
    · obtain ⟨q, hq, hbad⟩ := bad_of_ne I hX hn hrough (mem_filter.mp hd).1 heq
      have h1 : (1 : ℝ) ≤ badCount X n := by
        unfold badCount
        have : 0 < (n.divisors.filter fun q => q.Prime ∧ badPrime X q).card :=
          card_pos.mpr ⟨q, mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨Nat.dvd_of_mem_primeFactors hq, hn0⟩, Nat.prime_of_mem_primeFactors hq, hbad⟩⟩
        exact_mod_cast this
      calc _ ≤ |(ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ)| +
              |(ds4Num τ (d.primeFactorsList.map (ds4Cell X)) : ℝ)| := abs_sub _ _
        _ ≤ 500000000 + 500000000 := add_le_add (ds4Num_abs_le_real hτ _) (ds4Num_abs_le_real hτ _)
        _ ≤ 1000000000 * badCount X n := by nlinarith
  have hcard : ((n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362)).card : ℝ) ≤ 128 := by
    have hsub : n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362) ⊆
        n.divisors.filter Squarefree := by
      intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
    have hω := omega_le_seven (X := X) (by omega) (by omega) (I.le_x hn) hrough
    exact le_trans (by exact_mod_cast card_le_card hsub)
      (DsM1.card_squarefree_divisors_le hn0 hω)
  unfold numSum
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
        |(ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ) -
          (ds4Num τ (d.primeFactorsList.map (ds4Cell X)) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
        1000000000 * badCount X n := sum_le_sum hterm
    _ = ((n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362)).card : ℝ) *
        (1000000000 * badCount X n) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 128 * (1000000000 * badCount X n) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 2 ^ 37 * badCount X n := by nlinarith

/-! ### Slice bounds and prime sums dominated by moving windows -/

lemma tendsto_L' : Tendsto L atTop atTop := by
  have hscale : Tendsto (fun X : ℕ => 2 * x X) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  exact tendsto_atTop_add_const_left atTop (1 : ℝ) (Real.tendsto_log_atTop.comp hscale)

lemma tendsto_C_div_L (C : ℝ) : Tendsto (fun X : ℕ => C / L X) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
    tendsto_L'.inv_tendsto_atTop.const_mul C

/-- The common hypotheses of the analytic estimates. -/
structure SliceBounds (I : Iv) (C F : ℝ) (X₀ : ℕ) : Prop where
  two_le : 2 ≤ X₀
  est : ∀ X : ℕ, X₀ ≤ X → ∀ d : ℕ, 0 < d → (d : ℝ) ≤ x X ^ (3 / 5 : ℝ) →
    |d * slice I X d - ds4F (1 - primeExponent X d)| ≤ C / L X
  density : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |ds4F s| ≤ F

lemma SliceBounds.slice_le {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀) {X d : ℕ}
    (hX : X₀ ≤ X) (hd : 0 < d) (hdx : (d : ℝ) ≤ x X ^ (3 / 5 : ℝ)) :
    slice I X d ≤ (F + C / L X) * (d : ℝ)⁻¹ := by
  have hx : 1 < x X := x_gt_one (by have := hb.two_le; omega)
  have hs : 1 - primeExponent X d ∈ Set.Icc (2 / 5 : ℝ) 1 :=
    ⟨by linarith [(primeExponent_le_iff hx hd).mpr hdx],
      by linarith [primeExponent_nonneg hx hd]⟩
  exact Ds4M2m.slice_le hd (hb.density _ hs) (hb.est X hX d hd hdx)

lemma pow_le_level {X : ℕ} (hX : 1 ≤ X) {u : ℝ} (hu : u ≤ 362 / 641) {q : ℕ}
    (hq : (q : ℝ) ≤ x X ^ u) : (q : ℝ) ≤ x X ^ (3 / 5 : ℝ) := by
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast hX
  exact hq.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))

/-- A prime sum dominated by moving windows tends to zero. -/
lemma prime_slices_tendsto {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀) {ι : Type*}
    (U : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ U, u i ∈ Set.Icc ds4Theta ds4Level)
    (S : ℕ → Finset ℕ) (hS : ∀ X q, q ∈ S X → 0 < q ∧ ∃ i ∈ U, q ∈ windowSet X (u i)) :
    Tendsto (fun X : ℕ => ∑ q ∈ S X, srPhi (sr2Z X ds4Theta) q * slice I X q) atTop (𝓝 0) := by
  have hW := windows_tendsto U u hu
  have hlim : Tendsto (fun X : ℕ => (F + C / L X) *
      ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_C_div_L C).const_add F).mul hW
  refine squeeze_zero' (Eventually.of_forall fun X => sum_nonneg fun q _ =>
    mul_nonneg (phi_nonneg _ _) (slice_nonneg _ _ _)) ?_ hlim
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hFC : 0 ≤ F + C / L X := by
    have hd := hb.density 1 ⟨by norm_num, le_rfl⟩
    have hL : 0 < L X := by
      have := PowerSavingGap.one_le_L X
      linarith
    have hC : 0 ≤ C := by
      have := hb.est X hX 1 one_pos (by
        have hx : 1 ≤ x X := by
          unfold x; exact_mod_cast (show 1 ≤ X by have := hb.two_le; omega)
        simpa using Real.one_le_rpow hx (by norm_num))
      have := (abs_nonneg _).trans this
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hL))
    have := (abs_nonneg _).trans hd
    positivity
  calc ∑ q ∈ S X, srPhi (sr2Z X ds4Theta) q * slice I X q
      ≤ ∑ q ∈ S X, (F + C / L X) * (q : ℝ)⁻¹ := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq0, i, hi, hqW⟩ := hS X q hq
        have hle : (q : ℝ) ≤ x X ^ (3 / 5 : ℝ) := by
          have hu' := hu i hi
          refine pow_le_level (by have := hb.two_le; omega) ?_ (mem_filter.mp hqW).2.2.2
          exact hu'.2
        exact (mul_le_of_le_one_left (slice_nonneg _ _ _) (phi_le_one _ _)).trans
          (hb.slice_le hX hq0 hle)
    _ = (F + C / L X) * ∑ q ∈ S X, (q : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ (F + C / L X) * ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_inv_le_windows U u fun q hq => (hS X q hq).2) hFC

lemma quarter_lt_of_mem_Ioc {X m : ℕ} (h : m ∈ Ioc (X / 4) X) : x X / 4 < m := by
  have h1 := (mem_Ioc.mp h).1
  have : X < 4 * m := by omega
  have hr : (X : ℝ) < 4 * m := by exact_mod_cast this
  unfold x
  linarith

lemma root_window {X q : ℕ} (hX : 1 < X) (hq : q.Prime) (hroot : dsRoot X q) :
    ∃ j : ℕ, j ∈ Icc 2 7 ∧ q ∈ windowSet X (1 / (j : ℝ)) := by
  obtain ⟨j, hj, hjI⟩ := hroot
  refine ⟨j, hj, ?_⟩
  have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hlo : x X / 4 < ((q ^ j : ℕ) : ℝ) := quarter_lt_of_mem_Ioc hjI
  have hhi : ((q ^ j : ℕ) : ℝ) ≤ x X := by
    have h := (mem_Ioc.mp hjI).2
    unfold x
    exact_mod_cast h
  push_cast at hlo hhi
  have hroot : ((q : ℝ) ^ j) ^ (1 / (j : ℝ)) = q := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast hq0 hj0
  have hqle : q ≤ q ^ j := Nat.le_self_pow hj0 q
  have hqX : q ^ j ≤ X := (mem_Ioc.mp hjI).2
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos, by unfold Y; omega⟩, hq, ?_, ?_⟩
  · rw [← hroot]
    exact Real.rpow_le_rpow (by unfold x; positivity) hlo.le (by positivity)
  · rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) hhi (by positivity)

/-- The root deductions vanish in the limit. -/
lemma roots_tendsto {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀) :
    Tendsto (fun X : ℕ => (Real.log (x X) / I.len X) *
      ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * (DsM1.rootCount X n : ℝ)) atTop (𝓝 0) := by
  have h := prime_slices_tendsto hb (Icc 2 7) (fun j : ℕ => 1 / (j : ℝ))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := mem_Icc.mp hj
      have h1' : (2 : ℝ) ≤ j := by exact_mod_cast h1
      have h2' : (j : ℝ) ≤ 7 := by exact_mod_cast h2
      constructor
      · rw [le_div_iff₀ (by linarith)]
        unfold ds4Theta
        linarith
      · rw [div_le_iff₀ (by linarith)]
        unfold ds4Level
        linarith)
    (fun X => (Icc 1 X).filter fun q => q.Prime ∧ dsRoot X q)
    (fun X q hq => by
      obtain ⟨hI, hp, hr⟩ := mem_filter.mp hq
      have hX : 1 < X := by
        obtain ⟨j, hj, hjI⟩ := hr
        have h2 := (mem_Ioc.mp hjI).2
        have hq2 := hp.two_le
        have hj2 := (mem_Icc.mp hj).1
        have hpow : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hp.pos hj2
        have h4 : 4 ≤ q ^ 2 := by nlinarith
        omega
      exact ⟨hp.pos, root_window hX hp hr⟩)
  refine h.congr fun X => ?_
  have hcount : ∀ n, (DsM1.rootCount X n : ℝ) =
      ∑ d ∈ n.divisors.filter (fun d => d.Prime ∧ dsRoot X d), (1 : ℝ) := by
    intro n
    simp [DsM1.rootCount]
  simp_rw [hcount]
  rw [divisor_swap I X _ (fun _ => (1 : ℝ)), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold slice
  ring

/-- The cell replacement error vanishes in the limit. -/
lemma replacement_tendsto {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀) :
    Tendsto (fun X : ℕ => (Real.log (x X) / I.len X) *
      ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * badCount X n) atTop (𝓝 0) := by
  have h := prime_slices_tendsto hb (Icc 84 362) (fun c : ℕ => (c : ℝ) / 641)
    (fun c hc => by
      obtain ⟨h1, h2⟩ := mem_Icc.mp hc
      have h1' : (84 : ℝ) ≤ c := by exact_mod_cast h1
      have h2' : (c : ℝ) ≤ 362 := by exact_mod_cast h2
      refine ⟨?_, ?_⟩
      · unfold ds4Theta
        linarith
      · unfold ds4Level
        linarith)
    (fun X => (Icc 1 X).filter fun q => q.Prime ∧ badPrime X q)
    (fun X q hq => by
      obtain ⟨hI, hp, c, hc, hw⟩ := mem_filter.mp hq
      exact ⟨hp.pos, c, hc, hw⟩)
  refine h.congr fun X => ?_
  have hcount : ∀ n, badCount X n =
      ∑ d ∈ n.divisors.filter (fun d => d.Prime ∧ badPrime X d), (1 : ℝ) := by
    intro n
    simp [badCount]
  simp_rw [hcount]
  rw [divisor_swap I X _ (fun _ => (1 : ℝ)), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold slice
  ring

/-! ### The square deductions -/

lemma tendsto_log_div_pow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℕ => Real.log (x X) / x X ^ r) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma sum_inv_sq_Icc_le {Z K : ℕ} (hZ : 1 ≤ Z) :
    (∑ q ∈ Icc Z K, ((q : ℝ) ^ 2)⁻¹) ≤ 2 / Z := by
  have hset : Icc Z K = Ioo (Z - 1) (K + 1) := by
    ext q
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [hset]
  have h := sum_Ioo_inv_sq_le (α := ℝ) (Z - 1) (K + 1)
  have hc : ((Z - 1 : ℕ) : ℝ) + 1 = Z := by
    rw [Nat.cast_sub hZ]
    ring
  rwa [hc] at h

lemma squares_le (I : Iv) {X : ℕ} (hX : 16 ≤ X) :
    (Real.log (x X) / I.len X) *
      ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * (squareCount n : ℝ) ≤
      Real.log (x X) * (2 / x X ^ ds4Theta + 2 / ((I.γ - I.β) * Real.sqrt (x X))) := by
  set Z := sr2Z X ds4Theta with hZdef
  have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hZ1 : 1 ≤ Z := z_pos (by omega)
  have hZx : x X ^ ds4Theta ≤ (Z : ℝ) := z_ge X
  have hxt : 0 < x X ^ ds4Theta := Real.rpow_pos_of_pos hx0 _
  have hlen : 0 < I.len X := I.len_pos (by omega)
  have hg : 0 < I.γ - I.β := I.sub_pos'
  let Qsq : ℕ → Prop := fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d
  let S := (Icc 1 X).filter Qsq
  set K := Nat.sqrt X with hK
  -- step 1: drop the cell condition
  have h1 : ∑ n ∈ I.J X, srPhi Z n * (squareCount n : ℝ) ≤
      ∑ n ∈ I.J X, srPhi Z n * ∑ d ∈ n.divisors.filter Qsq, (1 : ℝ) := by
    refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (phi_nonneg _ _)
    rw [sum_const, nsmul_eq_mul, mul_one]
    unfold squareCount
    have hsub : (n.divisors.filter fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧
        2 * (ds4Cell n d.sqrt + 1) ≤ 362) ⊆ n.divisors.filter Qsq := by
      intro d hd
      obtain ⟨h1, h2, h3, -⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨h1, h2, h3⟩
    exact_mod_cast card_le_card hsub
  -- step 2: swap
  rw [divisor_swap I X Qsq (fun _ => (1 : ℝ))] at h1
  -- step 3: count bound and reindexing by the square root
  have h3 : ∑ d ∈ S, (1 : ℝ) * (srPhi Z d * rc I X d) ≤
      ∑ q ∈ Icc Z K, (I.len X * ((q : ℝ) ^ 2)⁻¹ + 1) := by
    calc ∑ d ∈ S, (1 : ℝ) * (srPhi Z d * rc I X d)
        ≤ ∑ d ∈ S.filter (fun d => srPhi Z d = 1),
            (I.len X * ((d.sqrt : ℝ) ^ 2)⁻¹ + 1) := by
          rw [Finset.sum_filter (fun d => srPhi Z d = 1)]
          refine sum_le_sum fun d hd => ?_
          have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
          have hsq : d.sqrt ^ 2 = d := (mem_filter.mp hd).2.2
          have hdr : ((d.sqrt : ℝ) ^ 2) = d := by exact_mod_cast hsq
          rw [one_mul]
          by_cases hphi : srPhi Z d = 1
          · rw [if_pos hphi, hphi, one_mul, hdr]
            refine (rc_le I X d).trans (le_of_eq ?_)
            field_simp
          · rw [if_neg hphi, phi_eq_zero_of_ne hphi, zero_mul]
      _ = ∑ q ∈ (S.filter (fun d => srPhi Z d = 1)).image Nat.sqrt,
            (I.len X * ((q : ℝ) ^ 2)⁻¹ + 1) := by
          rw [sum_image]
          intro d₁ h₁ d₂ h₂ he
          have hs₁ := (mem_filter.mp (mem_filter.mp h₁).1).2.2
          have hs₂ := (mem_filter.mp (mem_filter.mp h₂).1).2.2
          rw [← hs₁, ← hs₂, he]
      _ ≤ ∑ q ∈ Icc Z K, (I.len X * ((q : ℝ) ^ 2)⁻¹ + 1) := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          intro q hq
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
          obtain ⟨hdS, hphi⟩ := mem_filter.mp hd
          obtain ⟨hdI, hp, hsq⟩ := mem_filter.mp hdS
          have hd0 : 0 < d := (mem_Icc.mp hdI).1
          refine mem_Icc.mpr ⟨?_, Nat.sqrt_le_sqrt (mem_Icc.mp hdI).2⟩
          apply DsM1.rough_prime_ge hphi
          refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hd0.ne'⟩
          exact Dvd.intro _ (by rw [← pow_two]; exact hsq)
  have h4 : ∑ q ∈ Icc Z K, (I.len X * ((q : ℝ) ^ 2)⁻¹ + 1) ≤
      I.len X * (2 / Z) + (K + 1) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hZ1) hlen.le
    · have : ((K + 1 - Z : ℕ) : ℝ) ≤ K + 1 := by
        have : K + 1 - Z ≤ K + 1 := Nat.sub_le _ _
        exact_mod_cast this
      exact this
  have hKx : (K : ℝ) ≤ Real.sqrt (x X) := by
    refine (Nat.cast_le.mpr (Nat.sqrt_le_sqrt le_rfl)).trans ?_
    exact Real.nat_sqrt_le_real_sqrt
  have hs : 0 < Real.sqrt (x X) := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt (x X) * Real.sqrt (x X) = x X := Real.mul_self_sqrt hx0.le
  have hs1 : 1 ≤ Real.sqrt (x X) := Real.one_le_sqrt.mpr (by linarith)
  have hfac : 0 ≤ Real.log (x X) / I.len X := by positivity
  calc (Real.log (x X) / I.len X) *
        ∑ n ∈ I.J X, srPhi Z n * (squareCount n : ℝ)
      ≤ (Real.log (x X) / I.len X) * (I.len X * (2 / Z) + (K + 1)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h3.trans h4)) hfac
    _ = Real.log (x X) * (2 / Z + (K + 1) / I.len X) := by
        field_simp
    _ ≤ Real.log (x X) * (2 / x X ^ ds4Theta + 2 / ((I.γ - I.β) * Real.sqrt (x X))) := by
        apply mul_le_mul_of_nonneg_left _ hlog
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by norm_num) hxt hZx
        · have hKs : (K : ℝ) + 1 ≤ 2 * Real.sqrt (x X) := by linarith
          have hlen' : I.len X = (I.γ - I.β) * (Real.sqrt (x X) * Real.sqrt (x X)) := by
            unfold Iv.len
            rw [hsx]
          rw [hlen', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hg hs]

lemma squares_tendsto (I : Iv) :
    Tendsto (fun X : ℕ => (Real.log (x X) / I.len X) *
      ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * (squareCount n : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_log_div_pow (show (0 : ℝ) < ds4Theta by norm_num [ds4Theta])
  have h2 := tendsto_log_div_pow (show (0 : ℝ) < 1 / 2 by norm_num)
  have hg : 0 < I.γ - I.β := I.sub_pos'
  have hlim : Tendsto (fun X : ℕ => 2 * (Real.log (x X) / x X ^ ds4Theta) +
      2 / (I.γ - I.β) * (Real.log (x X) / x X ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add (h2.const_mul (2 / (I.γ - I.β)))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hlen : 0 ≤ I.len X := mul_nonneg I.sub_pos'.le (x_nonneg X)
    have : 0 ≤ Real.log (x X) / I.len X := by
      have := Real.log_natCast_nonneg X
      positivity
    exact mul_nonneg this (sum_nonneg fun n _ => mul_nonneg (phi_nonneg _ _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop 16] with X hX
    refine (squares_le I hX).trans (le_of_eq ?_)
    have hx0 : 0 < x X := x_pos (by omega)
    rw [← Real.sqrt_eq_rpow]
    field_simp

end

end Goldbach.Ds4M2m
