import Goldbach.DoubleSieveDefs
import Goldbach.SieveRange2Rough
import Goldbach.DoubleSieveRoughAuxPrefix
import Goldbach.DoubleSieveRoughAuxDelay
import Batteries.Tactic.OpenPrivate

/-! Double sieve, module R: rough-product layers of lengths 1 through 7 at the frozen
exponent `θ = 2/15`, the rough count against `dsF`, and the seven-layer delay identities
on `[1,8]`. Since `8 * (2/15) > 1`, every rough integer up to `x X` has at most seven
prime factors with multiplicity, and all upper endpoints lie below `z^8`.

This is stage 3's `SieveRange3Rough` with eight in place of seven (layers `Icc 1 7`, caps `z^8`,
`x X < (x X ^ t)^8` from `1/8 < t`). Stage 4's boundary case `x X = z^7` does not arise: the
inequality `x X < z^8` is strict, so `c = 1` is allowed again. The delay identities are in
`DoubleSieveRoughAuxDelay`, the layer regularity and prefix estimates on `[1,8]` in
`DoubleSieveRoughAuxDensity` and `DoubleSieveRoughAuxPrefix`. -/

namespace Goldbach

open Finset Filter SieveRange2Rough DoubleSieveRough
open scoped Classical Topology

open private sr2Eventually_iff_atTop phi_indicator lengthCount_eq_prefix_sub log_scale
  from Goldbach.SieveRange2Rough

noncomputable section

namespace DoubleSieveRough

lemma dsTheta_lower : 1 / 8 < dsTheta := by norm_num [dsTheta]

lemma dsTheta_le_one : dsTheta ≤ 1 := by norm_num [dsTheta]

/-- Stage 3's `lt_cutoff_seven` with eight: strict for `1/8 < t`. -/
lemma lt_cutoff_eight {X : ℕ} {t : ℝ} (hx : 1 < x X) (ht : 1 / 8 < t) :
    x X < (x X ^ t) ^ 8 := by
  calc
    x X = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < x X ^ (t * (8 : ℕ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num; linarith)
    _ = _ := Real.rpow_mul_natCast (by linarith) _ _

/-- Stage 3's `layer_uniform7`, re-proved with the cap `z^8`. -/
lemma layer_uniform8 (H : DirichletLZerosOnLine) {t b c s₀ : ℝ}
    (ht : 1 / 8 < t) (ht₁ : t ≤ 1) (hb : 0 < b) (hbc : b < c) (hc : c ≤ 1) (hts : t < s₀)
    (j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X t y b c j / ((c - b) * y) -
        sr2Layer j (s / t) / t| ≤ C / L X := by
  have ht₀ : 0 < t := by linarith
  have hwidth : 0 < c - b := sub_pos.mpr hbc
  obtain ⟨A, hA, hpre⟩ := prefix_estimate8 j hj
  obtain ⟨K, hK, _, hlip⟩ := layer_regular8 j
  let D := 2 * A + K * |Real.log b|
  have hD : 0 < D := by dsimp [D]; positivity
  let C := 6 * D / (t ^ 2 * (c - b))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hxT : Tendsto (fun X : ℕ => x X) atTop atTop := tendsto_natCast_atTop_atTop
  have hzT : Tendsto (fun X : ℕ => x X ^ t) atTop atTop := (tendsto_rpow_atTop ht₀).comp hxT
  have hlogT := (Real.tendsto_log_atTop.comp hxT).eventually_ge_atTop 1
  obtain ⟨N, _, hN⟩ := ps_log_budget_of b⁻¹ (s₀ - t) 1 (sub_pos.mpr hts)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hlogT, hzT.eventually (eventually_cutoff H),
    eventually_ge_atTop N] with X hX hlog hcut hXN
  change 1 ≤ Real.log (x X) at hlog
  intro s hs
  let y := x X ^ s
  let z := x X ^ t
  let h := Real.log z
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans hx
  have hy : 0 < y := Real.rpow_pos_of_pos hx₀ _
  have hz : 0 < z := Real.rpow_pos_of_pos hx₀ _
  have hh₁ : 1 ≤ h := hcut.one_le_log
  have hh : 0 < h := zero_lt_one.trans_le hh₁
  have hlogz : h = t * Real.log (x X) := Real.log_rpow hx₀ _
  obtain ⟨hLlo, hLhi⟩ := log_scale hx hlog
  have hL : 0 < L X := by linarith
  have hLh : h ≤ L X := by
    rw [hlogz]
    have he := mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ Real.log (x X) by linarith)
    linarith
  have hN' := hN X hXN
  rw [abs_of_pos (inv_pos.mpr hb), pow_one] at hN'
  have hgap : h / b ≤ x X ^ (s - t) := calc
    _ = b⁻¹ * h := by ring
    _ ≤ b⁻¹ * L X := mul_le_mul_of_nonneg_left hLh (by positivity)
    _ ≤ x X ^ (s₀ - t) := hN'
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (sub_le_sub_right hs.1 t)
  have hzh : z * h ≤ b * y := by
    have he : z * (b * x X ^ (s - t)) = b * y := by
      dsimp [z, y]
      rw [mul_left_comm, ← Real.rpow_add hx₀, show t + (s - t) = s by ring]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hgap) hz.le).trans_eq
      (by rwa [mul_comm (x X ^ (s - t)) b])
  have hby : z ≤ b * y := (le_mul_of_one_le_right hz.le hh₁).trans hzh
  have hb₁ : b ≤ 1 := hbc.le.trans hc
  have hzy : z ≤ y := hby.trans (by simpa using mul_le_mul_of_nonneg_right hb₁ hy.le)
  have hzerr : z ≤ y / h := (le_div_iff₀ hh).mpr
    (hzh.trans (by simpa using mul_le_mul_of_nonneg_right hb₁ hy.le))
  have hycap : y ≤ z ^ 8 := calc
    _ ≤ x X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hs.2
    _ = x X := Real.rpow_one _
    _ ≤ _ := (lt_cutoff_eight hx ht).le
  have hcenter : logRatio z y = s / t := by
    change Real.log (x X ^ s) / h = s / t
    rw [Real.log_rpow hx₀, hlogz]
    have hlog₀ : Real.log (x X) ≠ 0 := by linarith
    field_simp
  have hmainRange : s / t ∈ Set.Icc (1 : ℝ) 8 :=
    hcenter ▸ logRatio_mem8 (by linarith [hcut.two_le]) hzy hycap
  have hendpoint (d : ℝ) (hd : b ≤ d) (hd₁ : d ≤ 1) :
      |h * count z (d * y) j - d * y * sr2Layer j (s / t)| ≤ D * (y / h) := by
    have hd₀ := hb.trans_le hd
    have hdy₀ := mul_pos hd₀ hy
    have hdy : d * y ≤ y := by simpa using mul_le_mul_of_nonneg_right hd₁ hy.le
    have hdlo := hby.trans (mul_le_mul_of_nonneg_right hd hy.le)
    have hhi := hdy.trans hycap
    have hu := logRatio_mem8 (by linarith [hcut.two_le]) hdlo hhi
    have hdist : |logRatio z (d * y) - s / t| = |Real.log d| / h := by
      rw [← hcenter, logRatio, Real.log_mul hd₀.ne' hy.ne']
      change |(Real.log d + Real.log y) / h - Real.log y / h| = _
      rw [add_div, add_sub_cancel_right, abs_div, abs_of_pos hh]
    have hlogd : |Real.log d| ≤ |Real.log b| := by
      rw [abs_of_nonpos (Real.log_nonpos hd₀.le hd₁), abs_of_nonpos (Real.log_nonpos hb.le hb₁)]
      exact neg_le_neg (Real.log_le_log hb hd)
    have hf : |sr2Layer j (logRatio z (d * y)) - sr2Layer j (s / t)| ≤
        K * (|Real.log b| / h) := by
      have he := hlip _ hu _ hmainRange
      rw [hdist] at he
      exact he.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogd hh.le) hK.le)
    calc
      _ ≤ |h * count z (d * y) j - d * y * sr2Layer j (logRatio z (d * y))| +
          |d * y * (sr2Layer j (logRatio z (d * y)) - sr2Layer j (s / t))| := by
        simpa only [mul_sub] using abs_sub_le (h * count z (d * y) j)
          (d * y * sr2Layer j (logRatio z (d * y))) (d * y * sr2Layer j (s / t))
      _ ≤ A * ((d * y) / h + z) + (d * y) * (K * (|Real.log b| / h)) := by
        rw [abs_mul, abs_of_pos hdy₀]
        exact add_le_add (hpre z hcut (d * y) ⟨hdlo, hhi⟩) (mul_le_mul_of_nonneg_left hf hdy₀.le)
      _ ≤ A * (y / h + y / h) + y * (K * (|Real.log b| / h)) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_right hdy hh.le) hzerr) hA.le)
          (mul_le_mul_of_nonneg_right hdy (by positivity))
      _ = _ := by dsimp [D]; ring
  have hnorm :
      Real.log (x X) * sr2LengthCount X t y b c j / ((c - b) * y) -
        sr2Layer j (s / t) / t =
      ((h * count z (c * y) j - (c * y) * sr2Layer j (s / t)) -
        (h * count z (b * y) j - (b * y) * sr2Layer j (s / t))) / (t * ((c - b) * y)) := by
    rw [lengthCount_eq_prefix_sub (mul_nonneg hb.le hy.le)
      (mul_le_mul_of_nonneg_right hbc.le hy.le), hlogz]
    field_simp
    ring
  have hcomp : t * L X / 3 ≤ h := by
    rw [hlogz]
    linarith only [mul_le_mul_of_nonneg_left hLhi ht₀.le]
  change |Real.log (x X) * sr2LengthCount X t y b c j / ((c - b) * y) -
    sr2Layer j (s / t) / t| ≤ C / L X
  rw [hnorm, abs_div, abs_of_pos (by positivity : 0 < t * ((c - b) * y))]
  calc
    _ ≤ (D * (y / h) + D * (y / h)) / (t * ((c - b) * y)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have habs := abs_sub_le
        (h * count z (c * y) j - c * y * sr2Layer j (s / t)) 0
        (h * count z (b * y) j - b * y * sr2Layer j (s / t))
      rw [sub_zero, zero_sub, abs_neg] at habs
      exact habs.trans (add_le_add (hendpoint c hbc.le hc) (hendpoint b le_rfl hb₁))
    _ = (2 * D / (t * (c - b))) / h := by field_simp; ring
    _ ≤ (2 * D / (t * (c - b))) / (t * L X / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hcomp
    _ = _ := by dsimp [C]; field_simp; ring

/-- The layer identity: every integer of `(by, cy]` with `c ≤ 1` is at most `x X < z^8`, so a
rough one has at most seven prime factors. -/
lemma roughCount_eq_layers8 {X : ℕ} {t y b c : ℝ} (hx : 1 < x X)
    (ht : 1 / 8 < t) (hb : 1 ≤ b * y) (hc₀ : 0 ≤ c * y) (hc : c * y ≤ x X) :
    sr2RoughCount X t y b c = ∑ j ∈ Icc 1 7, sr2LengthCount X t y b c j := by
  simp only [sr2RoughCount, sr2LengthCount, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hnx := ((Nat.le_floor_iff hc₀).mp (mem_Ioc.mp hn).2).trans hc
  have hn₁ : 1 < n := ((Nat.one_le_floor_iff (b * y)).mpr hb).trans_lt (mem_Ioc.mp hn).1
  rw [phi_indicator]
  by_cases hrough : Rough (x X ^ t) n
  · have hlen₁ : 1 ≤ n.primeFactorsList.length := by
      have he := (Nat.primeFactorsList_ne_nil n).mpr hn₁
      have hl : n.primeFactorsList.length ≠ 0 := fun h => he (List.length_eq_zero_iff.mp h)
      omega
    have hlen₇ : n.primeFactorsList.length ≤ 7 := by
      by_contra! h
      have hz₁ : 1 ≤ x X ^ t := Real.one_le_rpow hx.le (by linarith)
      have hpow := pow_le_of_rough (zero_le_one.trans hz₁) hrough
      exact (lt_cutoff_eight hx ht).not_ge
        ((pow_le_pow_right₀ hz₁ (by omega : 8 ≤ n.primeFactorsList.length)).trans (hpow.trans hnx))
    rw [if_pos hrough, sum_eq_single_of_mem _ (mem_Icc.mpr ⟨hlen₁, hlen₇⟩)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hrough]

end DoubleSieveRough

open DoubleSieveRough

/-- GRH rough-product counts for all seven lengths at `t = 2/15`, uniformly across the full
range of scales and at the tuple junctions. -/
theorem ds_rough_layers_of : ds_rough_layers := by
  intro H b c s₀ hb hbc hc hts _hs₀
  let J := Icc (1 : ℕ) 7
  have hEach (j : J) := layer_uniform8 H dsTheta_lower dsTheta_le_one hb hbc hc hts (j : ℕ)
    (mem_Icc.mp j.property).1
  choose C hC hEv using hEach
  let K := ∑ j : J, C j
  have hOne : (1 : ℕ) ∈ J := by simp [J]
  have hK : 0 < K := (hC ⟨1, hOne⟩).trans_le
    (single_le_sum (f := C) (fun j _ => (hC j).le) (mem_univ (⟨1, hOne⟩ : J)))
  refine ⟨K, hK, sr2Eventually_iff_atTop.mpr ?_⟩
  filter_upwards [eventually_all.mpr hEv, eventually_ge_atTop (3 : ℕ)] with X hX hX₃
  intro s hs j hj
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hL : 0 ≤ L X := by
    have h := Real.log_nonneg (show 1 ≤ 2 * x X by linarith)
    unfold L
    linarith
  exact (hX ⟨j, hj⟩ s hs).trans (div_le_div_of_nonneg_right
    (single_le_sum (f := C) (fun i _ => (hC i).le) (mem_univ (⟨j, hj⟩ : J))) hL)

/-- Summing the seven layers gives the frozen density `dsF` with one uniform error on every
scale of the range. -/
theorem ds_rough_count_of : ds_rough_count := by
  intro H b c s₀ hb hbc hc hts hs₀
  obtain ⟨C, hC, hEv⟩ := ds_rough_layers_of H b c s₀ hb hbc hc hts hs₀
  refine ⟨7 * C, by positivity, sr2Eventually_iff_atTop.mpr ?_⟩
  have hs₀pos : 0 < s₀ := by linarith [dsTheta_lower]
  have htend : Tendsto (fun X : ℕ => x X ^ s₀) atTop atTop :=
    (tendsto_rpow_atTop hs₀pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [sr2Eventually_iff_atTop.mp hEv, eventually_ge_atTop (3 : ℕ),
    htend.eventually_ge_atTop b⁻¹] with X hX hX₃ hXb
  intro s hs
  let y := x X ^ s
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hy : 0 < y := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  have hc₀ : 0 ≤ c * y := mul_nonneg (hb.trans hbc).le hy.le
  have hcy : c * y ≤ x X :=
    (by simpa using mul_le_mul_of_nonneg_right hc hy.le : c * y ≤ y).trans
      ((Real.rpow_le_rpow_of_exponent_le hx.le hs.2).trans_eq (Real.rpow_one _))
  have hby : 1 ≤ b * y := calc
    _ = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
    _ ≤ b * x X ^ s₀ := mul_le_mul_of_nonneg_left hXb hb.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hs.1) hb.le
  change |Real.log (x X) * sr2RoughCount X dsTheta y b c / ((c - b) * y) -
    dsF s| ≤ 7 * C / L X
  rw [roughCount_eq_layers8 hx dsTheta_lower hby hc₀ hcy, dsF, dsOmega, mul_sum, sum_div,
    sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc (1 : ℕ) 7, C / L X := sum_le_sum fun j hj => hX s hs j hj
    _ = _ := by norm_num [nsmul_eq_mul]; ring

/-- The seven-layer density is continuous on `[1,8]`, equals `1/u` on `[1,2]`, and satisfies
both forms of the delay equation through `8`. -/
theorem ds_delay_of : ds_delay :=
  ⟨omega_continuousOn8, fun _ => omega_initial8, fun _ => omega_delay8,
    fun _ => omega_mul_hasDerivAt8⟩

end
end Goldbach
