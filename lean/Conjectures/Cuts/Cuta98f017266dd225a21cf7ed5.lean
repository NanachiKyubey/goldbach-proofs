import Mathlib

open Filter Finset

-- child 1 zh: 在实数二进区间上形式化 Kumchev 的一次 Mangoldt 指数和估计
-- child 1 en: Formalize the degree one Kumchev bound for Mangoldt sums on dyadic intervals
-- child 2 zh: 在分母平方附近以下以经典 Vaughan 界控制二进分解的起始短区间
-- child 2 en: Control the initial short range at the denominator square scale
set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Cuta98f017266dd225a21cf7ed5
    (h₁ :
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧ ∃ M : ℕ, ∀ (X : ℝ) (q : ℕ) (a : ℤ) (α : ℝ),
    (M:ℝ) ≤ X → 2 ≤ X → 0 < q → (q:ℝ)^2 ≤ X → a.natAbs.Coprime q →
    |α - (a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt X) →
    let b := max (q:ℝ) ((q:ℝ)*X*|α - (a:ℝ)/q|)
    ‖∑ m ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (m:ℝ) * α : ℝ):ℂ) * Complex.I)‖ ≤
       A * X^δ * (X/Real.sqrt b + Real.sqrt b * X^(11/20:ℝ)))
    (h₂ :
  ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ N₀ : ℕ,
    ∀ (N q : ℕ) (a : ℤ) (α : ℝ), N₀ ≤ N → 2 ≤ N → 0 < q → q^2 ≤ N → a.natAbs.Coprime q →
    let e := |α - (a:ℝ)/q|
    let B := max (q:ℝ) ((q:ℝ)*(N:ℝ)*e)
    e ≤ 1/((q:ℝ)*Real.sqrt N) → B ≤ (N:ℝ)^(9/20:ℝ) →
    ∀ Y ≤ N, Y < 2*max (q^2) M →
      ‖∑ m ∈ Ioc 0 Y, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (m:ℝ) * α : ℝ):ℂ) * Complex.I)‖ ≤ (N:ℝ)^δ * ((N:ℝ)/Real.sqrt B)) : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (2 / 5 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (5 / 12 : ℝ) → ‖∑ x16 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  have local_envelope {N X q e : ℝ} (hN : 1 ≤ N) (hX : 0 ≤ X) (hXN : X ≤ N)
      (hq : 0 < q) (he : 0 ≤ e) (hB : max q (q*N*e) ≤ N^(9/20:ℝ)) :
      let B := max q (q*N*e)
      let b := max q (q*X*e)
      X/Real.sqrt b + Real.sqrt b * X^(11/20:ℝ) ≤ 2*(N/Real.sqrt B) := by
    intro B b
    have hNp : 0 < N := by linarith
    have hBp : 0 < B := hq.trans_le (le_max_left ..)
    have hbp : 0 < b := hq.trans_le (le_max_left ..)
    have hsN := Real.sq_sqrt hNp.le
    have hsX := Real.sq_sqrt hX
    have hsb := Real.sqrt_pos.mpr hbp
    have hsB := Real.sqrt_pos.mpr hBp
    have hbB : b ≤ B := by
      apply max_le (le_max_left ..)
      refine le_trans ?_ (le_max_right ..)
      gcongr
    have hratio : (X/N)*B ≤ b := by
      dsimp [B,b]
      rw [mul_max_of_nonneg _ _ (by positivity)]
      refine max_le ((mul_le_of_le_one_left hq.le ((div_le_one hNp).2 hXN)).trans (le_max_left ..)) ?_
      convert le_max_right q (q*X*e) using 1
      field_simp [hNp.ne']
    have hscale : Real.sqrt X * Real.sqrt B ≤ Real.sqrt N * Real.sqrt b := by
      have h := (div_le_iff₀ hNp).mp (show X*B/N ≤ b by simpa only [div_mul_eq_mul_div] using hratio)
      calc
        _ = Real.sqrt (X*B) := (Real.sqrt_mul hX _).symm
        _ ≤ Real.sqrt (b*N) := Real.sqrt_le_sqrt h
        _ = _ := by rw [Real.sqrt_mul hbp.le, mul_comm]
    have h₁ : X / Real.sqrt b ≤ N / Real.sqrt B := by
      apply (div_le_div_iff₀ hsb hsB).mpr
      have hm := mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg X)
      have hs := Real.sqrt_le_sqrt hXN
      have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg N)) hsb.le
      calc
        _ = Real.sqrt X*(Real.sqrt X*Real.sqrt B) := by
          conv_lhs => rw [← hsX]
          ring
        _ ≤ Real.sqrt X*(Real.sqrt N*Real.sqrt b) := hm
        _ = Real.sqrt N*Real.sqrt X*Real.sqrt b := by ring
        _ ≤ Real.sqrt N*Real.sqrt N*Real.sqrt b := hv
        _ = N*Real.sqrt b := by
          conv_rhs => rw [← hsN]
          ring
    have h₂ : Real.sqrt b * X^(11/20:ℝ) ≤ N / Real.sqrt B := by
      apply (le_div_iff₀ hsB).mpr
      calc
        _ ≤ (Real.sqrt B * N^(11/20:ℝ)) * Real.sqrt B := by
          gcongr
        _ = B * N^(11/20:ℝ) := by
          calc
            _ = (Real.sqrt B)^2 * N^(11/20:ℝ) := by ring
            _ = _ := by rw [Real.sq_sqrt hBp.le]
        _ ≤ N^(9/20:ℝ) * N^(11/20:ℝ) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = N := by rw [← Real.rpow_add hNp]; norm_num
    linarith only [h₁,h₂]



  have telescope_halves (f : ℕ → ℂ) (Q N : ℕ) (hQ : 1 ≤ Q) (P A : ℝ) (hA : 0 ≤ A)
      (hInit : ∀ Y ≤ N, Y < 2*Q → ‖∑ j ∈ Ioc 0 Y, f j‖ ≤ P)
      (hBand : ∀ Y ≤ N, 2*Q ≤ Y → ‖∑ j ∈ Ioc (Y/2) Y, f j‖ ≤ A) :
      ‖∑ j ∈ Ioc 0 N, f j‖ ≤ P + (Nat.log 2 N : ℝ)*A := by
    suffices h : ∀ Y ≤ N, ‖∑ j ∈ Ioc 0 Y, f j‖ ≤ P + (Nat.log 2 Y : ℝ)*A from h N le_rfl
    intro Y
    induction Y using Nat.strong_induction_on with
    | ind Y ih =>
      intro hYN
      by_cases hY : Y < 2*Q
      · exact (hInit Y hYN hY).trans (le_add_of_nonneg_right (by positivity))
      · have hY2 : 2 ≤ Y := by omega
        have hh : Y/2 < Y := by omega
        have hcov : Ioc 0 Y = Ioc 0 (Y/2) ∪ Ioc (Y/2) Y := by
          ext j
          simp only [mem_Ioc,mem_union]
          omega
        have disj : Disjoint (Ioc 0 (Y/2)) (Ioc (Y/2) Y) := by
          apply disjoint_left.mpr
          intro j hj hk
          exact (not_lt_of_ge (mem_Ioc.mp hj).2) (mem_Ioc.mp hk).1
        rw [hcov,sum_union disj]
        have hlog : Nat.log 2 (Y/2) + 1 = Nat.log 2 Y := by
          rw [Nat.log_div_base]
          have hp : 1 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by decide) (by simpa using hY2)
          omega
        calc
          _ ≤ ‖∑ j ∈ Ioc 0 (Y/2), f j‖ + ‖∑ j ∈ Ioc (Y/2) Y, f j‖ := norm_add_le _ _
          _ ≤ (P + (Nat.log 2 (Y/2) : ℝ)*A) + A := by linarith [ih _ hh (by omega), hBand Y hYN (by omega)]
          _ = _ := by
            have hr : (Nat.log 2 (Y/2) : ℝ) + 1 = Nat.log 2 Y := by exact_mod_cast hlog
            rw [← hr]
            ring


  have transfer_real_dyadic (f : ℕ → ℂ) (Q N : ℕ) (hQ : 1 ≤ Q) (P A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
      (hInit : ∀ Y ≤ N, Y < 2*Q → ‖∑ j ∈ Ioc 0 Y, f j‖ ≤ P)
      (hBand : ∀ X : ℝ, (Q:ℝ) ≤ X → 2*X ≤ N →
        ‖∑ j ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, f j‖ ≤ A * X^δ) :
      ‖∑ j ∈ Ioc 0 N, f j‖ ≤ P + (Nat.log 2 N : ℝ)*(A * (N:ℝ)^δ) := by
    apply telescope_halves f Q N hQ P (A*(N:ℝ)^δ) (by positivity) hInit
    intro Y hYN hY
    let X : ℝ := (Y:ℝ)/2
    have hXQ : (Q:ℝ) ≤ X := by
      have hc : (2:ℝ)*(Q:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
      dsimp [X]
      linarith
    have heq : 2*X = (Y:ℝ) := by dsimp [X]; ring
    have hYN' : (Y:ℝ) ≤ (N:ℝ) := by exact_mod_cast hYN
    have hX0 : 0 ≤ X := by dsimp [X]; positivity
    have hxN : X ≤ (N:ℝ) := by linarith
    have hf₁ : ⌊X⌋₊ = Y / 2 := by
      dsimp [X]
      rw [Nat.floor_div_ofNat, Nat.floor_natCast]
    have hf₂ : ⌊2*X⌋₊ = Y := by rw [heq, Nat.floor_natCast]
    have hb := hBand X hXQ (heq ▸ hYN')
    rw [hf₁,hf₂] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hxN hδ) hA)





  have dyadic_log_le {N : ℕ} (hN : 1 ≤ N) :
      (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have hpow : (2:ℝ) ^ Nat.log 2 N ≤ (N:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow

  have eventually_cost (A η : ℝ) (hA : 0 ≤ A) (hη : 0 < η) :
      ∀ᶠ N : ℕ in atTop, (2 + A * (Nat.log 2 N : ℝ)) ≤ (N:ℝ)^η ∧
        Real.log N ≤ (N:ℝ)^η := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogs := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
    let C := 2 + A / Real.log 2
    have hC : 0 < C := by dsimp [C]; positivity
    have hc := (isLittleO_log_rpow_atTop hη).bound (inv_pos.mpr hC)
    filter_upwards [hlogs, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hc,
      eventually_ge_atTop (1:ℕ)] with N hlog hbound hN
    change 1 ≤ Real.log (N:ℝ) at hlog
    change ‖Real.log (N:ℝ)‖ ≤ C⁻¹ * ‖(N:ℝ)^η‖ at hbound
    rw [Real.norm_of_nonneg (zero_le_one.trans hlog), Real.norm_of_nonneg (by positivity)] at hbound
    have hc' : C * Real.log N ≤ (N:ℝ)^η := by
      apply (le_inv_mul_iff₀ hC).mp at hbound
      simpa [mul_comm] using hbound
    have hlog' := (le_div_iff₀ hlog2).mpr (dyadic_log_le hN)
    have hcl : 0 ≤ A / Real.log 2 := div_nonneg hA hlog2.le
    have hmul := mul_le_mul_of_nonneg_left hlog' hA
    rw [mul_div_left_comm] at hmul
    have hnon := mul_nonneg hcl (zero_le_one.trans hlog)
    dsimp [C] at hc'
    constructor <;> nlinarith only [hmul,hnon,hlog,hc']



  let term (α : ℝ) (m : ℕ) : ℂ :=
    (ArithmeticFunction.vonMangoldt m : ℂ) *
      Complex.exp (((2 * Real.pi * (m:ℝ) * α : ℝ):ℂ) * Complex.I)

  have endpoint {N : ℕ} (α : ℝ) :
      ‖∑ m ∈ range N, term α m‖ ≤ ‖∑ m ∈ Ioc 0 N, term α m‖ + Real.log N := by
    have hieq : (∑ m ∈ Ioc 0 N, term α m) = ∑ m ∈ range (N+1), term α m := by
      apply sum_subset (fun m hm => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hm).2))
      intro m hm hnot
      have hm0 : m = 0 := by
        by_contra h
        have hmN : m < N+1 := mem_range.mp hm
        exact hnot (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h, by omega⟩)
      simp [hm0, term]
    have hterm : ‖term α N‖ ≤ Real.log N := by
      dsimp only [term]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log
    have heq : (∑ m ∈ range N, term α m) = (∑ m ∈ Ioc 0 N, term α m) - term α N := by
      rw [hieq, sum_range_succ, add_sub_cancel_right]
    calc
      _ = ‖(∑ m ∈ Ioc 0 N, term α m) - term α N‖ := congrArg norm heq
      _ ≤ _ := by linarith [norm_sub_le (∑ m ∈ Ioc 0 N, term α m) (term α N), hterm]





  have full_from_dyadic
      (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ, ∀ (N q : ℕ) (a : ℤ) (α : ℝ),
      N₀ ≤ N → 2 ≤ N → 0 < q → q^2 ≤ N → a.natAbs.Coprime q →
      let e := |α - (a:ℝ)/q|
      let B := max (q:ℝ) ((q:ℝ)*(N:ℝ)*e)
      e ≤ 1/((q:ℝ)*Real.sqrt N) → B ≤ (N:ℝ)^(9/20:ℝ) →
      ‖∑ m ∈ range N, term α m‖ ≤ (N:ℝ)^η * (N:ℝ)/Real.sqrt B := by
    let δ : ℝ := η/2
    have hδ : 0 < δ := half_pos hη
    obtain ⟨A,hA,M,hM⟩ := h₁ δ hδ
    obtain ⟨R,hR⟩ := h₂ δ hδ (max M 2)
    obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_cost (2*A) δ (by positivity) hδ)
    refine ⟨max R L,?_⟩
    intro N q a α hN hN2 hq hqN ha e B he hB
    let Q := max (q^2) (max M 2)
    let S : ℝ := (N:ℝ)/Real.sqrt B
    have N1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have Npos : (0:ℝ) < N := zero_lt_one.trans_le N1
    have qpos : (0:ℝ) < q := by exact_mod_cast hq
    have Bpos : 0 < B := qpos.trans_le (le_max_left ..)
    have hS : 1 ≤ S := by
      have hb : B ≤ (N:ℝ) := hB.trans (by simpa using (Real.rpow_le_rpow_of_exponent_le N1 (by norm_num : (9/20:ℝ) ≤ 1)))
      apply (le_div_iff₀ (Real.sqrt_pos.mpr Bpos)).mpr
      simpa using (Real.sqrt_le_sqrt hb).trans (Real.sqrt_le_self_iff.mpr (.inr N1))
    have hQ2 : 2 ≤ Q := (le_max_right M 2).trans (le_max_right (q^2) (max M 2))
    have hQ : 1 ≤ Q := by omega
    have hInit : ∀ Y ≤ N, Y < 2*Q → ‖∑ j ∈ Ioc 0 Y, term α j‖ ≤ (N:ℝ)^δ*S :=
      hR N q a α ((le_max_left ..).trans hN) hN2 hq hqN ha he hB
    have hBand : ∀ X : ℝ, (Q:ℝ) ≤ X → 2*X ≤ N →
        ‖∑ j ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, term α j‖ ≤ (2*A*S)*X^δ := by
      intro X hX hXN
      have hX2 : (2:ℝ) ≤ X := (show (2:ℝ) ≤ (Q:ℝ) by exact_mod_cast hQ2).trans hX
      have hX0 : 0 ≤ X := by linarith
      have hXle : X ≤ (N:ℝ) := by linarith
      have hXq : (q:ℝ)^2 ≤ X :=
        (show (q:ℝ)^2 ≤ (Q:ℝ) by exact_mod_cast (show q^2 ≤ Q from le_max_left ..)).trans hX
      have hMX : (M:ℝ) ≤ X := (show (M:ℝ) ≤ (Q:ℝ) by exact_mod_cast (show M ≤ Q from (le_max_left M 2).trans (le_max_right ..))).trans hX
      have hphase : e ≤ 1/((q:ℝ)*Real.sqrt X) := he.trans
        (one_div_le_one_div_of_le (mul_pos qpos (Real.sqrt_pos.mpr (by linarith)))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXle) qpos.le))
      have h := hM X q a α hMX hX2 hq hXq ha hphase
      have henv := local_envelope N1 hX0 hXle qpos (show 0 ≤ e from abs_nonneg _) hB
      dsimp only at henv h
      exact h.trans ((mul_le_mul_of_nonneg_left henv (by positivity : 0 ≤ A*X^δ)).trans_eq (by ring))
    have hblock := transfer_real_dyadic (term α) Q N hQ ((N:ℝ)^δ*S) (2*A*S) δ
      (by positivity : 0 ≤ 2*A*S) hδ.le hInit hBand
    obtain ⟨hcost, hlog⟩ := hL N ((le_max_right ..).trans hN)
    have hexp : (N:ℝ)^δ * (N:ℝ)^δ = (N:ℝ)^η := by
      rw [← Real.rpow_add Npos, show δ+δ=η by dsimp [δ]; ring]
    rw [mul_div_assoc]
    change _ ≤ (N:ℝ)^η*S
    calc
      _ ≤ ‖∑ j ∈ Ioc 0 N, term α j‖ + Real.log N := endpoint α
      _ ≤ ((N:ℝ)^δ*S + (Nat.log 2 N:ℝ)*(2*A*S*(N:ℝ)^δ)) + (N:ℝ)^δ*S :=
        by linarith [hblock, hlog.trans (le_mul_of_one_le_right (by positivity) hS)]
      _ = (2 + (2*A)*(Nat.log 2 N:ℝ))*((N:ℝ)^δ * S) := by ring
      _ ≤ (N:ℝ)^δ * ((N:ℝ)^δ * S) := mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = _ := by rw [← mul_assoc, hexp]

  intro η hη
  obtain ⟨T,hT⟩ := full_from_dyadic η hη
  refine ⟨T,?_⟩
  intro N q hTn hN a α hq hqN ha he _ hB
  have hb : max (q:ℝ) ((q:ℝ)*(N:ℝ)*|α-(a:ℝ)/q|) ≤ (N:ℝ)^(9/20:ℝ) :=
    hB.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  exact hT N q a α hTn hN hq hqN ha he hb
