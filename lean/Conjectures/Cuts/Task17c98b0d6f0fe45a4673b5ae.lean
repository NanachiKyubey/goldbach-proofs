import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

private noncomputable def phase (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)

private theorem short_geometric {q : ℕ} (hq : q.Prime) (z : ℂ)
    (hz : IsPrimitiveRoot z q) (hu : ‖z‖ = 1) (L : ℕ) :
    ‖∑ k ∈ range L, z^(k+1)‖ ≤ (q : ℝ) := by
  let R := Nat.mod L q
  have hp : z^L = z^R := by
    calc
      z^L = z^(R + q * (L/q)) := congrArg (z ^ ·) (Nat.mod_add_div L q).symm
      _ = z^R := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  have heq : (∑ k ∈ range L, z^k) = ∑ k ∈ range R, z^k := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hz.ne_one hq.one_lt))
    rw [geom_sum_mul, geom_sum_mul, hp]
  calc
    _ = ‖(∑ k ∈ range L, z^k) * z‖ := by simp only [sum_mul, pow_succ]
    _ = ‖∑ k ∈ range R, z^k‖ := by rw [heq, norm_mul, hu, mul_one]
    _ ≤ ∑ k ∈ range R, ‖z^k‖ := norm_sum_le _ _
    _ = (R:ℝ) := by simp [norm_pow, hu]
    _ ≤ (q:ℝ) := by exact_mod_cast (Nat.mod_lt L hq.pos).le

private theorem progression_bound {N d q r : ℕ} (hd : 0 < d) (hdq : d < q)
    (hq : q.Prime) (hr : r.Coprime q) :
    ‖∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), phase m ((r : ℝ)/q)‖ ≤ (q:ℝ) := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((d*r : ℕ) : ℂ)/(q : ℂ)))
  have hcop : (d*r).Coprime q :=
    Nat.Coprime.mul_left (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hdq)).symm hr
  have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp_of_coprime _ _ hq.ne_zero hcop
  have hphase (k : ℕ) : phase (d*k) ((r : ℝ)/q) = z^k := by
    unfold phase z
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hu : ‖z‖ = 1 := by
    rw [← pow_one z, ← hphase 1]
    unfold phase
    rw [Complex.norm_exp_ofReal_mul_I]
  by_cases hN : N = 0
  · simp [hN]
  let L := (N-1)/d
  have hsum : (∑ k ∈ range L, phase (d*(k+1)) ((r : ℝ)/q)) =
      ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), phase m ((r:ℝ)/q) := by
    apply sum_bij (fun k _ => d*(k+1))
    · intro k hk
      have hk' : k+1 ≤ (N-1)/d := mem_range.mp hk
      have hb := (Nat.le_div_iff_mul_le hd).mp hk'
      have hp : 0 < d*(k+1) := Nat.mul_pos hd (by omega)
      refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp.ne'⟩⟩
      rw [Nat.mul_comm] at hb
      omega
    · intro k _ j _ he
      have := Nat.eq_of_mul_eq_mul_left hd he
      omega
    · intro m hm
      obtain ⟨hmN, hmD⟩ := mem_filter.mp hm
      obtain ⟨⟨v,rfl⟩, hm0⟩ := Nat.mem_divisors.mp hmD
      cases v with
      | zero => simp at hm0
      | succ k =>
        refine ⟨k, mem_range.mpr ?_, rfl⟩
        change k+1 ≤ (N-1)/d
        apply (Nat.le_div_iff_mul_le hd).mpr
        have hb := mem_range.mp hmN
        rw [Nat.mul_comm] at hb
        omega
    · intro k _
      rfl
  rw [← hsum]
  simpa only [hphase] using short_geometric hq z hz hu L

theorem Conjectures.Cuts.Task17c98b0d6f0fe45a4673b5ae : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * ↑x1 * x2) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ↑(ArithmeticFunction.moebius x2) * Real.log ↑x2; have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range x3, ↑(∑ x6 ∈ x5.divisors with x6 ^ (6 : ℕ) ≤ x3, x2 x6) * x1 x5 x4; ∃ (x4 : ℕ), ∀ x5 ≥ x4, (2 : ℕ) ≤ x5 → ∀ x8 ∈ {x9 ∈ Finset.Icc (2 : ℕ) x5.sqrt | Nat.Prime x9 ∧ x5 ≤ (4 : ℕ) * x9 ^ (2 : ℕ)}, ∀ x10 < x8, x10.Coprime x8 → ‖x3 x5 (↑x10 / ↑x8)‖ ≤ ↑x5 ^ (17 / 24 : ℝ)) := by
  classical
  intro E w short
  have logSmall : ∀ᶠ n : ℕ in Filter.atTop, ‖Real.log (n:ℝ)‖ ≤ 1 * ‖(n:ℝ)^(1/24 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).bound zero_lt_one)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp logSmall
  refine ⟨T, ?_⟩
  intro N hTN hN q hq r _ hr
  obtain ⟨hqI, hqp, hband⟩ := mem_filter.mp hq
  have hqN := (mem_Icc.mp hqI).2
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let D := (Icc 1 N).filter (fun d : ℕ => d^6 ≤ N)
  let x : ℝ := (r : ℝ)/q
  let G := fun d : ℕ => ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), phase m x
  have expand : short N x = ∑ d ∈ D, ((w d : ℝ) : ℂ) * G d := by
    change (∑ m ∈ range N, ((∑ d ∈ m.divisors.filter (fun d => d^6 ≤ N), w d : ℝ) : ℂ) * phase m x) = _
    calc
      _ = ∑ m ∈ range N, ∑ d ∈ D, if d ∈ m.divisors then ((w d : ℝ) : ℂ) * phase m x else 0 := by
        apply sum_congr rfl
        intro m hm
        have hset : m.divisors.filter (fun d => d^6 ≤ N) = D.filter (fun d => d ∈ m.divisors) := by
          ext d
          simp only [D, mem_filter, mem_Icc]
          constructor
          · rintro ⟨hd,hpow⟩
            obtain ⟨hdvd, hm0⟩ := Nat.mem_divisors.mp hd
            exact ⟨⟨⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd).trans (mem_range.mp hm).le⟩, hpow⟩,hd⟩
          · rintro ⟨⟨_,hpow⟩,hd⟩
            exact ⟨hd,hpow⟩
        rw [hset, Complex.ofReal_sum, sum_mul, sum_filter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        simp only [G, mul_sum, sum_filter, mul_ite, mul_zero]
  have hroot (d : ℕ) (hd : d ∈ D) : (d:ℝ) ≤ (N:ℝ)^(1/6 : ℝ) := by
    have hp : (d:ℝ)^6 ≤ (N:ℝ) := by exact_mod_cast (mem_filter.mp hd).2
    calc
      _ = ((d:ℝ)^6)^((6:ℝ)⁻¹) := by
        simpa only [Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast (Nat.cast_nonneg d) (by decide : (6:ℕ) ≠ 0)).symm
      _ ≤ _ := by simpa only [one_div] using Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ (6:ℝ)⁻¹)
  have hD : (D.card : ℝ) ≤ (N:ℝ)^(1/6 : ℝ) := by
    have sub : D ⊆ Icc 1 ⌊(N:ℝ)^(1/6 : ℝ)⌋₊ := by
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,
        (Nat.le_floor_iff (by positivity)).mpr (hroot d hd)⟩
    have hc := card_le_card sub
    rw [Nat.card_Icc] at hc
    have hc' : D.card ≤ ⌊(N:ℝ)^(1/6 : ℝ)⌋₊ := by omega
    exact (show (D.card:ℝ) ≤ (⌊(N:ℝ)^(1/6 : ℝ)⌋₊ : ℝ) by exact_mod_cast hc').trans (Nat.floor_le (by positivity))
  have hlog : Real.log (N:ℝ) ≤ (N:ℝ)^(1/24 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
      abs_of_nonneg (Real.rpow_nonneg hn.le _), one_mul] using hT N hTN
  have hw (d : ℕ) (hd : d ∈ D) : ‖((w d : ℝ) : ℂ)‖ ≤ (N:ℝ)^(1/24 : ℝ) := by
    obtain ⟨hd1,hdN⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hmoe : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    have hd1' : 1 ≤ (d:ℝ) := by exact_mod_cast hd1
    have hlogd := Real.log_nonneg hd1'
    change ‖(((ArithmeticFunction.moebius d : ℝ)*Real.log (d:ℝ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlogd]
    calc
      _ ≤ 1 * Real.log (d:ℝ) := mul_le_mul_of_nonneg_right hmoe hlogd
      _ ≤ (N:ℝ)^(1/24 : ℝ) := by
        rw [one_mul]
        exact (Real.log_le_log (by positivity) (by exact_mod_cast hdN)).trans hlog
  have hG (d : ℕ) (hd : d ∈ D) : ‖G d‖ ≤ (N:ℝ)^(1/2 : ℝ) := by
    have hdpos := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hd6 := (mem_filter.mp hd).2
    have hdq : d < q := by
      by_contra! hle
      have hq4 : 4 < q^4 := lt_of_lt_of_le (by decide : 4 < 2^4) (Nat.pow_le_pow_left hqp.two_le 4)
      have hlt : 4*q^2 < q^6 := by
        calc
          _ < q^4*q^2 := Nat.mul_lt_mul_of_pos_right hq4 (pow_pos hqp.pos 2)
          _ = _ := by ring
      exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 6).trans (hd6.trans hband))) hlt
    have h := progression_bound (N:=N) hdpos hdq hqp hr
    rw [← Real.sqrt_eq_rpow]
    exact h.trans <| (show (q:ℝ) ≤ (N.sqrt:ℝ) by exact_mod_cast hqN).trans Real.nat_sqrt_le_real_sqrt
  change ‖short N x‖ ≤ _
  rw [expand]
  calc
    _ ≤ ∑ d ∈ D, ‖((w d : ℝ) : ℂ) * G d‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ D, (N:ℝ)^(1/24 : ℝ) * (N:ℝ)^(1/2 : ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul]
      exact mul_le_mul (hw d hd) (hG d hd) (norm_nonneg _) (Real.rpow_nonneg hn.le _)
    _ = (D.card : ℝ)*((N:ℝ)^(1/24 : ℝ) * (N:ℝ)^(1/2 : ℝ)) := by simp
    _ ≤ (N:ℝ)^(1/6 : ℝ)*((N:ℝ)^(1/24 : ℝ) * (N:ℝ)^(1/2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, ← Real.rpow_add hn]; norm_num
