import Mathlib
import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge

open MeasureTheory Finset

-- Route: each exceptional even n has zero Fourier coefficient, so by the verified major-arc floor
-- (Conjectures.Goldbach.ArcMajorFloor) and the coefficient identity of
-- Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge, the remaining arcs contribute at most -cn.
-- Once the original major arcs lie inside the widened arcs, the remaining arcs split into the widened
-- remainder and the deep minor arcs. Squaring and summing over (X,2X] charges every exception c^2 X^2
-- against the two negative energies below, so o(X^(5/2)) for both gives o(sqrt X) exceptions.
-- child 1 zh: 扩宽弧区（分母至 n 的 1/3 次幂）去掉原主弧后，(X,2X] 内各偶数 n 的负积分贡献平方和为 o(X^(5/2))。
-- child 1 en: On the widened arcs (denominators up to n^(1/3)) minus the original major arcs, the squared negative parts over even n in (X,2X] sum to o(X^(5/2)).
-- child 2 zh: 扩宽弧区之外的深次弧上，(X,2X] 内各偶数 n 的负积分贡献平方和为 o(X^(5/2))。
-- child 2 en: On the deep minor arcs outside the widened arcs, the squared negative parts over even n in (X,2X] sum to o(X^(5/2)).

theorem Conjectures.Cuts.Cut8370e368a34c0d0cb13cc951
    (hwide :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let J := fun (n : ℕ) (A : Set ℝ) =>
        (∫ t in (0:ℝ)..1, A.indicator (fun u => (S n u)^2*E (-(n:ℝ)*u)) t).re
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∑ n ∈ (Finset.Ioc X (2*X)).filter Even, (max 0 (-J n (wideArcs n \ arcs n)))^2 ≤
          e*(X:ℝ)^2*Real.sqrt (X:ℝ))
    (hdeep :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let J := fun (n : ℕ) (A : Set ℝ) =>
        (∫ t in (0:ℝ)..1, A.indicator (fun u => (S n u)^2*E (-(n:ℝ)*u)) t).re
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∑ n ∈ (Finset.Ioc X (2*X)).filter Even, (max 0 (-J n (wideArcs n)ᶜ))^2 ≤
          e*(X:ℝ)^2*Real.sqrt (X:ℝ)) :
    (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) := by
  classical
  intro bad ε hε
  letI : DecidablePred bad := Classical.decPred bad
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0
  let E : ℝ → ℂ := fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let F : ℕ → ℝ → ℂ := fun n u =>
    (∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*u))^2*E (-(n:ℝ)*u)
  let Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2
  let A : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
  let Q₁ : ℕ → ℕ := fun n => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let W : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ ((256 * Q₁ n * Q n : ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
  let I : ℕ → Set ℝ → ℂ := fun n B => ∫ t in (0:ℝ)..1, B.indicator (F n) t
  -- the four inputs, restated with the local names
  have hfloor : ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n : ℕ, N ≤ n → Even n → c*(n:ℝ) ≤ (I n (A n)).re :=
    Conjectures.Goldbach.ArcMajorFloor
  have hcoef : ∀ n : ℕ, I n (A n) + I n (A n)ᶜ =
      ((∑ k ∈ Finset.range (n+1), w k * w (n-k) : ℝ) : ℂ) :=
    Conjectures.Goldbach.FourSevenths.Coefficient
  have hW : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ (Finset.Ioc X (2*X)).filter Even, (max 0 (-(I n (W n \ A n)).re))^2 ≤
        e*(X:ℝ)^2*Real.sqrt (X:ℝ) := hwide
  have hD : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ (Finset.Ioc X (2*X)).filter Even, (max 0 (-(I n (W n)ᶜ).re))^2 ≤
        e*(X:ℝ)^2*Real.sqrt (X:ℝ) := hdeep
  -- measurability of the arc systems
  have hmeas : ∀ (R : ℕ) (r : ℕ → ℝ), MeasurableSet {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤R ∧ a≤q ∧
      Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ r q} := by
    intro R r
    have hset : {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤R ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ r q} =
        ⋃ q : ℕ, ⋃ a : ℕ, ({_t : ℝ | 1≤q ∧ q≤R ∧ a≤q ∧ Nat.Coprime a q} ∩
          {t : ℝ | |t-(a:ℝ)/(q:ℝ)| ≤ r q}) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]
    rw [hset]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    exact (MeasurableSet.const _).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hAm : ∀ n, MeasurableSet (A n) := fun n => hmeas (Q n) (fun q => (Q n:ℝ)/((q:ℝ)*(n:ℝ)))
  have hWm : ∀ n, MeasurableSet (W n) := fun n =>
    hmeas (Q₁ n) (fun q => ((256 * Q₁ n * Q n : ℕ):ℝ)/((q:ℝ)*(n:ℝ)))
  have hFi : ∀ n, IntervalIntegrable (F n) volume 0 1 := by
    intro n
    have : Continuous (F n) := by dsimp only [F, E]; fun_prop
    exact this.intervalIntegrable 0 1
  -- the original major arcs lie inside the widened arcs for large n
  have hQ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Q n ≤ Q₁ n := by
    refine ⟨2^104, fun n hn => ?_⟩
    show (Nat.log 2 (n+2))^2 ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    set k := Nat.log 2 (n+2) with hk
    have hpow : 2^k ≤ n+2 := Nat.pow_log_le_self 2 (by omega)
    have hk104 : 104 ≤ k := by
      rw [hk]
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    set m := k / 8 with hm
    have hm13 : 13 ≤ m := by omega
    have hkm : k ≤ 16 * m := by omega
    have hk8 : 8 * m ≤ k := by omega
    have hm2 : m < 2^m := Nat.lt_two_pow_self
    have h1 : k^6 ≤ 2^24 * m^6 := by
      calc k^6 ≤ (16*m)^6 := Nat.pow_le_pow_left hkm 6
        _ = 2^24 * m^6 := by rw [mul_pow]; norm_num
    have h2 : m^6 < 2^(6*m) := by
      calc m^6 < (2^m)^6 := Nat.pow_lt_pow_left hm2 (by norm_num)
        _ = 2^(6*m) := by rw [← pow_mul, mul_comm]
    have h3 : 2^24 * 2^(6*m) * 2 ≤ 2^k := by
      rw [← pow_add, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : k^6 + 2 ≤ n + 2 := by
      have : 2^24 * m^6 < 2^24 * 2^(6*m) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      have h5 : 2 ≤ 2^24 * 2^(6*m) := by
        have : 1 ≤ 2^(6*m) := Nat.one_le_two_pow
        omega
      omega
    have h6 : ((k^2 : ℕ) : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
      by_contra hlt
      have hlt' := not_le.mp hlt
      have hn0 : (0:ℝ) ≤ n := by positivity
      have hc : ((n:ℝ)^(1/3:ℝ))^3 = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
      have h7 : ((n:ℝ)^(1/3:ℝ))^3 < ((k^2:ℕ):ℝ)^3 :=
        pow_lt_pow_left₀ hlt' (by positivity) (by norm_num)
      rw [hc] at h7
      have h8 : (n:ℝ) < ((k^6 : ℕ) : ℝ) := by
        have e : ((k^2:ℕ):ℝ)^3 = ((k^6:ℕ):ℝ) := by push_cast; ring
        linarith
      have : n < k^6 := by exact_mod_cast h8
      omega
    exact Nat.le_floor h6
  have hsub : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A n ⊆ W n := by
    obtain ⟨N, hN⟩ := hQ
    refine ⟨N, fun n hn t ht => ?_⟩
    obtain ⟨q, a, hq1, hqQ, haq, hcop, hd⟩ := ht
    have hQQ := hN n hn
    have hQ1 : 1 ≤ Q n := by
      show 1 ≤ (Nat.log 2 (n+2))^2
      have : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact Nat.one_le_pow _ _ this
    refine ⟨q, a, hq1, hqQ.trans hQQ, haq, hcop, hd.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : Q n ≤ 256 * Q₁ n * Q n := by
      have : 1 ≤ 256 * Q₁ n := by omega
      calc Q n = 1 * Q n := (one_mul _).symm
        _ ≤ 256 * Q₁ n * Q n := Nat.mul_le_mul_right _ this
    exact_mod_cast this
  -- split the remaining arcs into the widened remainder and the deep minor arcs
  have hsplit : ∀ n : ℕ, A n ⊆ W n → I n (A n)ᶜ = I n (W n \ A n) + I n (W n)ᶜ := by
    intro n hAW
    have hg : IntervalIntegrable ((A n)ᶜ.indicator (F n)) volume 0 1 :=
      ⟨(hFi n).1.indicator (hAm n).compl, (hFi n).2.indicator (hAm n).compl⟩
    have h := Conjectures.Goldbach.FourSevenths.Coefficient.indicator_integral_split (hWm n) hg
    rw [Set.indicator_indicator, Set.indicator_indicator] at h
    have e1 : W n ∩ (A n)ᶜ = W n \ A n := (Set.sdiff_eq _ _).symm
    have e2 : (W n)ᶜ ∩ (A n)ᶜ = (W n)ᶜ :=
      Set.inter_eq_left.mpr (Set.compl_subset_compl.mpr hAW)
    rw [e1, e2] at h
    exact h.symm
  -- assemble
  obtain ⟨c, N₀, hc, hm⟩ := hfloor
  obtain ⟨N₂, hN₂⟩ := hsub
  have he : 0 < ε * c^2 / 4 := by positivity
  obtain ⟨N₃, hN₃⟩ := hW (ε * c^2 / 4) he
  obtain ⟨N₄, hN₄⟩ := hD (ε * c^2 / 4) he
  refine ⟨max 1 (max N₀ (max N₂ (max N₃ N₄))), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_of_max_le_left hX
  have hXN₀ : N₀ ≤ X := le_trans (le_max_left _ _) (le_of_max_le_right hX)
  have hXN₂ : N₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_of_max_le_right hX)
  have hXN₃ : N₃ ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_of_max_le_right hX)
  have hXN₄ : N₄ ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_of_max_le_right hX)
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let B := @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))
  let T := (Finset.Ioc X (2*X)).filter Even
  let a : ℕ → ℝ := fun n => max 0 (-(I n (W n \ A n)).re)
  let b : ℕ → ℝ := fun n => max 0 (-(I n (W n)ᶜ).re)
  have hBT : B ⊆ T := fun n hn =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2.1⟩
  have hpoint : ∀ n ∈ B, (c*(X:ℝ))^2 ≤ 2*(a n)^2 + 2*(b n)^2 := by
    intro n hn
    obtain ⟨hnI, _, hev, hbad⟩ := Finset.mem_filter.mp hn
    have hXn : X < n := (Finset.mem_Ioc.mp hnI).1
    have hconv : (∑ k ∈ Finset.range (n+1), w k * w (n-k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
      by_cases hp : Nat.Prime k
      · have hq : ¬ Nat.Prime (n-k) := fun hq => hbad ⟨k, n-k, hp, hq, by omega⟩
        simp [w, hq]
      · simp [w, hp]
    have h0 := hcoef n
    rw [hconv, hsplit n (hN₂ n (by omega))] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_zero, Complex.zero_re] at hre
    have hl := hm n (by omega) hev
    have hXn' : (X:ℝ) ≤ n := by exact_mod_cast hXn.le
    have hcX : c*(X:ℝ) ≤ a n + b n := by
      have h1 : -(I n (W n \ A n)).re ≤ a n := le_max_right _ _
      have h2 : -(I n (W n)ᶜ).re ≤ b n := le_max_right _ _
      nlinarith
    have ha0 : 0 ≤ a n := le_max_left _ _
    have hb0 : 0 ≤ b n := le_max_left _ _
    have hcX0 : 0 ≤ c*(X:ℝ) := by positivity
    nlinarith [sq_nonneg (a n - b n)]
  have hsum : (B.card:ℝ)*(c*(X:ℝ))^2 ≤ ε*c^2*(X:ℝ)^2*Real.sqrt (X:ℝ) := by
    have hTa := hN₃ X hXN₃
    have hTb := hN₄ X hXN₄
    calc (B.card:ℝ)*(c*(X:ℝ))^2 = ∑ _n ∈ B, (c*(X:ℝ))^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ B, (2*(a n)^2 + 2*(b n)^2) := Finset.sum_le_sum hpoint
      _ ≤ ∑ n ∈ T, (2*(a n)^2 + 2*(b n)^2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hBT (fun _ _ _ => by positivity)
      _ = 2*(∑ n ∈ T, (a n)^2) + 2*(∑ n ∈ T, (b n)^2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2*(ε*c^2/4*(X:ℝ)^2*Real.sqrt (X:ℝ)) + 2*(ε*c^2/4*(X:ℝ)^2*Real.sqrt (X:ℝ)) := by
        gcongr
      _ = ε*c^2*(X:ℝ)^2*Real.sqrt (X:ℝ) := by ring
  have hpos : 0 < (c*(X:ℝ))^2 := by positivity
  change (B.card:ℝ) ≤ ε * Real.sqrt (X:ℝ)
  apply le_of_mul_le_mul_right _ hpos
  calc (B.card:ℝ)*(c*(X:ℝ))^2 ≤ ε*c^2*(X:ℝ)^2*Real.sqrt (X:ℝ) := hsum
    _ = ε * Real.sqrt (X:ℝ) * (c*(X:ℝ))^2 := by ring
