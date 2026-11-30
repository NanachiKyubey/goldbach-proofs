import Mathlib
import Conjectures.Goldbach.PacketSparseLagBudget

open Conjectures.Goldbach.PacketSparseLagBudget_aux

-- child 1 zh: 在剩余偶位移上，用同一二进块内的余弦系数均值加权相关性误差，二倍和最终至多为 n/73728。
-- child 1 en: On the remaining even lags, twice the sum of correlation errors weighted by the block mean cosine coefficient is eventually at most n/73728.
-- child 2 zh: 在相同剩余位移上，将余弦系数减去本块均值后加权相关性误差，二倍和最终至多为 n/73728。
-- child 2 en: On the same lags, twice the sum of correlation errors weighted by the deviation from the block mean cosine coefficient is eventually at most n/73728.
theorem Conjectures.Cuts.Cutd1a0fb33e23a2abcea5421a2 (meanBound : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); let F (n : ℕ) := (Finset.Icc (x6 n ^ 2 + 1) n).filter (fun h => Even h ∧ h ≤ n.sqrt.sqrt);
    let R (n : ℕ) := F n \ (F n).filter (fun h => h < ⌊Real.exp ((x6 n : ℝ)/16)⌋₊);
    let D (n h : ℕ) := x10 n h (x5 n) - (↑(n+1-h):ℝ) * x11 h;
    let M (n h : ℕ) := let J := (R n).filter (fun k => Nat.log 2 k = Nat.log 2 h);
      (∑ k ∈ J, x9 n k) / (J.card : ℝ);
    ∃ N : ℕ, ∀ n ≥ N, Even n → 2 * (∑ h ∈ R n, D n h * (M n h)) ≤ (n:ℝ)/73728) (variationBound : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); let F (n : ℕ) := (Finset.Icc (x6 n ^ 2 + 1) n).filter (fun h => Even h ∧ h ≤ n.sqrt.sqrt);
    let R (n : ℕ) := F n \ (F n).filter (fun h => h < ⌊Real.exp ((x6 n : ℝ)/16)⌋₊);
    let D (n h : ℕ) := x10 n h (x5 n) - (↑(n+1-h):ℝ) * x11 h;
    let M (n h : ℕ) := let J := (R n).filter (fun k => Nat.log 2 k = Nat.log 2 h);
      (∑ k ∈ J, x9 n k) / (J.card : ℝ);
    ∃ N : ℕ, ∀ n ≥ N, Even n → 2 * (∑ h ∈ R n, D n h * (x9 n h - M n h)) ≤ (n:ℝ)/73728) : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if Even x16 then if x16 ≤ x13.sqrt.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ) else (0 : ℝ)) ≤ ↑x13 / (18432 : ℝ)) := by
  have wheel_term_bound (x y v w : ℝ) (hw : |w| ≤ 4) :
      (x - y*w)*v ≤ |x*v| + 4*|y*v| := by
    calc
      _ = x*v - w*(y*v) := by ring
      _ ≤ |x*v| + |w*(y*v)| := by linarith [le_abs_self (x*v), neg_le_abs (w*(y*v))]
      _ ≤ _ := by simp only [abs_mul w (y*v)]; exact add_le_add_right (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) _

  have sparse_excess (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Finset ℕ) (a w : ℕ → ℝ),
        (F.card : ℝ) ≤ Real.exp ((length n : ℝ)/16) →
        (∀ k ≤ n, |a k| ≤ 4*(1+Real.log n)) →
        (∀ h ∈ F, |w h| ≤ 4) →
        2 * (∑ h ∈ F, (correlation n h a - (↑(n+1-h) : ℝ) * w h) *
          cosineMoment n h) ≤ ε*n := by
    obtain ⟨N, H⟩ := sparseLagBudget (ε/10) (by positivity)
    refine ⟨max 1 N, ?_⟩
    intro n hn F a w hF ha hw
    have hn1 : 1 ≤ n := by omega
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
    have hA := H n (by omega) F a hF ha
    have hB := H n (by omega) F (fun _ => 1) hF (by intro k hk; simp; linarith)
    have step := Finset.sum_le_sum (s := F) (fun h hh =>
      wheel_term_bound (correlation n h a) (↑(n+1-h)) (cosineMoment n h) (w h) (hw h hh))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at step
    change (∑ h ∈ F, |(∑ _k ∈ Finset.range (n+1-h), (1:ℝ)*1) * cosineMoment n h|) ≤ _ at hB
    simp at hB
    simp only [abs_mul, Nat.abs_cast] at step hA
    linarith

  let blockMean (R : Finset ℕ) (v : ℕ → ℝ) (h : ℕ) : ℝ :=
    let block := R.filter (fun k => Nat.log 2 k = Nat.log 2 h)
    (∑ k ∈ block, v k) / block.card

  have dyadic_remainder (R : ℕ → Finset ℕ) (D V : ℕ → ℕ → ℝ)
      (meanBound : ∃ N : ℕ, ∀ n ≥ N, Even n →
        2 * (∑ h ∈ R n, D n h * blockMean (R n) (V n) h) ≤ (n:ℝ)/73728)
      (variationBound : ∃ N : ℕ, ∀ n ≥ N, Even n →
        2 * (∑ h ∈ R n, D n h * (V n h - blockMean (R n) (V n) h)) ≤ (n:ℝ)/73728) :
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        2 * (∑ h ∈ R n, D n h * V n h) ≤ (n:ℝ)/36864 := by
    obtain ⟨N₁, hm⟩ := meanBound
    obtain ⟨N₂, hv⟩ := variationBound
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn he
    specialize hm n (by omega) he
    specialize hv n (by omega) he
    simp only [mul_sub, Finset.sum_sub_distrib] at hv
    linarith

  intro primeWeight Q arcs low high L K B V A W
  let F (n : ℕ) := (Finset.Icc (L n ^ 2 + 1) n).filter
    (fun h => Even h ∧ h ≤ n.sqrt.sqrt)
  let E (n : ℕ) := (F n).filter (fun h => h < ⌊Real.exp ((L n : ℝ)/16)⌋₊)
  let term (n h : ℕ) := (A n h (high n) - (↑(n+1-h) : ℝ) * W h) * V n h
  have remaining : ∃ N : ℕ, ∀ n ≥ N, Even n →
      2 * (∑ h ∈ F n \ E n, term n h) ≤ (n : ℝ)/36864 := by
    exact dyadic_remainder (fun n => F n \ E n) (fun n h => A n h (high n) - (↑(n+1-h):ℝ) * W h) V meanBound variationBound
  obtain ⟨N₁, hs⟩ := sparse_excess (1/36864) (by norm_num)
  obtain ⟨N₂, hr⟩ := remaining
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro n hn he
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_nonneg hn1
  have hc : ((E n).card : ℝ) ≤ Real.exp ((L n : ℝ)/16) := by
    have hsub : E n ⊆ Finset.range ⌊Real.exp ((L n : ℝ)/16)⌋₊ :=
      fun h hh => Finset.mem_range.mpr (Finset.mem_filter.mp hh).2
    have hc' := Finset.card_le_card hsub
    rw [Finset.card_range] at hc'
    exact le_trans (by exact_mod_cast hc') (Nat.floor_le (Real.exp_pos _).le)
  have ha (k : ℕ) (hk : k ≤ n) : |high n k| ≤ 4*(1+Real.log n) := by
    dsimp only [high, low, primeWeight]
    by_cases hcut : k^3 ≤ n
    · simp [hcut]; linarith
    · simp only [hcut, ite_false, sub_zero]
      split
      next hp =>
        have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hp.one_lt.le
        rw [abs_of_nonneg (Real.log_nonneg hk1)]
        have := Real.log_le_log (by linarith : 0 < (k:ℝ)) (show (k:ℝ) ≤ n by exact_mod_cast hk)
        linarith
      next => simp; linarith
  have hw (h : ℕ) (_ : h ∈ E n) : |W h| ≤ 4 := by
    dsimp [W]; split_ifs <;> norm_num
  have hs' : 2 * (∑ h ∈ E n, term n h) ≤ (1/36864:ℝ)*n :=
    hs n (by omega) (E n) (high n) W hc ha hw
  have hr' := hr n (by omega) he
  have hEF : E n ⊆ F n := Finset.filter_subset _ _
  have hd := Finset.sum_sdiff hEF (f := term n)
  change (∑ h ∈ F n \ E n, term n h) + (∑ h ∈ E n, term n h) = _ at hd
  have hsum : 2 * (∑ h ∈ F n, term n h) ≤ (n:ℝ)/18432 := by linarith
  convert hsum using 1; simp [F, term, Finset.sum_filter, ite_and]
