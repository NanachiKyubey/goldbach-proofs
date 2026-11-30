import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Cuta48a95ff4471f9a3fbc80b42 :
    (∀ p : ℕ, Nat.Prime p → Odd p → p < 1024 →
      ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ p < q ∧
        q ≤ ⌊(2 * (p : ℝ) + 61 * (Real.log (2 * (p : ℝ)))^2) / 2⌋₊) →
    (∃ b : ℝ, 0 < b ∧ ∀ p : ℕ, Nat.Prime p → Odd p → 1024 ≤ p →
      b * (Real.log (2 * (p : ℝ)))^2 ≤
        (((Finset.Ioc p ⌊(2 * (p : ℝ) + 61 * (Real.log (2 * (p : ℝ)))^2) / 2⌋₊).filter
          (fun q : ℕ => Nat.Prime q ∧ Odd q)).card : ℝ)^2) →
    ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         x1 * x4 ≤ ↑x5.card ^ (2 : ℕ) := by
  classical
  intro small large
  obtain ⟨b, hb, large⟩ := large
  let U (x : ℝ) := (x + 61 * (Real.log x)^2) / 2
  let win (x : ℝ) := (Finset.Ioc ⌊x/2⌋₊ ⌊U x⌋₊).filter fun q => Nat.Prime q ∧ Odd q
  let jump (p : ℕ) := (Finset.Ioc p ⌊U (2*(p:ℝ))⌋₊).filter fun q => Nat.Prime q ∧ Odd q
  let C := (Real.log (4096 : ℝ))^2
  have hC : 0 < C := pow_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4096)) 2
  let a := min (1/C) (b/4)
  have ha : 0 < a := lt_min (one_div_pos.mpr hC) (div_pos hb (by norm_num))
  have ac : a*C ≤ 1 := (le_div_iff₀ hC).mp (min_le_left _ (b/4))
  have ab : a*4 ≤ b := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (min_le_right (1/C) _)
  refine ⟨a, ha, ?_⟩
  intro x hx
  change a * (Real.log x)^2 ≤ ((win x).card : ℝ)^2
  have x1 : 1 ≤ x := by linarith only [hx]
  have x0 := zero_lt_one.trans_le x1
  have half0 : 0 ≤ x/2 := by linarith only [hx]
  have lx := Real.log_nonneg x1
  have short (bound : x ≤ 4096) (hit : (win x).Nonempty) :
      a * (Real.log x)^2 ≤ ((win x).card : ℝ)^2 := by
    have hlog : (Real.log x)^2 ≤ C := pow_le_pow_left₀ lx (Real.log_le_log x0 bound) 2
    have hnat : 1 ≤ (win x).card := Finset.card_pos.mpr hit
    have hcard : (1 : ℝ) ≤ (win x).card := by exact_mod_cast hnat
    calc
      _ ≤ a*C := mul_le_mul_of_nonneg_left hlog ha.le
      _ ≤ 1 := ac
      _ = (1 : ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hcard 2
  by_cases early : x < 6
  · apply short (by linarith only [early])
    refine ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, by decide, by decide⟩⟩
    · exact (Nat.floor_lt half0).mpr (by change x/2 < (3:ℝ); linarith only [early])
    · apply Nat.le_floor
      change (3 : ℝ) ≤ (x + 61*(Real.log x)^2)/2
      have l2 : (1/2 : ℝ) ≤ Real.log 2 := calc
        _ = 1-(2:ℝ)⁻¹ := by norm_num
        _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by norm_num)
      have hl := l2.trans (Real.log_le_log (by norm_num) hx)
      have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 2
      linarith only [hx, hs]
  have hx6 : (6 : ℝ) ≤ x := le_of_not_gt early
  let m := ⌊x/2⌋₊
  let S := (Finset.range (m+1)).filter fun n => Nat.Prime n ∧ Odd n
  have three : 3 ≤ m := Nat.le_floor (by change (3:ℝ) ≤ x/2; linarith only [hx6])
  have threeMem : 3 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le three), by decide, by decide⟩
  let p := S.max' ⟨3,threeMem⟩
  have pin : p ∈ S := Finset.max'_mem _ _
  obtain ⟨pin', pp, po⟩ := Finset.mem_filter.mp pin
  have pm : p ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp pin')
  have latest {r : ℕ} (after : p < r) (rp : Nat.Prime r) (ro : Odd r) : m < r := by
    by_contra! h
    have member : r ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), rp, ro⟩
    exact (not_le_of_gt after) (Finset.le_max' _ _ member)
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from pp.pos)
  have twoPos : (1:ℝ) ≤ 2*(p:ℝ) := by linarith only [p1]
  have left : 2*(p:ℝ) ≤ x := by
    have h := (Nat.le_floor_iff half0).mp pm
    linarith only [h]
  obtain ⟨r, rp, after, rend⟩ := Nat.exists_prime_lt_and_le_two_mul p pp.ne_zero
  have ro : Odd r := rp.odd_of_ne_two (by have := pp.two_le; omega)
  have xr := (Nat.floor_lt half0).mp (latest after rp ro)
  have rend' : (r:ℝ) ≤ 2*(p:ℝ) := by exact_mod_cast rend
  have x4 : x < 4*(p:ℝ) := by linarith only [xr, rend']
  have lp := Real.log_nonneg twoPos
  have logMono := Real.log_le_log (zero_lt_one.trans_le twoPos) left
  have sqMono := pow_le_pow_left₀ lp logMono 2
  have endMono : U (2*(p:ℝ)) ≤ U x := by dsimp [U]; linarith only [left, sqMono]
  have subset : jump p ⊆ win x := by
    intro q hq
    obtain ⟨interval, qp, qo⟩ := Finset.mem_filter.mp hq
    obtain ⟨pq, ub⟩ := Finset.mem_Ioc.mp interval
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨latest pq qp qo, ub.trans (Nat.floor_mono endMono)⟩, qp, qo⟩
  by_cases ps : p < 1024
  · have ps' : (p:ℝ) < 1024 := by exact_mod_cast ps
    apply short (by linarith only [x4, ps'])
    obtain ⟨q, qp, qo, pq, qe⟩ := small p pp po ps
    exact ⟨q, subset (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pq,qe⟩,qp,qo⟩)⟩
  · have lower : b*(Real.log (2*(p:ℝ)))^2 ≤ ((jump p).card:ℝ)^2 :=
      large p pp po (le_of_not_gt ps)
    have xx : x ≤ (2*(p:ℝ))^2 := by
      nlinarith only [x4, mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr p1)]
    have logx : Real.log x ≤ 2*Real.log (2*(p:ℝ)) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log x0 xx
    have count : ((jump p).card : ℝ) ≤ (win x).card := by exact_mod_cast Finset.card_le_card subset
    calc
      _ ≤ a*(2*Real.log (2*(p:ℝ)))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lx logx 2) ha.le
      _ = (a*4)*(Real.log (2*(p:ℝ)))^2 := by ring
      _ ≤ b*(Real.log (2*(p:ℝ)))^2 := mul_le_mul_of_nonneg_right ab (sq_nonneg _)
      _ ≤ ((jump p).card:ℝ)^2 := lower
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) count 2
