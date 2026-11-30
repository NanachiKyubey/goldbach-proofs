import Mathlib
import Conjectures.Goldbach.Type2MovingDiagonalMoment

open Finset GoldbachTransitionSquare TypeTwoDiagonal

private noncomputable def edge (m : ℕ) : ℕ := ⌊(m:ℝ)^(2/3:ℝ)⌋₊
private noncomputable def moment (m : ℕ) : ℝ :=
  (‖pairIntegral (deep m) m (full m (cutoffU m) (cutoffU m) (cutoffL m))
    (full m (cutoffU m) (cutoffB m) (edge m))‖ / (m:ℝ))^2

private theorem pointwise : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    moment n ≤ K * (n:ℝ)^(1/256:ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := fine_divisor_envelope
  let D := 3072*C^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(2*D^2)^2, by positivity, ?_⟩
  intro n hn
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hweight (a b k : ℕ) (hk : k ≤ n) : |full n (cutoffU n) a b k| ≤ D*(scale n)^3 := by
    have h := band_uniform_bound n (cutoffU n) a b k hk hn (hdiv n)
      (fun t => le_of_eq (abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := t))))
    have hl : Real.log (n:ℝ) ≤ 3072*scale n :=
      (Real.log_le_rpow_div (x := (n:ℝ)) (Nat.cast_nonneg _) (by norm_num : (0:ℝ)<1/3072)).trans_eq
        (by unfold scale; ring)
    exact h.trans ((mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_eq (by dsimp [D,scale]; ring))
  have henergy (a b : ℕ) : (∑ k ∈ range (n+1), (full n (cutoffU n) a b k)^2) ≤
      ((n:ℝ)+1) * (D*(scale n)^3)^2 := by
    calc
      _ ≤ ∑ _k ∈ range (n+1), (D*(scale n)^3)^2 := by
        apply sum_le_sum
        intro k hk
        have h := hweight a b k (Nat.le_of_lt_succ (mem_range.mp hk))
        simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by simp
  let J := pairIntegral (deep n) n (full n (cutoffU n) (cutoffU n) (cutoffL n))
    (full n (cutoffU n) (cutoffB n) (edge n))
  have hpair := pairIntegral_le_energy (deep n) (wide_measurable _ _ _).compl n
    (full n (cutoffU n) (cutoffU n) (cutoffL n)) (full n (cutoffU n) (cutoffB n) (edge n))
    (show (0:ℝ)<1 by norm_num)
  have hJ : ‖J‖ ≤ ((n:ℝ)+1) * (D*(scale n)^3)^2 := by
    simp only [one_mul,inv_one] at hpair
    dsimp only [J]
    linarith only [hpair,henergy (cutoffU n) (cutoffL n),henergy (cutoffB n) (edge n)]
  have hratio : ‖J‖/(n:ℝ) ≤ 2 * (D*(scale n)^3)^2 := by
    apply (div_le_iff₀ hn0).mpr
    exact hJ.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (sq_nonneg (D*(scale n)^3))])
  change (‖J‖/(n:ℝ))^2 ≤ _
  calc
    _ ≤ (2*(D*(scale n)^3)^2)^2 := pow_le_pow_left₀ (by positivity) hratio 2
    _ = (2*D^2)^2 * (scale n)^12 := by ring
    _ = _ := by rw [scale_power]; norm_num

private lemma jumps_count (f : ℕ → ℕ) (hf : Monotone f) (h : ℕ) :
    ((range h).filter (fun j => f (j+1) ≠ f j)).card + f 0 ≤ f h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [range_add_one,filter_insert]
    by_cases e : f (h+1) = f h
    · rw [ite_eq_right (not_not.mpr e), e]
      exact ih
    · have hn : h ∉ (range h).filter (fun j => f (j+1) ≠ f j) :=
        fun z => Nat.lt_irrefl h (mem_range.mp (mem_filter.mp z).1)
      rw [ite_eq_left e,card_insert_of_notMem hn]
      have hlt : f h < f (h+1) := lt_of_le_of_ne (hf (Nat.le_succ h)) (Ne.symm e)
      exact (by simpa only [Nat.add_right_comm] using Nat.add_le_add_right ih 1 :
        ((range h).filter (fun j => f (j+1) ≠ f j)).card + 1 + f 0 ≤ f h + 1).trans hlt

private lemma jump_bound (n H : ℕ) (hH : 1 ≤ H) :
    (((range H).filter (fun j => edge (n+2*j+2) ≠ edge (n+2*j))).card : ℝ) ≤
      3 * (H:ℝ)^(2/3:ℝ) := by
  let f := fun j : ℕ => edge (n+2*j)
  have hf : Monotone f := by
    intro a b hab
    apply Nat.floor_mono
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
    exact_mod_cast (show n+2*a ≤ n+2*b by omega)
  have h := jumps_count f hf H
  have eqstep (j : ℕ) : f (j+1) = edge (n+2*j+2) := by dsimp [f]; congr 1
  simp only [eqstep] at h
  have hc : (((range H).filter (fun j => edge (n+2*j+2) ≠ edge (n+2*j))).card : ℝ)
      + (edge n : ℝ) ≤ (edge (n+2*H) : ℝ) := by
    dsimp only [f, Nat.mul_zero, Nat.add_zero] at h
    exact_mod_cast h
  have hdown := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (n+2*H)) (2/3:ℝ))
  have hup := Nat.lt_floor_add_one ((n:ℝ)^(2/3:ℝ))
  have hs := Real.rpow_add_le_add_rpow (Nat.cast_nonneg n) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg H))
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 1)
  have htwo : (2:ℝ)^(2/3:ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hlarge : 1 ≤ (H:ℝ)^(2/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hH) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)] at hs
  change ((edge (n+2*H) : ℕ):ℝ) ≤ _ at hdown
  push_cast at hdown
  change _ < (edge n : ℝ) + 1 at hup
  linarith [mul_le_mul_of_nonneg_right htwo (show 0 ≤ (H:ℝ)^(2/3:ℝ) by positivity)]


theorem Conjectures.Cuts.Taskf967ea0bac614ab3bd6d264c : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ); ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → Even x11 → ∑ x14 ∈ Finset.range (x11.sqrt + (2 : ℕ)) with ¬x1 (x11 + (2 : ℕ) * x14 + (2 : ℕ)) (2 / 3 : ℝ) = x1 (x11 + (2 : ℕ) * x14) (2 / 3 : ℝ), x8 (x11 + (2 : ℕ) * x14) ≤ x9 * (↑x11 : ℝ) ^ (-(13 / 512 : ℝ)) * (↑(x11.sqrt + (2 : ℕ)) : ℝ)) := by
  classical
  obtain ⟨K,hK,hpoint⟩ := pointwise
  refine ⟨15*K, by positivity, 2, ?_⟩
  intro n hn _
  let H := n.sqrt + 2
  let jumps := (range H).filter (fun j => edge (n+2*j+2) ≠ edge (n+2*j))
  change ∑ j ∈ jumps, moment (n+2*j) ≤ (15*K) * (n:ℝ)^(-(13/512):ℝ) * (H:ℝ)
  have hH : 1 ≤ H := by dsimp [H]; omega
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hupper (j) (hj : j ∈ jumps) : moment (n+2*j) ≤
      (5*K)*(n:ℝ)^(1/256:ℝ) := by
    have hjH := mem_range.mp (mem_filter.mp hj).1
    have hs : n.sqrt ≤ n := Nat.sqrt_le_self n
    have hle : n+2*j ≤ 5*n := by dsimp only [H] at hjH; omega
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (n+2*j))
      (show ((n+2*j:ℕ):ℝ) ≤ 5*(n:ℝ) by exact_mod_cast hle) (by norm_num : (0:ℝ)≤1/256)
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)] at hpow
    have h5 : (5:ℝ)^(1/256:ℝ) ≤ 5 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    calc
      _ ≤ K*((n+2*j:ℕ):ℝ)^(1/256:ℝ) := hpoint _ (by omega)
      _ ≤ K*(5*(n:ℝ)^(1/256:ℝ)) := by gcongr; exact hpow.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
      _ = _ := by ring
  have hcard := jump_bound n H hH
  have hnH : (n:ℝ) ≤ (H:ℝ)^2 := by
    have h := Nat.lt_succ_sqrt' n
    exact_mod_cast (h.le.trans (Nat.pow_le_pow_left (show n.sqrt.succ ≤ H by dsimp [H]; omega) 2))
  have hscale : (H:ℝ)^(2/3:ℝ) * (n:ℝ)^(15/512:ℝ) ≤ (H:ℝ) := by
    have hs := Real.rpow_le_rpow (Nat.cast_nonneg n) hnH (by norm_num : (0:ℝ)≤15/512)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg H)] at hs
    calc
      _ ≤ (H:ℝ)^(2/3:ℝ) * (H:ℝ)^(2*(15/512):ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.cast_ofNat] using hs
      _ = (H:ℝ)^((2/3:ℝ)+2*(15/512)) :=
        (Real.rpow_add (show 0 < (H:ℝ) by linarith) _ _).symm
      _ ≤ (H:ℝ) := Real.rpow_le_self_of_one_le hHr (by norm_num)
  calc
    _ ≤ ∑ _j ∈ jumps, (5*K)*(n:ℝ)^(1/256:ℝ) := sum_le_sum hupper
    _ = (jumps.card:ℝ) * ((5*K)*(n:ℝ)^(1/256:ℝ)) := by simp
    _ ≤ (3*(H:ℝ)^(2/3:ℝ)) * ((5*K)*(n:ℝ)^(1/256:ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((15*K)*(n:ℝ)^(-(13/512):ℝ)) * ((H:ℝ)^(2/3:ℝ) * (n:ℝ)^(15/512:ℝ)) := by
      have he : (n:ℝ)^(1/256:ℝ) = (n:ℝ)^(-(13/512):ℝ) * (n:ℝ)^(15/512:ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
