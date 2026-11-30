import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset Real

private noncomputable def spline (h u : ℝ) :=
  if u ≤ -h then 1 else if u ≤ 0 then 1-(u+h)^2/(2*h^2)
  else if u < h then (h-u)^2/(2*h^2) else 0

private noncomputable def gate (c a : ℝ) : ℝ := if a ≤ c then 1 else 0
private noncomputable def envelope (a : ℝ) :=
  (gate 1 a + 3*gate (3/4) a + 5*gate (1/2) a + 7*gate (1/4) a)/32

private lemma gate_nonneg (a c : ℝ) : 0 ≤ gate c a := by unfold gate; split <;> norm_num
private lemma env_nonneg (a : ℝ) : 0 ≤ envelope a := by
  unfold envelope
  have := gate_nonneg a 1
  have := gate_nonneg a (3/4)
  have := gate_nonneg a (1/2)
  have := gate_nonneg a (1/4)
  linarith

private lemma quadratic_cap {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) :
    (1-a)^2/2 ≤ envelope a := by
  have cap (t : ℝ) (ht : t ≤ a) : (1-a)^2 ≤ (1-t)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith) 2
  unfold envelope gate
  by_cases hq : a ≤ 1/4
  · have hm : a ≤ 1/2 := by linarith
    have ht : a ≤ 3/4 := by linarith
    simp only [h1,hq,hm,ht,ite_true]
    linarith [cap 0 ha]
  by_cases hm : a ≤ 1/2
  · have ht : a ≤ 3/4 := by linarith
    simp only [h1,hq,hm,ht,ite_true,ite_false]
    linarith [cap (1/4) (le_of_not_ge hq)]
  by_cases ht : a ≤ 3/4
  · simp only [h1,hq,hm,ht,ite_true,ite_false]
    linarith [cap (1/2) (le_of_not_ge hm)]
  · simp only [h1,hq,hm,ht,ite_true,ite_false]
    linarith [cap (3/4) (le_of_not_ge ht)]

private lemma spline_error {h : ℝ} (hh : 0 < h) (u : ℝ) :
    |(if u ≤ 0 then 1 else 0) - spline h u| ≤ envelope (|u|/h) := by
  by_cases hneg : u ≤ -h
  · simpa [spline,hneg,show u ≤ 0 by linarith] using env_nonneg (|u|/h)
  by_cases hout : u < h
  · have h1 : |u|/h ≤ 1 := (div_le_iff₀ hh).mpr (by rw [one_mul]; exact abs_le.mpr ⟨by linarith,hout.le⟩)
    apply le_trans (b := (1-|u|/h)^2/2) _ (quadratic_cap (by positivity) h1)
    apply le_of_eq
    by_cases hleft : u ≤ 0
    · simp only [spline,hneg,hleft,ite_true,ite_false,abs_of_nonpos hleft]
      rw [show (1:ℝ)-(1-(u+h)^2/(2*h^2)) = (u+h)^2/(2*h^2) by ring]
      rw [abs_of_nonneg (show 0 ≤ (u+h)^2/(2*h^2) by positivity)]
      field_simp <;> ring
    · simp only [spline,hneg,hleft,hout,ite_true,ite_false,zero_sub,abs_neg, abs_of_nonneg (le_of_not_ge hleft)]
      rw [abs_of_nonneg (show 0 ≤ (h-u)^2/(2*h^2) by positivity)]
      field_simp <;> ring
  · have hpos : ¬ u ≤ 0 := by linarith
    simpa [spline,hneg,hout,hpos] using env_nonneg (|u|/h)

private lemma card_interval (S : Finset ℕ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ n ∈ S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b) : (S.card:ℝ) ≤ b-a+1 := by
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    let u := S.max' hn
    have hsub : S ⊆ Icc l u := fun n hh => mem_Icc.mpr ⟨S.min'_le n hh,S.le_max' n hh⟩
    have lu : l ≤ u := S.min'_le u (S.max'_mem hn)
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc' : S.card+l ≤ u+1 := by omega
    have hr : (S.card:ℝ) + (l:ℝ) ≤ (u:ℝ)+1 := by exact_mod_cast hc'
    linarith [(h l (S.min'_mem hn)).1,(h u (S.max'_mem hn)).2]
  · rw [not_nonempty_iff_eq_empty.mp hn]; simp; linarith

private lemma gate_count (x h : ℝ) (S : Finset ℕ) (hx : 0<x) (hh : 0<h)
    (hsmall : h ≤ 1/1000) (hpos : ∀ n ∈ S, 0<n) (c : ℝ) (hc : 0≤c) (hc1 : c≤1) :
    ∑ n ∈ S, gate c (|Real.log ((n:ℝ)/x)|/h) ≤ (201/100:ℝ)*c*h*x+1 := by
  classical
  let t := c*h
  have ht : 0 ≤ t := mul_nonneg hc hh.le
  have ht1 : t ≤ 1/1000 := (mul_le_of_le_one_left hh.le hc1).trans hsmall
  let V := S.filter (fun n : ℕ => |Real.log ((n:ℝ)/x)|/h ≤ c)
  have card := card_interval V (x*(1-t)) (x*(1+101/100*t)) (by nlinarith [mul_nonneg hx.le ht]) (by
    intro n hn
    obtain ⟨hs,ha⟩ := mem_filter.mp hn
    have hy : 0 < (n:ℝ)/x := div_pos (by exact_mod_cast hpos n hs) hx
    have hlog := abs_le.mp ((div_le_iff₀ hh).mp ha)
    have lower : Real.exp (-t) ≤ (n:ℝ)/x := (Real.le_log_iff_exp_le hy).mp hlog.1
    have upper : (n:ℝ)/x ≤ Real.exp t := (Real.log_le_iff_le_exp hy).mp hlog.2
    have el : 1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have ep := Real.exp_pos t
    have htpos : 0 < 1-t := by linarith
    have er : Real.exp t ≤ 1/(1-t) := by
      rw [le_div_iff₀ htpos]
      have m := mul_le_mul_of_nonneg_left el ep.le
      rwa [←Real.exp_add,add_neg_cancel,Real.exp_zero] at m
    have frac : 1/(1-t) ≤ 1+101/100*t := by
      rw [div_le_iff₀ htpos]
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    constructor
    · have := (le_div_iff₀ hx).mp (el.trans lower)
      linarith
    · have := (div_le_iff₀ hx).mp (upper.trans (er.trans frac))
      linarith)
  have eqn : (∑ n ∈ S, gate c (|Real.log ((n:ℝ)/x)|/h)) = (V.card:ℝ) := by
    simp [gate,V,←sum_filter]
  rw [eqn]
  dsimp only [t] at card
  linarith only [card]


theorem Conjectures.Cuts.Taska86504c1b9ae73c8928d5e78 : (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → (3 : ℕ) ≤ x2 → ‖∑ x7 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x7) * x4 ↑x7 - ∑ x7 ∈ Finset.Icc (1 : ℕ) ⌊Real.exp ((1 / 2 : ℝ) / √x1) * x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x7 * if Real.log (↑x7 / x1) ≤ -((1 / 2 : ℝ) / √x1) then (1 : ℝ) else if Real.log (↑x7 / x1) ≤ (0 : ℝ) then (1 : ℝ) - (Real.log (↑x7 / x1) + (1 / 2 : ℝ) / √x1) ^ (2 : ℕ) / ((2 : ℝ) * ((1 / 2 : ℝ) / √x1) ^ (2 : ℕ)) else if Real.log (↑x7 / x1) < (1 / 2 : ℝ) / √x1 then ((1 / 2 : ℝ) / √x1 - Real.log (↑x7 / x1)) ^ (2 : ℕ) / ((2 : ℝ) * ((1 / 2 : ℝ) / √x1) ^ (2 : ℕ)) else (0 : ℝ)) * x4 ↑x7‖ ≤ √x1 * ((1 / 4 : ℝ) * Real.log x1)) := by
  classical
  intro x q _ χ hx _
  let s := Real.sqrt x
  let h := (1/2:ℝ)/s
  have hxpos : 0<x := by norm_num at hx; linarith
  have hs : (10000:ℝ) ≤ s := (Real.le_sqrt (by norm_num) hxpos.le).mpr (by norm_num at hx ⊢; exact hx)
  have hspos : 0<s := by linarith
  have hs2 : s*s=x := Real.mul_self_sqrt hxpos.le
  have hh : 0<h := div_pos (by norm_num) hspos
  have hsmall : h ≤ 1/1000 := (div_le_iff₀ hspos).mpr (by linarith)
  have htimes : h*x = s/2 := by rw [←hs2]; dsimp only [h]; field_simp <;> ring
  have hl : 1 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ x by norm_num at hx ⊢; linarith)
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_two_gt_d9]
  let S := Icc 1 ⌊Real.exp h*x⌋₊
  let T := Icc 1 ⌊x⌋₊
  let u (n : ℕ) := Real.log ((n:ℝ)/x)
  let a (n : ℕ) := |u n|/h
  let f (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n:ℝ)*χ (n:ZMod q)
  have hpos (n) (hn : n ∈ S) : 0<n := (mem_Icc.mp hn).1
  have he : 1 ≤ Real.exp h := Real.one_le_exp hh.le
  have hsub : T = S.filter (fun k => u k ≤ 0) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hp,hk'⟩ := mem_Icc.mp hk
      have hkR : (k:ℝ) ≤ x := (Nat.cast_le.mpr hk').trans (Nat.floor_le hxpos.le)
      have hS : k ≤ ⌊Real.exp h*x⌋₊ := Nat.le_floor (hkR.trans (le_mul_of_one_le_left hxpos.le he))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hS⟩,(Real.log_nonpos_iff (by positivity)).mpr ((div_le_one hxpos).mpr hkR)⟩
    · intro hk
      obtain ⟨hS,hlog⟩ := mem_filter.mp hk
      have hkR := (Real.log_nonpos_iff (show 0 ≤ (k:ℝ)/x by positivity)).mp hlog
      exact mem_Icc.mpr ⟨hpos k hS,Nat.le_floor ((div_le_one hxpos).mp hkR)⟩
  have hnorm (k) (hk : k ∈ S) : ‖f k‖ ≤ (1001/1000:ℝ)*Real.log x := by
    have hkr : (k:ℝ) ≤ Real.exp h*x :=
      (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
    have hlg := Real.log_le_log (show 0 < (k:ℝ) by exact_mod_cast hpos k hk) hkr
    rw [Real.log_mul (Real.exp_pos _).ne' hxpos.ne',Real.log_exp] at hlg
    calc
      ‖f k‖ = ArithmeticFunction.vonMangoldt k * ‖χ (k:ZMod q)‖ := by
        simp [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ArithmeticFunction.vonMangoldt k := mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := by linarith
  have count (c : ℝ) (hc : 0≤c) (hc1 : c≤1) := gate_count x h S hxpos hh hsmall hpos c hc hc1
  have mass : (∑ k ∈ S, envelope (a k)) ≤ ((603/80:ℝ)*s+16)/32 := by
    have h1 := count 1 (by norm_num) (by norm_num)
    have h2 := count (3/4) (by norm_num) (by norm_num)
    have h3 := count (1/2) (by norm_num) (by norm_num)
    have h4 := count (1/4) (by norm_num) (by norm_num)
    change (∑ k ∈ S, (gate 1 (a k) + 3*gate (3/4) (a k) + 5*gate (1/2) (a k) + 7*gate (1/4) (a k))/32) ≤ _
    simp only [div_eq_mul_inv, ← sum_mul]
    simp only [sum_add_distrib,← mul_sum]
    dsimp only [a,u]
    nlinarith only [h1,h2,h3,h4,htimes]
  let d := fun k : ℕ => (if u k ≤ 0 then (1:ℝ) else 0) - spline h (u k)
  have hexact :
      (∑ k ∈ T, f k) - (∑ k ∈ S, ((ArithmeticFunction.vonMangoldt k * spline h (u k) : ℝ):ℂ)*χ (k:ZMod q)) =
      ∑ k ∈ S, (d k : ℂ)*f k := by
    rw [hsub,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl; intro k _
    by_cases hc : u k ≤ 0 <;> simp [d,f,hc] <;> ring
  change ‖(∑ k ∈ T, f k) - (∑ k ∈ S, ((ArithmeticFunction.vonMangoldt k * spline h (u k) : ℝ):ℂ)*χ (k:ZMod q))‖ ≤ _
  rw [hexact]
  calc
    _ ≤ ∑ k ∈ S, ‖(d k:ℂ)*f k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, envelope (a k) * ((1001/1000:ℝ)*Real.log x) := by
      apply sum_le_sum; intro k hk
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (spline_error hh (u k)) (hnorm k hk) (norm_nonneg _) (env_nonneg _)
    _ = (∑ k ∈ S, envelope (a k)) * ((1001/1000:ℝ)*Real.log x) := (sum_mul ..).symm
    _ ≤ (((603/80:ℝ)*s+16)/32) * ((1001/1000:ℝ)*Real.log x) := mul_le_mul_of_nonneg_right mass (by positivity)
    _ ≤ s*((1/4:ℝ)*Real.log x) := by
      have hcoeff : (((603/80:ℝ)*s+16)/32)*(1001/1000) ≤ s/4 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ Real.log x by linarith)]
