import Goldbach.DoubleSieve3SignAuxMass

/-!
# Double sieve 3 sign certificate: the overshoot terms of `ds3RMassK` against their ceilings

`ds3RMassK (ds3TableOf T1 T2 T3 T4) 5 ≤ ds3RChunk0 T1 T2 T3 T4 68 105 / 10^30` and
`ds3RMassK (ds3TableOf T1 T2 T3 T4) 2 ≤ ds3RChunk2 T1 T2 T3 T4 / 10^30` for well-formed data
(`ds3RMassK_five_le`, `ds3RMassK_two_le`). Each term of `ds3RMassK` (a `k`-cell list of
`ds3OverBoxes k`, `k = 5, 2`) is at most its ceiling `ds3RTerm5` / `ds3RTerm2` divided by `10^30`, and the
chunk sums are the sums of the ceilings in the order of `dsBoxesBetween` (`ds3BoxSum_eq`).

The symmetric chord numerator `e_k - (σ/k) e_{k-1} + (σ/k) e_{k-2}` is evaluated by the kernel as the
natural number `k e_k + σ e_{k-2} - σ e_{k-1}` (divided by `k`); a truncated subtraction can only
increase the ceiling (`nat_sub_ge`).
-/

namespace Goldbach.DS3Sign

open Goldbach

theorem nat_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have : a - b = 0 := by omega
    rw [this]
    have : (a : ℝ) < b := by exact_mod_cast (not_le.mp h)
    simp only [Nat.cast_zero]; linarith

/-- The generic ceiling: `r/10^8 · 524 · (w/wd) · A` with `A ≤ num/(k · pb · pc)`, divided by `sy`,
is at most `ds3RTermG / 10^30`. -/
theorem termG_le (k w wd r pb pc sy num ek ek1 ek2 σ : ℕ) (hk : 0 < k) (hwd : 0 < wd)
    (hpb : 0 < pb) (hpc : 0 < pc) (hsy : 0 < sy)
    (hnum : (k : ℝ) * ek + σ * ek2 - σ * ek1 ≤ num) :
    (r : ℝ) / 10 ^ 8 * (524 * ((w : ℝ) / wd)) *
        (((ek : ℝ) - σ / k * ek1 + σ / k * ek2) / (pb * pc)) / sy ≤
      (ds3RTermG k w wd r pb pc sy num : ℝ) / 10 ^ 30 := by
  have hD : 0 < wd * (k * (pb * (pc * sy))) := by positivity
  have hT : ds3RTermG k w wd r pb pc sy num =
      (524 * 10 ^ 22 * (r * (w * num)) + wd * (k * (pb * (pc * sy))) - 1) /
        (wd * (k * (pb * (pc * sy)))) := rfl
  have hc := ceil_div_mul_ge (524 * 10 ^ 22 * (r * (w * num))) _ hD
  rw [← hT] at hc
  have hc' : ((524 * 10 ^ 22 * (r * (w * num)) : ℕ) : ℝ) ≤
      (ds3RTermG k w wd r pb pc sy num : ℝ) * ((wd * (k * (pb * (pc * sy))) : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hwd' : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hpb' : (0 : ℝ) < pb := by exact_mod_cast hpb
  have hpc' : (0 : ℝ) < pc := by exact_mod_cast hpc
  have hsy' : (0 : ℝ) < sy := by exact_mod_cast hsy
  have h1 : ((ek : ℝ) - σ / k * ek1 + σ / k * ek2) ≤ (num : ℝ) / k := by
    have : ((ek : ℝ) - σ / k * ek1 + σ / k * ek2) = ((k : ℝ) * ek + σ * ek2 - σ * ek1) / k := by
      field_simp
      ring
    rw [this]
    exact div_le_div_of_nonneg_right hnum hk'.le
  calc (r : ℝ) / 10 ^ 8 * (524 * ((w : ℝ) / wd)) * (((ek : ℝ) - σ / k * ek1 + σ / k * ek2) / (pb * pc)) / sy
      ≤ (r : ℝ) / 10 ^ 8 * (524 * ((w : ℝ) / wd)) * (((num : ℝ) / k) / (pb * pc)) / sy := by
        gcongr
    _ = (524 * r * w * num : ℝ) / (10 ^ 8 * ((wd : ℝ) * (k * (pb * (pc * sy))))) := by
        field_simp
    _ ≤ (ds3RTermG k w wd r pb pc sy num : ℝ) / 10 ^ 30 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at hc'
        have := mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ 10 ^ 8 by norm_num)
        nlinarith [this]

/-! ## The overshoot numerator through the evaluator -/

theorem ds3RVal_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (k : ℕ) (b : List ℕ) :
    ds3RVal T1 T2 T3 T4 k b = ds3AccN T1 T2 T3 T4 false b.sum k b % 274877906944 -
      500000000 * (ds3AccN T1 T2 T3 T4 false b.sum k b / 274877906944) := by
  unfold ds3RVal
  rw [ds3SumN_eq, shr_eq]
  rfl

/-- `ds3RNum` of a `k`-cell list of the overshoot shape equals the evaluator's value. -/
theorem rnum_eq {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true) (k : ℕ) (b : List ℕ)
    (hl : b.length = k) (h44 : ∀ x ∈ b, 68 ≤ x) (hp : b.Pairwise (· ≤ ·)) (hs1 : 525 ≤ b.sum + k)
    (hs2 : b.sum ≤ 523) (hk : k ≤ 7) :
    (ds3RNum (ds3TableOf T1 T2 T3 T4) k b : ℝ) = (ds3RVal T1 T2 T3 T4 k b : ℝ) := by
  set v : List (ℕ × ℕ) := b.map fun c => (c, 1) with hv
  have hv1 : v.map Prod.fst = b := by simp [v, Function.comp_def]
  have hv2 : (v.map fun e => e.1 * e.2).sum = b.sum := by simp [v, Function.comp_def]
  have hv3 : (v.map Prod.snd).sum = k := by simp [v, Function.comp_def, hl]
  have key := ds3AccN_spec (tabWF_of hwf) false v (by rw [hv1]; exact hp)
    (by intro e he; simp only [v, List.mem_map] at he; obtain ⟨c, hc, rfl⟩ := he; exact h44 c hc)
    (by simp [v, hl, hk])
  rw [hv1, hv2, hv3] at key
  have hR : ds3RNum (ds3TableOf T1 T2 T3 T4) k b = max (ds3Poly (ds3TableOf T1 T2 T3 T4) false v) 0 := by
    unfold ds3RNum
    rw [List.Pairwise.insertionSort_eq hp]
    rw [if_pos (by refine ⟨hl, ?_, ?_⟩ <;> simp only [ds3H] <;> omega)]
  have hr : ((ds3RVal T1 T2 T3 T4 k b : ℕ) : ℤ) = max (ds3Poly (ds3TableOf T1 T2 T3 T4) false v) 0 := by
    rw [← key, ds3RVal_eq]
    omega
  have : ds3RNum (ds3TableOf T1 T2 T3 T4) k b = ((ds3RVal T1 T2 T3 T4 k b : ℕ) : ℤ) := by rw [hR, hr]
  rw [this]
  simp

/-! ## The five-cell terms -/

theorem ds3RTerm5_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) :
    ds3RTerm5 T1 T2 T3 T4 b = ds3RTermG 5 (ds3IHN (524 - b.sum)) 24 (ds3RVal T1 T2 T3 T4 5 b) b.prod
      (b.map (· + 1)).prod (dsSym b)
      ((5 * ds3Esym (b.map (· + 1)) 5 + (524 - b.sum) * ds3Esym (b.map (· + 1)) 3) -
        (524 - b.sum) * ds3Esym (b.map (· + 1)) 4) := by
  unfold ds3RTerm5
  simp only [ds3SumN_eq, ds3ProdN_eq, ds3MapSucc_eq, ds3SymN_eq, ds3EsV_eq]
  rfl

theorem term5_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true) (b : List ℕ)
    (hb : b ∈ ds3OverBoxes 5) :
    (ds3RNum (ds3TableOf T1 T2 T3 T4) 5 b : ℝ) / ds3Q * (ds3H * ds3IH 5 (ds3H - b.sum)) *
        ds3ASym 5 b / (dsSym b : ℝ) ≤ (ds3RTerm5 T1 T2 T3 T4 b : ℝ) / 10 ^ 30 := by
  obtain ⟨hl, h44, hp, hs1, hs2⟩ := ds3_mem_boxes 5 68 520 523 b hb
  have hR := rnum_eq hwf 5 b hl h44 hp (by omega) hs2 (by norm_num)
  have hpb : 0 < b.prod := prod_pos_of_ge h44
  have hpc : 0 < (b.map (· + 1)).prod := by
    apply prod_pos_of_ge
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h44 y hy; omega
  have hsy : 0 < dsSym b := ds3Sym_pos b
  rw [ds3RTerm5_eq]
  have hnum := nat_sub_ge (5 * ds3Esym (b.map (· + 1)) 5 + (524 - b.sum) * ds3Esym (b.map (· + 1)) 3)
    ((524 - b.sum) * ds3Esym (b.map (· + 1)) 4)
  have key := termG_le 5 (ds3IHN (524 - b.sum)) 24 (ds3RVal T1 T2 T3 T4 5 b) b.prod
    (b.map (· + 1)).prod (dsSym b)
    ((5 * ds3Esym (b.map (· + 1)) 5 + (524 - b.sum) * ds3Esym (b.map (· + 1)) 3) -
      (524 - b.sum) * ds3Esym (b.map (· + 1)) 4)
    (ds3Esym (b.map (· + 1)) 5) (ds3Esym (b.map (· + 1)) 4) (ds3Esym (b.map (· + 1)) 3) (524 - b.sum)
    (by norm_num) (by norm_num) hpb hpc hsy (by push_cast at hnum ⊢; linarith)
  refine le_trans (le_of_eq ?_) key
  rw [hR]
  unfold ds3ASym ds3IH
  have hQ : ((ds3Q : ℕ) : ℝ) = 10 ^ 8 := by norm_num [ds3Q]
  have hH : ((ds3H : ℕ) : ℝ) = 524 := by norm_num [ds3H]
  have h336 : ds3H - b.sum = 524 - b.sum := rfl
  rw [hQ, hH, h336, if_neg (by norm_num), ds3IHN_eq]
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

/-! ## The two-cell terms -/

theorem ds3W2_eq (σ : ℕ) : (@Bool.rec (fun _ => ℕ) 0 1 (Nat.beq σ 1)) = if σ = 1 then 1 else 0 := by
  rw [brec_eq]
  simp only [Nat.beq_eq]

theorem ds3RTerm2_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) :
    ds3RTerm2 T1 T2 T3 T4 b = ds3RTermG 2 (if 524 - b.sum = 1 then 1 else 0) 1 (ds3RVal T1 T2 T3 T4 2 b) b.prod
      (b.map (· + 1)).prod (dsSym b)
      ((2 * ds3Esym (b.map (· + 1)) 2 + (524 - b.sum) * ds3Esym (b.map (· + 1)) 0) -
        (524 - b.sum) * ds3Esym (b.map (· + 1)) 1) := by
  unfold ds3RTerm2
  simp only [ds3SumN_eq, ds3ProdN_eq, ds3MapSucc_eq, ds3SymN_eq, ds3EsV_eq]
  rw [show (Nat.sub 524 b.sum) = 524 - b.sum from rfl, ds3W2_eq]
  rfl

theorem term2_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true) (b : List ℕ)
    (hb : b ∈ ds3OverBoxes 2) :
    (ds3RNum (ds3TableOf T1 T2 T3 T4) 2 b : ℝ) / ds3Q * (ds3H * ds3IH 2 (ds3H - b.sum)) *
        ds3ASym 2 b / (dsSym b : ℝ) ≤ (ds3RTerm2 T1 T2 T3 T4 b : ℝ) / 10 ^ 30 := by
  obtain ⟨hl, h44, hp, hs1, hs2⟩ := ds3_mem_boxes 2 68 523 523 b hb
  have hR := rnum_eq hwf 2 b hl h44 hp (by omega) hs2 (by norm_num)
  have hpb : 0 < b.prod := prod_pos_of_ge h44
  have hpc : 0 < (b.map (· + 1)).prod := by
    apply prod_pos_of_ge
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h44 y hy; omega
  have hsy : 0 < dsSym b := ds3Sym_pos b
  have hσ : 524 - b.sum = 1 := by omega
  rw [ds3RTerm2_eq]
  have hnum := nat_sub_ge (2 * ds3Esym (b.map (· + 1)) 2 + (524 - b.sum) * ds3Esym (b.map (· + 1)) 0)
    ((524 - b.sum) * ds3Esym (b.map (· + 1)) 1)
  have key := termG_le 2 (if 524 - b.sum = 1 then 1 else 0) 1 (ds3RVal T1 T2 T3 T4 2 b) b.prod
    (b.map (· + 1)).prod (dsSym b)
    ((2 * ds3Esym (b.map (· + 1)) 2 + (524 - b.sum) * ds3Esym (b.map (· + 1)) 0) -
      (524 - b.sum) * ds3Esym (b.map (· + 1)) 1)
    (ds3Esym (b.map (· + 1)) 2) (ds3Esym (b.map (· + 1)) 1) (ds3Esym (b.map (· + 1)) 0) (524 - b.sum)
    (by norm_num) (by norm_num) hpb hpc hsy (by push_cast at hnum ⊢; linarith)
  refine le_trans (le_of_eq ?_) key
  rw [hR]
  unfold ds3ASym ds3IH
  have hQ : ((ds3Q : ℕ) : ℝ) = 10 ^ 8 := by norm_num [ds3Q]
  have hH : ((ds3H : ℕ) : ℝ) = 524 := by norm_num [ds3H]
  have h336 : ds3H - b.sum = 524 - b.sum := rfl
  rw [hQ, hH, h336, hσ]
  simp only [Nat.cast_ofNat, Nat.reduceSub, if_true, Nat.cast_one]
  ring

/-! ## The overshoot masses -/

theorem sum_map_div_real {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih, add_div]

/-- **Overshoot mass, five cells.** For well-formed data, `ds3RMassK τ 5 ≤ ds3RChunk0 … 68 105 / 10^30`. -/
theorem ds3RMassK_five_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true) :
    ds3RMassK (ds3TableOf T1 T2 T3 T4) 5 ≤ (ds3RChunk0 T1 T2 T3 T4 68 105 : ℝ) / 10 ^ 30 := by
  have hsum : ds3RChunk0 T1 T2 T3 T4 68 105 = ((ds3OverBoxes 5).map (ds3RTerm5 T1 T2 T3 T4)).sum := by
    have h5 := ds3BoxSum_eq (ds3RTerm5 T1 T2 T3 T4) 5 68 520 523 []
    simp only [List.nil_append] at h5
    rw [show ds3OverBoxes 5 = dsBoxesBetween 5 68 520 523 from rfl, ← h5]
    show ds3LoopSum _ 68 (ds3MinN 105 105) =
      ds3LoopSum (fun b => ds3BoxSum (ds3RTerm5 T1 T2 T3 T4) 4 b (520 - b) (523 - b) (ds3Snoc [] b)) 68
        (523 / 5 + 1)
    rw [ds3MinN_eq]
    apply ds3LoopSum_congr
    intro b1 _ _
    show ds3LoopSum _ b1 (ds3MinN 524 ((523 - b1) / 4 + 1)) =
      ds3LoopSum (fun b => ds3BoxSum (ds3RTerm5 T1 T2 T3 T4) 3 b (520 - b1 - b) (523 - b1 - b)
        (ds3Snoc [b1] b)) b1 ((523 - b1) / 4 + 1)
    rw [ds3MinN_eq, min_eq_right (by omega)]
    rfl
  unfold ds3RMassK
  have h1 : (((ds3OverBoxes 5).map fun b => (ds3RNum (ds3TableOf T1 T2 T3 T4) 5 b : ℝ) / ds3Q *
        (ds3H * ds3IH 5 (ds3H - b.sum)) * ds3ASym 5 b / (dsSym b : ℝ)).sum) ≤
      (((ds3OverBoxes 5).map fun b => (ds3RTerm5 T1 T2 T3 T4 b : ℝ) / 10 ^ 30).sum) :=
    List.sum_le_sum (fun b hb => term5_le hwf b hb)
  refine le_trans h1 (le_of_eq ?_)
  rw [hsum, Nat.cast_list_sum, List.map_map, ← sum_map_div_real]
  rfl

/-- **Overshoot mass, two cells.** For well-formed data, `ds3RMassK τ 2 ≤ ds3RChunk2 … / 10^30`. -/
theorem ds3RMassK_two_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds3TabWF T1 T2 T3 T4 = true) :
    ds3RMassK (ds3TableOf T1 T2 T3 T4) 2 ≤ (ds3RChunk2 T1 T2 T3 T4 : ℝ) / 10 ^ 30 := by
  have hsum : ds3RChunk2 T1 T2 T3 T4 = ((ds3OverBoxes 2).map (ds3RTerm2 T1 T2 T3 T4)).sum := by
    have h2 := ds3BoxSum_eq (ds3RTerm2 T1 T2 T3 T4) 2 68 523 523 []
    simp only [List.nil_append] at h2
    rw [show ds3OverBoxes 2 = dsBoxesBetween 2 68 523 523 from rfl, ← h2]
    rfl
  unfold ds3RMassK
  have h1 : (((ds3OverBoxes 2).map fun b => (ds3RNum (ds3TableOf T1 T2 T3 T4) 2 b : ℝ) / ds3Q *
        (ds3H * ds3IH 2 (ds3H - b.sum)) * ds3ASym 2 b / (dsSym b : ℝ)).sum) ≤
      (((ds3OverBoxes 2).map fun b => (ds3RTerm2 T1 T2 T3 T4 b : ℝ) / 10 ^ 30).sum) :=
    List.sum_le_sum (fun b hb => term2_le hwf b hb)
  refine le_trans h1 (le_of_eq ?_)
  rw [hsum, Nat.cast_list_sum, List.map_map, ← sum_map_div_real]
  rfl

end Goldbach.DS3Sign
