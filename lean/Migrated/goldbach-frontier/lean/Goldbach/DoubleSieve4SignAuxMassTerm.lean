import Goldbach.DoubleSieve4SignAuxMass

/-!
# Double sieve 4 sign certificate: the overshoot terms of `ds4RMassK` against their ceilings

`ds4RMassK (ds4TableOf T1 T2 T3 T4) 5 ≤ ds4RChunk0 T1 T2 T3 T4 83 129 / 10^30` and
`ds4RMassK (ds4TableOf T1 T2 T3 T4) 2 ≤ ds4RChunk2 T1 T2 T3 T4 / 10^30` for well-formed data
(`ds4RMassK_five_le`, `ds4RMassK_two_le`). Each term of `ds4RMassK` (a `k`-cell list of
`ds4OverBoxes k`, `k = 5, 2`) is at most its ceiling `ds4RTerm5` / `ds4RTerm2` divided by `10^30`, and the
chunk sums are the sums of the ceilings in the order of `dsBoxesBetween` (`ds4BoxSum_eq`).

The symmetric chord numerator `e_k - (σ/k) e_{k-1} + (σ/k) e_{k-2}` is evaluated by the kernel as the
natural number `k e_k + σ e_{k-2} - σ e_{k-1}` (divided by `k`); a truncated subtraction can only
increase the ceiling (`nat_sub_ge`).
-/

namespace Goldbach.DS4Sign

open Goldbach

theorem nat_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have : a - b = 0 := by omega
    rw [this]
    have : (a : ℝ) < b := by exact_mod_cast (not_le.mp h)
    simp only [Nat.cast_zero]; linarith

/-- The generic ceiling: `r/10^8 · 641 · (w/wd) · A` with `A ≤ num/(k · pb · pc)`, divided by `sy`,
is at most `ds4RTermG / 10^30`. -/
theorem termG_le (k w wd r pb pc sy num ek ek1 ek2 σ : ℕ) (hk : 0 < k) (hwd : 0 < wd)
    (hpb : 0 < pb) (hpc : 0 < pc) (hsy : 0 < sy)
    (hnum : (k : ℝ) * ek + σ * ek2 - σ * ek1 ≤ num) :
    (r : ℝ) / 10 ^ 8 * (641 * ((w : ℝ) / wd)) *
        (((ek : ℝ) - σ / k * ek1 + σ / k * ek2) / (pb * pc)) / sy ≤
      (ds4RTermG k w wd r pb pc sy num : ℝ) / 10 ^ 30 := by
  have hD : 0 < wd * (k * (pb * (pc * sy))) := by positivity
  have hT : ds4RTermG k w wd r pb pc sy num =
      (641 * 10 ^ 22 * (r * (w * num)) + wd * (k * (pb * (pc * sy))) - 1) /
        (wd * (k * (pb * (pc * sy)))) := rfl
  have hc := ceil_div_mul_ge (641 * 10 ^ 22 * (r * (w * num))) _ hD
  rw [← hT] at hc
  have hc' : ((641 * 10 ^ 22 * (r * (w * num)) : ℕ) : ℝ) ≤
      (ds4RTermG k w wd r pb pc sy num : ℝ) * ((wd * (k * (pb * (pc * sy))) : ℕ) : ℝ) := by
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
  calc (r : ℝ) / 10 ^ 8 * (641 * ((w : ℝ) / wd)) * (((ek : ℝ) - σ / k * ek1 + σ / k * ek2) / (pb * pc)) / sy
      ≤ (r : ℝ) / 10 ^ 8 * (641 * ((w : ℝ) / wd)) * (((num : ℝ) / k) / (pb * pc)) / sy := by
        gcongr
    _ = (641 * r * w * num : ℝ) / (10 ^ 8 * ((wd : ℝ) * (k * (pb * (pc * sy))))) := by
        field_simp
    _ ≤ (ds4RTermG k w wd r pb pc sy num : ℝ) / 10 ^ 30 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at hc'
        have := mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ 10 ^ 8 by norm_num)
        nlinarith [this]

/-! ## The overshoot numerator through the evaluator -/

theorem ds4RVal_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (k : ℕ) (b : List ℕ) :
    ds4RVal T1 T2 T3 T4 k b = ds4AccN T1 T2 T3 T4 false b.sum k b % 274877906944 -
      500000000 * (ds4AccN T1 T2 T3 T4 false b.sum k b / 274877906944) := by
  unfold ds4RVal
  rw [ds4SumN_eq, shr_eq]
  rfl

/-- `ds4RNum` of a `k`-cell list of the overshoot shape equals the evaluator's value. -/
theorem rnum_eq {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true) (k : ℕ) (b : List ℕ)
    (hl : b.length = k) (h44 : ∀ x ∈ b, 83 ≤ x) (hp : b.Pairwise (· ≤ ·)) (hs1 : 642 ≤ b.sum + k)
    (hs2 : b.sum ≤ 640) (hk : k ≤ 7) :
    (ds4RNum (ds4TableOf T1 T2 T3 T4) k b : ℝ) = (ds4RVal T1 T2 T3 T4 k b : ℝ) := by
  set v : List (ℕ × ℕ) := b.map fun c => (c, 1) with hv
  have hv1 : v.map Prod.fst = b := by simp [v, Function.comp_def]
  have hv2 : (v.map fun e => e.1 * e.2).sum = b.sum := by simp [v, Function.comp_def]
  have hv3 : (v.map Prod.snd).sum = k := by simp [v, Function.comp_def, hl]
  have key := ds4AccN_spec (tabWF_of hwf) false v (by rw [hv1]; exact hp)
    (by intro e he; simp only [v, List.mem_map] at he; obtain ⟨c, hc, rfl⟩ := he; exact h44 c hc)
    (by simp [v, hl, hk])
  rw [hv1, hv2, hv3] at key
  have hR : ds4RNum (ds4TableOf T1 T2 T3 T4) k b = max (ds4Poly (ds4TableOf T1 T2 T3 T4) false v) 0 := by
    unfold ds4RNum
    rw [List.Pairwise.insertionSort_eq hp]
    rw [if_pos (by refine ⟨hl, ?_, ?_⟩ <;> simp only [ds4H] <;> omega)]
  have hr : ((ds4RVal T1 T2 T3 T4 k b : ℕ) : ℤ) = max (ds4Poly (ds4TableOf T1 T2 T3 T4) false v) 0 := by
    rw [← key, ds4RVal_eq]
    omega
  have : ds4RNum (ds4TableOf T1 T2 T3 T4) k b = ((ds4RVal T1 T2 T3 T4 k b : ℕ) : ℤ) := by rw [hR, hr]
  rw [this]
  simp

/-! ## The five-cell terms -/

theorem ds4RTerm5_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) :
    ds4RTerm5 T1 T2 T3 T4 b = ds4RTermG 5 (ds4IHN (641 - b.sum)) 24 (ds4RVal T1 T2 T3 T4 5 b) b.prod
      (b.map (· + 1)).prod (dsSym b)
      ((5 * ds4Esym (b.map (· + 1)) 5 + (641 - b.sum) * ds4Esym (b.map (· + 1)) 3) -
        (641 - b.sum) * ds4Esym (b.map (· + 1)) 4) := by
  unfold ds4RTerm5
  simp only [ds4SumN_eq, ds4ProdN_eq, ds4MapSucc_eq, ds4SymN_eq, ds4EsV_eq]
  rfl

theorem term5_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true) (b : List ℕ)
    (hb : b ∈ ds4OverBoxes 5) :
    (ds4RNum (ds4TableOf T1 T2 T3 T4) 5 b : ℝ) / ds4Q * (ds4H * ds4IH 5 (ds4H - b.sum)) *
        ds4ASym 5 b / (dsSym b : ℝ) ≤ (ds4RTerm5 T1 T2 T3 T4 b : ℝ) / 10 ^ 30 := by
  obtain ⟨hl, h44, hp, hs1, hs2⟩ := ds4_mem_boxes 5 83 637 640 b hb
  have hR := rnum_eq hwf 5 b hl h44 hp (by omega) hs2 (by norm_num)
  have hpb : 0 < b.prod := prod_pos_of_ge h44
  have hpc : 0 < (b.map (· + 1)).prod := by
    apply prod_pos_of_ge
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h44 y hy; omega
  have hsy : 0 < dsSym b := ds4Sym_pos b
  rw [ds4RTerm5_eq]
  have hnum := nat_sub_ge (5 * ds4Esym (b.map (· + 1)) 5 + (641 - b.sum) * ds4Esym (b.map (· + 1)) 3)
    ((641 - b.sum) * ds4Esym (b.map (· + 1)) 4)
  have key := termG_le 5 (ds4IHN (641 - b.sum)) 24 (ds4RVal T1 T2 T3 T4 5 b) b.prod
    (b.map (· + 1)).prod (dsSym b)
    ((5 * ds4Esym (b.map (· + 1)) 5 + (641 - b.sum) * ds4Esym (b.map (· + 1)) 3) -
      (641 - b.sum) * ds4Esym (b.map (· + 1)) 4)
    (ds4Esym (b.map (· + 1)) 5) (ds4Esym (b.map (· + 1)) 4) (ds4Esym (b.map (· + 1)) 3) (641 - b.sum)
    (by norm_num) (by norm_num) hpb hpc hsy (by push_cast at hnum ⊢; linarith)
  refine le_trans (le_of_eq ?_) key
  rw [hR]
  unfold ds4ASym ds4IH
  have hQ : ((ds4Q : ℕ) : ℝ) = 10 ^ 8 := by norm_num [ds4Q]
  have hH : ((ds4H : ℕ) : ℝ) = 641 := by norm_num [ds4H]
  have h336 : ds4H - b.sum = 641 - b.sum := rfl
  rw [hQ, hH, h336, if_neg (by norm_num), ds4IHN_eq]
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

/-! ## The two-cell terms -/

theorem ds4W2_eq (σ : ℕ) : (@Bool.rec (fun _ => ℕ) 0 1 (Nat.beq σ 1)) = if σ = 1 then 1 else 0 := by
  rw [brec_eq]
  simp only [Nat.beq_eq]

theorem ds4RTerm2_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) :
    ds4RTerm2 T1 T2 T3 T4 b = ds4RTermG 2 (if 641 - b.sum = 1 then 1 else 0) 1 (ds4RVal T1 T2 T3 T4 2 b) b.prod
      (b.map (· + 1)).prod (dsSym b)
      ((2 * ds4Esym (b.map (· + 1)) 2 + (641 - b.sum) * ds4Esym (b.map (· + 1)) 0) -
        (641 - b.sum) * ds4Esym (b.map (· + 1)) 1) := by
  unfold ds4RTerm2
  simp only [ds4SumN_eq, ds4ProdN_eq, ds4MapSucc_eq, ds4SymN_eq, ds4EsV_eq]
  rw [show (Nat.sub 641 b.sum) = 641 - b.sum from rfl, ds4W2_eq]
  rfl

theorem term2_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true) (b : List ℕ)
    (hb : b ∈ ds4OverBoxes 2) :
    (ds4RNum (ds4TableOf T1 T2 T3 T4) 2 b : ℝ) / ds4Q * (ds4H * ds4IH 2 (ds4H - b.sum)) *
        ds4ASym 2 b / (dsSym b : ℝ) ≤ (ds4RTerm2 T1 T2 T3 T4 b : ℝ) / 10 ^ 30 := by
  obtain ⟨hl, h44, hp, hs1, hs2⟩ := ds4_mem_boxes 2 83 640 640 b hb
  have hR := rnum_eq hwf 2 b hl h44 hp (by omega) hs2 (by norm_num)
  have hpb : 0 < b.prod := prod_pos_of_ge h44
  have hpc : 0 < (b.map (· + 1)).prod := by
    apply prod_pos_of_ge
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h44 y hy; omega
  have hsy : 0 < dsSym b := ds4Sym_pos b
  have hσ : 641 - b.sum = 1 := by omega
  rw [ds4RTerm2_eq]
  have hnum := nat_sub_ge (2 * ds4Esym (b.map (· + 1)) 2 + (641 - b.sum) * ds4Esym (b.map (· + 1)) 0)
    ((641 - b.sum) * ds4Esym (b.map (· + 1)) 1)
  have key := termG_le 2 (if 641 - b.sum = 1 then 1 else 0) 1 (ds4RVal T1 T2 T3 T4 2 b) b.prod
    (b.map (· + 1)).prod (dsSym b)
    ((2 * ds4Esym (b.map (· + 1)) 2 + (641 - b.sum) * ds4Esym (b.map (· + 1)) 0) -
      (641 - b.sum) * ds4Esym (b.map (· + 1)) 1)
    (ds4Esym (b.map (· + 1)) 2) (ds4Esym (b.map (· + 1)) 1) (ds4Esym (b.map (· + 1)) 0) (641 - b.sum)
    (by norm_num) (by norm_num) hpb hpc hsy (by push_cast at hnum ⊢; linarith)
  refine le_trans (le_of_eq ?_) key
  rw [hR]
  unfold ds4ASym ds4IH
  have hQ : ((ds4Q : ℕ) : ℝ) = 10 ^ 8 := by norm_num [ds4Q]
  have hH : ((ds4H : ℕ) : ℝ) = 641 := by norm_num [ds4H]
  have h336 : ds4H - b.sum = 641 - b.sum := rfl
  rw [hQ, hH, h336, hσ]
  simp only [Nat.cast_ofNat, Nat.reduceSub, if_true, Nat.cast_one]
  ring

/-! ## The overshoot masses -/

theorem sum_map_div_real {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih, add_div]

/-- **Overshoot mass, five cells.** For well-formed data, `ds4RMassK τ 5 ≤ ds4RChunk0 … 83 129 / 10^30`. -/
theorem ds4RMassK_five_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true) :
    ds4RMassK (ds4TableOf T1 T2 T3 T4) 5 ≤ (ds4RChunk0 T1 T2 T3 T4 83 129 : ℝ) / 10 ^ 30 := by
  have hsum : ds4RChunk0 T1 T2 T3 T4 83 129 = ((ds4OverBoxes 5).map (ds4RTerm5 T1 T2 T3 T4)).sum := by
    have h5 := ds4BoxSum_eq (ds4RTerm5 T1 T2 T3 T4) 5 83 637 640 []
    simp only [List.nil_append] at h5
    rw [show ds4OverBoxes 5 = dsBoxesBetween 5 83 637 640 from rfl, ← h5]
    show ds4LoopSum _ 83 (ds4MinN 129 129) =
      ds4LoopSum (fun b => ds4BoxSum (ds4RTerm5 T1 T2 T3 T4) 4 b (637 - b) (640 - b) (ds4Snoc [] b)) 83
        (640 / 5 + 1)
    rw [ds4MinN_eq]
    apply ds4LoopSum_congr
    intro b1 _ _
    show ds4LoopSum _ b1 (ds4MinN 641 ((640 - b1) / 4 + 1)) =
      ds4LoopSum (fun b => ds4BoxSum (ds4RTerm5 T1 T2 T3 T4) 3 b (637 - b1 - b) (640 - b1 - b)
        (ds4Snoc [b1] b)) b1 ((640 - b1) / 4 + 1)
    rw [ds4MinN_eq, min_eq_right (by omega)]
    rfl
  unfold ds4RMassK
  have h1 : (((ds4OverBoxes 5).map fun b => (ds4RNum (ds4TableOf T1 T2 T3 T4) 5 b : ℝ) / ds4Q *
        (ds4H * ds4IH 5 (ds4H - b.sum)) * ds4ASym 5 b / (dsSym b : ℝ)).sum) ≤
      (((ds4OverBoxes 5).map fun b => (ds4RTerm5 T1 T2 T3 T4 b : ℝ) / 10 ^ 30).sum) :=
    List.sum_le_sum (fun b hb => term5_le hwf b hb)
  refine le_trans h1 (le_of_eq ?_)
  rw [hsum, Nat.cast_list_sum, List.map_map, ← sum_map_div_real]
  rfl

/-- **Overshoot mass, two cells.** For well-formed data, `ds4RMassK τ 2 ≤ ds4RChunk2 … / 10^30`. -/
theorem ds4RMassK_two_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true) :
    ds4RMassK (ds4TableOf T1 T2 T3 T4) 2 ≤ (ds4RChunk2 T1 T2 T3 T4 : ℝ) / 10 ^ 30 := by
  have hsum : ds4RChunk2 T1 T2 T3 T4 = ((ds4OverBoxes 2).map (ds4RTerm2 T1 T2 T3 T4)).sum := by
    have h2 := ds4BoxSum_eq (ds4RTerm2 T1 T2 T3 T4) 2 83 640 640 []
    simp only [List.nil_append] at h2
    rw [show ds4OverBoxes 2 = dsBoxesBetween 2 83 640 640 from rfl, ← h2]
    rfl
  unfold ds4RMassK
  have h1 : (((ds4OverBoxes 2).map fun b => (ds4RNum (ds4TableOf T1 T2 T3 T4) 2 b : ℝ) / ds4Q *
        (ds4H * ds4IH 2 (ds4H - b.sum)) * ds4ASym 2 b / (dsSym b : ℝ)).sum) ≤
      (((ds4OverBoxes 2).map fun b => (ds4RTerm2 T1 T2 T3 T4 b : ℝ) / 10 ^ 30).sum) :=
    List.sum_le_sum (fun b hb => term2_le hwf b hb)
  refine le_trans h1 (le_of_eq ?_)
  rw [hsum, Nat.cast_list_sum, List.map_map, ← sum_map_div_real]
  rfl

end Goldbach.DS4Sign
