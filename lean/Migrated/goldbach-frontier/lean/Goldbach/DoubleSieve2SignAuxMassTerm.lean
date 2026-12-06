import Goldbach.DoubleSieve2SignAuxMass

/-!
# Double sieve 2 sign certificate: the overshoot terms of `ds2RMassK` against their ceilings

`ds2RMassK (ds2TableOf T1 T2 T3 T4) 5 ≤ ds2RChunk0 T1 T2 T3 T4 44 68 / 10^30` and
`ds2RMassK (ds2TableOf T1 T2 T3 T4) 2 ≤ ds2RChunk2 T1 T2 T3 T4 / 10^30` for well-formed data
(`ds2RMassK_five_le`, `ds2RMassK_two_le`). Each term of `ds2RMassK` (a `k`-cell list of
`ds2OverBoxes k`, `k = 5, 2`) is at most its ceiling `ds2RTerm5` / `ds2RTerm2` divided by `10^30`, and the
chunk sums are the sums of the ceilings in the order of `dsBoxesBetween` (`ds2BoxSum_eq`).

The symmetric chord numerator `e_k - (σ/k) e_{k-1} + (σ/k) e_{k-2}` is evaluated by the kernel as the
natural number `k e_k + σ e_{k-2} - σ e_{k-1}` (divided by `k`); a truncated subtraction can only
increase the ceiling (`nat_sub_ge`).
-/

namespace Goldbach.DS2Sign

open Goldbach

theorem nat_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have : a - b = 0 := by omega
    rw [this]
    have : (a : ℝ) < b := by exact_mod_cast (not_le.mp h)
    simp only [Nat.cast_zero]; linarith

/-- The generic ceiling: `r/10^8 · 336 · (w/wd) · A` with `A ≤ num/(k · pb · pc)`, divided by `sy`,
is at most `ds2RTermG / 10^30`. -/
theorem termG_le (k w wd r pb pc sy num ek ek1 ek2 σ : ℕ) (hk : 0 < k) (hwd : 0 < wd)
    (hpb : 0 < pb) (hpc : 0 < pc) (hsy : 0 < sy)
    (hnum : (k : ℝ) * ek + σ * ek2 - σ * ek1 ≤ num) :
    (r : ℝ) / 10 ^ 8 * (336 * ((w : ℝ) / wd)) *
        (((ek : ℝ) - σ / k * ek1 + σ / k * ek2) / (pb * pc)) / sy ≤
      (ds2RTermG k w wd r pb pc sy num : ℝ) / 10 ^ 30 := by
  have hD : 0 < wd * (k * (pb * (pc * sy))) := by positivity
  have hT : ds2RTermG k w wd r pb pc sy num =
      (336 * 10 ^ 22 * (r * (w * num)) + wd * (k * (pb * (pc * sy))) - 1) /
        (wd * (k * (pb * (pc * sy)))) := rfl
  have hc := ceil_div_mul_ge (336 * 10 ^ 22 * (r * (w * num))) _ hD
  rw [← hT] at hc
  have hc' : ((336 * 10 ^ 22 * (r * (w * num)) : ℕ) : ℝ) ≤
      (ds2RTermG k w wd r pb pc sy num : ℝ) * ((wd * (k * (pb * (pc * sy))) : ℕ) : ℝ) := by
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
  calc (r : ℝ) / 10 ^ 8 * (336 * ((w : ℝ) / wd)) * (((ek : ℝ) - σ / k * ek1 + σ / k * ek2) / (pb * pc)) / sy
      ≤ (r : ℝ) / 10 ^ 8 * (336 * ((w : ℝ) / wd)) * (((num : ℝ) / k) / (pb * pc)) / sy := by
        gcongr
    _ = (336 * r * w * num : ℝ) / (10 ^ 8 * ((wd : ℝ) * (k * (pb * (pc * sy))))) := by
        field_simp
    _ ≤ (ds2RTermG k w wd r pb pc sy num : ℝ) / 10 ^ 30 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at hc'
        have := mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ 10 ^ 8 by norm_num)
        nlinarith [this]

/-! ## The overshoot numerator through the evaluator -/

theorem ds2RVal_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (k : ℕ) (b : List ℕ) :
    ds2RVal T1 T2 T3 T4 k b = ds2AccN T1 T2 T3 T4 false b.sum k b % 274877906944 -
      500000000 * (ds2AccN T1 T2 T3 T4 false b.sum k b / 274877906944) := by
  unfold ds2RVal
  rw [ds2SumN_eq, shr_eq]
  rfl

/-- `ds2RNum` of a `k`-cell list of the overshoot shape equals the evaluator's value. -/
theorem rnum_eq {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true) (k : ℕ) (b : List ℕ)
    (hl : b.length = k) (h44 : ∀ x ∈ b, 44 ≤ x) (hp : b.Pairwise (· ≤ ·)) (hs1 : 337 ≤ b.sum + k)
    (hs2 : b.sum ≤ 335) (hk : k ≤ 7) :
    (ds2RNum (ds2TableOf T1 T2 T3 T4) k b : ℝ) = (ds2RVal T1 T2 T3 T4 k b : ℝ) := by
  set v : List (ℕ × ℕ) := b.map fun c => (c, 1) with hv
  have hv1 : v.map Prod.fst = b := by simp [v, Function.comp_def]
  have hv2 : (v.map fun e => e.1 * e.2).sum = b.sum := by simp [v, Function.comp_def]
  have hv3 : (v.map Prod.snd).sum = k := by simp [v, Function.comp_def, hl]
  have key := ds2AccN_spec (tabWF_of hwf) false v (by rw [hv1]; exact hp)
    (by intro e he; simp only [v, List.mem_map] at he; obtain ⟨c, hc, rfl⟩ := he; exact h44 c hc)
    (by simp [v, hl, hk])
  rw [hv1, hv2, hv3] at key
  have hR : ds2RNum (ds2TableOf T1 T2 T3 T4) k b = max (ds2Poly (ds2TableOf T1 T2 T3 T4) false v) 0 := by
    unfold ds2RNum
    rw [List.Pairwise.insertionSort_eq hp]
    rw [if_pos (by refine ⟨hl, ?_, ?_⟩ <;> simp only [ds2H] <;> omega)]
  have hr : ((ds2RVal T1 T2 T3 T4 k b : ℕ) : ℤ) = max (ds2Poly (ds2TableOf T1 T2 T3 T4) false v) 0 := by
    rw [← key, ds2RVal_eq]
    omega
  have : ds2RNum (ds2TableOf T1 T2 T3 T4) k b = ((ds2RVal T1 T2 T3 T4 k b : ℕ) : ℤ) := by rw [hR, hr]
  rw [this]
  simp

/-! ## The five-cell terms -/

theorem ds2RTerm5_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) :
    ds2RTerm5 T1 T2 T3 T4 b = ds2RTermG 5 (ds2IHN (336 - b.sum)) 24 (ds2RVal T1 T2 T3 T4 5 b) b.prod
      (b.map (· + 1)).prod (dsSym b)
      ((5 * ds2Esym (b.map (· + 1)) 5 + (336 - b.sum) * ds2Esym (b.map (· + 1)) 3) -
        (336 - b.sum) * ds2Esym (b.map (· + 1)) 4) := by
  unfold ds2RTerm5
  simp only [ds2SumN_eq, ds2ProdN_eq, ds2MapSucc_eq, ds2SymN_eq, ds2EsV_eq]
  rfl

theorem term5_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true) (b : List ℕ)
    (hb : b ∈ ds2OverBoxes 5) :
    (ds2RNum (ds2TableOf T1 T2 T3 T4) 5 b : ℝ) / ds2Q * (ds2H * ds2IH 5 (ds2H - b.sum)) *
        ds2ASym 5 b / (dsSym b : ℝ) ≤ (ds2RTerm5 T1 T2 T3 T4 b : ℝ) / 10 ^ 30 := by
  obtain ⟨hl, h44, hp, hs1, hs2⟩ := ds2_mem_boxes 5 44 332 335 b hb
  have hR := rnum_eq hwf 5 b hl h44 hp (by omega) hs2 (by norm_num)
  have hpb : 0 < b.prod := prod_pos_of_ge h44
  have hpc : 0 < (b.map (· + 1)).prod := by
    apply prod_pos_of_ge
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h44 y hy; omega
  have hsy : 0 < dsSym b := ds2Sym_pos b
  rw [ds2RTerm5_eq]
  have hnum := nat_sub_ge (5 * ds2Esym (b.map (· + 1)) 5 + (336 - b.sum) * ds2Esym (b.map (· + 1)) 3)
    ((336 - b.sum) * ds2Esym (b.map (· + 1)) 4)
  have key := termG_le 5 (ds2IHN (336 - b.sum)) 24 (ds2RVal T1 T2 T3 T4 5 b) b.prod
    (b.map (· + 1)).prod (dsSym b)
    ((5 * ds2Esym (b.map (· + 1)) 5 + (336 - b.sum) * ds2Esym (b.map (· + 1)) 3) -
      (336 - b.sum) * ds2Esym (b.map (· + 1)) 4)
    (ds2Esym (b.map (· + 1)) 5) (ds2Esym (b.map (· + 1)) 4) (ds2Esym (b.map (· + 1)) 3) (336 - b.sum)
    (by norm_num) (by norm_num) hpb hpc hsy (by push_cast at hnum ⊢; linarith)
  refine le_trans (le_of_eq ?_) key
  rw [hR]
  unfold ds2ASym ds2IH
  have hQ : ((ds2Q : ℕ) : ℝ) = 10 ^ 8 := by norm_num [ds2Q]
  have hH : ((ds2H : ℕ) : ℝ) = 336 := by norm_num [ds2H]
  have h336 : ds2H - b.sum = 336 - b.sum := rfl
  rw [hQ, hH, h336, if_neg (by norm_num), ds2IHN_eq]
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

/-! ## The two-cell terms -/

theorem ds2W2_eq (σ : ℕ) : (@Bool.rec (fun _ => ℕ) 0 1 (Nat.beq σ 1)) = if σ = 1 then 1 else 0 := by
  rw [brec_eq]
  simp only [Nat.beq_eq]

theorem ds2RTerm2_eq (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) :
    ds2RTerm2 T1 T2 T3 T4 b = ds2RTermG 2 (if 336 - b.sum = 1 then 1 else 0) 1 (ds2RVal T1 T2 T3 T4 2 b) b.prod
      (b.map (· + 1)).prod (dsSym b)
      ((2 * ds2Esym (b.map (· + 1)) 2 + (336 - b.sum) * ds2Esym (b.map (· + 1)) 0) -
        (336 - b.sum) * ds2Esym (b.map (· + 1)) 1) := by
  unfold ds2RTerm2
  simp only [ds2SumN_eq, ds2ProdN_eq, ds2MapSucc_eq, ds2SymN_eq, ds2EsV_eq]
  rw [show (Nat.sub 336 b.sum) = 336 - b.sum from rfl, ds2W2_eq]
  rfl

theorem term2_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true) (b : List ℕ)
    (hb : b ∈ ds2OverBoxes 2) :
    (ds2RNum (ds2TableOf T1 T2 T3 T4) 2 b : ℝ) / ds2Q * (ds2H * ds2IH 2 (ds2H - b.sum)) *
        ds2ASym 2 b / (dsSym b : ℝ) ≤ (ds2RTerm2 T1 T2 T3 T4 b : ℝ) / 10 ^ 30 := by
  obtain ⟨hl, h44, hp, hs1, hs2⟩ := ds2_mem_boxes 2 44 335 335 b hb
  have hR := rnum_eq hwf 2 b hl h44 hp (by omega) hs2 (by norm_num)
  have hpb : 0 < b.prod := prod_pos_of_ge h44
  have hpc : 0 < (b.map (· + 1)).prod := by
    apply prod_pos_of_ge
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h44 y hy; omega
  have hsy : 0 < dsSym b := ds2Sym_pos b
  have hσ : 336 - b.sum = 1 := by omega
  rw [ds2RTerm2_eq]
  have hnum := nat_sub_ge (2 * ds2Esym (b.map (· + 1)) 2 + (336 - b.sum) * ds2Esym (b.map (· + 1)) 0)
    ((336 - b.sum) * ds2Esym (b.map (· + 1)) 1)
  have key := termG_le 2 (if 336 - b.sum = 1 then 1 else 0) 1 (ds2RVal T1 T2 T3 T4 2 b) b.prod
    (b.map (· + 1)).prod (dsSym b)
    ((2 * ds2Esym (b.map (· + 1)) 2 + (336 - b.sum) * ds2Esym (b.map (· + 1)) 0) -
      (336 - b.sum) * ds2Esym (b.map (· + 1)) 1)
    (ds2Esym (b.map (· + 1)) 2) (ds2Esym (b.map (· + 1)) 1) (ds2Esym (b.map (· + 1)) 0) (336 - b.sum)
    (by norm_num) (by norm_num) hpb hpc hsy (by push_cast at hnum ⊢; linarith)
  refine le_trans (le_of_eq ?_) key
  rw [hR]
  unfold ds2ASym ds2IH
  have hQ : ((ds2Q : ℕ) : ℝ) = 10 ^ 8 := by norm_num [ds2Q]
  have hH : ((ds2H : ℕ) : ℝ) = 336 := by norm_num [ds2H]
  have h336 : ds2H - b.sum = 336 - b.sum := rfl
  rw [hQ, hH, h336, hσ]
  simp only [Nat.cast_ofNat, Nat.reduceSub, if_true, Nat.cast_one]
  ring

/-! ## The overshoot masses -/

theorem sum_map_div_real {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih, add_div]

/-- **Overshoot mass, five cells.** For well-formed data, `ds2RMassK τ 5 ≤ ds2RChunk0 … 44 68 / 10^30`. -/
theorem ds2RMassK_five_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true) :
    ds2RMassK (ds2TableOf T1 T2 T3 T4) 5 ≤ (ds2RChunk0 T1 T2 T3 T4 44 68 : ℝ) / 10 ^ 30 := by
  have hsum : ds2RChunk0 T1 T2 T3 T4 44 68 = ((ds2OverBoxes 5).map (ds2RTerm5 T1 T2 T3 T4)).sum := by
    have h5 := ds2BoxSum_eq (ds2RTerm5 T1 T2 T3 T4) 5 44 332 335 []
    simp only [List.nil_append] at h5
    rw [show ds2OverBoxes 5 = dsBoxesBetween 5 44 332 335 from rfl, ← h5]
    show ds2LoopSum _ 44 (ds2MinN 68 68) =
      ds2LoopSum (fun b => ds2BoxSum (ds2RTerm5 T1 T2 T3 T4) 4 b (332 - b) (335 - b) (ds2Snoc [] b)) 44
        (335 / 5 + 1)
    rw [ds2MinN_eq]
    apply ds2LoopSum_congr
    intro b1 _ _
    show ds2LoopSum _ b1 (ds2MinN 336 ((335 - b1) / 4 + 1)) =
      ds2LoopSum (fun b => ds2BoxSum (ds2RTerm5 T1 T2 T3 T4) 3 b (332 - b1 - b) (335 - b1 - b)
        (ds2Snoc [b1] b)) b1 ((335 - b1) / 4 + 1)
    rw [ds2MinN_eq, min_eq_right (by omega)]
    rfl
  unfold ds2RMassK
  have h1 : (((ds2OverBoxes 5).map fun b => (ds2RNum (ds2TableOf T1 T2 T3 T4) 5 b : ℝ) / ds2Q *
        (ds2H * ds2IH 5 (ds2H - b.sum)) * ds2ASym 5 b / (dsSym b : ℝ)).sum) ≤
      (((ds2OverBoxes 5).map fun b => (ds2RTerm5 T1 T2 T3 T4 b : ℝ) / 10 ^ 30).sum) :=
    List.sum_le_sum (fun b hb => term5_le hwf b hb)
  refine le_trans h1 (le_of_eq ?_)
  rw [hsum, Nat.cast_list_sum, List.map_map, ← sum_map_div_real]
  rfl

/-- **Overshoot mass, two cells.** For well-formed data, `ds2RMassK τ 2 ≤ ds2RChunk2 … / 10^30`. -/
theorem ds2RMassK_two_le {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds2TabWF T1 T2 T3 T4 = true) :
    ds2RMassK (ds2TableOf T1 T2 T3 T4) 2 ≤ (ds2RChunk2 T1 T2 T3 T4 : ℝ) / 10 ^ 30 := by
  have hsum : ds2RChunk2 T1 T2 T3 T4 = ((ds2OverBoxes 2).map (ds2RTerm2 T1 T2 T3 T4)).sum := by
    have h2 := ds2BoxSum_eq (ds2RTerm2 T1 T2 T3 T4) 2 44 335 335 []
    simp only [List.nil_append] at h2
    rw [show ds2OverBoxes 2 = dsBoxesBetween 2 44 335 335 from rfl, ← h2]
    rfl
  unfold ds2RMassK
  have h1 : (((ds2OverBoxes 2).map fun b => (ds2RNum (ds2TableOf T1 T2 T3 T4) 2 b : ℝ) / ds2Q *
        (ds2H * ds2IH 2 (ds2H - b.sum)) * ds2ASym 2 b / (dsSym b : ℝ)).sum) ≤
      (((ds2OverBoxes 2).map fun b => (ds2RTerm2 T1 T2 T3 T4 b : ℝ) / 10 ^ 30).sum) :=
    List.sum_le_sum (fun b hb => term2_le hwf b hb)
  refine le_trans h1 (le_of_eq ?_)
  rw [hsum, Nat.cast_list_sum, List.map_map, ← sum_map_div_real]
  rfl

end Goldbach.DS2Sign
