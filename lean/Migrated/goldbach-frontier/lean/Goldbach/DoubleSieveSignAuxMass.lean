import Goldbach.DoubleSieveSignAuxEnum

/-!
# Double sieve sign certificate: the overshoot terms of `dsRMass`

`dsRMass (dsTableOf T1 T2 T3) ≤ dsRChunk0 T1 T2 T3 40 60 / 10^30` for well-formed data
(`dsRMass_le`): each term of `dsRMass` (a five-prime cell list of `dsFiveBoxes`) is at most its
ceiling `dsRTerm / 10^30`, and `dsRChunk0 … 40 60` is the sum of the ceilings in the order of
`dsBoxesBetween` (`dsBoxSum_eq`). Join lemmas for the chunk sums.
-/

namespace Goldbach.DSSign

open Goldbach

/-! ## Loops with sums -/

theorem dsLoopSum_succ (f : ℕ → ℕ) (lo k : ℕ) :
    dsLoopSum f lo (k + 1) = if k < lo then 0 else f k + dsLoopSum f lo k := by
  show @Bool.rec (fun _ => ℕ) (Nat.add (f k) (dsLoopSum f lo k)) 0 (Nat.blt k lo) = _
  rw [brec_eq]; simp only [Nat.blt_eq, Nat.add_eq]

theorem dsLoopSum_eq (f : ℕ → ℕ) (lo hi : ℕ) :
    dsLoopSum f lo hi = ((List.range' lo (hi - lo)).map f).sum := by
  induction hi with
  | zero => rw [Nat.zero_sub]; rfl
  | succ k ih =>
    rw [dsLoopSum_succ]
    split_ifs with h
    · rw [show k + 1 - lo = 0 by omega]; rfl
    · rw [ih, show k + 1 - lo = (k - lo) + 1 by omega, List.range'_concat, List.map_append,
        List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [show lo + 1 * (k - lo) = k by omega]
      ring

theorem dsLoopSum_join (f : ℕ → ℕ) (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsLoopSum f lo hi = dsLoopSum f lo mid + dsLoopSum f mid hi := by
  rw [dsLoopSum_eq, dsLoopSum_eq, dsLoopSum_eq, ← List.sum_append, ← List.map_append]
  congr 2
  rw [show hi - lo = (mid - lo) + (hi - mid) by omega, ← List.range'_append]
  simp only [Nat.one_mul]
  congr 2
  omega

theorem dsLoopSum_empty (f : ℕ → ℕ) (lo hi : ℕ) (h : hi ≤ lo) : dsLoopSum f lo hi = 0 := by
  rw [dsLoopSum_eq, show hi - lo = 0 by omega]; rfl

theorem dsLoopSum_cap_join (f : ℕ → ℕ) (lo mid hi E : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsLoopSum f lo (min hi E) = dsLoopSum f lo (min mid E) + dsLoopSum f mid (min hi E) := by
  by_cases hm : mid ≤ E
  · rw [min_eq_left hm]
    exact dsLoopSum_join _ lo mid (min hi E) h1 (le_min h2 hm)
  · rw [min_eq_right (by omega : E ≤ mid), min_eq_right (by omega : E ≤ hi),
      dsLoopSum_empty _ mid E (by omega)]
    rfl

theorem dsLoopSum_congr (f g : ℕ → ℕ) (lo hi : ℕ) (h : ∀ k, lo ≤ k → k < hi → f k = g k) :
    dsLoopSum f lo hi = dsLoopSum g lo hi := by
  rw [dsLoopSum_eq, dsLoopSum_eq]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range'_1] at hk
  exact h k hk.1 (by omega)

/-! ## The box enumeration -/

theorem sum_map_flatMap {α β : Type*} (L : List α) (F : α → List β) (h : β → ℕ) :
    ((L.flatMap F).map h).sum = (L.map fun a => ((F a).map h).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The box sum mirrors `dsBoxesBetween`. -/
theorem dsBoxSum_eq (g : List ℕ → ℕ) : ∀ (k lo smin smax : ℕ) (pre : List ℕ),
    dsBoxSum g k lo smin smax pre = ((dsBoxesBetween k lo smin smax).map fun b => g (pre ++ b)).sum := by
  intro k
  induction k with
  | zero =>
    intro lo smin smax pre
    show @Bool.rec (fun _ => ℕ) 0 (g pre) (Nat.beq smin 0) = _
    rw [brec_eq]
    simp only [dsBoxesBetween, Nat.beq_eq]
    split_ifs <;> simp
  | succ k ih =>
    intro lo smin smax pre
    show dsLoopSum (fun b => dsBoxSum g k b (smin - b) (smax - b) (dsSnoc pre b)) lo
      (smax / (k + 1) + 1) = _
    rw [dsLoopSum_eq]
    simp only [dsBoxesBetween]
    rw [sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [ih, dsSnoc_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp

theorem mem_dsBoxesBetween : ∀ (k lo smin smax : ℕ) (b : List ℕ), b ∈ dsBoxesBetween k lo smin smax →
    b.length = k ∧ (∀ x ∈ b, lo ≤ x) ∧ b.Pairwise (· ≤ ·) ∧ smin ≤ b.sum ∧ b.sum ≤ smax := by
  intro k
  induction k with
  | zero =>
    intro lo smin smax b hb
    simp only [dsBoxesBetween] at hb
    split_ifs at hb with h
    · simp at hb; subst hb; simp [h]
    · simp at hb
  | succ k ih =>
    intro lo smin smax b hb
    simp only [dsBoxesBetween, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hb
    obtain ⟨c, ⟨hc1, hc2⟩, rest, hrest, rfl⟩ := hb
    obtain ⟨r1, r2, r3, r4, r5⟩ := ih c (smin - c) (smax - c) rest hrest
    have hcs : c ≤ smax / (k + 1) := by omega
    have hcs' : c ≤ smax := le_trans hcs (Nat.div_le_self _ _)
    refine ⟨by simp [r1], ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact le_trans hc1 (r2 x hx)
    · exact List.Pairwise.cons (fun x hx => r2 x hx) r3
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons]; omega

/-! ## The arithmetic of one term -/

theorem dsCnt_eq (x : ℕ) (l : List ℕ) : dsCnt x l = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (dsCnt x l) (Nat.add (dsCnt x l) 1) (Nat.beq y x) = _
    rw [brec_eq, ih, List.count_cons]
    by_cases h : y = x
    · subst h; simp
    · simp [h, Nat.beq_eq]

theorem prod_map_single {d : List ℕ} (hd : d.Nodup) {x : ℕ} (hx : x ∈ d) (f g : ℕ → ℕ) (c : ℕ)
    (hg : ∀ v, v ≠ x → g v = f v) (hgx : g x = c * f x) : (d.map g).prod = c * (d.map f).prod := by
  induction d with
  | nil => simp at hx
  | cons y d ih =>
    rw [List.nodup_cons] at hd
    simp only [List.map_cons, List.prod_cons]
    by_cases hy : y = x
    · subst hy
      have : d.map g = d.map f := List.map_congr_left (fun v hv => hg v (fun h => hd.1 (h ▸ hv)))
      rw [this, hgx]; ring
    · have hx' : x ∈ d := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hy
        · exact h
      rw [ih hd.2 hx', hg y hy]; ring

theorem dsSym_cons (x : ℕ) (l : List ℕ) : dsSym (x :: l) = (l.count x + 1) * dsSym l := by
  unfold dsSym
  by_cases hx : x ∈ l
  · rw [List.dedup_cons_of_mem hx]
    apply prod_map_single (List.nodup_dedup l) (List.mem_dedup.mpr hx)
    · intro v hv
      rw [List.count_cons]
      simp [Ne.symm hv]
    · rw [List.count_cons]
      simp [Nat.factorial_succ]
  · rw [List.dedup_cons_of_notMem hx]
    simp only [List.map_cons, List.prod_cons, List.count_cons_self, List.count_eq_zero_of_not_mem hx]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.one_mul]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hvx : v ≠ x := fun h => hx (h ▸ List.mem_dedup.mp hv)
    rw [List.count_cons]
    simp [Ne.symm hvx]

theorem dsSymN_eq (l : List ℕ) : dsSymN l = dsSym l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show Nat.mul (Nat.add (dsCnt x l) 1) (dsSymN l) = _
    rw [ih, dsCnt_eq, dsSym_cons]; rfl

theorem dsProdN_eq (l : List ℕ) : dsProdN l = l.prod := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.mul x (dsProdN l) = _; rw [ih, List.prod_cons]; rfl

theorem dsSumN_eq (l : List ℕ) : dsSumN l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.add x (dsSumN l) = _; rw [ih, List.sum_cons]; rfl

theorem dsIHN_eq (σ : ℕ) : (dsIHN σ : ℝ) = 24 * dsIH5 σ := by
  unfold dsIHN dsIH5
  simp only [brec_eq, Nat.beq_eq]
  by_cases h1 : σ = 1
  · simp [h1]
  by_cases h4 : σ = 4
  · simp [h4]
  by_cases h2 : σ = 2
  · simp [h2]; norm_num
  by_cases h3 : σ = 3
  · simp [h3]; norm_num
  simp [h1, h2, h3, h4]

theorem ceil_div_mul_ge (x D : ℕ) (hD : 0 < D) : x ≤ (x + D - 1) / D * D := by
  have h1 := Nat.div_add_mod (x + D - 1) D
  have h2 := Nat.mod_lt (x + D - 1) hD
  have : (x + D - 1) / D * D = D * ((x + D - 1) / D) := Nat.mul_comm _ _
  omega

theorem prod_pos_of_ge {b : List ℕ} (h : ∀ x ∈ b, 40 ≤ x) : 0 < b.prod := by
  induction b with
  | nil => simp
  | cons x b ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (by have := h x (by simp); omega) (ih (fun y hy => h y (by simp [hy])))

theorem dsSym_pos (b : List ℕ) : 0 < dsSym b := by
  induction b with
  | nil => simp [dsSym]
  | cons x b ih => rw [dsSym_cons]; exact Nat.mul_pos (by omega) ih

/-- One term of `dsRMass` is at most its ceiling. -/
theorem term_le {T1 T2 : ℕ} {T3 : List ℕ} (hwf : dsTabWF T1 T2 T3 = true) (b : List ℕ)
    (hb : b ∈ dsFiveBoxes) :
    (dsRNum (dsTableOf T1 T2 T3) b : ℝ) / 10000 * (300 * dsIH5 (300 - b.sum)) /
        ((dsSym b : ℝ) * (b.prod : ℝ)) ≤ (dsRTerm T1 T2 T3 b : ℝ) / 10 ^ 30 := by
  obtain ⟨hl, h40, hp, hs1, hs2⟩ := mem_dsBoxesBetween 5 40 296 299 b hb
  -- `dsRNum` through the evaluator
  set v := b.map fun c => (c, 1)
  have hv1 : v.map Prod.fst = b := by simp [v, Function.comp_def]
  have hv2 : (v.map fun e => e.1 * e.2).sum = b.sum := by simp [v, Function.comp_def]
  have hv3 : (v.map Prod.snd).sum = 5 := by simp [v, Function.comp_def, hl]
  have key := dsAccN_spec (tabWF_of hwf) false v (by rw [hv1]; exact hp)
    (by intro e he; simp only [v, List.mem_map] at he; obtain ⟨c, hc, rfl⟩ := he; exact h40 c hc)
    (by simp [v, hl])
  rw [hv1, hv2, hv3] at key
  set acc := dsAccN T1 T2 T3 false b.sum 5 b
  have hR : dsRNum (dsTableOf T1 T2 T3) b = max (dsPoly (dsTableOf T1 T2 T3) false v) 0 := by
    unfold dsRNum
    rw [List.Pairwise.insertionSort_eq hp]
    rw [if_pos (by refine ⟨hl, ?_, ?_⟩ <;> simp only [dsH] <;> omega)]
  set r := acc % 16777216 - 40000 * (acc / 16777216)
  have hr : ((r : ℕ) : ℤ) = max (dsPoly (dsTableOf T1 T2 T3) false v) 0 := by
    rw [← key]; simp only [r]; omega
  -- the ceiling
  set D := 800 * (dsSymN b * dsProdN b)
  have hD : 0 < D := by
    simp only [D, dsSymN_eq, dsProdN_eq]
    exact Nat.mul_pos (by norm_num) (Nat.mul_pos (dsSym_pos b) (prod_pos_of_ge h40))
  have hterm : dsRTerm T1 T2 T3 b = (10 ^ 30 * (r * dsIHN (300 - b.sum)) + D - 1) / D := by
    show Nat.div (Nat.sub (Nat.add (Nat.mul _ (Nat.mul (Nat.sub (Nat.mod (dsAccN T1 T2 T3 false
      (dsSumN b) 5 b) 16777216) (Nat.mul 40000 (Nat.shiftRight (dsAccN T1 T2 T3 false (dsSumN b) 5 b)
      24))) (dsIHN (Nat.sub 300 (dsSumN b))))) _) 1) _ = _
    rw [dsSumN_eq, shr_eq]
    rfl
  have hc := ceil_div_mul_ge (10 ^ 30 * (r * dsIHN (300 - b.sum))) D hD
  rw [← hterm] at hc
  have hc' : ((10 ^ 30 * (r * dsIHN (300 - b.sum)) : ℕ) : ℝ) ≤ (dsRTerm T1 T2 T3 b : ℝ) * D := by
    exact_mod_cast hc
  have hRr : (dsRNum (dsTableOf T1 T2 T3) b : ℝ) = (r : ℝ) := by
    rw [hR]; exact_mod_cast hr.symm
  rw [hRr]
  have hDr : (D : ℝ) = 800 * ((dsSym b : ℝ) * (b.prod : ℝ)) := by
    simp only [D, dsSymN_eq, dsProdN_eq]; push_cast; ring
  have hsym : (0 : ℝ) < (dsSym b : ℝ) * (b.prod : ℝ) := by
    have := dsSym_pos b; have := prod_pos_of_ge h40; positivity
  have hI : dsIH5 (300 - b.sum) = (dsIHN (300 - b.sum) : ℝ) / 24 := by rw [dsIHN_eq]; ring
  rw [hI, div_le_div_iff₀ hsym (by positivity)]
  push_cast at hc'
  rw [hDr] at hc'
  have e : (r : ℝ) / 10000 * (300 * ((dsIHN (300 - b.sum) : ℝ) / 24)) * 10 ^ 30 =
      10 ^ 30 * ((r : ℝ) * (dsIHN (300 - b.sum) : ℝ)) / 800 := by ring
  rw [e, div_le_iff₀ (by norm_num)]
  linarith

/-- **Overshoot mass.** For well-formed data, `dsRMass ≤ dsRChunk0 … 40 60 / 10^30`. -/
theorem dsRMass_le {T1 T2 : ℕ} {T3 : List ℕ} (hwf : dsTabWF T1 T2 T3 = true) :
    dsRMass (dsTableOf T1 T2 T3) ≤ (dsRChunk0 T1 T2 T3 40 60 : ℝ) / 10 ^ 30 := by
  have hsum : dsRChunk0 T1 T2 T3 40 60 = (dsFiveBoxes.map (dsRTerm T1 T2 T3)).sum := by
    have h5 := dsBoxSum_eq (dsRTerm T1 T2 T3) 5 40 296 299 []
    simp only [List.nil_append] at h5
    rw [show dsFiveBoxes = dsBoxesBetween 5 40 296 299 from rfl, ← h5]
    show dsLoopSum _ 40 (dsMinN 60 60) =
      dsLoopSum (fun b => dsBoxSum (dsRTerm T1 T2 T3) 4 b (296 - b) (299 - b) (dsSnoc [] b)) 40 (299 / 5 + 1)
    rw [dsMinN_eq]
    apply dsLoopSum_congr
    intro b1 _ _
    show dsLoopSum _ b1 (dsMinN 300 ((299 - b1) / 4 + 1)) =
      dsLoopSum (fun b => dsBoxSum (dsRTerm T1 T2 T3) 3 b (296 - b1 - b) (299 - b1 - b) (dsSnoc [b1] b))
        b1 ((299 - b1) / 4 + 1)
    rw [dsMinN_eq, min_eq_right (by omega)]
    rfl
  unfold dsRMass
  rw [hsum, Nat.cast_list_sum, List.map_map, le_div_iff₀ (by positivity), ← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro b hb
  have := term_le hwf b hb
  rw [le_div_iff₀ (by positivity)] at this
  simpa using this

/-! ## Join lemmas for the overshoot chunks -/

theorem dsRChunk_join (T1 T2 : ℕ) (T3 : List ℕ) (b1 lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsRChunk T1 T2 T3 b1 lo hi = dsRChunk T1 T2 T3 b1 lo mid + dsRChunk T1 T2 T3 b1 mid hi := by
  unfold dsRChunk
  simp only [dsMinN_eq]
  exact dsLoopSum_cap_join _ _ _ _ _ h1 h2

theorem dsRChunk0_join (T1 T2 : ℕ) (T3 : List ℕ) (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsRChunk0 T1 T2 T3 lo hi = dsRChunk0 T1 T2 T3 lo mid + dsRChunk0 T1 T2 T3 mid hi := by
  unfold dsRChunk0
  simp only [dsMinN_eq]
  exact dsLoopSum_cap_join _ _ _ _ _ h1 h2

/-- The top end `300` of a second-cell range is the end of the frozen enumeration. -/
theorem dsRChunk_top (T1 T2 : ℕ) (T3 : List ℕ) (b1 lo : ℕ) :
    dsRChunk T1 T2 T3 b1 lo 300 = dsRChunk T1 T2 T3 b1 lo ((299 - b1) / 4 + 1) := by
  unfold dsRChunk
  congr 1
  show dsMinN 300 ((299 - b1) / 4 + 1) = dsMinN ((299 - b1) / 4 + 1) ((299 - b1) / 4 + 1)
  rw [dsMinN_eq, dsMinN_eq, min_self, min_eq_right (by omega)]

theorem dsRChunk0_one (T1 T2 : ℕ) (T3 : List ℕ) (b : ℕ) (hb : b < 60) :
    dsRChunk0 T1 T2 T3 b (b + 1) = dsRChunk T1 T2 T3 b b 300 := by
  unfold dsRChunk0
  rw [dsMinN_eq]
  simp only
  rw [min_eq_left (by omega), dsLoopSum_succ, if_neg (by omega), dsLoopSum_empty _ _ _ le_rfl]
  rfl

end Goldbach.DSSign
