import Goldbach.DoubleSieve2MeanDataSoundTerm
import Goldbach.DoubleSieve2Sign

/-!
# Double sieve 2 mean certificate: soundness of the kernel computations (module D2-data)

For arbitrary storage words `T1 T2 T3 T4` (S2-core layout) and grid data `G`:

* `meanLB_ge`: `(totS P - totS N) / 10^30 ≤ ds2MeanLB τ (gridF G)` for `τ = tabN neg T1 T2 T3 T4`
  (`ds2TableOf T1 T2 T3 T4`, or `dsNeg` of it when `neg`), where `totS g` is the sum of `g` over the four
  box enumerations `ds2BoxSum g k 44 0 189 []` (`k = 1 … 4`) and `P`, `N` are `boxP`, `boxN`;
* `gridOK_of`: `ds2GridOK (gridF G)` from the two loop checks of the grid;
* `gv_top`: `ds2Gv (gridF G) 43008 = gridF G 43008 / 10^24`;
* `net_ge`: a lower bound for `ds2Net` from bounds of its parts;
* join lemmas of the chunk sums `mSum` and of the grid loops, for the term-mode assembly.
-/

namespace Goldbach.DS2Mean

open Goldbach Goldbach.DS2Sign

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! ## The tables -/

/-- The table `ds2TableOf T1 T2 T3 T4`, negated when `neg`. -/
noncomputable def tabN (neg : Bool) (T1 : ℕ) (T2 T3 T4 : List ℕ) : DSTable :=
  if neg then dsNeg (ds2TableOf T1 T2 T3 T4) else ds2TableOf T1 T2 T3 T4

theorem ds2Num_neg (τ : DSTable) (S : List ℕ) : ds2Num (dsNeg τ) S = -ds2Num τ S := by
  unfold ds2Num dsNeg
  dsimp only
  split_ifs <;> simp

/-- A mark box: one to four sorted cells `≥ 44` with sum `≤ 189`. -/
def MarkBox (b : List ℕ) : Prop :=
  1 ≤ b.length ∧ b.length ≤ 4 ∧ b.Pairwise (· ≤ ·) ∧ (∀ x ∈ b, 44 ≤ x) ∧ b.sum ≤ 189

theorem num_fieldOf (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) (hb : MarkBox b) :
    ds2Num (ds2TableOf T1 T2 T3 T4) b = ds2FieldVal (fieldOf T1 T2 T3 T4 b) := by
  obtain ⟨hl1, hl4, hp, h44, hs⟩ := hb
  match b, hl1, hl4, hp, h44, hs with
  | [a], _, _, _, h44, hs =>
    simp only [List.sum_cons, List.sum_nil] at hs
    exact ds2Num_single T1 T2 T3 T4 a (h44 a (by simp)) (by omega)
  | [a, b], _, _, hp, h44, hs =>
    simp only [List.sum_cons, List.sum_nil] at hs
    have hab : a ≤ b := List.rel_of_pairwise_cons hp (by simp)
    exact ds2Num_pair T1 T2 T3 T4 a b (h44 a (by simp)) hab (by omega)
  | [a, b, c], _, _, hp, h44, hs =>
    simp only [List.sum_cons, List.sum_nil] at hs
    have hab : a ≤ b := List.rel_of_pairwise_cons hp (by simp)
    have hbc : b ≤ c := List.rel_of_pairwise_cons hp.of_cons (by simp)
    exact ds2Num_triple T1 T2 T3 T4 a b c (h44 a (by simp)) hab hbc (by omega)
  | [a, b, c, d], _, _, hp, h44, hs =>
    simp only [List.sum_cons, List.sum_nil] at hs
    have hab : a ≤ b := List.rel_of_pairwise_cons hp (by simp)
    have hbc : b ≤ c := List.rel_of_pairwise_cons hp.of_cons (by simp)
    have hcd : c ≤ d := List.rel_of_pairwise_cons hp.of_cons.of_cons (by simp)
    exact ds2Num_quad T1 T2 T3 T4 a b c d (h44 a (by simp)) hab hbc hcd (by omega)
  | _ :: _ :: _ :: _ :: _ :: _, _, hl4, _, _, _ =>
    simp only [List.length_cons] at hl4; omega

theorem clampF_eq (fd : ℕ) : clampF fd = min (fd - 274877906944) 1000000000 := by
  unfold clampF; rw [ds2MinN_eq]; rfl

theorem fieldVal_cast (fd : ℕ) :
    ((ds2FieldVal fd : ℤ) : ℚ) = ((clampF fd : ℕ) : ℚ) - 500000000 := by
  unfold ds2FieldVal; rw [clampF_eq]; push_cast; ring

/-- The coefficient of a mark box from the storage field. -/
theorem coefN_val (neg : Bool) (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ) (hb : MarkBox b) :
    val (coefN neg T1 T2 T3 T4 b) = (ds2Num (tabN neg T1 T2 T3 T4) b : ℚ) / (100000000 * dsSym b) ∧
      0 < (coefN neg T1 T2 T3 T4 b).d := by
  have hnum := num_fieldOf T1 T2 T3 T4 b hb
  have hsym := ds2SymN_eq b
  have hpos : 0 < Nat.mul 100000000 (ds2SymN b) := by
    rw [hsym]; exact Nat.mul_pos (by norm_num) (ds2Sym_pos b)
  cases neg
  · refine ⟨?_, hpos⟩
    show val (DQ.mk (Nat.sub (clampF (fieldOf T1 T2 T3 T4 b)) 500000000)
      (Nat.sub 500000000 (clampF (fieldOf T1 T2 T3 T4 b))) (Nat.mul 100000000 (ds2SymN b))) = _
    rw [val_mk]
    simp only [Nat.sub_eq, Nat.mul_eq]
    rw [cast_sub_trunc, hsym]
    unfold tabN
    simp only [Bool.false_eq_true, if_false]
    rw [hnum, fieldVal_cast]
    push_cast
    ring
  · refine ⟨?_, hpos⟩
    show val (DQ.mk (Nat.sub 500000000 (clampF (fieldOf T1 T2 T3 T4 b)))
      (Nat.sub (clampF (fieldOf T1 T2 T3 T4 b)) 500000000) (Nat.mul 100000000 (ds2SymN b))) = _
    rw [val_mk]
    simp only [Nat.sub_eq, Nat.mul_eq]
    rw [cast_sub_trunc, hsym]
    unfold tabN
    simp only [if_true]
    rw [ds2Num_neg, hnum, Int.cast_neg, fieldVal_cast]
    push_cast
    ring

/-- **One mark box**: `P - N ≤ 10^30 · ds2BoxTerm`. -/
theorem boxLB_le (neg : Bool) (G : List (List ℕ)) (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : List ℕ)
    (hb : MarkBox b) :
    ((boxLB neg G T1 T2 T3 T4 b).1 : ℚ) - (boxLB neg G T1 T2 T3 T4 b).2 ≤
      10 ^ 30 * ds2BoxTerm (tabN neg T1 T2 T3 T4) (gridF G) b := by
  obtain ⟨hv, hd⟩ := coefN_val neg T1 T2 T3 T4 b hb
  have h := boxTermN_le G (coefN neg T1 T2 T3 T4 b) hd b ⟨hb.1, hb.2.1, hb.2.2.2.1⟩
  rw [hv] at h
  exact h

/-! ## The sum over the mark boxes -/

theorem markBoxes_eq : ds2MarkBoxes = dsBoxesBetween 1 44 0 189 ++ (dsBoxesBetween 2 44 0 189 ++
    (dsBoxesBetween 3 44 0 189 ++ dsBoxesBetween 4 44 0 189)) := by
  simp only [ds2MarkBoxes, ds2L0, ds2U, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem markBox_of_mem (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (b : List ℕ)
    (hb : b ∈ dsBoxesBetween k 44 0 189) : MarkBox b := by
  obtain ⟨h1, h2, h3, _, h5⟩ := ds2_mem_boxes k 44 0 189 b hb
  exact ⟨by omega, by omega, h3, h2, h5⟩

/-- The sum of `g` over the four box enumerations (`k = 1 … 4`). -/
noncomputable def totS (g : List ℕ → ℕ) : ℕ :=
  ds2BoxSum g 1 44 0 189 [] + ds2BoxSum g 2 44 0 189 [] + ds2BoxSum g 3 44 0 189 [] +
    ds2BoxSum g 4 44 0 189 []

theorem sum_sub_map (L : List (List ℕ)) (f g : List ℕ → ℚ) :
    (L.map f).sum - (L.map g).sum = (L.map fun x => f x - g x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

theorem boxes_le (neg : Bool) (G : List (List ℕ)) (T1 : ℕ) (T2 T3 T4 : List ℕ) (k : ℕ) (hk1 : 1 ≤ k)
    (hk4 : k ≤ 4) :
    ((ds2BoxSum (boxP neg G T1 T2 T3 T4) k 44 0 189 [] : ℕ) : ℚ) -
        (ds2BoxSum (boxN neg G T1 T2 T3 T4) k 44 0 189 [] : ℕ) ≤
      10 ^ 30 * ((dsBoxesBetween k 44 0 189).map (ds2BoxTerm (tabN neg T1 T2 T3 T4) (gridF G))).sum := by
  rw [ds2BoxSum_eq, ds2BoxSum_eq]
  simp only [List.nil_append]
  have e : ∀ g : List ℕ → ℕ, ((((dsBoxesBetween k 44 0 189).map fun b => g b).sum : ℕ) : ℚ) =
      ((dsBoxesBetween k 44 0 189).map fun b => ((g b : ℕ) : ℚ)).sum := by
    intro g; rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [e, e, sum_sub_map, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro b hb
  exact boxLB_le neg G T1 T2 T3 T4 b (markBox_of_mem k hk1 hk4 b hb)

/-- **The certified lower bound** `ds2MeanLB` from the two natural totals. -/
theorem meanLB_ge (neg : Bool) (G : List (List ℕ)) (T1 : ℕ) (T2 T3 T4 : List ℕ) :
    ((((totS (boxP neg G T1 T2 T3 T4) : ℚ) - totS (boxN neg G T1 T2 T3 T4)) / 10 ^ 30 : ℚ) : ℝ) ≤
      ds2MeanLB (tabN neg T1 T2 T3 T4) (gridF G) := by
  unfold ds2MeanLB
  rw [Rat.cast_le, markBoxes_eq]
  simp only [List.map_append, List.sum_append]
  have h1 := boxes_le neg G T1 T2 T3 T4 1 le_rfl (by norm_num)
  have h2 := boxes_le neg G T1 T2 T3 T4 2 (by norm_num) (by norm_num)
  have h3 := boxes_le neg G T1 T2 T3 T4 3 (by norm_num) (by norm_num)
  have h4 := boxes_le neg G T1 T2 T3 T4 4 (by norm_num) le_rfl
  unfold totS
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## The grid -/

theorem ds2Loop_join (f : ℕ → Bool) (lo mid hi : ℕ) (h1 : ds2Loop f lo mid = true)
    (h2 : ds2Loop f mid hi = true) : ds2Loop f lo hi = true := by
  rw [ds2Loop_iff] at h1 h2 ⊢
  intro k hk1 hk2
  by_cases h : k < mid
  · exact h1 k hk1 h
  · exact h2 k (by omega) hk2

theorem gridOK_of (G : List (List ℕ)) (hI : ds2Loop (gridInit G) 5632 11265 = true)
    (hS : ds2Loop (gridStep G) 11265 43009 = true) : ds2GridOK (gridF G) := by
  rw [ds2Loop_iff] at hI hS
  constructor
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    have := hI i h1 (by omega)
    unfold gridInit at this
    exact Nat.eq_of_beq_eq_true this
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    have := hS i h1 (by omega)
    unfold gridStep at this
    exact Nat.eq_of_beq_eq_true this

theorem gv_top (G : List (List ℕ)) (F : ℕ) (hF : gridF G 43008 = F) :
    ds2Gv (gridF G) 43008 = (F : ℚ) / 10 ^ 24 := by
  unfold ds2Gv
  rw [hF]
  field_simp
  push_cast
  ring

/-! ## The net -/

/-- The certified net from bounds of its parts (`ds2RMass` enters through an upper bound). -/
theorem net_ge (τm τp : DSTable) (f : ℕ → ℕ) (c Z Lm Lp Rb : ℝ)
    (hZ : ((ds2Gv f 43008 : ℚ) : ℝ) = Z) (hM : Lm ≤ ds2MeanLB τm f) (hP : Lp ≤ ds2MeanLB (dsNeg τp) f)
    (hR : ds2RMass τm ≤ Rb) (hR0 : 0 ≤ ds2RMass τm) (hB : 0 ≤ Z + 1 / 10 ^ 6 - Lp)
    (hc : c ≤ (Z - 1 / 10 ^ 6 + Lm) - (Z + 1 / 10 ^ 6 - Lp) * (129 / 128) * Rb) :
    c ≤ ds2Net τm τp f := by
  unfold ds2Net ds2GridErr
  push_cast
  rw [hZ]
  have h1 : (Z + 1 / 10 ^ 6 - ds2MeanLB (dsNeg τp) f) * (129 / 128) * ds2RMass τm ≤
      (Z + 1 / 10 ^ 6 - Lp) * (129 / 128) * ds2RMass τm :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hR0
  have h2 : (Z + 1 / 10 ^ 6 - Lp) * (129 / 128) * ds2RMass τm ≤ (Z + 1 / 10 ^ 6 - Lp) * (129 / 128) * Rb :=
    mul_le_mul_of_nonneg_left hR (mul_nonneg hB (by norm_num))
  linarith

/-! ## Joins of the chunk sums -/

theorem mSum_split (g : List ℕ → ℕ) (r : ℕ) (pre : List ℕ) (lo mid hi a b : ℕ) (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) (ha : mSum g r pre lo mid = a) (hb : mSum g r pre mid hi = b) :
    mSum g r pre lo hi = a + b := by
  rw [← ha, ← hb]
  exact ds2LoopSum_join _ _ _ _ h1 h2

theorem mSum_cell (g : List ℕ → ℕ) (r : ℕ) (pre pre' : List ℕ) (c E a : ℕ) (hpre : pre ++ [c] = pre')
    (hE : (189 - pre.sum - c) / (r + 1) + 1 = E) (h : mSum g r pre' c E = a) :
    mSum g (r + 1) pre c (c + 1) = a := by
  rw [← h, ← hpre, ← hE]
  unfold mSum
  rw [ds2LoopSum_succ, if_neg (lt_irrefl c), ds2LoopSum_empty _ _ _ le_rfl, Nat.add_zero]
  show ds2LoopSum (fun b => ds2BoxSum g r b (Nat.sub 0 b) (Nat.sub (Nat.sub (Nat.sub 189 (ds2SumN pre)) c) b)
      (ds2Snoc (ds2Snoc pre c) b)) c (Nat.add (Nat.div (Nat.sub (Nat.sub 189 (ds2SumN pre)) c) (Nat.add r 1)) 1) = _
  simp only [Nat.sub_eq, Nat.add_eq, ds2SumN_eq, ds2Snoc_eq, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  apply ds2LoopSum_congr
  intro b _ _
  simp only [Nat.zero_sub, Nat.sub_sub]

theorem mSum_top (g : List ℕ → ℕ) (k E a : ℕ) (hE : 189 / (k + 1) + 1 = E) (h : mSum g k [] 44 E = a) :
    ds2BoxSum g (k + 1) 44 0 189 [] = a := by
  rw [← h, ← hE]
  show ds2LoopSum (fun b => ds2BoxSum g k b (Nat.sub 0 b) (Nat.sub 189 b) (ds2Snoc [] b)) 44
    (Nat.add (Nat.div 189 (Nat.add k 1)) 1) = _
  unfold mSum
  simp only [Nat.sub_eq, Nat.add_eq, ds2SumN_eq, List.sum_nil, Nat.sub_zero]
  apply ds2LoopSum_congr
  intro b _ _
  rw [Nat.zero_sub]

theorem mSum_last (g : List ℕ → ℕ) (pre : List ℕ) (lo hi : ℕ) :
    mSum g 0 pre lo hi = ds2LoopSum (fun c => g (ds2Snoc pre c)) lo hi := rfl

/-! ## Join wrappers with explicit numerals (for the generated term proofs) -/

theorem mSum_split' (g : List ℕ → ℕ) (r : ℕ) (pre : List ℕ) (lo mid hi a b c : ℕ) (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) (hc : a + b = c) (ha : mSum g r pre lo mid = a) (hb : mSum g r pre mid hi = b) :
    mSum g r pre lo hi = c := by
  rw [← hc]; exact mSum_split g r pre lo mid hi a b h1 h2 ha hb

theorem mSum_cell' (g : List ℕ → ℕ) (r r1 : ℕ) (pre pre' : List ℕ) (c c1 E a : ℕ) (hr : r + 1 = r1)
    (hc : c + 1 = c1) (hpre : pre ++ [c] = pre') (hE : (189 - pre.sum - c) / (r + 1) + 1 = E)
    (h : mSum g r pre' c E = a) : mSum g r1 pre c c1 = a := by
  subst hr hc; exact mSum_cell g r pre pre' c E a hpre hE h

theorem mSum_top' (g : List ℕ → ℕ) (k k1 E a : ℕ) (hk : k + 1 = k1) (hE : 189 / (k + 1) + 1 = E)
    (h : mSum g k [] 44 E = a) : ds2BoxSum g k1 44 0 189 [] = a := by
  subst hk; exact mSum_top g k E a hE h

theorem totS_eq (g : List ℕ → ℕ) (a b c d t : ℕ) (h1 : ds2BoxSum g 1 44 0 189 [] = a)
    (h2 : ds2BoxSum g 2 44 0 189 [] = b) (h3 : ds2BoxSum g 3 44 0 189 [] = c)
    (h4 : ds2BoxSum g 4 44 0 189 [] = d) (ht : a + b + c + d = t) : totS g = t := by
  unfold totS; rw [h1, h2, h3, h4]; exact ht

/-- `meanLB_ge` with the two totals given as numerals. -/
theorem meanLB_of (neg : Bool) (G : List (List ℕ)) (T1 : ℕ) (T2 T3 T4 : List ℕ) (A B : ℕ)
    (hA : totS (boxP neg G T1 T2 T3 T4) = A) (hB : totS (boxN neg G T1 T2 T3 T4) = B) :
    ((((A : ℚ) - (B : ℚ)) / 10 ^ 30 : ℚ) : ℝ) ≤ ds2MeanLB (tabN neg T1 T2 T3 T4) (gridF G) := by
  rw [← hA, ← hB]; exact meanLB_ge neg G T1 T2 T3 T4

end Goldbach.DS2Mean
