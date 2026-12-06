import Goldbach.DoubleSieve4SignAuxEnum

/-!
# Double sieve 4 sign certificate: the overshoot terms of `ds4RMassK` (kernel side)

Loop sums, the mirror `ds4BoxSum_eq` of `dsBoxesBetween`, and the equalities of the kernel functions
`ds4SymN`, `ds4ProdN`, `ds4SumN`, `ds4MapSucc`, `ds4EsV` (elementary symmetric polynomials), `ds4IHN` with
the frozen mathematical definitions. The per-list ceilings `ds4RTerm5`, `ds4RTerm2` are compared with the
terms of `ds4RMassK` in `DoubleSieve4SignAuxMassTerm.lean`.
-/

namespace Goldbach.DS4Sign

open Goldbach

/-! ## Loops with sums -/

theorem ds4LoopSum_succ (f : ℕ → ℕ) (lo k : ℕ) :
    ds4LoopSum f lo (k + 1) = if k < lo then 0 else f k + ds4LoopSum f lo k := by
  show @Bool.rec (fun _ => ℕ) (Nat.add (f k) (ds4LoopSum f lo k)) 0 (Nat.blt k lo) = _
  rw [brec_eq]; simp only [Nat.blt_eq, Nat.add_eq]

theorem ds4LoopSum_eq (f : ℕ → ℕ) (lo hi : ℕ) :
    ds4LoopSum f lo hi = ((List.range' lo (hi - lo)).map f).sum := by
  induction hi with
  | zero => rw [Nat.zero_sub]; rfl
  | succ k ih =>
    rw [ds4LoopSum_succ]
    split_ifs with h
    · rw [show k + 1 - lo = 0 by omega]; rfl
    · rw [ih, show k + 1 - lo = (k - lo) + 1 by omega, List.range'_concat, List.map_append,
        List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [show lo + 1 * (k - lo) = k by omega]
      ring

theorem ds4LoopSum_join (f : ℕ → ℕ) (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ds4LoopSum f lo hi = ds4LoopSum f lo mid + ds4LoopSum f mid hi := by
  rw [ds4LoopSum_eq, ds4LoopSum_eq, ds4LoopSum_eq, ← List.sum_append, ← List.map_append]
  congr 2
  rw [show hi - lo = (mid - lo) + (hi - mid) by omega, ← List.range'_append]
  simp only [Nat.one_mul]
  congr 2
  omega

theorem ds4LoopSum_empty (f : ℕ → ℕ) (lo hi : ℕ) (h : hi ≤ lo) : ds4LoopSum f lo hi = 0 := by
  rw [ds4LoopSum_eq, show hi - lo = 0 by omega]; rfl

theorem ds4LoopSum_cap_join (f : ℕ → ℕ) (lo mid hi E : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ds4LoopSum f lo (min hi E) = ds4LoopSum f lo (min mid E) + ds4LoopSum f mid (min hi E) := by
  by_cases hm : mid ≤ E
  · rw [min_eq_left hm]
    exact ds4LoopSum_join _ lo mid (min hi E) h1 (le_min h2 hm)
  · rw [min_eq_right (by omega : E ≤ mid), min_eq_right (by omega : E ≤ hi),
      ds4LoopSum_empty _ mid E (by omega)]
    rfl

theorem ds4LoopSum_congr (f g : ℕ → ℕ) (lo hi : ℕ) (h : ∀ k, lo ≤ k → k < hi → f k = g k) :
    ds4LoopSum f lo hi = ds4LoopSum g lo hi := by
  rw [ds4LoopSum_eq, ds4LoopSum_eq]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range'_1] at hk
  exact h k hk.1 (by omega)

/-! ## The box enumeration -/

theorem ds4_sum_map_flatMap {α β : Type*} (L : List α) (F : α → List β) (h : β → ℕ) :
    ((L.flatMap F).map h).sum = (L.map fun a => ((F a).map h).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The box sum mirrors `dsBoxesBetween`. -/
theorem ds4BoxSum_eq (g : List ℕ → ℕ) : ∀ (k lo smin smax : ℕ) (pre : List ℕ),
    ds4BoxSum g k lo smin smax pre = ((dsBoxesBetween k lo smin smax).map fun b => g (pre ++ b)).sum := by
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
    show ds4LoopSum (fun b => ds4BoxSum g k b (smin - b) (smax - b) (ds4Snoc pre b)) lo
      (smax / (k + 1) + 1) = _
    rw [ds4LoopSum_eq]
    simp only [dsBoxesBetween]
    rw [ds4_sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [ih, ds4Snoc_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp

theorem ds4_mem_boxes : ∀ (k lo smin smax : ℕ) (b : List ℕ), b ∈ dsBoxesBetween k lo smin smax →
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

theorem ds4Cnt_eq (x : ℕ) (l : List ℕ) : ds4Cnt x l = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (ds4Cnt x l) (Nat.add (ds4Cnt x l) 1) (Nat.beq y x) = _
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

theorem ds4Sym_cons (x : ℕ) (l : List ℕ) : dsSym (x :: l) = (l.count x + 1) * dsSym l := by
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

theorem ds4SymN_eq (l : List ℕ) : ds4SymN l = dsSym l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show Nat.mul (Nat.add (ds4Cnt x l) 1) (ds4SymN l) = _
    rw [ih, ds4Cnt_eq, ds4Sym_cons]; rfl

theorem ds4ProdN_eq (l : List ℕ) : ds4ProdN l = l.prod := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.mul x (ds4ProdN l) = _; rw [ih, List.prod_cons]; rfl

theorem ds4SumN_eq (l : List ℕ) : ds4SumN l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.add x (ds4SumN l) = _; rw [ih, List.sum_cons]; rfl


theorem ds4MapSucc_eq (l : List ℕ) : ds4MapSucc l = l.map (· + 1) := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.add x 1 :: ds4MapSucc l = _; rw [ih]; rfl

theorem ds4EsV_eq (c : List ℕ) :
    ds4EsV c = (ds4Esym c 0, ds4Esym c 1, ds4Esym c 2, ds4Esym c 3, ds4Esym c 4, ds4Esym c 5) := by
  induction c with
  | nil => rfl
  | cons a l ih =>
    show (1, Nat.add (ds4EsV l).2.1 (Nat.mul a (ds4EsV l).1),
      Nat.add (ds4EsV l).2.2.1 (Nat.mul a (ds4EsV l).2.1),
      Nat.add (ds4EsV l).2.2.2.1 (Nat.mul a (ds4EsV l).2.2.1),
      Nat.add (ds4EsV l).2.2.2.2.1 (Nat.mul a (ds4EsV l).2.2.2.1),
      Nat.add (ds4EsV l).2.2.2.2.2 (Nat.mul a (ds4EsV l).2.2.2.2.1)) = _
    rw [ih]
    simp [ds4Esym]

theorem ds4IHN_eq (σ : ℕ) : (ds4IHN σ : ℝ) = 24 * dsIH5 σ := by
  unfold ds4IHN dsIH5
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

theorem prod_pos_of_ge {b : List ℕ} (h : ∀ x ∈ b, 83 ≤ x) : 0 < b.prod := by
  induction b with
  | nil => simp
  | cons x b ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (by have := h x (by simp); omega) (ih (fun y hy => h y (by simp [hy])))

theorem ds4Sym_pos (b : List ℕ) : 0 < dsSym b := by
  induction b with
  | nil => simp [dsSym]
  | cons x b ih => rw [ds4Sym_cons]; exact Nat.mul_pos (by omega) ih

/-! ## Join lemmas for the overshoot chunks -/

theorem ds4RChunk_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (b1 lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ds4RChunk T1 T2 T3 T4 b1 lo hi = ds4RChunk T1 T2 T3 T4 b1 lo mid + ds4RChunk T1 T2 T3 T4 b1 mid hi := by
  unfold ds4RChunk
  simp only [ds4MinN_eq]
  exact ds4LoopSum_cap_join _ _ _ _ _ h1 h2

theorem ds4RChunk0_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ds4RChunk0 T1 T2 T3 T4 lo hi = ds4RChunk0 T1 T2 T3 T4 lo mid + ds4RChunk0 T1 T2 T3 T4 mid hi := by
  unfold ds4RChunk0
  simp only [ds4MinN_eq]
  exact ds4LoopSum_cap_join _ _ _ _ _ h1 h2

/-- The top end `641` of a second-cell range is the end of the frozen enumeration. -/
theorem ds4RChunk_top (T1 : ℕ) (T2 T3 T4 : List ℕ) (b1 lo : ℕ) :
    ds4RChunk T1 T2 T3 T4 b1 lo 641 = ds4RChunk T1 T2 T3 T4 b1 lo ((640 - b1) / 4 + 1) := by
  unfold ds4RChunk
  congr 1
  show ds4MinN 641 ((640 - b1) / 4 + 1) = ds4MinN ((640 - b1) / 4 + 1) ((640 - b1) / 4 + 1)
  rw [ds4MinN_eq, ds4MinN_eq, min_self, min_eq_right (by omega)]

theorem ds4RChunk0_one (T1 : ℕ) (T2 T3 T4 : List ℕ) (b : ℕ) (hb : b < 129) :
    ds4RChunk0 T1 T2 T3 T4 b (b + 1) = ds4RChunk T1 T2 T3 T4 b b 641 := by
  unfold ds4RChunk0
  rw [ds4MinN_eq]
  simp only
  rw [min_eq_left (by omega), ds4LoopSum_succ, if_neg (by omega), ds4LoopSum_empty _ _ _ le_rfl]
  rfl

end Goldbach.DS4Sign
