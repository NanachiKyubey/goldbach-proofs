import Goldbach.DoubleSieve3SignAuxEval

/-!
# Double sieve 3 sign certificate: the chunk checks cover every valid label list

`ds3Walk_sound`: a passing node covers every valid list extending its prefix (each next label is
among the candidate cells of `ds3Kids`, `kid_step`). `ds3Chunk_sound`, `ds3Chunk1_sound`,
`ds3Chunk0_sound`: the three chunk levels; `ds3Chunk0_all`: `ds3Chunk0 T1 T2 T3 T4 plus 68 524 = true`
gives the test for every `ds3Valid` list. Join lemmas for the data shards.
-/

namespace Goldbach.DS3Sign

open Goldbach

def wsum (v : List (ℕ × ℕ)) : ℕ := (v.map fun e => e.1 * e.2).sum
def msum (v : List (ℕ × ℕ)) : ℕ := (v.map Prod.snd).sum

@[simp] theorem wsum_nil : wsum [] = 0 := rfl
@[simp] theorem msum_nil : msum [] = 0 := rfl
@[simp] theorem wsum_cons (e : ℕ × ℕ) (v : List (ℕ × ℕ)) : wsum (e :: v) = e.1 * e.2 + wsum v := by
  simp [wsum]
@[simp] theorem msum_cons (e : ℕ × ℕ) (v : List (ℕ × ℕ)) : msum (e :: v) = e.2 + msum v := by
  simp [msum]
@[simp] theorem wsum_append (v w : List (ℕ × ℕ)) : wsum (v ++ w) = wsum v + wsum w := by
  simp [wsum]
@[simp] theorem msum_append (v w : List (ℕ × ℕ)) : msum (v ++ w) = msum v + msum w := by
  simp [msum]

/-- The test passes for the list `v`. -/
def ds3Good (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (v : List (ℕ × ℕ)) : Prop :=
  ds3TestN T1 T2 T3 T4 plus (wsum v) (msum v) v.length (v.map Prod.fst) = true

/-- Labels after a cell `lo`: nondecreasing cells `≥ lo`, multiplicity rules. -/
def ExtOK (lo : ℕ) (w : List (ℕ × ℕ)) : Prop :=
  (w.map Prod.fst).Pairwise (· ≤ ·) ∧ ∀ e ∈ w, lo ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → 296 < 2 * (e.1 + 1))

theorem msum_ge_length {w : List (ℕ × ℕ)} (h : ∀ e ∈ w, 1 ≤ e.2) : w.length ≤ msum w :=
  length_le_msum w h

theorem wsum_ge (lo : ℕ) (w : List (ℕ × ℕ)) (h : ExtOK lo w) (hw : w ≠ []) : lo ≤ wsum w := by
  obtain ⟨e, w', rfl⟩ := List.exists_cons_of_ne_nil hw
  have h1 := (h.2 e (by simp))
  simp only [wsum_cons]
  have : lo * 1 ≤ e.1 * e.2 := Nat.mul_le_mul h1.1 h1.2.1
  omega

theorem ExtOK.tail {lo c m : ℕ} {w : List (ℕ × ℕ)} (h : ExtOK lo ((c, m) :: w)) : ExtOK c w := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.map_cons] at h1
  refine ⟨h1.of_cons, fun e he => ⟨?_, (h2 e (by simp [he])).2⟩⟩
  exact List.rel_of_pairwise_cons h1 (List.mem_map_of_mem he)

/-! ## Unfolding -/

theorem ds3Leaf_iff (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (s nf len : ℕ) (cells : List ℕ) :
    ds3Leaf T1 T2 T3 T4 plus s nf len cells = true ↔
      (2 ≤ len → 524 < s + nf → ds3TestN T1 T2 T3 T4 plus s nf len cells = true) := by
  unfold ds3Leaf
  rw [brec_eq, brec_eq]
  by_cases h2 : 2 ≤ len
  · by_cases h3 : 524 < s + nf
    · simp [h2, h3, Nat.ble_eq, Nat.blt_eq, Nat.add_eq]
    · simp [h2, h3, Nat.ble_eq, Nat.blt_eq, Nat.add_eq]
  · simp [h2, Nat.ble_eq]

theorem ite_false_and (b x : Bool) : (if b = true then x else false) = (b && x) := by
  cases b <;> rfl

theorem ds3Kids_iff (ih : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) (lo s nf len : ℕ) (cells : List ℕ)
    (clo chi m : ℕ) :
    ds3Kids ih lo s nf len cells clo chi m = true ↔
      ∀ c, ((ds3LoM lo m ≤ c ∧ c < ds3ExtHi s nf m) ∨ (ds3FinLo lo s nf m ≤ c ∧ c < (523 - s) / m + 1)) →
        clo ≤ c → c < chi → ih c (s + c * m) (nf + m) (len + 1) (cells ++ [c]) = true := by
  show @Bool.rec (fun _ => Bool) false
      (ds3Loop (fun c => ih c (s + c * m) (nf + m) (len + 1) (ds3Snoc cells c))
        (ds3MaxN (ds3FinLo lo s nf m) clo) (ds3MinN ((523 - s) / m + 1) chi))
      (ds3Loop (fun c => ih c (s + c * m) (nf + m) (len + 1) (ds3Snoc cells c))
        (ds3MaxN (ds3LoM lo m) clo) (ds3MinN (ds3ExtHi s nf m) chi)) = true ↔ _
  rw [brec_eq, ite_false_and]
  simp only [Bool.and_eq_true, ds3Loop_iff, ds3MaxN_eq, ds3MinN_eq, ds3Snoc_eq]
  constructor
  · rintro ⟨h1, h⟩ c hc hclo hchi
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h1 c (by omega) (by omega)
    · exact h c (by omega) (by omega)
  · intro h
    exact ⟨fun c hc1 hc2 => h c (Or.inl ⟨by omega, by omega⟩) (by omega) (by omega),
      fun c hc1 hc2 => h c (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega)⟩

theorem ds3LoM_eq (lo m : ℕ) : ds3LoM lo m = if m = 1 then lo else max lo 148 := by
  unfold ds3LoM; rw [brec_eq, ds3MaxN_eq]; simp only [Nat.beq_eq]

theorem ds3ExtHi_eq (s nf m : ℕ) : ds3ExtHi s nf m = if nf + m < 7 then (523 - s) / (m + 1) + 1 else 0 := by
  unfold ds3ExtHi; rw [brec_eq]; simp only [Nat.blt_eq]; rfl

theorem ds3FinLo_eq (lo s nf m : ℕ) :
    ds3FinLo lo s nf m = max (max (ds3LoM lo m) (ds3ExtHi s nf m)) ((525 - nf - m - s + m - 1) / m) := by
  unfold ds3FinLo; rw [ds3MaxN_eq, ds3MaxN_eq]; rfl

theorem ds3MHi_eq (lo s nf : ℕ) : ds3MHi lo s nf = min (8 - nf) ((523 - s) / lo + 1) := by
  unfold ds3MHi; rw [ds3MinN_eq]; rfl

theorem ds3MTop_eq (c : ℕ) : ds3MTop c = if 147 < c then 8 else 2 := by
  unfold ds3MTop; rw [brec_eq]; simp only [Nat.blt_eq]

/-- Every next label of a valid continuation is a candidate of `ds3Kids`. -/
theorem kid_step (ih : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) (lo s nf len : ℕ) (cells : List ℕ)
    (clo chi : ℕ) (hk : ds3Loop (ds3Kids ih lo s nf len cells clo chi) 1 (ds3MHi lo s nf) = true)
    (c m : ℕ) (w : List (ℕ × ℕ)) (h40 : 68 ≤ lo) (hext : ExtOK lo ((c, m) :: w))
    (hs : s + c * m + wsum w < 524) (hnf : nf + m + msum w ≤ 7)
    (hfin : w = [] → 524 < s + c * m + nf + m) (hclo : clo ≤ c) (hchi : c < chi) :
    ih c (s + c * m) (nf + m) (len + 1) (cells ++ [c]) = true := by
  obtain ⟨hlo, hm1, hmok⟩ := hext.2 (c, m) (by simp)
  simp only at hlo hm1 hmok
  have hcm : lo * m ≤ c * m := Nat.mul_le_mul_right m hlo
  have hlm : m * lo ≤ 523 - s := by rw [Nat.mul_comm]; omega
  rw [ds3Loop_iff] at hk
  have hk' := hk m hm1 (by
    rw [ds3MHi_eq, lt_min_iff]
    exact ⟨by omega, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr hlm)⟩)
  rw [ds3Kids_iff] at hk'
  have hLoM : ds3LoM lo m ≤ c := by
    rw [ds3LoM_eq]; split_ifs with h
    · exact hlo
    · have := hmok (by omega); omega
  apply hk' c _ hclo hchi
  by_cases hw : w = []
  · have hf := hfin hw
    by_cases hc : c < ds3ExtHi s nf m
    · exact Or.inl ⟨hLoM, hc⟩
    · right
      refine ⟨?_, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))⟩
      rw [ds3FinLo_eq]
      refine max_le (max_le hLoM (by omega)) ?_
      have hm0 : 0 < m := by omega
      have : (525 - nf - m - s + m - 1) / m < c + 1 := by
        rw [Nat.div_lt_iff_lt_mul hm0, Nat.add_mul, Nat.one_mul]
        omega
      omega
  · have hwc := wsum_ge c w hext.tail hw
    have hmw : 1 ≤ msum w := by
      have := msum_ge_length (fun e he => (hext.tail.2 e he).2.1)
      have : w.length ≠ 0 := by simpa using hw
      omega
    left
    refine ⟨hLoM, ?_⟩
    rw [ds3ExtHi_eq, if_pos (by omega)]
    have : c * (m + 1) ≤ 523 - s := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr this)

theorem ds3Walk_succ (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (f lo s nf len : ℕ) (cells : List ℕ) :
    ds3Walk T1 T2 T3 T4 plus (f + 1) lo s nf len cells = true ↔
      ds3Leaf T1 T2 T3 T4 plus s nf len cells = true ∧
        ds3Loop (ds3Kids (ds3Walk T1 T2 T3 T4 plus f) lo s nf len cells 0 524) 1 (ds3MHi lo s nf) = true := by
  show @Bool.rec (fun _ => Bool) false
      (ds3Loop (ds3Kids (ds3Walk T1 T2 T3 T4 plus f) lo s nf len cells 0 524) 1 (ds3MHi lo s nf))
      (ds3Leaf T1 T2 T3 T4 plus s nf len cells) = true ↔ _
  rw [brec_eq, ite_false_and, Bool.and_eq_true]

/-- A passing node covers every valid list extending its prefix. -/
theorem ds3Walk_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) : ∀ (fuel : ℕ) (pre : List (ℕ × ℕ))
    (lo : ℕ), 68 ≤ lo →
    ds3Walk T1 T2 T3 T4 plus fuel lo (wsum pre) (msum pre) pre.length (pre.map Prod.fst) = true →
    ∀ w, ExtOK lo w → w.length ≤ fuel → wsum pre + wsum w < 524 → msum pre + msum w ≤ 7 →
      2 ≤ pre.length + w.length → 524 < wsum pre + wsum w + (msum pre + msum w) →
      ds3Good T1 T2 T3 T4 plus (pre ++ w) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pre lo _ h w _ hw hs hm h2 h3
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    have h' := (ds3Leaf_iff T1 T2 T3 T4 plus _ _ _ _).mp h
    simp only [wsum_nil, msum_nil, List.length_nil, Nat.add_zero] at hs h2 h3
    unfold ds3Good
    simpa using h' h2 h3
  | succ f ih =>
    intro pre lo h40 h w hext hw hs hm h2 h3
    obtain ⟨hleaf, hloop⟩ := (ds3Walk_succ T1 T2 T3 T4 plus f lo _ _ _ _).mp h
    match w, hext, hw, hs, hm, h2, h3 with
    | [], _, _, hs, hm, h2, h3 =>
      simp only [wsum_nil, msum_nil, List.length_nil, Nat.add_zero] at hs h2 h3
      unfold ds3Good
      simpa using (ds3Leaf_iff T1 T2 T3 T4 plus _ _ _ _).mp hleaf h2 h3
    | (c, m) :: w', hext, hw, hs, hm, h2, h3 =>
      simp only [wsum_cons, msum_cons, List.length_cons] at hs hm h2 h3 hw
      have hkid := kid_step (ds3Walk T1 T2 T3 T4 plus f) lo (wsum pre) (msum pre) pre.length
        (pre.map Prod.fst) 0 524 hloop c m w' h40 hext (by omega) (by omega)
        (fun hw' => by subst hw'; simp at h3 ⊢; omega) (Nat.zero_le _) (by
          have := (hext.2 (c, m) (by simp)).2.1
          have : c ≤ c * m := Nat.le_mul_of_pos_right c this
          omega)
      have hc40 : 68 ≤ c := le_trans h40 (hext.2 (c, m) (by simp)).1
      have key := ih (pre ++ [(c, m)]) c hc40 (by simpa using hkid) w' hext.tail (by omega)
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      simpa using key

/-! ## The chunk levels -/

theorem valid_split {c1 m1 c2 m2 : ℕ} {w : List (ℕ × ℕ)} (h : ds3Valid ((c1, m1) :: (c2, m2) :: w)) :
    68 ≤ c1 ∧ c1 ≤ c2 ∧ 1 ≤ m1 ∧ 1 ≤ m2 ∧ (1 < m1 → 296 < 2 * (c1 + 1)) ∧
      (1 < m2 → 296 < 2 * (c2 + 1)) ∧ ExtOK c2 w ∧
      wsum ((c1, m1) :: (c2, m2) :: w) < 524 ∧ msum ((c1, m1) :: (c2, m2) :: w) ≤ 7 ∧
      524 < wsum ((c1, m1) :: (c2, m2) :: w) + msum ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨hp, -, h7, he, hs, hf⟩ := h
  have e1 := he (c1, m1) (by simp)
  have e2 := he (c2, m2) (by simp)
  simp only [List.map_cons] at hp
  have h12 : c1 ≤ c2 := List.rel_of_pairwise_cons hp (by simp)
  refine ⟨e1.1, h12, e1.2.1, e2.2.1, e1.2.2, e2.2.2, ⟨hp.of_cons.of_cons, fun e hw => ?_⟩, hs, h7, hf⟩
  exact ⟨List.rel_of_pairwise_cons hp.of_cons (List.mem_map_of_mem hw), (he e (by simp [hw])).2⟩

theorem ds3Pre2_iff (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo hi s nf : ℕ) :
    ds3Pre2 T1 T2 T3 T4 plus c1 c2 lo hi s nf = true ↔
      (lo ≤ c2 → ds3Leaf T1 T2 T3 T4 plus s nf 2 [c1, c2] = true) ∧
        ds3Loop (ds3Kids (ds3Walk T1 T2 T3 T4 plus 4) c2 s nf 2 [c1, c2] lo hi) 1 (ds3MHi c2 s nf) = true := by
  unfold ds3Pre2
  rw [brec_eq, ite_false_and, Bool.and_eq_true, brec_eq]
  by_cases h : lo ≤ c2
  · simp [h, Nat.ble_eq]
  · simp [h, Nat.ble_eq]

theorem ds3Pre2_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo hi m1 m2 : ℕ)
    (h : ds3Pre2 T1 T2 T3 T4 plus c1 c2 lo hi (c1 * m1 + c2 * m2) (m1 + m2) = true)
    (w : List (ℕ × ℕ)) (hv : ds3Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : w = [] → lo ≤ c2)
    (hr : ∀ c3 m3 w', w = (c3, m3) :: w' → lo ≤ c3 ∧ c3 < hi) :
    ds3Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, -, -, hext, hs, hm, hf⟩ := valid_split hv
  obtain ⟨hleaf, hloop⟩ := (ds3Pre2_iff T1 T2 T3 T4 plus c1 c2 lo hi _ _).mp h
  have hlen := (ds3Valid_props hv).2.2.1
  simp only [wsum_cons, msum_cons] at hs hm hf
  match w, hext, hlo, hr, hs, hm, hf, hlen with
  | [], _, hlo, _, hs, hm, hf, _ =>
    have := (ds3Leaf_iff T1 T2 T3 T4 plus _ _ _ _).mp (hleaf (hlo rfl)) (le_refl 2) (by simp at hf; omega)
    unfold ds3Good
    simpa [Nat.add_assoc] using this
  | (c3, m3) :: w', hext, _, hr, hs, hm, hf, hlen =>
    obtain ⟨hl3, hh3⟩ := hr c3 m3 w' rfl
    simp only [wsum_cons, msum_cons] at hs hm hf
    have hkid := kid_step (ds3Walk T1 T2 T3 T4 plus 4) c2 (c1 * m1 + c2 * m2) (m1 + m2) 2 [c1, c2] lo hi
      hloop c3 m3 w' (le_trans h40 h12) hext (by omega) (by omega)
      (fun hw' => by subst hw'; simp at hf; omega) hl3 hh3
    have hc3 : 68 ≤ c3 := le_trans (le_trans h40 h12) (hext.2 (c3, m3) (by simp)).1
    have key := ds3Walk_sound T1 T2 T3 T4 plus 4 [(c1, m1), (c2, m2), (c3, m3)] c3 hc3
      (by simpa [Nat.add_assoc] using hkid) w' hext.tail (by simp at hlen; omega)
      (by simp; omega) (by simp; omega) (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp; omega)
    simpa using key

theorem ds3Chunk_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo hi : ℕ)
    (h : ds3Chunk T1 T2 T3 T4 plus c1 c2 lo hi = true) (m1 m2 : ℕ) (w : List (ℕ × ℕ))
    (hv : ds3Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : w = [] → lo ≤ c2)
    (hr : ∀ c3 m3 w', w = (c3, m3) :: w' → lo ≤ c3 ∧ c3 < hi) :
    ds3Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, hk1, hk2, -, hs, hm, -⟩ := valid_split hv
  simp only [wsum_cons, msum_cons] at hs hm
  have hc1m : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
  have hc2m : c2 ≤ c2 * m2 := Nat.le_mul_of_pos_right c2 hm2
  unfold ds3Chunk at h
  rw [ds3Loop_iff] at h
  have h1 := h m1 hm1 (by rw [ds3MTop_eq]; split_ifs <;> omega)
  rw [ds3Loop_iff] at h1
  have h2 := h1 m2 hm2 (by
    show m2 < ds3MinN (8 - m1) (ds3MTop c2)
    rw [ds3MinN_eq, ds3MTop_eq]
    split_ifs with hh
    · omega
    · by_cases hm2' : 1 < m2
      · have := hk2 hm2'; omega
      · omega)
  rw [brec_eq, if_pos (by simp only [Nat.blt_eq, Nat.add_eq, Nat.mul_eq]; omega)] at h2
  exact ds3Pre2_sound T1 T2 T3 T4 plus c1 c2 lo hi m1 m2 h2 w hv hlo hr

theorem ds3Chunk1_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 lo hi : ℕ)
    (h : ds3Chunk1 T1 T2 T3 T4 plus c1 lo hi = true) (m1 c2 m2 : ℕ) (w : List (ℕ × ℕ))
    (hv : ds3Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : lo ≤ c2) (hhi : c2 < hi) :
    ds3Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, -, -, hext, hs, -, -⟩ := valid_split hv
  simp only [wsum_cons] at hs
  have hc1m : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
  have hc2m : c2 ≤ c2 * m2 := Nat.le_mul_of_pos_right c2 hm2
  unfold ds3Chunk1 at h
  rw [ds3Loop_iff, ds3MinN_eq] at h
  simp only [Nat.sub_eq] at h
  apply ds3Chunk_sound T1 T2 T3 T4 plus c1 c2 c2 524 (h c2 hlo (by omega)) m1 m2 w hv (fun _ => le_refl _)
  intro c3 m3 w' hw
  subst hw
  have hc3 := (hext.2 (c3, m3) (by simp))
  have : c3 ≤ c3 * m3 := Nat.le_mul_of_pos_right c3 hc3.2.1
  simp only [wsum_cons] at hs
  exact ⟨hc3.1, by omega⟩

theorem ds3Chunk0_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (lo hi : ℕ)
    (h : ds3Chunk0 T1 T2 T3 T4 plus lo hi = true) (m1 c1 c2 m2 : ℕ) (w : List (ℕ × ℕ))
    (hv : ds3Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : lo ≤ c1) (hhi : c1 < hi) :
    ds3Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, -, -, -, hs, -, -⟩ := valid_split hv
  simp only [wsum_cons] at hs
  have hc1m : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
  have hc2m : c2 ≤ c2 * m2 := Nat.le_mul_of_pos_right c2 hm2
  unfold ds3Chunk0 at h
  rw [ds3Loop_iff, ds3MinN_eq] at h
  simp only at h
  exact ds3Chunk1_sound T1 T2 T3 T4 plus c1 c1 524 (h c1 hlo (by omega)) m1 c2 m2 w hv h12 (by omega)

/-- `ds3Chunk0 T1 T2 T3 T4 plus 68 524 = true`: every valid list passes the test. -/
theorem ds3Chunk0_all (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool)
    (h : ds3Chunk0 T1 T2 T3 T4 plus 68 524 = true) (v : List (ℕ × ℕ)) (hv : ds3Valid v) :
    ds3Good T1 T2 T3 T4 plus v := by
  match v, hv with
  | (c1, m1) :: (c2, m2) :: w, hv =>
    obtain ⟨h40, -, hm1, -, -, -, -, hs, -, -⟩ := valid_split hv
    simp only [wsum_cons] at hs
    have : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
    exact ds3Chunk0_sound T1 T2 T3 T4 plus 68 524 h m1 c1 c2 m2 w hv h40 (by omega)
  | [], hv => exact absurd hv.2.1 (by simp)
  | [_], hv => exact absurd hv.2.1 (by simp)

/-! ## Join lemmas for the data shards -/

theorem ds3Chunk0_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (lo mid hi : ℕ)
    (ha : ds3Chunk0 T1 T2 T3 T4 plus lo mid = true) (hb : ds3Chunk0 T1 T2 T3 T4 plus mid hi = true) :
    ds3Chunk0 T1 T2 T3 T4 plus lo hi = true := by
  unfold ds3Chunk0 at *
  rw [ds3Loop_iff, ds3MinN_eq] at *
  intro k hk1 hk2
  by_cases hk : k < mid
  · exact ha k hk1 (by omega)
  · exact hb k (by omega) (by omega)

theorem ds3Chunk0_one (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c : ℕ)
    (h : ds3Chunk1 T1 T2 T3 T4 plus c c 524 = true) : ds3Chunk0 T1 T2 T3 T4 plus c (c + 1) = true := by
  unfold ds3Chunk0
  rw [ds3Loop_iff, ds3MinN_eq]
  intro k hk1 hk2
  have : k = c := by omega
  subst this; exact h

theorem ds3Chunk1_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 lo mid hi : ℕ)
    (ha : ds3Chunk1 T1 T2 T3 T4 plus c1 lo mid = true) (hb : ds3Chunk1 T1 T2 T3 T4 plus c1 mid hi = true) :
    ds3Chunk1 T1 T2 T3 T4 plus c1 lo hi = true := by
  unfold ds3Chunk1 at *
  rw [ds3Loop_iff, ds3MinN_eq] at *
  intro k hk1 hk2
  by_cases hk : k < mid
  · exact ha k hk1 (by omega)
  · exact hb k (by omega) (by omega)

theorem ds3Chunk1_one (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c : ℕ)
    (h : ds3Chunk T1 T2 T3 T4 plus c1 c c 524 = true) : ds3Chunk1 T1 T2 T3 T4 plus c1 c (c + 1) = true := by
  unfold ds3Chunk1
  rw [ds3Loop_iff, ds3MinN_eq]
  intro k hk1 hk2
  have : k = c := by omega
  subst this; exact h

theorem ds3Pre2_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo mid hi s nf : ℕ)
    (ha : ds3Pre2 T1 T2 T3 T4 plus c1 c2 lo mid s nf = true)
    (hb : ds3Pre2 T1 T2 T3 T4 plus c1 c2 mid hi s nf = true) :
    ds3Pre2 T1 T2 T3 T4 plus c1 c2 lo hi s nf = true := by
  rw [ds3Pre2_iff] at *
  obtain ⟨la, ka⟩ := ha
  obtain ⟨-, kb⟩ := hb
  refine ⟨la, ?_⟩
  rw [ds3Loop_iff] at *
  intro m hm1 hm2
  have kam := ka m hm1 hm2
  have kbm := kb m hm1 hm2
  rw [ds3Kids_iff] at *
  intro c hc hclo hchi
  by_cases hk : c < mid
  · exact kam c hc hclo hk
  · exact kbm c hc (by omega) hchi

theorem ds3Chunk_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo mid hi : ℕ)
    (ha : ds3Chunk T1 T2 T3 T4 plus c1 c2 lo mid = true) (hb : ds3Chunk T1 T2 T3 T4 plus c1 c2 mid hi = true) :
    ds3Chunk T1 T2 T3 T4 plus c1 c2 lo hi = true := by
  unfold ds3Chunk at *
  rw [ds3Loop_iff] at *
  intro m1 hm1 hm1'
  have ka := ha m1 hm1 hm1'
  have kb := hb m1 hm1 hm1'
  rw [ds3Loop_iff] at *
  intro m2 hm2 hm2'
  have ka2 := ka m2 hm2 hm2'
  have kb2 := kb m2 hm2 hm2'
  rw [brec_eq] at *
  split_ifs at * with hh
  · exact ds3Pre2_join T1 T2 T3 T4 plus c1 c2 lo mid hi _ _ ka2 kb2
  · rfl

end Goldbach.DS3Sign
