import Goldbach.DoubleSieve2SignAuxEval

/-!
# Double sieve 2 sign certificate: the chunk checks cover every valid label list

`ds2Walk_sound`: a passing node covers every valid list extending its prefix (each next label is
among the candidate cells of `ds2Kids`, `kid_step`). `ds2Chunk_sound`, `ds2Chunk1_sound`,
`ds2Chunk0_sound`: the three chunk levels; `ds2Chunk0_all`: `ds2Chunk0 T1 T2 T3 T4 plus 44 336 = true`
gives the test for every `ds2Valid` list. Join lemmas for the data shards.
-/

namespace Goldbach.DS2Sign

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
def ds2Good (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (v : List (ℕ × ℕ)) : Prop :=
  ds2TestN T1 T2 T3 T4 plus (wsum v) (msum v) v.length (v.map Prod.fst) = true

/-- Labels after a cell `lo`: nondecreasing cells `≥ lo`, multiplicity rules. -/
def ExtOK (lo : ℕ) (w : List (ℕ × ℕ)) : Prop :=
  (w.map Prod.fst).Pairwise (· ≤ ·) ∧ ∀ e ∈ w, lo ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → 190 < 2 * (e.1 + 1))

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

theorem ds2Leaf_iff (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (s nf len : ℕ) (cells : List ℕ) :
    ds2Leaf T1 T2 T3 T4 plus s nf len cells = true ↔
      (2 ≤ len → 336 < s + nf → ds2TestN T1 T2 T3 T4 plus s nf len cells = true) := by
  unfold ds2Leaf
  rw [brec_eq, brec_eq]
  by_cases h2 : 2 ≤ len
  · by_cases h3 : 336 < s + nf
    · simp [h2, h3, Nat.ble_eq, Nat.blt_eq, Nat.add_eq]
    · simp [h2, h3, Nat.ble_eq, Nat.blt_eq, Nat.add_eq]
  · simp [h2, Nat.ble_eq]

theorem ite_false_and (b x : Bool) : (if b = true then x else false) = (b && x) := by
  cases b <;> rfl

theorem ds2Kids_iff (ih : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) (lo s nf len : ℕ) (cells : List ℕ)
    (clo chi m : ℕ) :
    ds2Kids ih lo s nf len cells clo chi m = true ↔
      ∀ c, ((ds2LoM lo m ≤ c ∧ c < ds2ExtHi s nf m) ∨ (ds2FinLo lo s nf m ≤ c ∧ c < (335 - s) / m + 1)) →
        clo ≤ c → c < chi → ih c (s + c * m) (nf + m) (len + 1) (cells ++ [c]) = true := by
  show @Bool.rec (fun _ => Bool) false
      (ds2Loop (fun c => ih c (s + c * m) (nf + m) (len + 1) (ds2Snoc cells c))
        (ds2MaxN (ds2FinLo lo s nf m) clo) (ds2MinN ((335 - s) / m + 1) chi))
      (ds2Loop (fun c => ih c (s + c * m) (nf + m) (len + 1) (ds2Snoc cells c))
        (ds2MaxN (ds2LoM lo m) clo) (ds2MinN (ds2ExtHi s nf m) chi)) = true ↔ _
  rw [brec_eq, ite_false_and]
  simp only [Bool.and_eq_true, ds2Loop_iff, ds2MaxN_eq, ds2MinN_eq, ds2Snoc_eq]
  constructor
  · rintro ⟨h1, h⟩ c hc hclo hchi
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h1 c (by omega) (by omega)
    · exact h c (by omega) (by omega)
  · intro h
    exact ⟨fun c hc1 hc2 => h c (Or.inl ⟨by omega, by omega⟩) (by omega) (by omega),
      fun c hc1 hc2 => h c (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega)⟩

theorem ds2LoM_eq (lo m : ℕ) : ds2LoM lo m = if m = 1 then lo else max lo 95 := by
  unfold ds2LoM; rw [brec_eq, ds2MaxN_eq]; simp only [Nat.beq_eq]

theorem ds2ExtHi_eq (s nf m : ℕ) : ds2ExtHi s nf m = if nf + m < 7 then (335 - s) / (m + 1) + 1 else 0 := by
  unfold ds2ExtHi; rw [brec_eq]; simp only [Nat.blt_eq]; rfl

theorem ds2FinLo_eq (lo s nf m : ℕ) :
    ds2FinLo lo s nf m = max (max (ds2LoM lo m) (ds2ExtHi s nf m)) ((337 - nf - m - s + m - 1) / m) := by
  unfold ds2FinLo; rw [ds2MaxN_eq, ds2MaxN_eq]; rfl

theorem ds2MHi_eq (lo s nf : ℕ) : ds2MHi lo s nf = min (8 - nf) ((335 - s) / lo + 1) := by
  unfold ds2MHi; rw [ds2MinN_eq]; rfl

theorem ds2MTop_eq (c : ℕ) : ds2MTop c = if 94 < c then 8 else 2 := by
  unfold ds2MTop; rw [brec_eq]; simp only [Nat.blt_eq]

/-- Every next label of a valid continuation is a candidate of `ds2Kids`. -/
theorem kid_step (ih : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) (lo s nf len : ℕ) (cells : List ℕ)
    (clo chi : ℕ) (hk : ds2Loop (ds2Kids ih lo s nf len cells clo chi) 1 (ds2MHi lo s nf) = true)
    (c m : ℕ) (w : List (ℕ × ℕ)) (h40 : 44 ≤ lo) (hext : ExtOK lo ((c, m) :: w))
    (hs : s + c * m + wsum w < 336) (hnf : nf + m + msum w ≤ 7)
    (hfin : w = [] → 336 < s + c * m + nf + m) (hclo : clo ≤ c) (hchi : c < chi) :
    ih c (s + c * m) (nf + m) (len + 1) (cells ++ [c]) = true := by
  obtain ⟨hlo, hm1, hmok⟩ := hext.2 (c, m) (by simp)
  simp only at hlo hm1 hmok
  have hcm : lo * m ≤ c * m := Nat.mul_le_mul_right m hlo
  have hlm : m * lo ≤ 335 - s := by rw [Nat.mul_comm]; omega
  rw [ds2Loop_iff] at hk
  have hk' := hk m hm1 (by
    rw [ds2MHi_eq, lt_min_iff]
    exact ⟨by omega, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr hlm)⟩)
  rw [ds2Kids_iff] at hk'
  have hLoM : ds2LoM lo m ≤ c := by
    rw [ds2LoM_eq]; split_ifs with h
    · exact hlo
    · have := hmok (by omega); omega
  apply hk' c _ hclo hchi
  by_cases hw : w = []
  · have hf := hfin hw
    by_cases hc : c < ds2ExtHi s nf m
    · exact Or.inl ⟨hLoM, hc⟩
    · right
      refine ⟨?_, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))⟩
      rw [ds2FinLo_eq]
      refine max_le (max_le hLoM (by omega)) ?_
      have hm0 : 0 < m := by omega
      have : (337 - nf - m - s + m - 1) / m < c + 1 := by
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
    rw [ds2ExtHi_eq, if_pos (by omega)]
    have : c * (m + 1) ≤ 335 - s := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr this)

theorem ds2Walk_succ (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (f lo s nf len : ℕ) (cells : List ℕ) :
    ds2Walk T1 T2 T3 T4 plus (f + 1) lo s nf len cells = true ↔
      ds2Leaf T1 T2 T3 T4 plus s nf len cells = true ∧
        ds2Loop (ds2Kids (ds2Walk T1 T2 T3 T4 plus f) lo s nf len cells 0 336) 1 (ds2MHi lo s nf) = true := by
  show @Bool.rec (fun _ => Bool) false
      (ds2Loop (ds2Kids (ds2Walk T1 T2 T3 T4 plus f) lo s nf len cells 0 336) 1 (ds2MHi lo s nf))
      (ds2Leaf T1 T2 T3 T4 plus s nf len cells) = true ↔ _
  rw [brec_eq, ite_false_and, Bool.and_eq_true]

/-- A passing node covers every valid list extending its prefix. -/
theorem ds2Walk_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) : ∀ (fuel : ℕ) (pre : List (ℕ × ℕ))
    (lo : ℕ), 44 ≤ lo →
    ds2Walk T1 T2 T3 T4 plus fuel lo (wsum pre) (msum pre) pre.length (pre.map Prod.fst) = true →
    ∀ w, ExtOK lo w → w.length ≤ fuel → wsum pre + wsum w < 336 → msum pre + msum w ≤ 7 →
      2 ≤ pre.length + w.length → 336 < wsum pre + wsum w + (msum pre + msum w) →
      ds2Good T1 T2 T3 T4 plus (pre ++ w) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pre lo _ h w _ hw hs hm h2 h3
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    have h' := (ds2Leaf_iff T1 T2 T3 T4 plus _ _ _ _).mp h
    simp only [wsum_nil, msum_nil, List.length_nil, Nat.add_zero] at hs h2 h3
    unfold ds2Good
    simpa using h' h2 h3
  | succ f ih =>
    intro pre lo h40 h w hext hw hs hm h2 h3
    obtain ⟨hleaf, hloop⟩ := (ds2Walk_succ T1 T2 T3 T4 plus f lo _ _ _ _).mp h
    match w, hext, hw, hs, hm, h2, h3 with
    | [], _, _, hs, hm, h2, h3 =>
      simp only [wsum_nil, msum_nil, List.length_nil, Nat.add_zero] at hs h2 h3
      unfold ds2Good
      simpa using (ds2Leaf_iff T1 T2 T3 T4 plus _ _ _ _).mp hleaf h2 h3
    | (c, m) :: w', hext, hw, hs, hm, h2, h3 =>
      simp only [wsum_cons, msum_cons, List.length_cons] at hs hm h2 h3 hw
      have hkid := kid_step (ds2Walk T1 T2 T3 T4 plus f) lo (wsum pre) (msum pre) pre.length
        (pre.map Prod.fst) 0 336 hloop c m w' h40 hext (by omega) (by omega)
        (fun hw' => by subst hw'; simp at h3 ⊢; omega) (Nat.zero_le _) (by
          have := (hext.2 (c, m) (by simp)).2.1
          have : c ≤ c * m := Nat.le_mul_of_pos_right c this
          omega)
      have hc40 : 44 ≤ c := le_trans h40 (hext.2 (c, m) (by simp)).1
      have key := ih (pre ++ [(c, m)]) c hc40 (by simpa using hkid) w' hext.tail (by omega)
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      simpa using key

/-! ## The chunk levels -/

theorem valid_split {c1 m1 c2 m2 : ℕ} {w : List (ℕ × ℕ)} (h : ds2Valid ((c1, m1) :: (c2, m2) :: w)) :
    44 ≤ c1 ∧ c1 ≤ c2 ∧ 1 ≤ m1 ∧ 1 ≤ m2 ∧ (1 < m1 → 190 < 2 * (c1 + 1)) ∧
      (1 < m2 → 190 < 2 * (c2 + 1)) ∧ ExtOK c2 w ∧
      wsum ((c1, m1) :: (c2, m2) :: w) < 336 ∧ msum ((c1, m1) :: (c2, m2) :: w) ≤ 7 ∧
      336 < wsum ((c1, m1) :: (c2, m2) :: w) + msum ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨hp, -, h7, he, hs, hf⟩ := h
  have e1 := he (c1, m1) (by simp)
  have e2 := he (c2, m2) (by simp)
  simp only [List.map_cons] at hp
  have h12 : c1 ≤ c2 := List.rel_of_pairwise_cons hp (by simp)
  refine ⟨e1.1, h12, e1.2.1, e2.2.1, e1.2.2, e2.2.2, ⟨hp.of_cons.of_cons, fun e hw => ?_⟩, hs, h7, hf⟩
  exact ⟨List.rel_of_pairwise_cons hp.of_cons (List.mem_map_of_mem hw), (he e (by simp [hw])).2⟩

theorem ds2Pre2_iff (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo hi s nf : ℕ) :
    ds2Pre2 T1 T2 T3 T4 plus c1 c2 lo hi s nf = true ↔
      (lo ≤ c2 → ds2Leaf T1 T2 T3 T4 plus s nf 2 [c1, c2] = true) ∧
        ds2Loop (ds2Kids (ds2Walk T1 T2 T3 T4 plus 4) c2 s nf 2 [c1, c2] lo hi) 1 (ds2MHi c2 s nf) = true := by
  unfold ds2Pre2
  rw [brec_eq, ite_false_and, Bool.and_eq_true, brec_eq]
  by_cases h : lo ≤ c2
  · simp [h, Nat.ble_eq]
  · simp [h, Nat.ble_eq]

theorem ds2Pre2_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo hi m1 m2 : ℕ)
    (h : ds2Pre2 T1 T2 T3 T4 plus c1 c2 lo hi (c1 * m1 + c2 * m2) (m1 + m2) = true)
    (w : List (ℕ × ℕ)) (hv : ds2Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : w = [] → lo ≤ c2)
    (hr : ∀ c3 m3 w', w = (c3, m3) :: w' → lo ≤ c3 ∧ c3 < hi) :
    ds2Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, -, -, hext, hs, hm, hf⟩ := valid_split hv
  obtain ⟨hleaf, hloop⟩ := (ds2Pre2_iff T1 T2 T3 T4 plus c1 c2 lo hi _ _).mp h
  have hlen := (ds2Valid_props hv).2.2.1
  simp only [wsum_cons, msum_cons] at hs hm hf
  match w, hext, hlo, hr, hs, hm, hf, hlen with
  | [], _, hlo, _, hs, hm, hf, _ =>
    have := (ds2Leaf_iff T1 T2 T3 T4 plus _ _ _ _).mp (hleaf (hlo rfl)) (le_refl 2) (by simp at hf; omega)
    unfold ds2Good
    simpa [Nat.add_assoc] using this
  | (c3, m3) :: w', hext, _, hr, hs, hm, hf, hlen =>
    obtain ⟨hl3, hh3⟩ := hr c3 m3 w' rfl
    simp only [wsum_cons, msum_cons] at hs hm hf
    have hkid := kid_step (ds2Walk T1 T2 T3 T4 plus 4) c2 (c1 * m1 + c2 * m2) (m1 + m2) 2 [c1, c2] lo hi
      hloop c3 m3 w' (le_trans h40 h12) hext (by omega) (by omega)
      (fun hw' => by subst hw'; simp at hf; omega) hl3 hh3
    have hc3 : 44 ≤ c3 := le_trans (le_trans h40 h12) (hext.2 (c3, m3) (by simp)).1
    have key := ds2Walk_sound T1 T2 T3 T4 plus 4 [(c1, m1), (c2, m2), (c3, m3)] c3 hc3
      (by simpa [Nat.add_assoc] using hkid) w' hext.tail (by simp at hlen; omega)
      (by simp; omega) (by simp; omega) (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp; omega)
    simpa using key

theorem ds2Chunk_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo hi : ℕ)
    (h : ds2Chunk T1 T2 T3 T4 plus c1 c2 lo hi = true) (m1 m2 : ℕ) (w : List (ℕ × ℕ))
    (hv : ds2Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : w = [] → lo ≤ c2)
    (hr : ∀ c3 m3 w', w = (c3, m3) :: w' → lo ≤ c3 ∧ c3 < hi) :
    ds2Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, hk1, hk2, -, hs, hm, -⟩ := valid_split hv
  simp only [wsum_cons, msum_cons] at hs hm
  have hc1m : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
  have hc2m : c2 ≤ c2 * m2 := Nat.le_mul_of_pos_right c2 hm2
  unfold ds2Chunk at h
  rw [ds2Loop_iff] at h
  have h1 := h m1 hm1 (by rw [ds2MTop_eq]; split_ifs <;> omega)
  rw [ds2Loop_iff] at h1
  have h2 := h1 m2 hm2 (by
    show m2 < ds2MinN (8 - m1) (ds2MTop c2)
    rw [ds2MinN_eq, ds2MTop_eq]
    split_ifs with hh
    · omega
    · by_cases hm2' : 1 < m2
      · have := hk2 hm2'; omega
      · omega)
  rw [brec_eq, if_pos (by simp only [Nat.blt_eq, Nat.add_eq, Nat.mul_eq]; omega)] at h2
  exact ds2Pre2_sound T1 T2 T3 T4 plus c1 c2 lo hi m1 m2 h2 w hv hlo hr

theorem ds2Chunk1_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 lo hi : ℕ)
    (h : ds2Chunk1 T1 T2 T3 T4 plus c1 lo hi = true) (m1 c2 m2 : ℕ) (w : List (ℕ × ℕ))
    (hv : ds2Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : lo ≤ c2) (hhi : c2 < hi) :
    ds2Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, -, -, hext, hs, -, -⟩ := valid_split hv
  simp only [wsum_cons] at hs
  have hc1m : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
  have hc2m : c2 ≤ c2 * m2 := Nat.le_mul_of_pos_right c2 hm2
  unfold ds2Chunk1 at h
  rw [ds2Loop_iff, ds2MinN_eq] at h
  simp only [Nat.sub_eq] at h
  apply ds2Chunk_sound T1 T2 T3 T4 plus c1 c2 c2 336 (h c2 hlo (by omega)) m1 m2 w hv (fun _ => le_refl _)
  intro c3 m3 w' hw
  subst hw
  have hc3 := (hext.2 (c3, m3) (by simp))
  have : c3 ≤ c3 * m3 := Nat.le_mul_of_pos_right c3 hc3.2.1
  simp only [wsum_cons] at hs
  exact ⟨hc3.1, by omega⟩

theorem ds2Chunk0_sound (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (lo hi : ℕ)
    (h : ds2Chunk0 T1 T2 T3 T4 plus lo hi = true) (m1 c1 c2 m2 : ℕ) (w : List (ℕ × ℕ))
    (hv : ds2Valid ((c1, m1) :: (c2, m2) :: w)) (hlo : lo ≤ c1) (hhi : c1 < hi) :
    ds2Good T1 T2 T3 T4 plus ((c1, m1) :: (c2, m2) :: w) := by
  obtain ⟨h40, h12, hm1, hm2, -, -, -, hs, -, -⟩ := valid_split hv
  simp only [wsum_cons] at hs
  have hc1m : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
  have hc2m : c2 ≤ c2 * m2 := Nat.le_mul_of_pos_right c2 hm2
  unfold ds2Chunk0 at h
  rw [ds2Loop_iff, ds2MinN_eq] at h
  simp only at h
  exact ds2Chunk1_sound T1 T2 T3 T4 plus c1 c1 336 (h c1 hlo (by omega)) m1 c2 m2 w hv h12 (by omega)

/-- `ds2Chunk0 T1 T2 T3 T4 plus 44 336 = true`: every valid list passes the test. -/
theorem ds2Chunk0_all (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool)
    (h : ds2Chunk0 T1 T2 T3 T4 plus 44 336 = true) (v : List (ℕ × ℕ)) (hv : ds2Valid v) :
    ds2Good T1 T2 T3 T4 plus v := by
  match v, hv with
  | (c1, m1) :: (c2, m2) :: w, hv =>
    obtain ⟨h40, -, hm1, -, -, -, -, hs, -, -⟩ := valid_split hv
    simp only [wsum_cons] at hs
    have : c1 ≤ c1 * m1 := Nat.le_mul_of_pos_right c1 hm1
    exact ds2Chunk0_sound T1 T2 T3 T4 plus 44 336 h m1 c1 c2 m2 w hv h40 (by omega)
  | [], hv => exact absurd hv.2.1 (by simp)
  | [_], hv => exact absurd hv.2.1 (by simp)

/-! ## Join lemmas for the data shards -/

theorem ds2Chunk0_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (lo mid hi : ℕ)
    (ha : ds2Chunk0 T1 T2 T3 T4 plus lo mid = true) (hb : ds2Chunk0 T1 T2 T3 T4 plus mid hi = true) :
    ds2Chunk0 T1 T2 T3 T4 plus lo hi = true := by
  unfold ds2Chunk0 at *
  rw [ds2Loop_iff, ds2MinN_eq] at *
  intro k hk1 hk2
  by_cases hk : k < mid
  · exact ha k hk1 (by omega)
  · exact hb k (by omega) (by omega)

theorem ds2Chunk0_one (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c : ℕ)
    (h : ds2Chunk1 T1 T2 T3 T4 plus c c 336 = true) : ds2Chunk0 T1 T2 T3 T4 plus c (c + 1) = true := by
  unfold ds2Chunk0
  rw [ds2Loop_iff, ds2MinN_eq]
  intro k hk1 hk2
  have : k = c := by omega
  subst this; exact h

theorem ds2Chunk1_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 lo mid hi : ℕ)
    (ha : ds2Chunk1 T1 T2 T3 T4 plus c1 lo mid = true) (hb : ds2Chunk1 T1 T2 T3 T4 plus c1 mid hi = true) :
    ds2Chunk1 T1 T2 T3 T4 plus c1 lo hi = true := by
  unfold ds2Chunk1 at *
  rw [ds2Loop_iff, ds2MinN_eq] at *
  intro k hk1 hk2
  by_cases hk : k < mid
  · exact ha k hk1 (by omega)
  · exact hb k (by omega) (by omega)

theorem ds2Chunk1_one (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c : ℕ)
    (h : ds2Chunk T1 T2 T3 T4 plus c1 c c 336 = true) : ds2Chunk1 T1 T2 T3 T4 plus c1 c (c + 1) = true := by
  unfold ds2Chunk1
  rw [ds2Loop_iff, ds2MinN_eq]
  intro k hk1 hk2
  have : k = c := by omega
  subst this; exact h

theorem ds2Pre2_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo mid hi s nf : ℕ)
    (ha : ds2Pre2 T1 T2 T3 T4 plus c1 c2 lo mid s nf = true)
    (hb : ds2Pre2 T1 T2 T3 T4 plus c1 c2 mid hi s nf = true) :
    ds2Pre2 T1 T2 T3 T4 plus c1 c2 lo hi s nf = true := by
  rw [ds2Pre2_iff] at *
  obtain ⟨la, ka⟩ := ha
  obtain ⟨-, kb⟩ := hb
  refine ⟨la, ?_⟩
  rw [ds2Loop_iff] at *
  intro m hm1 hm2
  have kam := ka m hm1 hm2
  have kbm := kb m hm1 hm2
  rw [ds2Kids_iff] at *
  intro c hc hclo hchi
  by_cases hk : c < mid
  · exact kam c hc hclo hk
  · exact kbm c hc (by omega) hchi

theorem ds2Chunk_join (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (c1 c2 lo mid hi : ℕ)
    (ha : ds2Chunk T1 T2 T3 T4 plus c1 c2 lo mid = true) (hb : ds2Chunk T1 T2 T3 T4 plus c1 c2 mid hi = true) :
    ds2Chunk T1 T2 T3 T4 plus c1 c2 lo hi = true := by
  unfold ds2Chunk at *
  rw [ds2Loop_iff] at *
  intro m1 hm1 hm1'
  have ka := ha m1 hm1 hm1'
  have kb := hb m1 hm1 hm1'
  rw [ds2Loop_iff] at *
  intro m2 hm2 hm2'
  have ka2 := ka m2 hm2 hm2'
  have kb2 := kb m2 hm2 hm2'
  rw [brec_eq] at *
  split_ifs at * with hh
  · exact ds2Pre2_join T1 T2 T3 T4 plus c1 c2 lo mid hi _ _ ka2 kb2
  · rfl

end Goldbach.DS2Sign
