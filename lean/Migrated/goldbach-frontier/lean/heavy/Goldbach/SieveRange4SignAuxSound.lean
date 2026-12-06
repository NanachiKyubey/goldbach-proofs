import Goldbach.SieveRange4SignAuxLanes

/-!
# Stage 4 sign certificate: soundness of the three-status block test

`block_sound4`: if `signTest4 m c r = true` then every residue vector `e` of the block gives
`sr4Polynomial v ≤ -2`, where `v` carries the cells `143 + 8 c_i + e_i` with multiplicities `m_i`.
`sign_certificate4` assembles the frozen statement from the coverage of the block enumeration.
-/

namespace Goldbach.SieveRange4Sign

open Goldbach.SieveRange3Sign

private theorem num_zero_of_length4 {b : List ℕ} (h : ¬ (1 ≤ b.length ∧ b.length ≤ 3)) :
    sr4Num b = 0 := by
  have hf : sr4Eligible (sr3Sort b) = false := Bool.eq_false_iff.mpr fun he => by
    simp only [sr4Eligible, Bool.and_eq_true, decide_eq_true_eq, sort_length] at he
    exact h he.1.1
  simp [sr4Num, hf]

private theorem filter_sum_of_zero {α : Type} {xs : List α} {p : α → Bool} {f : α → ℤ}
    (h : ∀ a ∈ xs, p a = false → f a = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hp : p a with
    | false => simp [hp, hh, h a (by simp) hp]
    | true => simp [hp, hh]

theorem markValue_of_zero {v S : List (ℕ × ℕ)} (h : sr4Num (S.map Prod.fst) = 0) :
    sr4MarkValue v S = 0 := by
  unfold sr4MarkValue
  simp only [h]
  split_ifs <;> simp

/-- Only marks with one to three labels contribute. -/
theorem polynomial_marked4 (v : List (ℕ × ℕ)) :
    sr4Polynomial v = 10000 + ((markedAxes v.length).map fun a =>
      sr4MarkValue v (select a v)).sum := by
  let f := fun a => sr4MarkValue v (select a v)
  have hall : ((axes v.length).map f).sum = (v.sublists.map (sr4MarkValue v)).sum := by
    rw [← axes_sublists v, List.map_map]
    rfl
  have hfilter : ((markedAxes v.length).map f).sum = ((axes v.length).map f).sum := by
    apply filter_sum_of_zero
    intro a ha hd
    apply markValue_of_zero
    apply num_zero_of_length4
    rw [List.length_map, select_length (axes_length ha)]
    intro hok
    simp [hok.1, hok.2] at hd
  unfold sr4Polynomial
  rw [← hall, ← hfilter]

theorem sum_shift {α : Type} {xs : List α} {g : α → ℤ} {L : α → ℕ} {b : ℤ}
    (h : ∀ x ∈ xs, g x + b = (L x : ℤ)) :
    (xs.map g).sum + b * (xs.length : ℤ) = (((xs.map L).sum : ℕ) : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add]
    push_cast at h2 ⊢
    linarith

theorem sum_lt_eight {es : List ℕ} (h : ∀ w ∈ es, w < 8) : es.sum ≤ 7 * es.length := by
  induction es with
  | nil => simp
  | cons w es ih =>
    have := h w (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem select_cw_le {a : List Bool} {c m : List ℕ} (hac : a.length = c.length)
    (hcm : c.length = m.length) (hm : ∀ x ∈ m, 1 ≤ x) :
    ((select a c).map fun x => 143 + 8 * x).sum ≤ coarseWeight4 m c := by
  induction a generalizing c m with
  | nil => simp [select]
  | cons f a ih =>
    cases c with
    | nil => simp at hac
    | cons x c =>
      cases m with
      | nil => simp at hcm
      | cons y m =>
        have h := ih (c := c) (m := m) (by simpa using hac) (by simpa using hcm)
          (fun z hz => hm z (by simp [hz]))
        have hy := hm y (by simp)
        have hxy : 143 + 8 * x ≤ (143 + 8 * x) * y := Nat.le_mul_of_pos_right _ hy
        cases f
        · simp only [select, Bool.false_eq_true, if_false, coarseWeight4]
          omega
        · simp only [select, if_true, List.map_cons, List.sum_cons, coarseWeight4]
          omega

private theorem broadcast_read4 {c e : List ℕ} {a : List Bool} (ha : a ∈ markedAxes c.length)
    (hlen : c.length = e.length) (he : ∀ v ∈ e, v < 8) :
    digit (liftFrom 0 a (sr4Tile (select a c))) (radix e) =
      digit (sr4Tile (select a c)) (radix (select a e)) := by
  simpa only [List.length_nil, List.nil_append] using
    lift_digit (sr4Tile (select a c)) (pre := []) ((marked_spec ha).1.trans hlen) (by simp) he

private theorem selected_bounds4 (checked : tableRows4.all rowOK4 = true)
    {c e : List ℕ} {a : List Bool} (ha : a ∈ markedAxes c.length)
    (hlen : c.length = e.length) (he : ∀ v ∈ e, v < 8) :
    let raw := digit (sr4Tile (select a c)) (radix (select a e))
    raw ≤ 160000 ∧ raw ≤ tileCap4 (select a c) := by
  obtain ⟨ha₁, ha₂, ha₃⟩ := marked_spec ha
  have hc' := select_length (a := a) (xs := c) ha₁
  have he' := select_length (a := a) (xs := e) (ha₁.trans hlen)
  have hi := radix_lt (fun v hv => he v ((select_sublist a e).subset hv))
  have h := tile_layout4 checked (c := select a c) (i := radix (select a e))
    (by simpa only [hc'] using ha₂) (by simpa only [hc'] using ha₃)
    (by simpa only [hc', he'] using hi)
  exact ⟨h.1, h.2.1⟩

/-- The digit of the mark `a` in the lane of the residue vector `e`:
`80000 + sr4MarkValue` (sure: tile digit; absent: `80000`; straddle: `max` of the two). -/
def laneOf (m c e : List ℕ) (r : ℕ) (a : List Bool) : ℕ :=
  laneDigit (digit (sr4Tile (select a c)) (radix (select a e)))
    ((select a c).map fun x => 143 + 8 * x).sum (select a c).length m.sum r
    (select a e).sum (dot (restMult a m) e)

/-- The value of one mark in one lane, in tile-digit units (`80000 +` value). -/
theorem mark_value_eq (checked : tableRows4.all rowOK4 = true)
    {m c e : List ℕ} {r : ℕ} {v : List (ℕ × ℕ)}
    (hv₁ : v.map Prod.fst = cells4 c e) (hv₂ : v.map Prod.snd = m)
    (hmc : m.length = c.length) (hce : c.length = e.length)
    (hc : c.Pairwise (· ≤ ·)) (hm1 : ∀ x ∈ m, 1 ≤ x)
    (he : ∀ w ∈ e, w < 8) (hcw : coarseWeight4 m c + r = 1001)
    {a : List Bool} (ha : a ∈ markedAxes c.length) :
    (sr4MarkValue v (select a v) : ℤ) + 80000 = (laneOf m c e r a : ℕ) := by
  unfold laneOf
  obtain ⟨hal, h1, h3⟩ := marked_spec ha
  have hcl := select_length (a := a) (xs := c) hal
  have hel := select_length (a := a) (xs := e) (hal.trans hce)
  have hsl : (select a c).length = (select a e).length := hcl.trans hel.symm
  have hvl : v.length = c.length := by
    have := congrArg List.length hv₁
    simpa [cells4_length hce] using this
  have hSfst : (select a v).map Prod.fst = cells4 (select a c) (select a e) := by
    rw [select_map, hv₁, select_cells4 a hce]
  have hSlen : (select a v).length = (select a c).length := by
    rw [select_length (hal.trans hvl.symm), hcl]
  have hbs : ((select a v).map Prod.fst).sum =
      ((select a c).map fun x => 143 + 8 * x).sum + (select a e).sum := by
    rw [hSfst, cells4_sum hsl]
  have hs : (v.map fun p => p.1 * p.2).sum = coarseWeight4 m c + dot m e := by
    rw [← dot_labels v, hv₁, hv₂, dot_cells4 hmc hce]
  have hnf : (v.map Prod.snd).sum = m.sum := by rw [hv₂]
  have hA : sr4Num ((select a v).map Prod.fst) =
      (digit (sr4Tile (select a c)) (radix (select a e)) : ℤ) - 80000 := by
    rw [hSfst]
    exact ((table_bounds4 checked).2 (select a c) (select a e) (hc.sublist (select_sublist a c))
      (hcl ▸ h1) (hcl ▸ h3) hsl (fun w hw => he w ((select_sublist a e).subset hw))).symm
  have hsplit := dot_split (a := a) (m := m) (e := e) (hal.trans hmc.symm) (hmc.trans hce) hm1
  rw [dot_toNat (hal.trans hce)] at hsplit
  unfold sr4MarkValue
  simp only [hA, hbs, hs, hnf, hSlen]
  unfold laneDigit
  split_ifs <;> omega

/-- The word of one mark, as in `packedTest`. -/
def markOf (m c : List ℕ) (r : ℕ) (a : List Bool) : ℕ :=
  markWord (units c.length) (liftFrom 0 a (sr4Tile (select a c)))
    (weightedDigits (a.map Bool.toNat)) (weightedDigits (restMult a m))
    ((select a c).map fun x => 143 + 8 * x).sum (select a c).length m.sum r

theorem packedTest_eq (m c : List ℕ) (r : ℕ) :
    packedTest m c r =
      (((2^23 - 1 - (80000 * (markedAxes c.length).length - 10002)) * units c.length +
          ((markedAxes c.length).map (markOf m c r)).sum) &&&
        activeMask m.sum r (units c.length) (weightedDigits m) == 0) := rfl

/-- The scalar fast path. -/
theorem cap_sound4 (checked : tableRows4.all rowOK4 = true) {m c e : List ℕ} {r : ℕ}
    (hcaps : capsPass c = true) (hce : c.length = e.length) (he : ∀ w ∈ e, w < 8) :
    ((markedAxes c.length).map (laneOf m c e r)).sum ≤
      80000 * (markedAxes c.length).length - 10002 := by
  have hcap : ((markedAxes c.length).map fun a => markCap (select a c)).sum ≤
      80000 * (markedAxes c.length).length - 10002 := by
    simpa [capsPass] using hcaps
  refine (sum_map_le ?_).trans hcap
  intro a ha
  obtain ⟨hal, h1, h3⟩ := marked_spec ha
  have hcl := select_length (a := a) (xs := c) hal
  have hel := select_length (a := a) (xs := e) (hal.trans hce)
  have hb := selected_bounds4 checked ha hce he
  have hE7 := sum_lt_eight (fun w hw => he w ((select_sublist a e).subset hw))
  rw [hel, ← hcl] at hE7
  unfold laneOf markCap
  by_cases hsure : ((select a c).map fun x => 143 + 8 * x).sum + 8 * (select a c).length ≤ 572
  · rw [if_pos hsure]
    unfold laneDigit
    rw [if_pos (Or.inl (by omega))]
    exact hb.2
  · rw [if_neg hsure]
    exact (laneDigit_le _ _ _ _ _ _ _).trans (max_le_max hb.2 le_rfl)

/-- The packed test: the high-bit test of the lane word at the lane of `e`. -/
theorem packed_sound4 (checked : tableRows4.all rowOK4 = true) {m c e : List ℕ} {r : ℕ}
    (hpacked : packedTest m c r = true) (hmc : m.length = c.length) (hce : c.length = e.length)
    (hd : 2 ≤ c.length) (hm1 : ∀ x ∈ m, 1 ≤ x) (hm : m.sum ≤ 6) (hd' : c.length ≤ 6)
    (he : ∀ w ∈ e, w < 8) (hr : r ≤ 48) (hcw : coarseWeight4 m c + r = 1001)
    (hn : 1 ≤ m.sum) (hlo : r + 1 - m.sum ≤ dot m e) (hhi : dot m e < r) :
    ((markedAxes c.length).map (laneOf m c e r)).sum ≤
      80000 * (markedAxes c.length).length - 10002 := by
  rw [packedTest_eq, beq_iff_eq] at hpacked
  have hk : 1 ≤ (markedAxes c.length).length ∧ (markedAxes c.length).length ≤ 41 :=
    marked_count hd hd'
  set marks := markedAxes c.length with hmarks
  set target := 80000 * marks.length - 10002 with htarget
  have hi : radix e < 8^c.length := hce ▸ radix_lt he
  have hselC : ∀ a ∈ marks, ((select a c).map fun x => 143 + 8 * x).sum ≤ 1001 := fun a ha =>
    (select_cw_le (marked_spec ha).1 hmc.symm hm1).trans (by omega)
  have hTw : ∀ a ∈ marks, ∀ k < 8^c.length,
      digit (liftFrom 0 a (sr4Tile (select a c))) k ≤ 160000 := by
    intro a ha k hk'
    have hlen : c.length = (residues c.length k).length := by simp
    have hb := broadcast_read4 ha hlen (residues_lt c.length k)
    rw [radix_residues hk'] at hb
    rw [hb]
    exact (selected_bounds4 checked ha hlen (residues_lt c.length k)).1
  have hEw : ∀ a ∈ marks, ∀ k < 8^c.length,
      digit (weightedDigits (a.map Bool.toNat)) k ≤ 42 := by
    intro a ha k hk'
    obtain ⟨hal, h1, h3⟩ := marked_spec ha
    have hlen : (a.map Bool.toNat).length = c.length := by simp [hal]
    have hsum : (a.map Bool.toNat).sum ≤ 6 := by rw [sum_toNat]; omega
    rw [weighted_digit_at hsum (by rw [hlen]; exact hk')]
    have := dot_le (m := a.map Bool.toNat) (residues_lt (a.map Bool.toNat).length k)
    rw [sum_toNat] at this
    omega
  have hVw : ∀ a ∈ marks, ∀ k < 8^c.length,
      digit (weightedDigits (restMult a m)) k ≤ 42 := by
    intro a ha k hk'
    obtain ⟨hal, h1, h3⟩ := marked_spec ha
    have hlen : (restMult a m).length = c.length :=
      (restMult_length (hal.trans hmc.symm)).trans hmc
    have hsum : (restMult a m).sum ≤ 6 := (restMult_sum_le a m).trans hm
    rw [weighted_digit_at hsum (by rw [hlen]; exact hk')]
    have := dot_le (m := restMult a m) (residues_lt (restMult a m).length k)
    omega
  have hbig : ∀ a ∈ marks, ((select a c).map fun x => 143 + 8 * x).sum + r +
      (select a c).length + m.sum < 2^22 := by
    intro a ha
    have := hselC a ha
    have hj : (select a c).length ≤ 3 := by
      rw [select_length (marked_spec ha).1]
      exact (marked_spec ha).2.2
    omega
  have hmark : ∀ a ∈ marks, ∀ k < 8^c.length, digit (markOf m c r a) k =
      laneDigit (digit (liftFrom 0 a (sr4Tile (select a c))) k)
        ((select a c).map fun x => 143 + 8 * x).sum (select a c).length m.sum r
        (digit (weightedDigits (a.map Bool.toNat)) k) (digit (weightedDigits (restMult a m)) k) := by
    intro a ha k hk'
    exact markWord_digit (fun k hk => lt_of_le_of_lt (hTw a ha k hk) (by norm_num))
      (hEw a ha) (hVw a ha) (hbig a ha) hk'
  have hmarkLe : ∀ a ∈ marks, ∀ k < 8^c.length, digit (markOf m c r a) k ≤ 160000 := by
    intro a ha k hk'
    rw [hmark a ha k hk']
    exact (laneDigit_le _ _ _ _ _ _ _).trans (max_le (hTw a ha k hk') (by norm_num))
  have hmarkAt : ∀ a ∈ marks, digit (markOf m c r a) (radix e) = laneOf m c e r a := by
    intro a ha
    obtain ⟨hal, h1, h3⟩ := marked_spec ha
    rw [hmark a ha _ hi]
    have hT := broadcast_read4 ha hce he
    have hlenA : (a.map Bool.toNat).length = e.length := by simp [hal, hce]
    have hE : digit (weightedDigits (a.map Bool.toNat)) (radix e) = (select a e).sum := by
      have hsum : (a.map Bool.toNat).sum ≤ 6 := by rw [sum_toNat]; omega
      rw [weighted_digit_at hsum (by rw [hlenA]; exact hce ▸ hi), hlenA, residues_radix he,
        dot_toNat (hal.trans hce)]
    have hlenV : (restMult a m).length = e.length :=
      ((restMult_length (hal.trans hmc.symm)).trans hmc).trans hce
    have hV : digit (weightedDigits (restMult a m)) (radix e) = dot (restMult a m) e := by
      have hsum : (restMult a m).sum ≤ 6 := (restMult_sum_le a m).trans hm
      rw [weighted_digit_at hsum (by rw [hlenV]; exact hce ▸ hi), hlenV, residues_radix he]
    rw [hT, hE, hV]
    rfl
  have hwords (j : ℕ) (hj : j < 8^c.length) :
      digit (marks.map (markOf m c r)).sum j =
        (marks.map fun a => digit (markOf m c r a) j).sum := by
    have hnoCarry : ∀ k ≤ j, ((marks.map (markOf m c r)).map fun w => digit w k).sum < 2^24 := by
      intro k hk'
      have hb := sum_map_bound (xs := marks) (f := fun a => digit (markOf m c r a) k)
        (cap := 160000) (fun a ha => hmarkLe a ha k (hk'.trans_lt hj))
      simp only [List.map_map, Function.comp_def]
      omega
    rw [digit_sum hnoCarry]
    simp only [List.map_map, Function.comp_def]
  have hdread : digit (marks.map (markOf m c r)).sum (radix e) = (marks.map (laneOf m c e r)).sum := by
    rw [hwords _ hi]
    exact congrArg List.sum (List.map_congr_left fun a ha => hmarkAt a ha)
  have hoff : 2^23 - 1 - target ≤ 2^23 - 1 := Nat.sub_le _ _
  have hoff' : 2^23 - 1 - target < 2^24 := by omega
  have hdigit : digit ((2^23 - 1 - target) * units c.length + (marks.map (markOf m c r)).sum)
      (radix e) = (2^23 - 1 - target) + (marks.map (laneOf m c e r)).sum := by
    rw [digit_add, units_scaled_digit hi hoff', hdread]
    intro j hj
    rw [units_scaled_digit (hj.trans_lt hi) hoff', hwords j (hj.trans_lt hi)]
    have hh := sum_map_bound (xs := marks) (f := fun a => digit (markOf m c r a) j)
      (cap := 160000) (fun a ha => hmarkLe a ha j (hj.trans_lt hi))
    omega
  have hsmall (j : ℕ) (hj : j ≤ radix e) : digit (weightedDigits m) j ≤ 42 := by
    rw [weighted_digit_at hm (by simpa only [hmc] using hj.trans_lt hi)]
    have h := dot_le (m := m) (residues_lt m.length j)
    omega
  have hsumAt : digit (weightedDigits m) (radix e) = dot m e := by
    rw [weighted_digit_at hm (by simpa only [hmc] using hi), hmc, hce, residues_radix he]
  have hmask := active_bit hi (show r ≤ 2^23 by omega) hsmall
    (hsumAt.symm ▸ hlo) (hsumAt.symm ▸ hhi) hn
  have hz := congrArg (fun w : ℕ => w.testBit (24 * radix e + 23)) hpacked
  have hbit : ((2^23 - 1 - target) * units c.length +
      (marks.map (markOf m c r)).sum).testBit (24 * radix e + 23) = false := by
    simpa only [Nat.testBit_and, hmask, Bool.and_true, Nat.zero_testBit] using hz
  have hclear : digit ((2^23 - 1 - target) * units c.length +
      (marks.map (markOf m c r)).sum) (radix e) < 2^23 := by
    by_contra! h
    have hh := high_bit.mpr h
    rw [hbit] at hh
    exact absurd hh (by decide)
  have htargetSmall : target ≤ 2^23 - 1 := by omega
  rw [hdigit] at hclear
  omega

/-- A block that passes `signTest4` gives `sr4Polynomial v ≤ -2` on every admissible lane. -/
theorem block_sound4 (checked : tableRows4.all rowOK4 = true) {m c e : List ℕ} {r : ℕ}
    {v : List (ℕ × ℕ)} (hv₁ : v.map Prod.fst = cells4 c e) (hv₂ : v.map Prod.snd = m)
    (htest : signTest4 m c r = true) (hmc : m.length = c.length) (hce : c.length = e.length)
    (hc : c.Pairwise (· ≤ ·)) (hd : 2 ≤ c.length) (hm1 : ∀ x ∈ m, 1 ≤ x)
    (hm : m.sum ≤ 6) (hd' : c.length ≤ 6) (he : ∀ w ∈ e, w < 8) (hr : r ≤ 48)
    (hcw : coarseWeight4 m c + r = 1001)
    (hlo : r + 1 - m.sum ≤ dot m e) (hhi : dot m e < r) :
    sr4Polynomial v ≤ -2 := by
  have hn : 1 ≤ m.sum := by
    have := length_le_sum hm1
    omega
  have hvl : v.length = c.length := by
    have := congrArg List.length hv₁
    simpa [cells4_length hce] using this
  have hk : 1 ≤ (markedAxes c.length).length ∧ (markedAxes c.length).length ≤ 41 :=
    marked_count hd hd'
  have hL : ((markedAxes c.length).map (laneOf m c e r)).sum ≤
      80000 * (markedAxes c.length).length - 10002 := by
    have htest' : capsPass c = true ∨ packedTest m c r = true := by
      unfold signTest4 at htest
      simpa [Bool.or_eq_true] using htest
    rcases htest' with hcaps | hpacked
    · exact cap_sound4 checked hcaps hce he
    · exact packed_sound4 checked hpacked hmc hce hd hm1 hm hd' he hr hcw hn hlo hhi
  have hval : ∀ a ∈ markedAxes c.length,
      (sr4MarkValue v (select a v) : ℤ) + 80000 = (laneOf m c e r a : ℤ) := fun a ha =>
    mark_value_eq checked hv₁ hv₂ hmc hce hc hm1 he hcw ha
  have hsum := sum_shift (b := (80000 : ℤ)) hval
  rw [polynomial_marked4, hvl]
  omega

private theorem zip_labels4 (v : List (ℕ × ℕ)) :
    (v.map Prod.snd).zip ((v.map Prod.fst).map coarseCell4) =
      v.map (fun p => (p.2, coarseCell4 p.1)) := by
  induction v with
  | nil => rfl
  | cons p v ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- The frozen sign certificate, from the layout check and the sign check of all blocks. -/
theorem sign_certificate4 (checked : tableRows4.all rowOK4 = true)
    (blocks : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
      (signBlocks4 n).all (fun (m, c, r) => signTest4 m c r) = true) :
    sr4_sign_certificate := by
  intro v
  dsimp only
  intro hsort hlen hcount hpos hlo hhi
  set b := v.map Prod.fst with hbdef
  set m := v.map Prod.snd with hmdef
  set c := b.map coarseCell4 with hcdef
  set e := b.map residueCell4 with hedef
  have hmc : m.length = c.length := by simp [m, c, b]
  have hce : c.length = e.length := by simp [c, e]
  have hm : ∀ w ∈ m, 1 ≤ w := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact (hpos p hp).2.1
  have hb : ∀ w ∈ b, 143 ≤ w := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact (hpos p hp).1
  have he : ∀ w ∈ e, w < 8 := by
    intro w hw
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
    exact Nat.mod_lt _ (by decide)
  have hcs : c.Pairwise (· ≤ ·) := List.pairwise_map.mpr
    (hsort.imp (fun hp => Nat.div_le_div_right (Nat.sub_le_sub_right hp 143)))
  have hrep : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2 := by
    change ∀ p ∈ (v.map Prod.snd).zip ((v.map Prod.fst).map coarseCell4), _
    rw [zip_labels4]
    intro p hp hm'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    have h := (hpos w hw).2.2 hm'
    change 17 ≤ coarseCell4 w.1
    unfold coarseCell4
    omega
  have hcLen : 2 ≤ c.length := by simpa [c, b] using hlen
  have hmLen : 2 ≤ m.length := hmc ▸ hcLen
  have hle := length_le_sum hm
  have hn : 2 ≤ m.sum := hmLen.trans hle
  have hn' : m.sum ≤ 6 := hcount
  have hcLen' : c.length ≤ 6 := hmc ▸ hle.trans hn'
  have hcell : cells4 c e = b := cells4_decompose hb
  have hsum : (v.map fun p => p.1 * p.2).sum = coarseWeight4 m c + dot m e :=
    calc
      _ = dot m b := (dot_labels v).symm
      _ = dot m (cells4 c e) := congrArg (dot m) hcell.symm
      _ = _ := dot_cells4 hmc hce
  rw [hsum] at hlo hhi
  change 1001 < (coarseWeight4 m c + dot m e) + m.sum at hhi
  have heSum := dot_le (m := m) he
  have hcoarse : coarseWeight4 m c < 1001 := by omega
  have hcoarse' : 1001 < coarseWeight4 m c + 8 * m.sum := by omega
  have hmem := signBlocks4_complete hmc hm hmLen hcs hrep hcoarse hcoarse'
  obtain ⟨r, hr⟩ : ∃ r, r = 1001 - coarseWeight4 m c := ⟨_, rfl⟩
  have hmem' : (m, c, r) ∈ signBlocks4 m.sum := by rw [hr]; exact hmem
  have htest : signTest4 m c r = true := List.all_eq_true.mp (blocks m.sum hn hn') _ hmem'
  exact block_sound4 (m := m) (c := c) (e := e) (r := r) (v := v) checked hcell.symm rfl htest
    hmc hce hcs hcLen hm hn' hcLen' he (by omega) (by omega) (by omega) (by omega)

end Goldbach.SieveRange4Sign
