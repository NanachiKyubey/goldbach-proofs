import Goldbach.SieveRange3SignAuxLanes

namespace Goldbach.SieveRange3Sign

private theorem num_zero_of_length {b : List ℕ} (h : ¬ (1 ≤ b.length ∧ b.length ≤ 3)) :
    sr3Num b = 0 := by
  have hf : sr3Eligible (sr3Sort b) = false := Bool.eq_false_iff.mpr fun he => by
    simp only [sr3Eligible, Bool.and_eq_true, decide_eq_true_eq, sort_length] at he
    exact h he.1.1
  simp [sr3Num, hf]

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

private theorem polynomial_marked {c e : List ℕ} (hlen : c.length = e.length) :
    sr3Polynomial (cells c e) = 10000 + ((markedAxes c.length).map fun a =>
      sr3Num (cells (select a c) (select a e))).sum := by
  let f := fun a => sr3Num (select a (cells c e))
  have hall : ((axes c.length).map f).sum = ((cells c e).sublists.map sr3Num).sum := by
    rw [← axes_sublists, cells_length hlen, List.map_map]
    rfl
  have hfilter : ((markedAxes c.length).map f).sum = ((axes c.length).map f).sum := by
    apply filter_sum_of_zero
    intro a ha hd
    apply num_zero_of_length
    rw [select_length ((axes_length ha).trans (cells_length hlen).symm)]
    intro hok
    simp [hok.1, hok.2] at hd
  unfold sr3Polynomial
  rw [← hall, ← hfilter]
  simp only [f, select_cells _ hlen]

private theorem sum_bias (xs : List ℕ) :
    (xs.map fun w : ℕ => (w : ℤ) - 40000).sum = (xs.sum : ℤ) - 40000 * (xs.length : ℤ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem broadcast_read {c e : List ℕ} {a : List Bool} (ha : a ∈ markedAxes c.length)
    (hlen : c.length = e.length) (he : ∀ v ∈ e, v < 8) :
    digit (liftFrom 0 a (sr3Tile (select a c))) (radix e) =
      digit (sr3Tile (select a c)) (radix (select a e)) := by
  simpa only [List.length_nil, List.nil_append] using
    lift_digit (sr3Tile (select a c)) (pre := []) ((marked_spec ha).1.trans hlen) (by simp) he

private theorem selected_bounds (checked : tableRows.all rowOK = true)
    {c e : List ℕ} {a : List Bool} (ha : a ∈ markedAxes c.length)
    (hlen : c.length = e.length) (he : ∀ v ∈ e, v < 8) :
    let raw := digit (sr3Tile (select a c)) (radix (select a e))
    raw ≤ 80000 ∧ raw ≤ tileCap (select a c) := by
  obtain ⟨ha₁, ha₂, ha₃⟩ := marked_spec ha
  have hc' := select_length (a := a) (xs := c) ha₁
  have he' := select_length (a := a) (xs := e) (ha₁.trans hlen)
  have hi := radix_lt (fun v hv => he v ((select_sublist a e).subset hv))
  have h := tile_layout checked (c := select a c) (i := radix (select a e))
    (by simpa only [hc'] using ha₂) (by simpa only [hc'] using ha₃)
    (by simpa only [hc', he'] using hi)
  exact ⟨h.1, h.2.1⟩

theorem block_sound (checked : tableRows.all rowOK = true) {m c e : List ℕ} {r : ℕ}
    (htest : signTest m c r = true) (hmc : m.length = c.length)
    (hce : c.length = e.length) (hc : c.Pairwise (· ≤ ·)) (hd : 2 ≤ c.length)
    (hn : 1 ≤ m.sum) (hm : m.sum ≤ 6) (hd' : c.length ≤ 6)
    (he : ∀ v ∈ e, v < 8) (hr : r ≤ 48)
    (hlo : r + 1 - m.sum ≤ dot m e) (hhi : dot m e < r) :
    sr3Polynomial (cells c e) ≤ -2 := by
  let marks := markedAxes c.length
  let target := 40000 * marks.length - 10002
  let read := fun a => digit (sr3Tile (select a c)) (radix (select a e))
  have hk : 1 ≤ marks.length ∧ marks.length ≤ 41 := marked_count hd hd'
  have htarg : target + 10002 = 40000 * marks.length := by
    dsimp [target]
    omega
  have hpoly :
      (marks.map (fun a => sr3Num (cells (select a c) (select a e)))).sum =
        ((marks.map read).sum : ℤ) - 40000 * (marks.length : ℤ) := by
    have hmap : (marks.map fun a => sr3Num (cells (select a c) (select a e))) =
        (marks.map fun a => (read a : ℤ) - 40000) := by
      apply List.map_congr_left
      intro a ha
      obtain ⟨hl, h₁, h₃⟩ := marked_spec ha
      have hc' := select_length (a := a) (xs := c) hl
      have he' := select_length (a := a) (xs := e) (hl.trans hce)
      exact ((table_bounds checked).2 (select a c) (select a e)
        (hc.sublist (select_sublist a c)) (hc' ▸ h₁) (hc' ▸ h₃)
        (hc'.trans he'.symm) (fun w hw => he w ((select_sublist a e).subset hw))).symm
    rw [hmap]
    simpa only [List.map_map, Function.comp_def, List.length_map] using sum_bias (marks.map read)
  suffices hread : (marks.map read).sum ≤ target by
    rw [polynomial_marked hce, hpoly]
    omega
  let caps := (marks.map fun a => tileCap (select a c)).sum
  let tileWord := fun a => liftFrom 0 a (sr3Tile (select a c))
  let words := marks.map tileWord
  let offset := 2^23 - 1 - target
  let word := offset * units c.length + words.sum
  change (if caps ≤ target then true else
    (word &&& activeMask m.sum r (units c.length) (weightedDigits m)) == 0) = true at htest
  by_cases hupper : caps ≤ target
  · exact (sum_map_le (fun a ha => (selected_bounds checked ha hce he).2)).trans hupper
  rw [if_neg hupper] at htest
  let i := radix e
  have hi : i < 8^c.length := hce ▸ radix_lt he
  have hwordBound (j : ℕ) (hj : j < 8^c.length) :
      (marks.map fun a => digit (tileWord a) j).sum ≤ marks.length * 80000 := by
    apply sum_map_bound
    intro a ha
    have hlen : c.length = (residues c.length j).length := by simp
    have hb := broadcast_read ha hlen (residues_lt c.length j)
    rw [radix_residues hj] at hb
    rw [show tileWord a = liftFrom 0 a (sr3Tile (select a c)) from rfl, hb]
    exact (selected_bounds checked ha hlen (residues_lt c.length j)).1
  have hwords (j : ℕ) (hj : j < 8^c.length) :
      digit words.sum j = (marks.map fun a => digit (tileWord a) j).sum := by
    have hnoCarry : ∀ k ≤ j, (words.map fun w => digit w k).sum < 2^24 := by
      intro k hk
      have hb := hwordBound k (hk.trans_lt hj)
      simp only [words, List.map_map, Function.comp_def]
      omega
    rw [digit_sum hnoCarry]
    simp only [words, List.map_map, Function.comp_def]
  have hdread : digit words.sum i = (marks.map read).sum := by
    rw [hwords i hi]
    exact congrArg List.sum (List.map_congr_left fun _ ha => broadcast_read ha hce he)
  have hsmall (j : ℕ) (hj : j ≤ i) : digit (weightedDigits m) j ≤ 42 := by
    rw [weighted_digit_at hm (by simpa only [hmc] using hj.trans_lt hi)]
    have h := dot_le (m := m) (residues_lt m.length j)
    omega
  have hsumAt : digit (weightedDigits m) i = dot m e := by
    rw [weighted_digit_at hm (by simpa only [hmc] using hi), hmc, hce, residues_radix he]
  have hmask := active_bit hi (show r ≤ 2^23 by omega) hsmall
    (hsumAt.symm ▸ hlo) (hsumAt.symm ▸ hhi) hn
  have hoff : offset ≤ 2^23 - 1 := Nat.sub_le _ _
  have hoff' : offset < 2^24 := by omega
  have hdigit : digit word i = offset + (marks.map read).sum := by
    change digit (offset * units c.length + words.sum) i = _
    rw [digit_add, units_scaled_digit hi hoff', hdread]
    intro j hj
    rw [units_scaled_digit (hj.trans_lt hi) hoff', hwords j (hj.trans_lt hi)]
    have hh := hwordBound j (hj.trans_lt hi)
    omega
  have hz := congrArg (fun w : ℕ => w.testBit (24*i+23)) (beq_iff_eq.mp htest)
  have hbit : word.testBit (24*i+23) = false := by
    simpa only [Nat.testBit_and, hmask, Bool.and_true, Nat.zero_testBit] using hz
  have hclear : digit word i < 2^23 := by
    by_contra! h
    have hh := high_bit.mpr h
    simp [hbit] at hh
  have htargetSmall : target ≤ 2^23 - 1 := by omega
  rw [hdigit] at hclear
  dsimp only [offset] at hclear
  omega

private theorem zip_labels (v : List (ℕ × ℕ)) :
    (v.map Prod.snd).zip ((v.map Prod.fst).map coarseCell) =
      v.map (fun p => (p.2, coarseCell p.1)) := by
  induction v with
  | nil => rfl
  | cons p v ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem sign_certificate (checked : tableRows.all rowOK = true)
    (blocks : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
      (signBlocks n).all (fun (m, c, r) => signTest m c r) = true) :
    sr3_sign_certificate := by
  intro v
  dsimp only
  intro hsort hlen hcount hpos hlo hhi
  let b := v.map Prod.fst
  let m := v.map Prod.snd
  let c := b.map coarseCell
  let e := b.map residueCell
  have hmc : m.length = c.length := by simp [m, c, b]
  have hce : c.length = e.length := by simp [c, e]
  have hm : ∀ w ∈ m, 1 ≤ w := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact (hpos p hp).2.1
  have hb : ∀ w ∈ b, 138 ≤ w := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact (hpos p hp).1
  have he : ∀ w ∈ e, w < 8 := by
    intro w hw
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
    exact Nat.mod_lt _ (by decide)
  have hcs : c.Pairwise (· ≤ ·) := List.pairwise_map.mpr
    (hsort.imp (fun hp => Nat.div_le_div_right (Nat.sub_le_sub_right hp 138)))
  have hrep : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2 := by
    change ∀ p ∈ (v.map Prod.snd).zip ((v.map Prod.fst).map coarseCell), _
    rw [zip_labels]
    intro p hp hm'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    have h := (hpos w hw).2.2 hm'
    change 17 ≤ coarseCell w.1
    unfold coarseCell
    omega
  have hcLen : 2 ≤ c.length := by simpa [c, b] using hlen
  have hmLen : 2 ≤ m.length := hmc ▸ hcLen
  have hle := length_le_sum hm
  have hn : 2 ≤ m.sum := hmLen.trans hle
  have hn' : m.sum ≤ 6 := hcount
  have hcLen' : c.length ≤ 6 := hmc ▸ hle.trans hn'
  have hcell : cells c e = b := cells_decompose hb
  have hsum : (v.map fun p => p.1 * p.2).sum = coarseWeight m c + dot m e :=
    calc
      _ = dot m b := (dot_labels v).symm
      _ = dot m (cells c e) := congrArg (dot m) hcell.symm
      _ = _ := dot_cells hmc hce
  rw [hsum] at hlo hhi
  change 960 < (coarseWeight m c + dot m e) + m.sum at hhi
  have heSum := dot_le (m := m) he
  have hcoarse : coarseWeight m c < 960 := by omega
  have hcoarse' : 960 < coarseWeight m c + 8*m.sum := by omega
  have hmem := signBlocks_complete hmc hm hmLen hcs hrep hcoarse hcoarse'
  let r := 960 - coarseWeight m c
  have htest : signTest m c r = true := List.all_eq_true.mp (blocks m.sum hn hn') _ hmem
  change sr3Polynomial b ≤ -2
  rw [← hcell]
  apply block_sound checked htest hmc hce hcs hcLen (by omega) hn' hcLen' he
  all_goals dsimp only [r]; omega

end Goldbach.SieveRange3Sign
