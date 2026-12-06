import Goldbach.SieveRange3SignAuxArithmetic
import Goldbach.SieveRange3SignAuxEnumeration

namespace Goldbach.SieveRange3Sign

theorem select_sublist {α : Type} (a : List Bool) (xs : List α) :
    List.Sublist (select a xs) xs := by
  induction a generalizing xs with
  | nil => simp [select]
  | cons flag a ih =>
    cases xs with
    | nil => simp [select]
    | cons x xs =>
      cases flag
      · simpa [select] using (ih xs).cons x
      · simpa [select] using List.Sublist.cons_cons x (ih xs)

theorem select_length {α : Type} {a : List Bool} {xs : List α} (h : a.length = xs.length) :
    (select a xs).length = a.count true := by
  induction a generalizing xs with
  | nil => simp [select]
  | cons flag a ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have h' := ih (xs := xs) (by simpa using h)
      cases flag <;> simp [select, h']

theorem select_cells (a : List Bool) {c e : List ℕ} (hce : c.length = e.length) :
    select a (cells c e) = cells (select a c) (select a e) := by
  induction a generalizing c e with
  | nil => rfl
  | cons flag a ih =>
    cases c with
    | nil => cases flag <;> simp [select, cells]
    | cons v c =>
      cases e with
      | nil => simp at hce
      | cons w e =>
        have h' := ih (c := c) (e := e) (by simpa using hce)
        change select (flag::a) ((138+8*v+w) :: cells c e) =
          cells (select (flag::a) (v::c)) (select (flag::a) (w::e))
        cases flag
        · simpa only [select, Bool.false_eq_true, if_false] using h'
        · simpa only [select, if_true, cells, List.zipWith_cons_cons] using
            congrArg (List.cons (138+8*v+w)) h'

theorem axes_sublists {α : Type} (xs : List α) :
    (axes xs.length).map (fun a => select a xs) = xs.sublists := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, axes, List.map_flatMap, List.sublists_cons, ← ih,
      List.bind_eq_flatMap, List.flatMap_map]
    simp [select]

theorem axes_length {a : List Bool} {d : ℕ} (ha : a ∈ axes d) : a.length = d := by
  induction d generalizing a with
  | zero =>
    have : a = [] := by simpa [axes] using ha
    simp [this]
  | succ d ih =>
    rw [axes, List.mem_flatMap] at ha
    obtain ⟨b, hb, hab⟩ := ha
    rcases (show a = false :: b ∨ a = true :: b by simpa using hab) with rfl | rfl <;>
      simp [ih hb]

theorem marked_spec {a : List Bool} {d : ℕ} (h : a ∈ markedAxes d) :
    a.length = d ∧ 1 ≤ a.count true ∧ a.count true ≤ 3 := by
  obtain ⟨ha, hn⟩ := List.mem_filter.mp h
  exact ⟨axes_length ha, by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hn⟩

theorem marked_count {d : ℕ} (hl : 2 ≤ d) (hu : d ≤ 6) :
    1 ≤ (markedAxes d).length ∧ (markedAxes d).length ≤ 41 := by
  interval_cases d <;> decide +kernel

theorem lift_digit (word : ℕ) {pre e : List ℕ} {a : List Bool}
    (hlen : a.length = e.length) (hpre : ∀ v ∈ pre, v < 8) (he : ∀ v ∈ e, v < 8) :
    digit (liftFrom pre.length a word) (radix (pre ++ e)) =
      digit word (radix (pre ++ select a e)) := by
  induction a generalizing pre e word with
  | nil => cases e <;> simp_all [liftFrom, select]
  | cons flag a ih =>
    cases e with
    | nil => simp at hlen
    | cons v e =>
      have hlen' : a.length = e.length := by simpa using hlen
      have hv := he v (by simp)
      have ht : ∀ w ∈ e, w < 8 := fun w hw => he w (by simp [hw])
      have hp : ∀ w ∈ pre ++ [v], w < 8 := by
        intro w hw
        rcases List.mem_append.mp hw with hh | hh
        · exact hpre w hh
        · simpa [List.mem_singleton.mp hh] using hv
      cases flag
      · have h' := ih (pre := pre ++ [v]) (e := e)
          (word := insertAxis pre.length (a.count true) word) hlen' hp ht
        have hc := select_length (a := a) (xs := e) hlen'
        have ins := insertAxis_digit word (before := pre) (after := select a e) (t := v)
          hpre (fun w hw => ht w ((select_sublist a e).subset hw)) hv
        rw [hc] at ins
        have hh : digit (liftFrom (pre.length+1) a (insertAxis pre.length (a.count true) word))
            (radix (pre ++ v :: e)) =
            digit (insertAxis pre.length (a.count true) word) (radix (pre ++ v :: select a e)) := by
          simpa [List.append_assoc] using h'
        simpa [liftFrom, select] using hh.trans ins
      · simpa [liftFrom, select, List.append_assoc] using
          ih (pre := pre ++ [v]) (e := e) (word := word) hlen' hp ht

private theorem select_all_false (d : ℕ) (e : List ℕ) :
    select (List.replicate d false) e = [] := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih => cases e <;> simp [List.replicate_succ, select, ih]

private theorem axis_digits_checked :
    (List.range 8).all (fun i => digit axisDigits i == i) = true := by decide +kernel

private theorem first_axis_at {d i : ℕ} (hi : i < 8^(d+1)) :
    digit (liftFrom 0 (true :: List.replicate d false) axisDigits) i = i % 8 := by
  have h := lift_digit axisDigits (pre := []) (e := residues (d+1) i)
    (a := true :: List.replicate d false) (by simp) (by simp) (residues_lt _ _)
  simp only [List.length_nil, List.nil_append] at h
  rw [radix_residues hi] at h
  simp only [residues, select, if_true, select_all_false, radix_cons, radix_nil,
    mul_zero, add_zero] at h
  rw [h]
  exact beq_iff_eq.mp (List.all_eq_true.mp axis_digits_checked _ (List.mem_range.mpr
    (Nat.mod_lt _ (by decide))))

private theorem div_lane_lt {d i : ℕ} (hi : i < 8^(d+1)) : i/8 < 8^d :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hi)

private theorem insert_front_digit (word : ℕ) {d i : ℕ} (hi : i < 8^(d+1)) :
    digit (insertAxis 0 d word) i = digit word (i/8) := by
  have h := insertAxis_digit word (before := []) (after := residues d (i/8)) (t := i%8)
    (by simp) (residues_lt _ _) (Nat.mod_lt _ (by decide))
  change digit (insertAxis 0 (residues d (i/8)).length word) (radix (residues (d+1) i)) =
    digit word (radix (residues d (i/8))) at h
  simpa only [residues_length, radix_residues hi, radix_residues (div_lane_lt hi)] using h

theorem weighted_digit_at {m : List ℕ} {i : ℕ} (hm : m.sum ≤ 6) (hi : i < 8^m.length) :
    digit (weightedDigits m) i = dot m (residues m.length i) := by
  induction m generalizing i with
  | nil => simp [weightedDigits, digit, dot]
  | cons a m ih =>
    simp only [List.sum_cons] at hm
    have ha : a ≤ 6 := by omega
    have ht : m.sum ≤ 6 := by omega
    have small (j : ℕ) : a * (j%8) ≤ 42 :=
      Nat.mul_le_mul ha (by omega : j%8 ≤ 7)
    have hfirst (j : ℕ) (hj : j ≤ i) :
        digit (a * liftFrom 0 (true :: List.replicate m.length false) axisDigits) j = a * (j%8) := by
      rw [digit_scale, first_axis_at (hj.trans_lt hi)]
      intro k hk
      rw [first_axis_at ((hk.trans hj).trans_lt hi)]
      exact (small k).trans_lt (by decide)
    have hsuf (j : ℕ) (hj : j ≤ i) :
        digit (insertAxis 0 m.length (weightedDigits m)) j = dot m (residues m.length (j/8)) := by
      rw [insert_front_digit _ (hj.trans_lt hi)]
      exact ih ht (div_lane_lt (hj.trans_lt hi))
    rw [weightedDigits, digit_add, hfirst i le_rfl, hsuf i le_rfl]
    · rfl
    · intro j hj
      rw [hfirst j hj, hsuf j hj]
      have hb := dot_le (m := m) (residues_lt m.length (j/8))
      have hc := small j
      omega

end Goldbach.SieveRange3Sign
