import Goldbach.DoubleSieve4MeanDataSoundBox

/-!
# Double sieve 4 mean certificate: one mark box (module D2-data)

For a mark box `b` (one to four sorted cells `≥ 83` with sum `≤ 361`) and grid data `G`:
`boxLB_le`: `P - N ≤ 10^30 · ds4BoxTerm τ (gridF G) b` for `(P, N) = boxLB neg G T1 T2 T3 T4 b` and
`τ = tabN neg T1 T2 T3 T4` (`ds4TableOf T1 T2 T3 T4`, or its negation when `neg`).

Proof: `sub_val` (each sub-box of a cut box is `ds4Sub`), `cutSum_le` (sum of the floors over the
`4^k` offsets), `boxTermN_le` (`ds4BoxBounds`: M1 or the sub-boxes, and the sign choice of
`ds4BoxTerm`), `coefN_val` (the coefficient from the storage field, S2-core's `ds4Num_single … quad`).
-/

namespace Goldbach.DS4Mean

open Goldbach Goldbach.DS4Sign

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! ## Sub-boxes -/

theorem zip4_ge (b js : List ℕ) (hb : ∀ c ∈ b, 83 ≤ c) :
    ∀ x ∈ List.zipWith (fun c j => 4 * c + j) b js, 1 ≤ x := by
  induction b generalizing js with
  | nil => simp
  | cons c b ih =>
    cases js with
    | nil => simp
    | cons j js =>
      intro x hx
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := hb c (by simp); omega
      · exact ih js (fun c' hc' => hb c' (by simp [hc'])) x hx

theorem offsets_length : ∀ (k : ℕ), ∀ js ∈ ds4Offsets k, js.length = k
  | 0 => by intro js hjs; simp [ds4Offsets] at hjs; simp [hjs]
  | k + 1 => by
    intro js hjs
    simp only [ds4Offsets, List.mem_flatMap, List.mem_map] at hjs
    obtain ⟨j, _, js', hjs', rfl⟩ := hjs
    simp [offsets_length k js' hjs']

/-- **Sub-boxes of the evaluator** are the frozen `ds4Sub`. -/
theorem sub_val (G : List (List ℕ)) (b js : List ℕ) (hb : ∀ c ∈ b, 83 ≤ c)
    (hlen : js.length = b.length) (hk : b.length ≤ 4) :
    val (subQ G b js).1 = (ds4Sub (gridF G) b js).1 ∧
      val (subQ G b js).2 = (ds4Sub (gridF G) b js).2 := by
  have hms := zip4_ge b js hb
  have hl : (List.zipWith (fun c j => 4 * c + j) b js).length = b.length := by simp [hlen]
  unfold subQ ds4Sub
  simp only [brec_eq, Nat.beq_eq, Nat.ble_eq, zip4_eq, ds4SumN_eq, ds4LenN_eq, Nat.sub_eq]
  rw [show 4 * ds4U = 1448 from rfl]
  split_ifs with h1 h2
  · exact ⟨val_zero, val_zero⟩
  · exact uncut_val G 2564 _ hms
  · exact cut_val G 2564 _ _ (by rw [hl]; exact hk) (by omega) (by rw [hl]; omega)

/-! ## The sign test and the sums over the sub-boxes -/

theorem sign_iff (c : DQ) (hd : 0 < c.d) : Nat.ble c.n c.p = true ↔ 0 ≤ val c := by
  rw [Nat.ble_eq]
  unfold val
  have hdq : (0 : ℚ) < c.d := by exact_mod_cast hd
  rw [div_nonneg_iff]
  constructor
  · intro h; left; exact ⟨by have : (c.n : ℚ) ≤ c.p := by exact_mod_cast h
                             linarith, hdq.le⟩
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · have : (c.n : ℚ) ≤ c.p := by linarith
      exact_mod_cast this
    · linarith

/-- The choice of `lo` or `hi` by the sign of the coefficient. -/
theorem val_choice (c : DQ) (hd : 0 < c.d) (X : DQ × DQ) (lo hi : ℚ) (hlo : val X.1 = lo)
    (hhi : val X.2 = hi) :
    val (qmul c (@Bool.rec (fun _ => DQ) X.2 X.1 (Nat.ble c.n c.p))) =
      if 0 ≤ val c then val c * lo else val c * hi := by
  rw [brec_eq, val_qmul]
  by_cases h : 0 ≤ val c
  · rw [if_pos ((sign_iff c hd).mpr h), if_pos h, hlo]
  · rw [if_neg (fun h' => h ((sign_iff c hd).mp h')), if_neg h, hhi]

theorem cutSum_le (G : List (List ℕ)) (c : DQ) (hd : 0 < c.d) (b : List ℕ) (l : List (List ℕ))
    (hsub : ∀ js ∈ l, val (subQ G b js).1 = (ds4Sub (gridF G) b js).1 ∧
      val (subQ G b js).2 = (ds4Sub (gridF G) b js).2) :
    ((cutSum G c b l).1 : ℚ) - (cutSum G c b l).2 ≤
      10 ^ 30 * (l.map fun js => if 0 ≤ val c then val c * (ds4Sub (gridF G) b js).1
        else val c * (ds4Sub (gridF G) b js).2).sum := by
  induction l with
  | nil => show ((0 : ℕ) : ℚ) - ((0 : ℕ) : ℚ) ≤ _; simp
  | cons js l ih =>
    have h1 := qfloor_le ds4D (qmul c (@Bool.rec (fun _ => DQ) (subQ G b js).2 (subQ G b js).1
      (Nat.ble c.n c.p)))
    have hj := hsub js (by simp)
    rw [val_choice c hd (subQ G b js) _ _ hj.1 hj.2] at h1
    have h2 := ih (fun js' hjs' => hsub js' (by simp [hjs']))
    show ((Nat.add _ _ : ℕ) : ℚ) - ((Nat.add _ _ : ℕ) : ℚ) ≤ _
    simp only [Nat.add_eq, Nat.cast_add, List.map_cons, List.sum_cons]
    have hD : ((ds4D : ℕ) : ℚ) = 10 ^ 30 := by norm_num [ds4D]
    rw [hD] at h1
    unfold cutSum at h2
    linarith

/-! ## One box -/

theorem foldr_pair (L : List (ℚ × ℚ)) :
    (L.foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0)) = ((L.map Prod.fst).sum, (L.map Prod.snd).sum) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.foldr_cons, ih, List.map_cons, List.sum_cons]

theorem sum_ite_mul (c : ℚ) (L : List (List ℕ)) (F1 F2 : List ℕ → ℚ) :
    (if 0 ≤ c then c * (L.map F1).sum else c * (L.map F2).sum) =
      (L.map fun x => if 0 ≤ c then c * F1 x else c * F2 x).sum := by
  by_cases h : 0 ≤ c
  · simp only [if_pos h]; rw [List.sum_map_mul_left]
  · simp only [if_neg h]; rw [List.sum_map_mul_left]

/-- A mark box (cells and length) for the evaluator. -/
def BoxOK (b : List ℕ) : Prop := 1 ≤ b.length ∧ b.length ≤ 4 ∧ ∀ x ∈ b, 83 ≤ x

theorem boxTermN_le (G : List (List ℕ)) (c : DQ) (hd : 0 < c.d) (b : List ℕ) (hb : BoxOK b) :
    ((boxTermN G c b).1 : ℚ) - (boxTermN G c b).2 ≤
      10 ^ 30 * (if 0 ≤ val c then val c * (ds4BoxBounds (gridF G) b).1
        else val c * (ds4BoxBounds (gridF G) b).2) := by
  obtain ⟨hk1, hk4, h44⟩ := hb
  have hD : ((ds4D : ℕ) : ℚ) = 10 ^ 30 := by norm_num [ds4D]
  unfold boxTermN ds4BoxBounds
  rw [brec_eq]
  simp only [Nat.ble_eq, Nat.add_eq, ds4SumN_eq, ds4LenN_eq]
  rw [show ds4U = 362 from rfl]
  by_cases hcut : b.sum + b.length ≤ 362
  · rw [if_pos hcut, if_pos hcut]
    have hu := uncut_val G 641 b (fun m hm => by have := h44 m hm; omega)
    have h1 := qfloor_le ds4D (qmul c (@Bool.rec (fun _ => DQ) (uncutQ G 641 b).2 (uncutQ G 641 b).1
      (Nat.ble c.n c.p)))
    rw [val_choice c hd (uncutQ G 641 b) _ _ hu.1 hu.2, hD] at h1
    exact h1
  · rw [if_neg hcut, if_neg hcut, foldr_pair, List.map_map, List.map_map, sum_ite_mul, offsN_eq]
    apply cutSum_le G c hd b
    intro js hjs
    exact sub_val G b js h44 (offsets_length _ js hjs) hk4

end Goldbach.DS4Mean
