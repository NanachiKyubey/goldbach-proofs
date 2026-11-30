import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Cut68f593c05e168082f0c4ee5c :
    (∀ (d : ℕ) (e : ℤ), 0 < d →
      let g := d.gcd e.natAbs
      let a := d / g
      let b := e / (g : ℤ)
      0 < a ∧ a.Coprime b.natAbs ∧ d = g * a ∧ e = (g : ℤ) * b ∧
      ∀ (s : ℕ) (v : ℤ), 0 < s → s < d →
        ((d : ℤ) * v = (s : ℤ) * e ↔
          ∃ m : ℕ, 1 ≤ m ∧ m < g ∧ s = m * a ∧ v = (m : ℤ) * b)) →
    (∀ p : ℕ, Nat.Prime p → ∃ S : Finset (ℕ × ℕ),
      (∀ w ∈ S, w.1 < p ∧ w.2 < p) ∧
      (∀ i < p, (S.filter (fun w => w.1 = i)).card = 2) ∧
      ∀ (a : ℕ) (b c : ℤ), 0 < a → a.Coprime b.natAbs →
        (S.filter (fun w => (a : ℤ) * (w.2 : ℤ) - b * (w.1 : ℤ) = c)).card ≤ 2) →
    ∀ (x1 : ℕ),   Nat.Prime x1 →     ∃ (x3 : ℕ → ℕ) (x4 : ℕ → ℕ),       (∀ x5 < x1, x3 x5 < x4 x5 ∧ x4 x5 < x1) ∧         ∀ (x5 x6 x7 : ℕ),           x5 < x6 →             x6 < x7 →               x7 < x1 →                 ∀ (x11 x12 : ℕ),                   x11 = x3 x5 ∨ x11 = x4 x5 →                     x12 = x3 x7 ∨ x12 = x4 x7 →                       have x15 : ℕ := x7 - x5;                       have x16 : ℕ := x6 - x5;                       have x17 : ℤ := ↑x12 - ↑x11;                       x15 / x15.gcd x17.natAbs ∣ x16 →                         have x19 : ℤ := ↑x11 + ↑x16 * x17 / ↑x15;                         x19 ≠ ↑(x3 x6) ∧ x19 ≠ ↑(x4 x6) := by
  intro segment construct p hp
  obtain ⟨S, inside, columns, fibers⟩ := construct p hp
  have column (i : ℕ) : ∃ u v : ℕ, i < p →
      u < v ∧ v < p ∧ (i, u) ∈ S ∧ (i, v) ∈ S := by
    by_cases hi : i < p
    · obtain ⟨P, Q, hn, pair⟩ := Finset.card_eq_two.mp (columns i hi)
      have atP : P ∈ S ∧ P.1 = i := by
        have h : P ∈ S.filter (fun w => w.1 = i) := by rw [pair]; simp
        exact Finset.mem_filter.mp h
      have atQ : Q ∈ S ∧ Q.1 = i := by
        have h : Q ∈ S.filter (fun w => w.1 = i) := by rw [pair]; simp
        exact Finset.mem_filter.mp h
      have distinct : P.2 ≠ Q.2 := fun h => hn (Prod.ext (atP.2.trans atQ.2.symm) h)
      have mP : (i, P.2) ∈ S := by rw [← atP.2]; exact atP.1
      have mQ : (i, Q.2) ∈ S := by rw [← atQ.2]; exact atQ.1
      rcases lt_or_gt_of_ne distinct with lt | gt
      · exact ⟨P.2, Q.2, fun _ => ⟨lt, (inside Q atQ.1).2, mP, mQ⟩⟩
      · exact ⟨Q.2, P.2, fun _ => ⟨gt, (inside P atP.1).2, mQ, mP⟩⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose f h chosen using column
  have pick (i v : ℕ) (hi : i < p) (hv : v = f i ∨ v = h i) : (i, v) ∈ S := by
    rcases hv with rfl | rfl
    · exact (chosen i hi).2.2.1
    · exact (chosen i hi).2.2.2
  refine ⟨f, h, fun i hi => ⟨(chosen i hi).1, (chosen i hi).2.1⟩, ?_⟩
  intro i j k hij hjk hkp y z hy hz
  let d := k - i
  let s := j - i
  let e : ℤ := (z : ℤ) - (y : ℤ)
  let g := d.gcd e.natAbs
  let a := d / g
  let b := e / (g : ℤ)
  change a ∣ s → (y : ℤ) + (s : ℤ) * e / (d : ℤ) ≠ (f j : ℤ) ∧
    (y : ℤ) + (s : ℤ) * e / (d : ℤ) ≠ (h j : ℤ)
  intro hit
  have hd : 0 < d := Nat.sub_pos_of_lt (hij.trans hjk)
  have hs : 0 < s := Nat.sub_pos_of_lt hij
  have hsd : s < d := by dsimp only [s, d]; omega
  obtain ⟨ha, prim, decomp, rise, lattice⟩ := segment d e hd
  have width : d = g * a := decomp
  have height : (z : ℤ) - (y : ℤ) = (g : ℤ) * b := rise
  obtain ⟨m, hm⟩ := hit
  have stride : s = m * a := hm.trans (Nat.mul_comm _ _)
  have hmpos : 1 ≤ m := by
    by_contra hn
    have zero : m = 0 := by omega
    rw [zero, zero_mul] at stride
    omega
  have hmg : m < g := (Nat.mul_lt_mul_right (show 0 < a from ha)).mp (by
    calc
      m * a = s := stride.symm
      _ < d := hsd
      _ = g * a := width)
  have cross : (d : ℤ) * ((m : ℤ) * b) = (s : ℤ) * e :=
    (lattice s ((m : ℤ) * b) hs hsd).mpr ⟨m, hmpos, hmg, stride, rfl⟩
  have denom : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have interp : (s : ℤ) * e / (d : ℤ) = (m : ℤ) * b := by
    rw [← cross]
    exact Int.mul_ediv_cancel_left _ denom
  have rightX : (k : ℤ) = (i : ℤ) + (g : ℤ) * (a : ℤ) := by
    have n : k = i + d := by dsimp only [d]; omega
    rw [width] at n
    exact_mod_cast n
  have middleX : (j : ℤ) = (i : ℤ) + (m : ℤ) * (a : ℤ) := by
    have n : j = i + s := by dsimp only [s]; omega
    rw [stride] at n
    exact_mod_cast n
  let intercept (w : ℕ × ℕ) : ℤ := (a : ℤ) * (w.2 : ℤ) - b * (w.1 : ℤ)
  let c := intercept (i, y)
  let line := S.filter (fun w => intercept w = c)
  have cap : line.card ≤ 2 := fibers a b c ha prim
  have through (t : ℤ) {u v : ℕ} (hx : (u : ℤ) = (i : ℤ) + t * (a : ℤ))
      (hy' : (v : ℤ) = (y : ℤ) + t * b) : intercept (u, v) = c := by
    change (a : ℤ) * (v : ℤ) - b * (u : ℤ) = (a : ℤ) * (y : ℤ) - b * (i : ℤ)
    rw [hx, hy']
    ring
  have leftMem : (i, y) ∈ line := Finset.mem_filter.mpr ⟨pick i y (hij.trans (hjk.trans hkp)) hy, rfl⟩
  have rightMem : (k, z) ∈ line := Finset.mem_filter.mpr
    ⟨pick k z hkp hz, through (g : ℤ) rightX (by omega)⟩
  have different {u v Y Z : ℕ} (huv : u < v) : (u, Y) ≠ (v, Z) :=
    fun eq => huv.ne (congrArg Prod.fst eq)
  have exclude (v : ℕ) (hv : (j, v) ∈ S) : (y : ℤ) + (s : ℤ) * e / (d : ℤ) ≠ (v : ℤ) := by
    intro eq
    have my : (v : ℤ) = (y : ℤ) + (m : ℤ) * b := eq.symm.trans (congrArg (fun t : ℤ => (y : ℤ) + t) interp)
    have middleMem : (j, v) ∈ line := Finset.mem_filter.mpr ⟨hv, through (m : ℤ) middleX my⟩
    exact (not_lt_of_ge cap) (Finset.two_lt_card_iff.mpr
      ⟨(i, y), (j, v), (k, z), leftMem, middleMem, rightMem,
        different hij, different (hij.trans hjk), different hjk⟩)
  exact ⟨exclude (f j) ((chosen j (hjk.trans hkp)).2.2.1),
    exclude (h j) ((chosen j (hjk.trans hkp)).2.2.2)⟩
