import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

For three points `p, q, r` with `p.1 ≤ q.1 ≤ r.1 < n`, the horizontal cyclic lift
`lift n k p = ((p.1 + k) % n, p.2)` keeps the second coordinate, so the signed determinant
of the lifted triple is affine in the three wrap indicators.  Splitting `k ∈ range n` at
`n - r.1`, `n - q.1`, `n - p.1` gives four intervals on which the lifted determinant is
constant: it equals `det p q r` on the first and the last (together `n - (r.1 - p.1)`
values of `k`), `det p q r + n (q.2 - p.2)` on the second (`r.1 - q.1` values) and
`det p q r + n (q.2 - r.2)` on the third (`q.1 - p.1` values).  A shift produces an
integer-collinear triple only if the corresponding determinant vanishes, which is exactly
one of the three conditions in the bound, so the counting function is dominated by the
three wrap lengths.
-/

namespace Conjectures.Cuts.Task7bdedd7d50b100d91a99a019_aux


def det (a b c : ℕ × ℕ) : ℤ :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) - ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

def lift (n k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := ((p.1 + k) % n, p.2)

def cnt (n : ℕ) (p q r : ℕ × ℕ) : ℕ :=
  {k ∈ Finset.range n | det (lift n k p) (lift n k q) (lift n k r) = (0 : ℤ)}.card

def bnd (n : ℕ) (p q r : ℕ × ℕ) : ℕ :=
  ((if det p q r = (0 : ℤ) then n - (r.1 - p.1) else (0 : ℕ)) +
    if det p q r = -↑n * ((q.2 : ℤ) - (p.2 : ℤ)) then r.1 - q.1 else (0 : ℕ)) +
  if det p q r = ↑n * ((r.2 : ℤ) - (q.2 : ℤ)) then q.1 - p.1 else (0 : ℕ)

private theorem mod_add_ge {n d k : ℕ} (hd : d < n) (hk : k < n) (h : n ≤ d + k) :
    (d + k) % n = d + k - n := by
  have hdn : d + k - n < n := by omega
  have h1 : (d + k) % n = (d + k - n + n) % n := by rw [Nat.sub_add_cancel h]
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdn]

private theorem cast_sub_add {a k n : ℕ} (h : n ≤ a + k) :
    ((a + k - n : ℕ) : ℤ) = (a : ℤ) + (k : ℤ) - (n : ℤ) := by
  rw [Nat.cast_sub h, Nat.cast_add]

private theorem det_lift_1 {n k : ℕ} {p q r : ℕ × ℕ}
    (_hk : k < n) (_hp : p.1 < n) (_hq : q.1 < n) (_hr : r.1 < n)
    (hpk : p.1 + k < n) (hqk : q.1 + k < n) (hrk : r.1 + k < n) :
    det (lift n k p) (lift n k q) (lift n k r) = det p q r := by
  have e1 : (p.1 + k) % n = p.1 + k := Nat.mod_eq_of_lt hpk
  have e2 : (q.1 + k) % n = q.1 + k := Nat.mod_eq_of_lt hqk
  have e3 : (r.1 + k) % n = r.1 + k := Nat.mod_eq_of_lt hrk
  have c1 : ((p.1 + k : ℕ) : ℤ) = (p.1 : ℤ) + (k : ℤ) := by rw [Nat.cast_add]
  have c2 : ((q.1 + k : ℕ) : ℤ) = (q.1 : ℤ) + (k : ℤ) := by rw [Nat.cast_add]
  have c3 : ((r.1 + k : ℕ) : ℤ) = (r.1 : ℤ) + (k : ℤ) := by rw [Nat.cast_add]
  dsimp only [lift, det]
  rw [e1, e2, e3, c1, c2, c3]
  ring

private theorem det_lift_2 {n k : ℕ} {p q r : ℕ × ℕ}
    (_hk : k < n) (_hp : p.1 < n) (_hq : q.1 < n) (_hr : r.1 < n)
    (hpk : p.1 + k < n) (hqk : q.1 + k < n) (hrk : n ≤ r.1 + k) :
    det (lift n k p) (lift n k q) (lift n k r) =
      det p q r + (n : ℤ) * ((q.2 : ℤ) - (p.2 : ℤ)) := by
  have e1 : (p.1 + k) % n = p.1 + k := Nat.mod_eq_of_lt hpk
  have e2 : (q.1 + k) % n = q.1 + k := Nat.mod_eq_of_lt hqk
  have e3 : (r.1 + k) % n = r.1 + k - n := mod_add_ge _hr _hk hrk
  have c1 : ((p.1 + k : ℕ) : ℤ) = (p.1 : ℤ) + (k : ℤ) := by rw [Nat.cast_add]
  have c2 : ((q.1 + k : ℕ) : ℤ) = (q.1 : ℤ) + (k : ℤ) := by rw [Nat.cast_add]
  have c3 : ((r.1 + k - n : ℕ) : ℤ) = (r.1 : ℤ) + (k : ℤ) - (n : ℤ) := cast_sub_add hrk
  dsimp only [lift, det]
  rw [e1, e2, e3, c1, c2, c3]
  ring

private theorem det_lift_3 {n k : ℕ} {p q r : ℕ × ℕ}
    (_hk : k < n) (_hp : p.1 < n) (_hq : q.1 < n) (_hr : r.1 < n)
    (hpk : p.1 + k < n) (hqk : n ≤ q.1 + k) (hrk : n ≤ r.1 + k) :
    det (lift n k p) (lift n k q) (lift n k r) =
      det p q r + (n : ℤ) * ((q.2 : ℤ) - (r.2 : ℤ)) := by
  have e1 : (p.1 + k) % n = p.1 + k := Nat.mod_eq_of_lt hpk
  have e2 : (q.1 + k) % n = q.1 + k - n := mod_add_ge _hq _hk hqk
  have e3 : (r.1 + k) % n = r.1 + k - n := mod_add_ge _hr _hk hrk
  have c1 : ((p.1 + k : ℕ) : ℤ) = (p.1 : ℤ) + (k : ℤ) := by rw [Nat.cast_add]
  have c2 : ((q.1 + k - n : ℕ) : ℤ) = (q.1 : ℤ) + (k : ℤ) - (n : ℤ) := cast_sub_add hqk
  have c3 : ((r.1 + k - n : ℕ) : ℤ) = (r.1 : ℤ) + (k : ℤ) - (n : ℤ) := cast_sub_add hrk
  dsimp only [lift, det]
  rw [e1, e2, e3, c1, c2, c3]
  ring

private theorem det_lift_4 {n k : ℕ} {p q r : ℕ × ℕ}
    (_hk : k < n) (_hp : p.1 < n) (_hq : q.1 < n) (_hr : r.1 < n)
    (hpk : n ≤ p.1 + k) (hqk : n ≤ q.1 + k) (hrk : n ≤ r.1 + k) :
    det (lift n k p) (lift n k q) (lift n k r) = det p q r := by
  have e1 : (p.1 + k) % n = p.1 + k - n := mod_add_ge _hp _hk hpk
  have e2 : (q.1 + k) % n = q.1 + k - n := mod_add_ge _hq _hk hqk
  have e3 : (r.1 + k) % n = r.1 + k - n := mod_add_ge _hr _hk hrk
  have c1 : ((p.1 + k - n : ℕ) : ℤ) = (p.1 : ℤ) + (k : ℤ) - (n : ℤ) := cast_sub_add hpk
  have c2 : ((q.1 + k - n : ℕ) : ℤ) = (q.1 : ℤ) + (k : ℤ) - (n : ℤ) := cast_sub_add hqk
  have c3 : ((r.1 + k - n : ℕ) : ℤ) = (r.1 : ℤ) + (k : ℤ) - (n : ℤ) := cast_sub_add hrk
  dsimp only [lift, det]
  rw [e1, e2, e3, c1, c2, c3]
  ring

theorem main (n : ℕ) (p q r : ℕ × ℕ) (hpq : p.1 ≤ q.1) (hqr : q.1 ≤ r.1) (hrn : r.1 < n) :
    cnt n p q r ≤ bnd n p q r := by
  have hpn : p.1 < n := lt_of_le_of_lt (le_trans hpq hqr) hrn
  have hqn : q.1 < n := lt_of_le_of_lt hqr hrn
  let T0 : Finset ℕ :=
    if det p q r = (0 : ℤ) then Finset.range (n - r.1) ∪ Finset.Ico (n - p.1) n else ∅
  let T1 : Finset ℕ :=
    if det p q r = -↑n * ((q.2 : ℤ) - (p.2 : ℤ)) then Finset.Ico (n - r.1) (n - q.1) else ∅
  let T2 : Finset ℕ :=
    if det p q r = ↑n * ((r.2 : ℤ) - (q.2 : ℤ)) then Finset.Ico (n - q.1) (n - p.1) else ∅
  have hsub : {k ∈ Finset.range n | det (lift n k p) (lift n k q) (lift n k r) = (0 : ℤ)} ⊆
      T0 ∪ T1 ∪ T2 := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkn, hDk⟩ := hk
    have hmem : (k ∈ T0 ∨ k ∈ T1) ∨ k ∈ T2 := by
      by_cases hrk : r.1 + k < n
      · have hqk : q.1 + k < n := by omega
        have hpk : p.1 + k < n := by omega
        have hd : det p q r = (0 : ℤ) := by
          rw [det_lift_1 hkn hpn hqn hrn hpk hqk hrk] at hDk
          exact hDk
        refine Or.inl (Or.inl ?_)
        dsimp only [T0]
        rw [ite_eq_left hd]
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      · by_cases hqk : q.1 + k < n
        · have hpk : p.1 + k < n := by omega
          have hd : det p q r = -↑n * ((q.2 : ℤ) - (p.2 : ℤ)) := by
            rw [det_lift_2 hkn hpn hqn hrn hpk hqk (by omega)] at hDk
            linarith
          refine Or.inl (Or.inr ?_)
          dsimp only [T1]
          rw [ite_eq_left hd]
          simp only [Finset.mem_Ico]
          omega
        · by_cases hpk : p.1 + k < n
          · have hd : det p q r = ↑n * ((r.2 : ℤ) - (q.2 : ℤ)) := by
              rw [det_lift_3 hkn hpn hqn hrn hpk (by omega) (by omega)] at hDk
              linarith
            refine Or.inr ?_
            dsimp only [T2]
            rw [ite_eq_left hd]
            simp only [Finset.mem_Ico]
            omega
          · have hd : det p q r = (0 : ℤ) := by
              rw [det_lift_4 hkn hpn hqn hrn (by omega) (by omega) (by omega)] at hDk
              exact hDk
            refine Or.inl (Or.inl ?_)
            dsimp only [T0]
            rw [ite_eq_left hd]
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
    rcases hmem with h01 | h2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr h01))
    · exact Finset.mem_union.mpr (Or.inr h2)
  have hcard : ({k ∈ Finset.range n | det (lift n k p) (lift n k q) (lift n k r) = (0 : ℤ)} :
      Finset ℕ).card ≤ T0.card + T1.card + T2.card := by
    calc _ ≤ (T0 ∪ T1 ∪ T2).card := Finset.card_le_card hsub
      _ ≤ (T0 ∪ T1).card + T2.card := Finset.card_union_le _ _
      _ ≤ (T0.card + T1.card) + T2.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have c0 : T0.card ≤ if det p q r = (0 : ℤ) then n - (r.1 - p.1) else 0 := by
    by_cases h : det p q r = (0 : ℤ)
    · rw [ite_eq_left h]
      have hT : T0 = Finset.range (n - r.1) ∪ Finset.Ico (n - p.1) n := by
        dsimp only [T0]; rw [ite_eq_left h]
      rw [hT]
      calc (Finset.range (n - r.1) ∪ Finset.Ico (n - p.1) n).card
          ≤ (Finset.range (n - r.1)).card + (Finset.Ico (n - p.1) n).card :=
            Finset.card_union_le _ _
        _ = (n - r.1) + (n - (n - p.1)) := by rw [Finset.card_range, Nat.card_Ico]
        _ = n - (r.1 - p.1) := by omega
    · rw [ite_eq_right h]
      have hT : T0 = ∅ := by dsimp only [T0]; rw [ite_eq_right h]
      rw [hT]; simp
  have c1 : T1.card ≤ if det p q r = -↑n * ((q.2 : ℤ) - (p.2 : ℤ)) then r.1 - q.1 else 0 := by
    by_cases h : det p q r = -↑n * ((q.2 : ℤ) - (p.2 : ℤ))
    · rw [ite_eq_left h]
      have hT : T1 = Finset.Ico (n - r.1) (n - q.1) := by dsimp only [T1]; rw [ite_eq_left h]
      rw [hT, Nat.card_Ico]
      omega
    · rw [ite_eq_right h]
      have hT : T1 = ∅ := by dsimp only [T1]; rw [ite_eq_right h]
      rw [hT]; simp
  have c2 : T2.card ≤ if det p q r = ↑n * ((r.2 : ℤ) - (q.2 : ℤ)) then q.1 - p.1 else 0 := by
    by_cases h : det p q r = ↑n * ((r.2 : ℤ) - (q.2 : ℤ))
    · rw [ite_eq_left h]
      have hT : T2 = Finset.Ico (n - q.1) (n - p.1) := by dsimp only [T2]; rw [ite_eq_left h]
      rw [hT, Nat.card_Ico]
      omega
    · rw [ite_eq_right h]
      have hT : T2 = ∅ := by dsimp only [T2]; rw [ite_eq_right h]
      rw [hT]; simp
  unfold cnt bnd
  calc _ ≤ T0.card + T1.card + T2.card := hcard
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add c0 c1) c2


end Conjectures.Cuts.Task7bdedd7d50b100d91a99a019_aux

theorem Conjectures.Cuts.Task7bdedd7d50b100d91a99a019 :
have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ := fun (x2 x3 : ℕ) (x4 : ℕ × ℕ) => ((x4.1 + x3).mod x2, x4.2); have x3 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x3 : ℕ) (x4 x5 x6 : ℕ × ℕ) => {x7 ∈ Finset.range x3 | x1 (x2 x3 x7 x4) (x2 x3 x7 x5) (x2 x3 x7 x6) = (0 : ℤ)}.card; have x4 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x4 : ℕ) (x5 x6 x7 : ℕ × ℕ) => ((if x1 x5 x6 x7 = (0 : ℤ) then x4 - (x7.1 - x5.1) else (0 : ℕ)) + if x1 x5 x6 x7 = -↑x4 * (↑x6.2 - ↑x5.2) then x7.1 - x6.1 else (0 : ℕ)) + if x1 x5 x6 x7 = ↑x4 * (↑x7.2 - ↑x6.2) then x6.1 - x5.1 else (0 : ℕ); ∀ (x5 : ℕ) (x6 x7 x8 : ℕ × ℕ), x6.1 ≤ x7.1 → x7.1 ≤ x8.1 → x8.1 < x5 → x3 x5 x6 x7 x8 ≤ x4 x5 x6 x7 x8 := by
  intro d l c b n p q r h1 h2 h3
  exact Conjectures.Cuts.Task7bdedd7d50b100d91a99a019_aux.main n p q r h1 h2 h3
