import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwFastCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Pure-Init binary trie / Braun map keyed by `Nat` with `O(log N)` lookup and
    exact power-of-two subtree sharding (`ev`/`od`). -/
inductive MapTree (α : Type) : Type where
  | empty
  | node (v : Option α) (ev od : MapTree α)
  deriving DecidableEq, Repr

def MapTree.get {α : Type} : MapTree α → Nat → Option α
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

def MapTree.allAt {α : Type} (p : Nat → α → Bool) : MapTree α → Nat → Nat → Bool
  | .empty, _, _ => true
  | .node v ev od, base, step =>
    (match v with | none => true | some x => p base x) &&
    ev.allAt p (base + step) (2 * step) &&
    od.allAt p (base + 2 * step) (2 * step)

theorem MapTree.get_of_allAt {α : Type} (p : Nat → α → Bool) :
    ∀ (t : MapTree α) (base step k : Nat) (x : α),
      t.allAt p base step = true → t.get k = some x → p (base + k * step) x = true
  | .empty, _, _, _, _, _, hg => by cases hg
  | .node v ev od, base, step, 0, x, ha, hg => by
    simp only [MapTree.get] at hg
    simp only [MapTree.allAt, Bool.and_eq_true] at ha
    rw [hg] at ha
    simpa [Nat.zero_mul, Nat.add_zero] using ha.1.1
  | .node v ev od, base, step, k + 1, x, ha, hg => by
    simp only [MapTree.allAt, Bool.and_eq_true] at ha
    simp only [MapTree.get] at hg
    by_cases hpar : (k % 2 == 0) = true
    · simp only [hpar, ↓reduceIte] at hg
      have hsub := MapTree.get_of_allAt p ev (base + step) (2 * step) (k / 2) x ha.1.2 hg
      have hmod : k % 2 = 0 := beq_iff_eq.mp hpar
      have hk : base + step + (k / 2) * (2 * step) = base + (k + 1) * step := by
        have hdm : 2 * (k / 2) = k := by
          have := Nat.div_add_mod k 2; lia
        calc base + step + (k / 2) * (2 * step)
            = base + step + (2 * (k / 2)) * step := by
                rw [← Nat.mul_assoc, Nat.mul_comm (k / 2) 2]
          _ = base + step + k * step := by rw [hdm]
          _ = base + (k + 1) * step := by rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm step (k * step)]
      rw [hk] at hsub; exact hsub
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hg
      have hsub := MapTree.get_of_allAt p od (base + 2 * step) (2 * step) (k / 2) x ha.2 hg
      have hne : k % 2 ≠ 0 := fun h0 => hpar (beq_iff_eq.mpr h0)
      have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
      have hmod : k % 2 = 1 := by lia
      have hk : base + 2 * step + (k / 2) * (2 * step) = base + (k + 1) * step := by
        have hdm : 2 * (k / 2) + 1 = k := by
          have := Nat.div_add_mod k 2; lia
        calc base + 2 * step + (k / 2) * (2 * step)
            = base + 2 * step + (2 * (k / 2)) * step := by
                rw [← Nat.mul_assoc, Nat.mul_comm (k / 2) 2]
          _ = base + (2 * (k / 2) + 2) * step := by
                rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_comm 2 (2 * (k / 2))]
          _ = base + (k + 1) * step := by
                have : 2 * (k / 2) + 2 = k + 1 := by lia
                rw [this]
      rw [hk] at hsub; exact hsub

theorem MapTree.get_of_allAt_root {α : Type} {p : Nat → α → Bool} {t : MapTree α}
    (ha : t.allAt p 0 1 = true) {k : Nat} {x : α} (hg : t.get k = some x) :
    p k x = true := by
  simpa [Nat.zero_add, Nat.mul_one] using MapTree.get_of_allAt p t 0 1 k x ha hg

theorem MapTree.allAt_node {α : Type} {p : Nat → α → Bool} {v : Option α} {ev od : MapTree α}
    {base step : Nat}
    (hv : (match v with | none => true | some x => p base x) = true)
    (hev : ev.allAt p (base + step) (2 * step) = true)
    (hod : od.allAt p (base + 2 * step) (2 * step) = true) :
    (MapTree.node v ev od).allAt p base step = true := by
  simp [MapTree.allAt, hv, hev, hod]

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
