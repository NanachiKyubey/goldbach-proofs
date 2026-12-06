import Goldbach.SieveRange4SignAuxPackedData
import Goldbach.SieveRange3SignAuxEnumeration

/-!
# Stage 4 sign certificate: the block enumeration is complete

Stage 3 `SieveRange3SignAuxEnumeration` with `960 → 1001`, `138 → 143` (`959 → 1000`);
a repeated label still has coarse index at least `17` (`143 + 8·17 + 7 = 286`).
-/

namespace Goldbach.SieveRange4Sign

open Goldbach.SieveRange3Sign

def coarseWeight4 : List ℕ → List ℕ → ℕ
  | m :: ms, c :: cs => (143 + 8*c) * m + coarseWeight4 ms cs
  | _, _ => 0

theorem dot_cells4 {m c e : List ℕ} (hmc : m.length = c.length)
    (hce : c.length = e.length) :
    dot m (cells4 c e) = coarseWeight4 m c + dot m e := by
  induction m generalizing c e with
  | nil => cases c <;> cases e <;> simp [coarseWeight4, dot] at *
  | cons a m ih =>
    cases c with
    | nil => simp at hmc
    | cons v c =>
      cases e with
      | nil => simp at hce
      | cons r e =>
        change a * (143 + 8*v + r) + dot m (cells4 c e) =
          ((143 + 8*v)*a + coarseWeight4 m c) + (a*r + dot m e)
        rw [ih (by simpa using hmc) (by simpa using hce)]
        ring

private theorem coarse_lower4 {m c : List ℕ} {lo : ℕ} (hlen : m.length = c.length)
    (hlo : ∀ a ∈ c, lo ≤ a) : (143 + 8*lo) * m.sum ≤ coarseWeight4 m c := by
  induction m generalizing c with
  | nil => cases c <;> simp [coarseWeight4]
  | cons a m ih =>
    cases c with
    | nil => simp at hlen
    | cons v c =>
      have ha := hlo v (by simp)
      have ht := ih (by simpa using hlen) (fun b hb => hlo b (by simp [hb]))
      rw [coarseWeight4, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right a (by omega)) ht

theorem blocksFrom4_complete {n used lo : ℕ} {m c : List ℕ}
    (hlen : m.length = c.length) (hm : ∀ a ∈ m, 1 ≤ a)
    (hc : c.Pairwise (· ≤ ·)) (hlo : ∀ a ∈ c, lo ≤ a)
    (hrep : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2)
    (hused : used + coarseWeight4 m c < 1001)
    (htop : 1001 < used + coarseWeight4 m c + 8*n) :
    (c, 1001 - (used + coarseWeight4 m c)) ∈ blocksFrom4 n m used lo := by
  induction m generalizing c used lo with
  | nil =>
    cases c with
    | nil =>
      have hl : used < 1001 := by simpa [coarseWeight4] using hused
      have hh : 1001 < used + 8*n := by simpa [coarseWeight4] using htop
      simp [blocksFrom4, coarseWeight4, hl, hh]
    | cons a c => simp at hlen
  | cons a m ih =>
    cases c with
    | nil => simp at hlen
    | cons v c =>
      let rem := a + m.sum
      let first := max lo (if 1 < a then 17 else 0)
      let last := (1000 - used - 143*rem) / (8*rem)
      have hlen' : m.length = c.length := by simpa using hlen
      have hp := List.pairwise_cons.mp hc
      have ha := hm a (by simp)
      have hrem : 0 < rem := by dsimp [rem]; omega
      have hfirst : first ≤ v := by
        apply max_le (hlo v (by simp))
        by_cases h : 1 < a
        · exact if_pos h ▸ hrep (a,v) (by simp) h
        · simp [h]
      have hlower : (143 + 8*v) * rem ≤ coarseWeight4 (a::m) (v::c) :=
        coarse_lower4 hlen (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact hp.1 x hx)
      have hlower' : 143*rem + v*(8*rem) ≤ coarseWeight4 (a::m) (v::c) := by
        simpa only [show 143*rem + v*(8*rem) = (143 + 8*v)*rem by ring] using hlower
      have hremBudget : used + 143*rem < 1001 := by omega
      have hvLast : v ≤ last := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmem : v ∈ List.range' first (last + 1 - first) :=
        List.mem_range'_1.mpr ⟨hfirst, by omega⟩
      have hr : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2 := by
        intro p hp' h
        exact hrep p (by simp [hp']) h
      have hsum : used + coarseWeight4 (a::m) (v::c) =
          used + (143+8*v)*a + coarseWeight4 m c := by simp only [coarseWeight4, Nat.add_assoc]
      have htail := ih hlen' (fun x hx => hm x (by simp [hx])) hp.2 hp.1 hr
        (by rwa [← hsum]) (by rwa [← hsum])
      rw [blocksFrom4]
      change _ ∈ if 1001 ≤ used + 143*rem then [] else
        (List.range' first (last+1-first)).flatMap fun a' =>
          (blocksFrom4 n m (used+(143+8*a')*a) a').map fun (bs,r) => (a'::bs,r)
      rw [if_neg (by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨v, hmem, List.mem_map.mpr ?_⟩
      exact ⟨_, htail, by simp only [hsum]⟩

theorem signBlocks4_complete {m c : List ℕ} (hlen : m.length = c.length)
    (hm : ∀ a ∈ m, 1 ≤ a) (hd : 2 ≤ m.length)
    (hc : c.Pairwise (· ≤ ·)) (hrep : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2)
    (hused : coarseWeight4 m c < 1001) (htop : 1001 < coarseWeight4 m c + 8*m.sum) :
    (m,c,1001-coarseWeight4 m c) ∈ signBlocks4 m.sum := by
  unfold signBlocks4
  apply List.mem_flatMap.mpr
  refine ⟨m, compositions_complete hm, ?_⟩
  rw [if_pos hd]
  exact List.mem_map.mpr ⟨_, blocksFrom4_complete hlen hm hc (fun _ _ => Nat.zero_le _)
    hrep (by simpa using hused) (by simpa using htop), by simp⟩

end Goldbach.SieveRange4Sign
