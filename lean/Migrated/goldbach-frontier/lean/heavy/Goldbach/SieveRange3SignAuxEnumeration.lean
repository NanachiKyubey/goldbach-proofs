import Goldbach.SieveRange3SignAuxPackedData

namespace Goldbach.SieveRange3Sign

def dot : List ℕ → List ℕ → ℕ
  | m :: ms, e :: es => m * e + dot ms es
  | _, _ => 0

def coarseWeight : List ℕ → List ℕ → ℕ
  | m :: ms, c :: cs => (138 + 8*c) * m + coarseWeight ms cs
  | _, _ => 0

theorem dot_le {m e : List ℕ} (he : ∀ v ∈ e, v < 8) :
    dot m e ≤ 7 * m.sum := by
  induction m generalizing e with
  | nil => cases e <;> simp [dot]
  | cons a m ih =>
    cases e with
    | nil => simp [dot]
    | cons v e =>
      have hv := he v (by simp)
      have hi := ih (e := e) (fun w hw => he w (by simp [hw]))
      have hm := Nat.mul_le_mul_left a (show v ≤ 7 by omega)
      rw [dot, List.sum_cons, Nat.mul_add, Nat.mul_comm 7 a]
      exact Nat.add_le_add hm hi

theorem dot_cells {m c e : List ℕ} (hmc : m.length = c.length)
    (hce : c.length = e.length) :
    dot m (cells c e) = coarseWeight m c + dot m e := by
  induction m generalizing c e with
  | nil => cases c <;> cases e <;> simp [coarseWeight, dot] at *
  | cons a m ih =>
    cases c with
    | nil => simp at hmc
    | cons v c =>
      cases e with
      | nil => simp at hce
      | cons r e =>
        change a * (138 + 8*v + r) + dot m (cells c e) =
          ((138 + 8*v)*a + coarseWeight m c) + (a*r + dot m e)
        rw [ih (by simpa using hmc) (by simpa using hce)]
        ring

theorem dot_labels (v : List (ℕ × ℕ)) :
    dot (v.map Prod.snd) (v.map Prod.fst) = (v.map fun e => e.1 * e.2).sum := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp [dot, ih, Nat.mul_comm a.1 a.2]

theorem length_le_sum {m : List ℕ} (hm : ∀ v ∈ m, 1 ≤ v) : m.length ≤ m.sum := by
  induction m with
  | nil => simp
  | cons a m ih =>
    have ha := hm a (by simp)
    have ht := ih (fun v hv => hm v (by simp [hv]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem compositions_complete {m : List ℕ} (hm : ∀ v ∈ m, 1 ≤ v) :
    m ∈ compositions m.sum := by
  generalize hsum : m.sum = n
  induction n generalizing m with
  | zero =>
    cases m with
    | nil => simp [compositions]
    | cons a m =>
      have ha := hm a (by simp)
      simp only [List.sum_cons] at hsum
      omega
  | succ n ih =>
    cases m with
    | nil => simp at hsum
    | cons a m =>
      rw [compositions, List.mem_flatMap]
      have ha := hm a (by simp)
      have ht : ∀ v ∈ m, 1 ≤ v := fun v hv => hm v (by simp [hv])
      simp only [List.sum_cons] at hsum
      by_cases h : a = 1
      · subst a
        refine ⟨m, ih ht (by omega), ?_⟩
        cases m <;> simp
      · have hp : ∀ v ∈ (a-1) :: m, 1 ≤ v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · omega
          · exact ht v hv
        refine ⟨(a-1)::m, ih hp (by simp only [List.sum_cons]; omega), ?_⟩
        have he : a - 1 + 1 = a := by omega
        simp [he]

private theorem coarse_lower {m c : List ℕ} {lo : ℕ} (hlen : m.length = c.length)
    (hlo : ∀ a ∈ c, lo ≤ a) : (138 + 8*lo) * m.sum ≤ coarseWeight m c := by
  induction m generalizing c with
  | nil => cases c <;> simp [coarseWeight]
  | cons a m ih =>
    cases c with
    | nil => simp at hlen
    | cons v c =>
      have ha := hlo v (by simp)
      have ht := ih (by simpa using hlen) (fun b hb => hlo b (by simp [hb]))
      rw [coarseWeight, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right a (by omega)) ht

theorem blocksFrom_complete {n used lo : ℕ} {m c : List ℕ}
    (hlen : m.length = c.length) (hm : ∀ a ∈ m, 1 ≤ a)
    (hc : c.Pairwise (· ≤ ·)) (hlo : ∀ a ∈ c, lo ≤ a)
    (hrep : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2)
    (hused : used + coarseWeight m c < 960)
    (htop : 960 < used + coarseWeight m c + 8*n) :
    (c, 960 - (used + coarseWeight m c)) ∈ blocksFrom n m used lo := by
  induction m generalizing c used lo with
  | nil =>
    cases c with
    | nil =>
      have hl : used < 960 := by simpa [coarseWeight] using hused
      have hh : 960 < used + 8*n := by simpa [coarseWeight] using htop
      simp [blocksFrom, coarseWeight, hl, hh]
    | cons a c => simp at hlen
  | cons a m ih =>
    cases c with
    | nil => simp at hlen
    | cons v c =>
      let rem := a + m.sum
      let first := max lo (if 1 < a then 17 else 0)
      let last := (959 - used - 138*rem) / (8*rem)
      have hlen' : m.length = c.length := by simpa using hlen
      have hp := List.pairwise_cons.mp hc
      have ha := hm a (by simp)
      have hrem : 0 < rem := by dsimp [rem]; omega
      have hfirst : first ≤ v := by
        apply max_le (hlo v (by simp))
        by_cases h : 1 < a
        · exact if_pos h ▸ hrep (a,v) (by simp) h
        · simp [h]
      have hlower : (138 + 8*v) * rem ≤ coarseWeight (a::m) (v::c) :=
        coarse_lower hlen (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact hp.1 x hx)
      have hlower' : 138*rem + v*(8*rem) ≤ coarseWeight (a::m) (v::c) := by
        simpa only [show 138*rem + v*(8*rem) = (138 + 8*v)*rem by ring] using hlower
      have hremBudget : used + 138*rem < 960 := by omega
      have hvLast : v ≤ last := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmem : v ∈ List.range' first (last + 1 - first) :=
        List.mem_range'_1.mpr ⟨hfirst, by omega⟩
      have hr : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2 := by
        intro p hp' h
        exact hrep p (by simp [hp']) h
      have hsum : used + coarseWeight (a::m) (v::c) =
          used + (138+8*v)*a + coarseWeight m c := by simp only [coarseWeight, Nat.add_assoc]
      have htail := ih hlen' (fun x hx => hm x (by simp [hx])) hp.2 hp.1 hr
        (by rwa [← hsum]) (by rwa [← hsum])
      rw [blocksFrom]
      change _ ∈ if 960 ≤ used + 138*rem then [] else
        (List.range' first (last+1-first)).flatMap fun a' =>
          (blocksFrom n m (used+(138+8*a')*a) a').map fun (bs,r) => (a'::bs,r)
      rw [if_neg (by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨v, hmem, List.mem_map.mpr ?_⟩
      exact ⟨_, htail, by simp only [hsum]⟩

theorem signBlocks_complete {m c : List ℕ} (hlen : m.length = c.length)
    (hm : ∀ a ∈ m, 1 ≤ a) (hd : 2 ≤ m.length)
    (hc : c.Pairwise (· ≤ ·)) (hrep : ∀ p ∈ m.zip c, 1 < p.1 → 17 ≤ p.2)
    (hused : coarseWeight m c < 960) (htop : 960 < coarseWeight m c + 8*m.sum) :
    (m,c,960-coarseWeight m c) ∈ signBlocks m.sum := by
  unfold signBlocks
  apply List.mem_flatMap.mpr
  refine ⟨m, compositions_complete hm, ?_⟩
  rw [if_pos hd]
  exact List.mem_map.mpr ⟨_, blocksFrom_complete hlen hm hc (fun _ _ => Nat.zero_le _)
    hrep (by simpa using hused) (by simpa using htop), by simp⟩

theorem sign_join (n start a b : ℕ) (ha : signRange n start a = true)
    (hb : signRange n (start + a) b = true) : signRange n start (a + b) = true := by
  unfold signRange at *
  rw [List.take_add, List.drop_drop, List.all_append, ha, hb]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signCounts :
    (signBlocks 2).length = 86 ∧ (signBlocks 3).length = 1278 ∧
    (signBlocks 4).length = 3393 ∧ (signBlocks 5).length = 3774 ∧
    (signBlocks 6).length = 509 := by
  decide +kernel

end Goldbach.SieveRange3Sign
