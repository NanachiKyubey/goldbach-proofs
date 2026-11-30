import GBLinnikMajorAnalyticCompactRowsRadius

namespace GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowScale

def fourthFloor (x : ℕ) : ℕ := x.sqrt.sqrt

lemma le_fourthFloor_iff {a n : ℕ} : a≤fourthFloor n ↔ a^4≤n := by
  unfold fourthFloor
  rw [Nat.le_sqrt',Nat.le_sqrt',← pow_mul]

lemma fourthFloor_mono {a b : ℕ} (h : a≤b) : fourthFloor a≤fourthFloor b :=
  (le_fourthFloor_iff.mpr <| (le_fourthFloor_iff.mp le_rfl).trans h)

theorem fourthFloor_ofReal (n : ℕ) :
    fourthFloor n=⌊(n:ℝ)^(1/4:ℝ)⌋₊ := by
  have he : ((n:ℝ)^(1/4:ℝ))^4=n := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    norm_num
  have hn : (0:ℝ)≤(n:ℝ)^(1/4:ℝ) := by positivity
  apply Nat.le_antisymm
  · apply (Nat.le_floor_iff hn).mpr
    apply (pow_le_pow_iff_left₀ (by positivity) hn (by decide : (4:ℕ)≠0)).mp
    rw [he]
    have h := le_fourthFloor_iff (a:=fourthFloor n) (n:=n) |>.mp le_rfl
    exact_mod_cast h
  · apply le_fourthFloor_iff.mpr
    have h := pow_le_pow_left₀ (by positivity) (Nat.floor_le hn) 4
    rw [he] at h
    exact_mod_cast h

/-- The replay uses pre-rounded fourth roots in the early slabs. In the
high slabs the variable cutoff is exactly the floor of the fourth root. -/
def exactQ (i : Item) (N : ℕ) : ℕ := if i.1 < 96 then i.2.1.Q else fourthFloor N

def lowerQ (i : Item) : ℕ := if i.1 < 96 then i.2.1.Q else fourthFloor i.2.1.lo

theorem exactQ_bounds (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) :
    0<lowerQ i ∧ lowerQ i≤exactQ i N ∧ exactQ i N ≤ i.2.1.Q := by
  have hFit : (i.1,i.2.1)∈rows := by
    rw [← fitted_items]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  have hP : presetCheck (i.1,i.2.1) := (all_checked _ hFit).2
  obtain ⟨hn,_,hq,_,_⟩ := item_good i hi
  by_cases he : i.1<96
  · simp [lowerQ,exactQ,he,hq]
  · simp only [lowerQ,exactQ,ite_eq_right he]
    have hq' : 1≤fourthFloor i.2.1.lo := le_fourthFloor_iff.mpr (by norm_num; omega)
    have hP : i.2.1.hi ≤ i.2.1.Q^4 := (hP.1 (Nat.le_of_not_gt he)).1
    exact ⟨hq',fourthFloor_mono hN,(fourthFloor_mono (hHi.trans hP)).trans
      (by unfold fourthFloor; rw [show i.2.1.Q^4=(i.2.1.Q^2)^2 by ring,Nat.sqrt_eq',Nat.sqrt_eq'])⟩

end GBLinnikMajorAnalyticCompactRowsCharge
#print axioms GBLinnikMajorAnalyticCompactRowsCharge.exactQ_bounds
