import LinnikArcGeometry
import GBLinnikMajorAnalyticCompactGeometry
import Mathlib.Data.Rat.Lemmas

open Set Finset
namespace LinnikMajorIndex

def pairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Q+1)) ×ˢ (Finset.range Q)).filter
    (fun t => Odd t.1 ∧ t.2 < t.1 ∧ t.2.Coprime t.1)

def indices (Q : ℕ) : Finset ((ℕ × ℕ) × Bool) := (pairs Q) ×ˢ Finset.univ

lemma mem_indices {Q : ℕ} {i : (ℕ × ℕ) × Bool} :
    i ∈ indices Q ↔ i.1.1 ≤ Q ∧ Odd i.1.1 ∧ i.1.2 < i.1.1 ∧ i.1.2.Coprime i.1.1 := by
  rcases i with ⟨⟨q,a⟩,b⟩
  unfold indices
  rw [Finset.mem_product]
  simp only [Finset.mem_univ, and_true]
  unfold pairs
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  simp only [Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hq, _⟩, ho, ha, hc⟩
    exact ⟨hq, ho, ha, hc⟩
  · rintro ⟨hq, ho, ha, hc⟩
    exact ⟨⟨hq, ha.trans_le hq⟩, ho, ha, hc⟩

def base (t : ℕ × ℕ) : ℚ := (t.2 : ℚ) / (t.1 : ℚ)
def twin (r : ℚ) : ℚ := if r < 1/2 then r + 1/2 else r - 1/2
def center (i : (ℕ × ℕ) × Bool) : ℚ := if i.2 then twin (base i.1) else base i.1
def arc (L : ℝ) (i : (ℕ × ℕ) × Bool) : Set ℝ :=
  Ioc ((center i : ℝ) - L) ((center i : ℝ) + L)

lemma base_den {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) :
    (base (q,a)).den = q := by
  unfold base
  simpa using Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq) (by simpa using hcop)

lemma base_num {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) :
    (base (q,a)).num = a := by
  unfold base
  simpa using Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq) (by simpa using hcop)

lemma base_bounds {q a : ℕ} (ha : a < q) : 0 ≤ base (q,a) ∧ base (q,a) < 1 := by
  have hq : (0 : ℚ) < q := by exact_mod_cast ((Nat.zero_le _).trans_lt ha)
  unfold base
  exact ⟨by positivity, (div_lt_one hq).mpr (by exact_mod_cast ha)⟩

lemma twin_bounds {r : ℚ} (hr : 0 ≤ r ∧ r < 1) : 0 ≤ twin r ∧ twin r < 1 := by
  unfold twin
  split <;> constructor <;> linarith [hr.1, hr.2]

lemma center_bounds {Q : ℕ} {i : (ℕ × ℕ) × Bool} (hi : i ∈ indices Q) :
    0 ≤ center i ∧ center i < 1 := by
  have hi' := (mem_indices.mp hi).2.2.1
  unfold center
  split
  · exact twin_bounds (base_bounds hi')
  · exact base_bounds hi'

lemma center_den_le {Q : ℕ} {i : (ℕ × ℕ) × Bool} (hi : i ∈ indices Q) :
    (center i).den ≤ 2 * Q := by
  obtain ⟨hqQ, _, ha, hc⟩ := mem_indices.mp hi
  have hb := base_den ((Nat.zero_le _).trans_lt ha) hc
  have hd : (1/2 : ℚ).den = 2 := by
    simp
  unfold center
  split
  · unfold twin
    split
    · have H := Nat.le_of_dvd (Nat.mul_pos (Rat.pos (base i.1)) (Rat.pos (1/2))) (Rat.add_den_dvd (base i.1) (1/2))
      rw [hb, hd] at H
      omega
    · have H := Nat.le_of_dvd (Nat.mul_pos (Rat.pos (base i.1)) (Rat.pos (1/2))) (Rat.sub_den_dvd (base i.1) (1/2))
      rw [hb, hd] at H
      omega
  · rw [hb]
    omega

lemma twin_injective {r s : ℚ} (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s ∧ s < 1)
    (h : twin r = twin s) : r = s := by
  unfold twin at h
  split at h <;> split at h <;> linarith [hr.1,hr.2,hs.1,hs.2]

lemma base_ne_twin {q a r b : ℕ} (hq : Odd q) (hr : Odd r) :
    base (q,a) ≠ twin (base (r,b)) := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hr0 : (0 : ℚ) < r := by exact_mod_cast hr.pos
  intro h
  unfold twin base at h
  split at h
  · have hm : (2:ℚ) * a * r = 2 * b * q + (q:ℚ) * r := by
      field_simp at h
      linarith
    have hm' : 2*a*r = 2*b*q + q*r := by exact_mod_cast hm
    have hodd := hq.mul hr
    obtain ⟨k,hk⟩ := hodd
    rw [show 2*a*r = 2*(a*r) by ring, show 2*b*q = 2*(b*q) by ring, hk] at hm'
    omega
  · have hm : (2:ℚ) * a * r + (q:ℚ) * r = 2 * b * q := by
      field_simp at h
      linarith
    have hm' : 2*a*r + q*r = 2*b*q := by exact_mod_cast hm
    have hodd := hq.mul hr
    obtain ⟨k,hk⟩ := hodd
    rw [show 2*a*r = 2*(a*r) by ring, show 2*b*q = 2*(b*q) by ring, hk] at hm'
    omega

lemma center_inj {Q : ℕ} {i j : (ℕ × ℕ) × Bool} (hi : i ∈ indices Q) (hj : j ∈ indices Q)
    (h : center i = center j) : i = j := by
  obtain ⟨_, hoi, hai, hci⟩ := mem_indices.mp hi
  obtain ⟨_, hoj, haj, hcj⟩ := mem_indices.mp hj
  have eqbase (hb : base i.1 = base j.1) : i.1 = j.1 := by
    have hd := congrArg Rat.den hb
    have hn := congrArg Rat.num hb
    rw [base_den ((Nat.zero_le _).trans_lt hai) hci, base_den ((Nat.zero_le _).trans_lt haj) hcj] at hd
    rw [base_num ((Nat.zero_le _).trans_lt hai) hci, base_num ((Nat.zero_le _).trans_lt haj) hcj] at hn
    exact Prod.ext hd (by exact_mod_cast hn)
  have hc (hb : base i.1 = base j.1) (hs : i.2 = j.2) := Prod.ext (eqbase hb) hs
  unfold center at h
  split at h <;> split at h
  · apply hc (twin_injective (base_bounds hai) (base_bounds haj) h)
    simp_all
  · exact False.elim (base_ne_twin hoj hoi h.symm)
  · exact False.elim (base_ne_twin hoi hoj h)
  · exact hc h (by simp_all)


lemma arcs_disjoint {Q : ℕ} {L : ℝ} (hL : 0 ≤ L) (hS : 8*L*(Q:ℝ)^2 < 1) :
    (↑(indices Q) : Set ((ℕ × ℕ) × Bool)).Pairwise (fun i j => Disjoint (arc L i) (arc L j)) := by
  intro i hi j hj hne
  change i ∈ indices Q at hi
  change j ∈ indices Q at hj
  have hn : center i ≠ center j := fun h => hne (center_inj hi hj h)
  have hi' : ((center i).den : ℝ) ≤ 2*(Q:ℝ) := by exact_mod_cast center_den_le hi
  have hj' : ((center j).den : ℝ) ≤ 2*(Q:ℝ) := by exact_mod_cast center_den_le hj
  have hqi : (0:ℝ) < (center i).den := Nat.cast_pos.mpr (center i).pos
  have hqj : (0:ℝ) < (center j).den := Nat.cast_pos.mpr (center j).pos
  have hgap := LinnikArcGeometry.rat_separation hn
  have hsmall : 2*L < 1/((center i).den * ((center j).den : ℝ)) := by
    apply (lt_div_iff₀ (mul_pos hqi hqj)).mpr
    have hh := mul_le_mul hi' hj' hqj.le (show 0≤2*(Q:ℝ) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤2*L by positivity)
    exact hh'.trans_lt (by convert hS using 1; ring)
  have hd := GBLinnikMajorAnalyticCompactGeometry.disjoint_closed_of_gap (hsmall.trans_le hgap)
  exact hd.mono Ioc_subset_Icc_self Ioc_subset_Icc_self

lemma arc_containment {Q : ℕ} {L : ℝ} (hL : 0 ≤ L) (hS : 8*L*(Q:ℝ)^2 < 1)
    {i : (ℕ × ℕ) × Bool} (hi : i ∈ indices Q) :
    arc L i ⊆ Ioc (-L) (1-L) := by
  have hQ0 : 0 < Q := by
    obtain ⟨h,_,ha,_⟩ := mem_indices.mp hi
    omega
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hQ0
  have hb0 : (0 : ℝ) ≤ center i := by exact_mod_cast (center_bounds hi).1
  have hb1 : (center i : ℝ) < 1 := by exact_mod_cast (center_bounds hi).2
  have hden : ((center i).den : ℝ) ≤ 2*(Q:ℝ) := by exact_mod_cast center_den_le hi
  have hd : (0:ℝ) < (center i).den := by exact_mod_cast (center i).pos
  have hg := LinnikArcGeometry.rat_separation (r:=1) (s:=center i) (by exact_mod_cast hb1.ne.symm)
  have hg' : (1 : ℝ) / (center i).den ≤ 1 - (center i : ℝ) := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hb1.le)] using hg
  have hsmall : 2*L ≤ 1/((center i).den : ℝ) := by
    apply (le_div_iff₀ hd).mpr
    have h1 := mul_le_mul_of_nonneg_left hden (show 0≤2*L by positivity)
    have hp : (0:ℝ) ≤ 4*L*(Q:ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2*(Q:ℝ) by linarith) hp
    exact h1.trans (by nlinarith only [hh,hS])
  intro x hx
  change (center i : ℝ) - L < x ∧ x ≤ (center i : ℝ)+L at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2, hsmall.trans hg']⟩

lemma zero_and_half_in_indices {Q : ℕ} (hQ : 1 ≤ Q) :
    ((1,0),false) ∈ indices Q ∧ ((1,0),true) ∈ indices Q ∧
    center ((1,0),false) = 0 ∧ center ((1,0),true) = 1/2 := by
  constructor
  · exact mem_indices.mpr ⟨hQ, by decide, by decide, by decide⟩
  constructor
  · exact mem_indices.mpr ⟨hQ, by decide, by decide, by decide⟩
  exact ⟨by norm_num [center, base], by norm_num [center, twin, base]⟩

def major (Q : ℕ) (L : ℝ) : Set ℝ := ⋃ i ∈ indices Q, arc L i

lemma major_containment {Q : ℕ} {L : ℝ} (hL : 0 ≤ L) (hS : 8*L*(Q:ℝ)^2 < 1) :
    major Q L ⊆ Ioc (-L) (1-L) := by
  intro x hx
  simp only [major, mem_iUnion] at hx
  obtain ⟨i, hi, hx⟩ := hx
  exact arc_containment hL hS hi hx


lemma mem_indices_real {Q : ℝ} (hQ : 0 ≤ Q) {i : (ℕ × ℕ) × Bool} :
    i ∈ indices ⌊Q⌋₊ ↔
      (i.1.1 : ℝ) ≤ Q ∧ Odd i.1.1 ∧ i.1.2 < i.1.1 ∧ i.1.2.Coprime i.1.1 := by
  rw [mem_indices, Nat.le_floor_iff hQ]

lemma arcs_disjoint_of_real {Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hS : 8*L*Q^2 < 1) :
    (↑(indices ⌊Q⌋₊) : Set ((ℕ × ℕ) × Bool)).Pairwise
      (fun i j => Disjoint (arc L i) (arc L j)) := by
  apply arcs_disjoint hL
  apply lt_of_le_of_lt _ hS
  have hf : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ
  have hh : (⌊Q⌋₊ : ℝ)^2 ≤ Q^2 := pow_le_pow_left₀ (by positivity) hf 2
  exact mul_le_mul_of_nonneg_left hh (by positivity)

lemma major_containment_of_real {Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hS : 8*L*Q^2 < 1) :
    major ⌊Q⌋₊ L ⊆ Ioc (-L) (1-L) := by
  apply major_containment hL
  apply lt_of_le_of_lt _ hS
  have hf : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ
  have hh : (⌊Q⌋₊ : ℝ)^2 ≤ Q^2 := pow_le_pow_left₀ (by positivity) hf 2
  exact mul_le_mul_of_nonneg_left hh (by positivity)

noncomputable def rawCenter (i : (ℕ × ℕ) × Bool) : ℝ :=
  (base i.1 : ℝ) + if i.2 then 1/2 else 0

set_option maxHeartbeats 100000 in
lemma periodic_center {F : ℝ → ℝ} (hF : Function.Periodic F 1)
    (i : (ℕ × ℕ) × Bool) (β : ℝ) :
    F ((center i : ℝ) + β) = F (rawCenter i + β) := by
  unfold center rawCenter
  split
  · unfold twin
    split
    · simp [Rat.cast_add]
    · push_cast
      have he : ((base i.1 : ℝ) - 1/2 + β) + 1 = (base i.1 : ℝ) + 1/2 + β := by ring
      simpa only [he] using (hF ((base i.1 : ℝ) - 1/2 + β)).symm
  · rw [add_zero]

open MeasureTheory
set_option maxHeartbeats 100000 in
theorem major_integral {Q : ℕ} {L : ℝ} (hL : 0 ≤ L) (hS : 8*L*(Q:ℝ)^2 < 1)
    (F : ℝ → ℝ) (hF : Function.Periodic F 1)
    (hI : ∀ i ∈ indices Q, IntegrableOn F (arc L i)) :
    (∫ α in major Q L, F α) =
      ∑ i ∈ indices Q, ∫ β in -L..L, F (rawCenter i + β) := by
  exact GBLinnikMajorAnalyticCompactGeometry.major_arc_union_integral
    (indices Q) (fun i => (center i : ℝ)) hL (arcs_disjoint hL hS)
    F (fun i β => F (rawCenter i + β)) hI
    (fun i _ β _ => periodic_center hF i β)

end LinnikMajorIndex
#print axioms LinnikMajorIndex.major_integral
#print axioms LinnikMajorIndex.major_containment_of_real
