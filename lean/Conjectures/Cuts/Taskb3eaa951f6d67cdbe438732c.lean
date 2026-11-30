import Mathlib
open Finset

private theorem same_target_class {a d n m : ℕ} (ha : a < d)
    (hn : d ∣ 2*a*(n+d-a)+1) (hm : d ∣ 2*a*(m+d-a)+1) : Nat.ModEq d n m := by
  let k := 2*a
  have unit : k.Coprime (k*(n+d-a)+1) := by
    rw [show k*(n+d-a)+1 = 1+(n+d-a)*k by ring, Nat.coprime_add_mul_right_right]
    simp
  have hcop : k.Coprime d := Nat.Coprime.of_dvd_right hn unit
  have h1 : Nat.ModEq d (k*(n+d-a)+1) (k*(m+d-a)+1) :=
    (Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm
  have hprod := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n := d) 1) h1
  have hr : Nat.ModEq d (n+d-a) (m+d-a) := Nat.ModEq.cancel_left_of_coprime hcop.symm hprod
  have hsum := hr.add (Nat.ModEq.refl (n := d) a)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at hsum
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n := d) d) hsum

theorem Conjectures.Cuts.Taskb3eaa951f6d67cdbe438732c : (∀ (x1 x2 : ℕ),   (0 : ℕ) < x2 →     x2 ≤ x1 →       have x5 : ℕ → ℕ → Finset ℕ := fun (x5 x6 : ℕ) => {x7 ∈ Finset.range x6 | x7.Coprime x6 ∧ (x5 + x6 - x7).Coprime x6};       have x6 : ℕ → ℕ → Finset ℕ := fun (x6 x7 : ℕ) => {x8 ∈ x5 x6 x7 | x7 ∣ (2 : ℕ) * x8 * (x6 + x7 - x8) + (1 : ℕ)};       ∑ x7 ∈ Finset.Ioc (x1 / (2 : ℕ)) x1, (x6 x7 x2).card ≤ (2 : ℕ) * x1) := by
  classical
  intro X d hd hdX
  let I := Finset.Ioc (X/2) X
  let U := fun n => (Finset.range d).filter (fun a => a.Coprime d ∧ (n+d-a).Coprime d)
  let V := fun n => (U n).filter (fun a => d ∣ 2*a*(n+d-a)+1)
  let fiber := fun a => I.filter (fun n => a ∈ V n)
  have hcard (a : ℕ) (ha : a ∈ range d) : (fiber a).card ≤ X/d+1 := by
    have hle : (fiber a).card ≤ (range (X/d+1)).card := by
      apply card_le_card_of_injOn (fun n => n/d)
      · intro n hn
        have hX := (mem_Ioc.mp (mem_filter.mp hn).1).2
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hX))
      · intro n hn m hm hdiv
        have hr := same_target_class (mem_range.mp ha)
          (mem_filter.mp (mem_filter.mp hn).2).2 (mem_filter.mp (mem_filter.mp hm).2).2
        have hmod : Nat.mod n d = Nat.mod m d := hr
        change n/d = m/d at hdiv
        calc
          n = Nat.mod n d + d*(n/d) := (Nat.mod_add_div n d).symm
          _ = Nat.mod m d + d*(m/d) := by rw [hmod,hdiv]
          _ = m := Nat.mod_add_div m d
    simpa using hle
  have by_residue (n : ℕ) : (V n).card = ∑ a ∈ range d, if a ∈ V n then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext a
    simp only [mem_filter]
    constructor
    · intro h
      exact ⟨(mem_filter.mp (mem_filter.mp h).1).1,h⟩
    · exact And.right
  change (∑ n ∈ I, (V n).card) ≤ 2*X
  calc
    _ = ∑ a ∈ range d, (fiber a).card := by
      simp_rw [by_residue]
      rw [sum_comm]
      simp [fiber, sum_boole]
    _ ≤ ∑ _a ∈ range d, (X/d+1) := sum_le_sum hcard
    _ = d*(X/d)+d := by simp [Nat.mul_add]
    _ ≤ _ := by have := Nat.mul_div_le X d; omega
