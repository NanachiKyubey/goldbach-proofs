import Mathlib

open Finset

private theorem factor_coprime_shift (a b : ℕ) : a.Coprime (2*a*b+1) := by
  rw [show 2*a*b+1 = 1+(2*b)*a by ring, Nat.coprime_add_mul_right_right]
  simp

private theorem reflected_root_iff (n p d : ℕ) (hp : p ≤ n) (hd : 0 < d) :
    let a := Nat.mod p d
    (a ∈ ((Finset.range d).filter (fun a => a.Coprime d ∧ (n+d-a).Coprime d)).filter
      (fun a => d ∣ 2*a*(n+d-a)+1)) ↔ d ∣ 2*p*(n-p)+1 := by
  let a := Nat.mod p d
  have ha : a < d := Nat.mod_lt p hd
  have hmod : Nat.ModEq d a p := Nat.mod_modEq p d
  have hnd : Nat.ModEq d (n+d) n := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right n d)).mpr
    simp
  have hr : Nat.ModEq d (n+d-a) (n-p) := Nat.ModEq.sub (by omega) hp hnd hmod
  have hprod : Nat.ModEq d (2*a*(n+d-a)+1) (2*p*(n-p)+1) :=
    (((Nat.ModEq.refl 2).mul hmod).mul hr).add (Nat.ModEq.refl 1)
  have he := hprod.dvd_iff (dvd_refl d)
  constructor
  · intro h
    exact he.mp (mem_filter.mp h).2
  · intro h
    have hdiv := he.mpr h
    have hleft : a.Coprime d := Nat.Coprime.of_dvd_right hdiv (factor_coprime_shift a (n+d-a))
    have hright : (n+d-a).Coprime (2*a*(n+d-a)+1) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using factor_coprime_shift (n+d-a) a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ha,hleft,Nat.Coprime.of_dvd_right hdiv hright⟩,hdiv⟩

theorem Conjectures.Cuts.Task88d8405010c5f71290475367 : (∀ (x1 : ℕ) (x2 x3 : Finset ℕ),   (∀ x4 ∈ x2, x4 ≤ x1) →     (∀ x5 ∈ x3, (0 : ℕ) < x5) →       ∀ (x6 : ℕ → ℝ),         have x7 : ℕ → ℕ → Finset ℕ := fun (x7 x8 : ℕ) => {x9 ∈ Finset.range x8 | x9.Coprime x8 ∧ (x7 + x8 - x9).Coprime x8};         have x8 : ℕ → ℕ → Finset ℕ := fun (x8 x9 : ℕ) => {x10 ∈ x7 x8 x9 | x9 ∣ (2 : ℕ) * x10 * (x8 + x9 - x10) + (1 : ℕ)};         ∑ x9 ∈ x3, x6 x9 * ∑ x10 ∈ x8 x1 x9, ↑{x11 ∈ x2 | x11.mod x9 = x10}.card = ∑ x9 ∈ x2, ∑ x10 ∈ x3 with x10 ∣ (2 : ℕ) * x9 * (x1 - x9) + (1 : ℕ), x6 x10) := by
  classical
  intro n B D hB hD w
  let U := fun d => (Finset.range d).filter (fun a => a.Coprime d ∧ (n+d-a).Coprime d)
  let V := fun d => (U d).filter (fun a => d ∣ 2*a*(n+d-a)+1)
  let Q := fun p => 2*p*(n-p)+1
  change (∑ d ∈ D, w d * ∑ a ∈ V d, ((B.filter (fun p => Nat.mod p d = a)).card : ℝ)) =
    ∑ p ∈ B, ∑ d ∈ D with d ∣ Q p, w d
  calc
    _ = ∑ d ∈ D, ∑ p ∈ B, if d ∣ Q p then w d else 0 := by
      apply sum_congr rfl
      intro d hd
      have split_count (a : ℕ) : ((B.filter (fun p => Nat.mod p d = a)).card : ℝ) =
          ∑ p ∈ B, if Nat.mod p d = a then (1:ℝ) else 0 := (sum_boole _ _).symm
      simp_rw [split_count]
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro p hp
      have hroot : Nat.mod p d ∈ V d ↔ d ∣ Q p := reflected_root_iff n p d (hB p hp) (hD d hd)
      rw [sum_ite_eq]
      by_cases divs : d ∣ Q p <;> simp [hroot, divs]
    _ = _ := by rw [sum_comm]; simp only [sum_filter]
