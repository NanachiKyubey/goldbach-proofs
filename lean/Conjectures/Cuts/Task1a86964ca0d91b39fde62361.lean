import Mathlib

namespace Conjectures.Cuts.Task1a86964ca0d91b39fde62361_aux

private lemma dvd_mod_sq (m p : ℕ) : p ∣ (m % p) ^ 2 + 1 ↔ p ∣ m ^ 2 + 1 := by
  have h : ((m % p) ^ 2 + 1) % p = (m ^ 2 + 1) % p :=
    (Nat.ModEq.pow 2 (Nat.mod_mod m p)).add (Nat.ModEq.refl 1)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h]

private lemma residue_swap {x1 p : ℕ} (hp : 2 ≤ p) (Q : ℕ → Prop) [DecidablePred Q] (f : ℕ → ℝ) :
    (∑ r ∈ (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1),
      ∑ m ∈ (Finset.Ioc x1 (2 * x1)).filter (fun m => m % p = r ∧ Q m), f m) =
    ∑ m ∈ (Finset.Ioc x1 (2 * x1)).filter (fun m => Q m ∧ p ∣ m ^ 2 + 1), f m := by
  have hmap : ∀ m ∈ (Finset.Ioc x1 (2 * x1)).filter (fun m => Q m ∧ p ∣ m ^ 2 + 1),
      m % p ∈ (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, _, hdvd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m (by omega)),
      (dvd_mod_sq m p).mpr hdvd⟩
  have hfib : ∀ r ∈ (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1),
      (Finset.Ioc x1 (2 * x1)).filter (fun m => m % p = r ∧ Q m) =
      ((Finset.Ioc x1 (2 * x1)).filter (fun m => Q m ∧ p ∣ m ^ 2 + 1)).filter
        (fun m => m % p = r) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hrdvd⟩
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmIoc, hmod, hQ⟩
      exact ⟨⟨hmIoc, hQ, (dvd_mod_sq m p).mp (hmod ▸ hrdvd)⟩, hmod⟩
    · rintro ⟨⟨hmIoc, hQ, _⟩, hmod⟩
      exact ⟨hmIoc, hmod, hQ⟩
  calc (∑ r ∈ (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1),
        ∑ m ∈ (Finset.Ioc x1 (2 * x1)).filter (fun m => m % p = r ∧ Q m), f m)
      = ∑ r ∈ (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1),
        ∑ m ∈ ((Finset.Ioc x1 (2 * x1)).filter (fun m => Q m ∧ p ∣ m ^ 2 + 1)).filter
          (fun m => m % p = r), f m := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hfib r hr]
    _ = ∑ m ∈ (Finset.Ioc x1 (2 * x1)).filter (fun m => Q m ∧ p ∣ m ^ 2 + 1), f m :=
        Finset.sum_fiberwise_of_maps_to hmap _

end Conjectures.Cuts.Task1a86964ca0d91b39fde62361_aux

theorem Conjectures.Cuts.Task1a86964ca0d91b39fde62361 :
∀ (x1 : ℕ),   Odd x1 →     ∀ (x3 : ℕ → ℕ → ℝ),       have x4 : Finset ℕ := Finset.Ioc x1 ((2 : ℕ) * x1);       have x5 : Finset ℕ := {x5 ∈ (((2 : ℕ) * x1) ^ (2 : ℕ) + (1 : ℕ)).primesLE | x1 < x5};       have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.range x6 | x6 ∣ x7 ^ (2 : ℕ) + (1 : ℕ)};       let x7 : ℕ → ℕ → Prop := fun (x7 x8 : ℕ) => x8 ^ (100000 : ℕ) ≤ x7 ^ (132301 : ℕ) ∧ x8 ^ (20 : ℕ) ≤ x7 ^ (23 : ℕ);       ∑ x8 ∈ x4, ∑ x9 ∈ (x8 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x1 < x9 ∧ x7 x8 x9, x3 x8 x9 = ∑ x8 ∈ x5, ∑ x9 ∈ x6 x8, ∑ x10 ∈ x4 with x10 % x8 = x9 ∧ x7 x10 x8, x3 x10 x8 := by
  intro x1 _ x3
  dsimp only
  have hR1 : (∑ p ∈ (((2 : ℕ) * x1) ^ (2 : ℕ) + (1 : ℕ)).primesLE with x1 < p,
      ∑ r ∈ Finset.range p with p ∣ r ^ (2 : ℕ) + (1 : ℕ),
      ∑ m ∈ Finset.Ioc x1 ((2 : ℕ) * x1) with
        m % p = r ∧ (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ)),
        x3 m p) =
    ∑ p ∈ (((2 : ℕ) * x1) ^ (2 : ℕ) + (1 : ℕ)).primesLE with x1 < p,
      ∑ m ∈ Finset.Ioc x1 ((2 : ℕ) * x1) with
        (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ)) ∧
          p ∣ m ^ (2 : ℕ) + (1 : ℕ),
        x3 m p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    exact Conjectures.Cuts.Task1a86964ca0d91b39fde62361_aux.residue_swap hprime.two_le _ _
  have hR2 : (∑ p ∈ (((2 : ℕ) * x1) ^ (2 : ℕ) + (1 : ℕ)).primesLE with x1 < p,
      ∑ m ∈ Finset.Ioc x1 ((2 : ℕ) * x1) with
        (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ)) ∧
          p ∣ m ^ (2 : ℕ) + (1 : ℕ),
        x3 m p) =
    ∑ m ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
      ∑ p ∈ (((2 : ℕ) * x1) ^ (2 : ℕ) + (1 : ℕ)).primesLE with
        x1 < p ∧ (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ)) ∧
          p ∣ m ^ (2 : ℕ) + (1 : ℕ), x3 m p :=
    Finset.sum_comm' (fun p m => by
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, hx1⟩, ⟨hm, hQ, hd⟩⟩
        exact ⟨⟨hp, hx1, hQ, hd⟩, hm⟩
      · rintro ⟨⟨hp, hx1, hQ, hd⟩, hm⟩
        exact ⟨⟨hp, hx1⟩, ⟨hm, hQ, hd⟩⟩)
  have hL : (∑ m ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
      ∑ p ∈ (m ^ (2 : ℕ) + (1 : ℕ)).primeFactors with
        x1 < p ∧ (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ)), x3 m p) =
    ∑ m ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
      ∑ p ∈ (((2 : ℕ) * x1) ^ (2 : ℕ) + (1 : ℕ)).primesLE with
        x1 < p ∧ (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ)) ∧
          p ∣ m ^ (2 : ℕ) + (1 : ℕ), x3 m p := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ 2 * x1 := (Finset.mem_Ioc.mp hm).2
    have hset : ((m ^ (2 : ℕ) + (1 : ℕ)).primeFactors).filter
        (fun p => x1 < p ∧ (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ))) =
        ((((2 : ℕ) * x1) ^ (2 : ℕ) + (1 : ℕ)).primesLE).filter
        (fun p => x1 < p ∧ (p ^ (100000 : ℕ) ≤ m ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ m ^ (23 : ℕ)) ∧
          p ∣ m ^ (2 : ℕ) + (1 : ℕ)) := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hpf, hx1, hP⟩
        rcases Nat.mem_primeFactors.mp hpf with ⟨hprime, hdvd, _⟩
        refine Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hprime⟩, hx1, hP, hdvd⟩
        calc p ≤ m ^ (2 : ℕ) + 1 := Nat.le_of_dvd (by omega) hdvd
          _ ≤ (2 * x1) ^ (2 : ℕ) + 1 :=
              Nat.add_le_add_right (Nat.pow_le_pow_left hmle 2) 1
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hple, hx1, hP, hdvd⟩
        rcases Nat.mem_primesLE.mp hple with ⟨_, hprime⟩
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd, by omega⟩, hx1, hP⟩
    rw [hset]
  exact hL.trans (hR1.trans hR2).symm
