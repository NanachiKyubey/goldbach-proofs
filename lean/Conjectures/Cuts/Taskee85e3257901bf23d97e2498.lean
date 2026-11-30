import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve

open scoped BigOperators
open Finset

namespace Taskee85e325Aux

/-! ## Section 1: Arithmetic Large Sieve -/

noncomputable def Ex (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma Ex_int (m : ℤ) : Ex (m : ℝ) = 1 := by
  unfold Ex
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma Ex_conj (x : ℝ) : (starRingEnd ℂ) (Ex x) = Ex (-x) := by
  unfold Ex
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma Ex_period_nat (k q a : ℕ) (hq : 0 < q) :
    Ex ((k : ℝ) * ((Nat.mod a q : ℕ) : ℝ) / (q : ℝ)) =
      Ex ((k : ℝ) * (a : ℝ) / (q : ℝ)) := by
  have hdiv : a = q * (a / q) + Nat.mod a q := (Nat.div_add_mod a q).symm
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have heq : (k : ℝ) * (a : ℝ) / (q : ℝ) =
      (((k * (a / q) : ℕ) : ℤ) : ℝ) + (k : ℝ) * ((Nat.mod a q : ℕ) : ℝ) / (q : ℝ) := by
    have ha : (a : ℝ) = (q : ℝ) * ((a / q : ℕ) : ℝ) + ((Nat.mod a q : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [ha, Int.cast_natCast, Nat.cast_mul]
    field_simp [hq0]
  rw [heq, Ex_add, Ex_int, one_mul]

private lemma mod_mod_of_dvd_nat (a b c : ℕ) (h : b ∣ c) :
    Nat.mod (Nat.mod a c) b = Nat.mod a b := Nat.mod_mod_of_dvd a h

private lemma add_mul_mod_self_right_nat (a b c : ℕ) :
    Nat.mod (a + b * c) c = Nat.mod a c := Nat.add_mul_mod_self_right a b c

private lemma mul_add_mod_self_right_nat (a b c : ℕ) :
    Nat.mod (a * b + c) b = Nat.mod c b := Nat.mul_add_mod_self_right a b c

private lemma Ex_sum_mod (p : ℕ) (hp : 0 < p) (d : ℤ) :
    (∑ a ∈ Finset.range p, Ex ((d : ℝ) * (a : ℝ) / (p : ℝ))) =
      if (p : ℤ) ∣ d then (p : ℂ) else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  by_cases hd : (p : ℤ) ∣ d
  · rw [ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    have hterm : ∀ a ∈ Finset.range p, Ex (((p : ℤ) * m : ℤ) * (a : ℝ) / (p : ℝ)) = 1 := by
      intro a _
      have heq : (((p : ℤ) * m : ℤ) : ℝ) * (a : ℝ) / (p : ℝ) = ((m * (a : ℤ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hp0]
      rw [heq, Ex_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hd]
    set z : ℂ := Ex ((d : ℝ) / (p : ℝ)) with hz
    have hpow : ∀ a : ℕ, Ex ((d : ℝ) * (a : ℝ) / (p : ℝ)) = z ^ a := by
      intro a
      induction a with
      | zero => simp [Ex]
      | succ a ih =>
        rw [pow_succ, ← ih, hz, ← Ex_add]
        congr 1
        push_cast
        ring
    simp_rw [hpow]
    have hz1 : z ≠ 1 := by
      intro h1
      rw [hz, Ex, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hreal : (d : ℝ) / (p : ℝ) = (k : ℝ) := by
        have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
          apply mul_ne_zero
          · exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
          · exact Complex.I_ne_zero
        have hc : ((d : ℝ) / (p : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
            (k : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
          have : (((2 * Real.pi * ((d : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
              ((d : ℝ) / (p : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
            push_cast
            ring
          rw [← this, hk]
        have hc' := mul_right_cancel₀ hpi hc
        exact_mod_cast hc'
      have hdk : (d : ℝ) = (p : ℝ) * (k : ℝ) := by
        rw [← hreal]
        field_simp [hp0]
      have hdkz : d = (p : ℤ) * k := by exact_mod_cast hdk
      exact hd ⟨k, hdkz⟩
    have hzp : z ^ p = 1 := by
      rw [← hpow p]
      have heq : (d : ℝ) * (p : ℝ) / (p : ℝ) = (d : ℝ) := by field_simp [hp0]
      rw [heq, Ex_int]
    rw [geom_sum_eq hz1, hzp, sub_self, zero_div]

private lemma plancherel_mod_prime {p : ℕ} (hp : p.Prime) (I : Finset ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.range p, ‖∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2) =
      (p : ℝ) * ∑ r ∈ Finset.range p, ‖∑ n ∈ I.filter (fun n => Nat.mod n p = r), f n‖ ^ 2 := by
  classical
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hC : ((∑ a ∈ Finset.range p, ‖∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
      ((p : ℝ) * ∑ r ∈ Finset.range p, ‖∑ n ∈ I.filter (fun n => Nat.mod n p = r), f n‖ ^ 2 : ℝ) := by
    push_cast
    simp_rw [hnorm]
    have hlhs : (∑ a ∈ Finset.range p,
        (∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ)))) *
          (starRingEnd ℂ) (∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ))))) =
        ∑ n ∈ I, ∑ m ∈ I, f n * (starRingEnd ℂ) (f m) *
          ∑ a ∈ Finset.range p, Ex ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := by
      have hterm : ∀ a ∈ Finset.range p,
          (∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ)))) *
            (starRingEnd ℂ) (∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ)))) =
          ∑ n ∈ I, ∑ m ∈ I,
            f n * (starRingEnd ℂ) (f m) *
              Ex ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := by
        intro a _
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [map_mul, Ex_conj]
        have hE : Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ))) *
            Ex (-((m : ℝ) * ((a : ℝ) / (p : ℝ)))) =
            Ex ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := by
          rw [← Ex_add]
          congr 1
          push_cast
          ring
        calc f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ))) *
              ((starRingEnd ℂ) (f m) * Ex (-((m : ℝ) * ((a : ℝ) / (p : ℝ)))))
            = f n * (starRingEnd ℂ) (f m) *
              (Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ))) *
                Ex (-((m : ℝ) * ((a : ℝ) / (p : ℝ))))) := by ring
          _ = _ := by rw [hE]
      calc _ = ∑ a ∈ Finset.range p, ∑ n ∈ I, ∑ m ∈ I,
              f n * (starRingEnd ℂ) (f m) *
                Ex ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) :=
            Finset.sum_congr rfl hterm
        _ = ∑ n ∈ I, ∑ a ∈ Finset.range p, ∑ m ∈ I,
              f n * (starRingEnd ℂ) (f m) *
                Ex ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := Finset.sum_comm
        _ = ∑ n ∈ I, ∑ m ∈ I, ∑ a ∈ Finset.range p,
              f n * (starRingEnd ℂ) (f m) *
                Ex ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := by
            apply Finset.sum_congr rfl
            intro n _
            exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl
            intro n _
            apply Finset.sum_congr rfl
            intro m _
            rw [← Finset.mul_sum]
    rw [hlhs]
    simp_rw [Ex_sum_mod p hp.pos]
    have hdvd_iff : ∀ n m : ℕ, ((p : ℤ) ∣ (n : ℤ) - (m : ℤ)) ↔ Nat.mod n p = Nat.mod m p := by
      intro n m
      have hn : (n : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) + ((Nat.mod n p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod n p).symm
      have hm : (m : ℤ) = (p : ℤ) * ((m / p : ℕ) : ℤ) + ((Nat.mod m p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod m p).symm
      have hrn : Nat.mod n p < p := Nat.mod_lt n hp.pos
      have hrm : Nat.mod m p < p := Nat.mod_lt m hp.pos
      constructor
      · rintro ⟨k, hk⟩
        have hsub : ((Nat.mod n p : ℕ) : ℤ) - ((Nat.mod m p : ℕ) : ℤ) =
            (p : ℤ) * (k - ((n / p : ℕ) : ℤ) + ((m / p : ℕ) : ℤ)) := by linarith
        have hlt1 : -((p : ℤ)) < ((Nat.mod n p : ℕ) : ℤ) - ((Nat.mod m p : ℕ) : ℤ) := by omega
        have hlt2 : ((Nat.mod n p : ℕ) : ℤ) - ((Nat.mod m p : ℕ) : ℤ) < (p : ℤ) := by omega
        have h0 : k - ((n / p : ℕ) : ℤ) + ((m / p : ℕ) : ℤ) = 0 := by nlinarith
        rw [h0, mul_zero] at hsub
        omega
      · intro h
        refine ⟨((n / p : ℕ) : ℤ) - ((m / p : ℕ) : ℤ), ?_⟩
        linarith [congrArg (fun x : ℕ => (x : ℤ)) h]
    have hrhs : (p : ℂ) * ∑ r ∈ Finset.range p,
        (∑ n ∈ I.filter (fun n => Nat.mod n p = r), f n) *
          (starRingEnd ℂ) (∑ n ∈ I.filter (fun n => Nat.mod n p = r), f n) =
        ∑ n ∈ I, ∑ m ∈ I,
          if Nat.mod n p = Nat.mod m p then f n * (starRingEnd ℂ) (f m) * (p : ℂ) else 0 := by
      have hpart : ∀ n ∈ I, Nat.mod n p ∈ Finset.range p := fun n _ =>
        Finset.mem_range.mpr (Nat.mod_lt n hp.pos)
      calc (p : ℂ) * ∑ r ∈ Finset.range p,
            (∑ n ∈ I.filter (fun n => Nat.mod n p = r), f n) *
              (starRingEnd ℂ) (∑ n ∈ I.filter (fun n => Nat.mod n p = r), f n)
          = ∑ r ∈ Finset.range p, ∑ n ∈ I.filter (fun n => Nat.mod n p = r),
              ∑ m ∈ I.filter (fun m => Nat.mod m p = r),
                f n * (starRingEnd ℂ) (f m) * (p : ℂ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            rw [map_sum, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            ring
        _ = ∑ r ∈ Finset.range p, ∑ n ∈ I,
              if Nat.mod n p = r then
                ∑ m ∈ I, if Nat.mod m p = r then f n * (starRingEnd ℂ) (f m) * (p : ℂ) else 0
              else 0 := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro n _
            by_cases hnr : Nat.mod n p = r
            · simp [hnr, Finset.sum_filter]
            · simp [hnr]
        _ = ∑ n ∈ I, ∑ r ∈ Finset.range p,
              if Nat.mod n p = r then
                ∑ m ∈ I, if Nat.mod m p = r then f n * (starRingEnd ℂ) (f m) * (p : ℂ) else 0
              else 0 := Finset.sum_comm
        _ = ∑ n ∈ I, ∑ m ∈ I,
              if Nat.mod n p = Nat.mod m p then f n * (starRingEnd ℂ) (f m) * (p : ℂ) else 0 := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Finset.sum_ite_eq]
            rw [ite_eq_left (hpart n hn)]
            apply Finset.sum_congr rfl
            intro m _
            by_cases hnm : Nat.mod n p = Nat.mod m p
            · simp [hnm]
            · have hmn : Nat.mod m p ≠ Nat.mod n p := fun h => hnm h.symm
              simp [hnm, hmn]
    rw [hrhs]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    by_cases hnm : Nat.mod n p = Nat.mod m p
    · have hd : (p : ℤ) ∣ (n : ℤ) - (m : ℤ) := (hdvd_iff n m).mpr hnm
      simp [hnm, hd]
    · have hd : ¬ ((p : ℤ) ∣ (n : ℤ) - (m : ℤ)) := fun h => hnm ((hdvd_iff n m).mp h)
      simp [hnm, hd]
  exact_mod_cast hC

private lemma single_prime_sieve {M N p : ℕ} (hp : p.Prime)
    (avoid : Finset ℕ) (havoid_sub : avoid ⊆ Finset.range p) (havoid_lt : avoid.card < p)
    (f : ℕ → ℂ)
    (hvanish : ∀ n ∈ Finset.Ico M (M + N), Nat.mod n p ∈ avoid → f n = 0) :
    ((avoid.card : ℝ) / ((p : ℝ) - (avoid.card : ℝ))) *
      ‖∑ n ∈ Finset.Ico M (M + N), f n‖ ^ 2 ≤
      ∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
        ‖∑ n ∈ Finset.Ico M (M + N), f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2 := by
  classical
  let I := Finset.Ico M (M + N)
  let S (a : ℕ) : ℂ := ∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / (p : ℝ)))
  let Z (r : ℕ) : ℂ := ∑ n ∈ I.filter (fun n => Nat.mod n p = r), f n
  have hS0 : S 0 = ∑ n ∈ I, f n := by
    simp [S, Ex]
  have hplanch : (∑ a ∈ Finset.range p, ‖S a‖ ^ 2) =
      (p : ℝ) * ∑ r ∈ Finset.range p, ‖Z r‖ ^ 2 :=
    plancherel_mod_prime hp I f
  have hcop : (Finset.range p).filter (fun a => Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hcp⟩
      refine ⟨?_, ha⟩
      intro h0
      subst h0
      rw [Nat.coprime_zero_left] at hcp
      exact hp.ne_one hcp
    · rintro ⟨ha0, ha⟩
      exact ⟨ha, (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) ha)).symm⟩
  have hsplit_a : (∑ a ∈ Finset.range p, ‖S a‖ ^ 2) =
      ‖S 0‖ ^ 2 + ∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p), ‖S a‖ ^ 2 := by
    rw [hcop]
    exact (Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)).symm
  let T := Finset.range p \ avoid
  have hTcard : T.card = p - avoid.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr havoid_sub, Finset.card_range]
  have hZzero : ∀ r ∈ avoid, Z r = 0 := by
    intro r hr
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hnI, hnr⟩ := Finset.mem_filter.mp hn
    exact hvanish n hnI (hnr.symm ▸ hr)
  have hsumZ : S 0 = ∑ r ∈ T, Z r := by
    rw [hS0]
    have hpart : ∑ n ∈ I, f n = ∑ r ∈ Finset.range p, Z r := by
      have hmap : ∀ n ∈ I, Nat.mod n p ∈ Finset.range p := fun n _ =>
        Finset.mem_range.mpr (Nat.mod_lt n hp.pos)
      exact (Finset.sum_fiberwise_of_maps_to hmap f).symm
    rw [hpart]
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro r hr hrT
    have hrav : r ∈ avoid := by
      by_contra h
      exact hrT (Finset.mem_sdiff.mpr ⟨hr, h⟩)
    exact hZzero r hrav
  have hsumZsq : ∑ r ∈ T, ‖Z r‖ ^ 2 = ∑ r ∈ Finset.range p, ‖Z r‖ ^ 2 := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro r hr hrT
    have hrav : r ∈ avoid := by
      by_contra h
      exact hrT (Finset.mem_sdiff.mpr ⟨hr, h⟩)
    simp [hZzero r hrav]
  have hcs : ‖S 0‖ ^ 2 ≤ (T.card : ℝ) * ∑ r ∈ T, ‖Z r‖ ^ 2 := by
    rw [hsumZ]
    have h1 : ‖∑ r ∈ T, Z r‖ ≤ ∑ r ∈ T, ‖Z r‖ := norm_sum_le _ _
    have h2 : ‖∑ r ∈ T, Z r‖ ^ 2 ≤ (∑ r ∈ T, ‖Z r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ r ∈ T, ‖Z r‖) ^ 2 ≤ (T.card : ℝ) * ∑ r ∈ T, ‖Z r‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    exact h2.trans h3
  have hTpos : (0 : ℝ) < (p : ℝ) - (avoid.card : ℝ) := by
    have : (avoid.card : ℝ) < (p : ℝ) := by exact_mod_cast havoid_lt
    linarith
  have hTcast : (T.card : ℝ) = (p : ℝ) - (avoid.card : ℝ) := by
    rw [hTcard, Nat.cast_sub havoid_lt.le]
  rw [hTcast, hsumZsq] at hcs
  have hdiv : ‖S 0‖ ^ 2 / ((p : ℝ) - (avoid.card : ℝ)) ≤ ∑ r ∈ Finset.range p, ‖Z r‖ ^ 2 :=
    (div_le_iff₀' hTpos).mpr hcs
  have hmul : (p : ℝ) * (‖S 0‖ ^ 2 / ((p : ℝ) - (avoid.card : ℝ))) ≤
      (p : ℝ) * ∑ r ∈ Finset.range p, ‖Z r‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg p)
  rw [← hplanch, hsplit_a] at hmul
  have halg : ((avoid.card : ℝ) / ((p : ℝ) - (avoid.card : ℝ))) * ‖S 0‖ ^ 2 =
      (p : ℝ) * (‖S 0‖ ^ 2 / ((p : ℝ) - (avoid.card : ℝ))) - ‖S 0‖ ^ 2 := by
    field_simp [hTpos.ne']
    ring
  rw [← hS0, halg]
  linarith

private lemma crt_coprime_bij {p m : ℕ} (hp : p.Prime) (hmpos : 0 < m) (hcop_pm : Nat.Coprime p m) :
    let Rp := (Finset.range p).filter (fun a => Nat.Coprime a p)
    let Rm := (Finset.range m).filter (fun a => Nat.Coprime a m)
    let Rpm := (Finset.range (p * m)).filter (fun a => Nat.Coprime a (p * m))
    let phi : ℕ × ℕ → ℕ := fun x => Nat.mod (x.1 * m + x.2 * p) (p * m)
    Set.InjOn phi ((Rp ×ˢ Rm : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧ (Rp ×ˢ Rm).image phi = Rpm := by
  classical
  intro Rp Rm Rpm phi
  have hmaps : ∀ x ∈ Rp ×ˢ Rm, phi x ∈ Rpm := by
    rintro ⟨a1, a2⟩ hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    obtain ⟨_, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hc2⟩ := Finset.mem_filter.mp h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (mul_pos hp.pos hmpos)), ?_⟩
    rw [Nat.coprime_mul_iff_right]
    have hcp1 : Nat.Coprime (Nat.mod (a1 * m + a2 * p) (p * m)) p := by
      have h2 : Nat.Coprime (a1 * m) p := hc1.mul_left hcop_pm.symm
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at h2 ⊢
      change (Nat.mod (Nat.mod (a1 * m + a2 * p) (p * m)) p).gcd p = 1
      rw [mod_mod_of_dvd_nat _ _ _ (dvd_mul_right p m), add_mul_mod_self_right_nat]
      exact h2
    have hcp2 : Nat.Coprime (Nat.mod (a1 * m + a2 * p) (p * m)) m := by
      have h2 : Nat.Coprime (a2 * p) m := hc2.mul_left hcop_pm
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at h2 ⊢
      change (Nat.mod (Nat.mod (a1 * m + a2 * p) (p * m)) m).gcd m = 1
      rw [mod_mod_of_dvd_nat _ _ _ (dvd_mul_left m p), mul_add_mod_self_right_nat]
      exact h2
    exact ⟨hcp1, hcp2⟩
  have hinj : Set.InjOn phi ((Rp ×ˢ Rm : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a1, a2⟩ hx ⟨b1, b2⟩ hy heq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    have ha1 : a1 < p := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have ha2 : a2 < m := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    have hb1 : b1 < p := Finset.mem_range.mp (Finset.mem_filter.mp h3).1
    have hb2 : b2 < m := Finset.mem_range.mp (Finset.mem_filter.mp h4).1
    have hm1 : Nat.ModEq p (a1 * m) (b1 * m) := by
      have h := congrArg (fun z => Nat.mod z p) heq
      dsimp [phi] at h
      rw [mod_mod_of_dvd_nat _ _ _ (dvd_mul_right p m),
        mod_mod_of_dvd_nat _ _ _ (dvd_mul_right p m)] at h
      rw [add_mul_mod_self_right_nat, add_mul_mod_self_right_nat] at h
      exact h
    have hm2 : Nat.ModEq m (a2 * p) (b2 * p) := by
      have h := congrArg (fun z => Nat.mod z m) heq
      dsimp [phi] at h
      rw [mod_mod_of_dvd_nat _ _ _ (dvd_mul_left m p),
        mod_mod_of_dvd_nat _ _ _ (dvd_mul_left m p)] at h
      rw [mul_add_mod_self_right_nat, mul_add_mod_self_right_nat] at h
      exact h
    have he1 : a1 = b1 := by
      have h := Nat.ModEq.cancel_right_of_coprime hcop_pm hm1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h
    have he2 : a2 = b2 := by
      have h := Nat.ModEq.cancel_right_of_coprime hcop_pm.symm hm2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h
    exact Prod.ext he1 he2
  have hcard_eq : (Rp ×ˢ Rm).card = Rpm.card := by
    rw [Finset.card_product]
    have htot : ∀ t : ℕ, ((Finset.range t).filter (fun a => Nat.Coprime a t)).card = t.totient := by
      intro t
      rw [Nat.totient_eq_card_coprime]
      congr 1
      apply Finset.filter_congr
      intro a _
      exact Nat.coprime_comm
    rw [htot p, htot m, htot (p * m), Nat.totient_mul hcop_pm]
  have himg : (Rp ×ˢ Rm).image phi = Rpm :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
      (by rw [Finset.card_image_of_injOn hinj, hcard_eq])
  exact ⟨hinj, himg⟩

private lemma crt_sum_eq {p m : ℕ} (hp : p.Prime) (hmpos : 0 < m) (hcop_pm : Nat.Coprime p m)
    (I : Finset ℕ) (f : ℕ → ℂ) :
    ∑ a ∈ (Finset.range (p * m)).filter (fun a => Nat.Coprime a (p * m)),
      ‖∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / ((p * m : ℕ) : ℝ)))‖ ^ 2 =
    ∑ a2 ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
      ∑ a1 ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
        ‖∑ n ∈ I, (f n * Ex ((n : ℝ) * ((a2 : ℝ) / (m : ℝ)))) *
          Ex ((n : ℝ) * ((a1 : ℝ) / (p : ℝ)))‖ ^ 2 := by
  classical
  obtain ⟨hinj, himg⟩ := crt_coprime_bij hp hmpos hcop_pm
  let G : ℕ → ℝ := fun a => ‖∑ n ∈ I, f n * Ex ((n : ℝ) * ((a : ℝ) / ((p * m : ℕ) : ℝ)))‖ ^ 2
  have h1 : ∑ a ∈ (Finset.range (p * m)).filter (fun a => Nat.Coprime a (p * m)), G a =
      ∑ x ∈ ((Finset.range p).filter (fun a => Nat.Coprime a p)) ×ˢ
            ((Finset.range m).filter (fun a => Nat.Coprime a m)),
        G (Nat.mod (x.1 * m + x.2 * p) (p * m)) := by
    rw [← himg, Finset.sum_image hinj]
  have h2 : ∑ x ∈ ((Finset.range p).filter (fun a => Nat.Coprime a p)) ×ˢ
            ((Finset.range m).filter (fun a => Nat.Coprime a m)),
        G (Nat.mod (x.1 * m + x.2 * p) (p * m)) =
      ∑ a2 ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
        ∑ a1 ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
          G (Nat.mod (a1 * m + a2 * p) (p * m)) :=
    Finset.sum_product_right _ _ _
  change ∑ a ∈ (Finset.range (p * m)).filter (fun a => Nat.Coprime a (p * m)), G a = _
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro a2 _
  apply Finset.sum_congr rfl
  intro a1 _
  dsimp only [G]
  have hsum : (∑ n ∈ I, f n * Ex ((n : ℝ) * (((Nat.mod (a1 * m + a2 * p) (p * m) : ℕ) : ℝ) / ((p * m : ℕ) : ℝ)))) =
      ∑ n ∈ I, (f n * Ex ((n : ℝ) * ((a2 : ℝ) / (m : ℝ)))) *
        Ex ((n : ℝ) * ((a1 : ℝ) / (p : ℝ))) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_assoc, ← Ex_add]
    congr 1
    have hper := Ex_period_nat n (p * m) (a1 * m + a2 * p) (mul_pos hp.pos hmpos)
    rw [← mul_div_assoc, hper]
    congr 1
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
    push_cast
    field_simp [hp0, hm0]
    ring
  rw [hsum]

private lemma squarefree_sieve_lower {M N : ℕ}
    (avoid : ℕ → Finset ℕ)
    (havoid_sub : ∀ p, p.Prime → avoid p ⊆ Finset.range p)
    (q : ℕ) (hqpos : 0 < q) (hsq : Squarefree q)
    (havoid_lt : ∀ p ∈ q.primeFactors, (avoid p).card < p)
    (f : ℕ → ℂ)
    (hvanish : ∀ p ∈ q.primeFactors, ∀ n ∈ Finset.Ico M (M + N), Nat.mod n p ∈ avoid p → f n = 0) :
    (∏ p ∈ q.primeFactors, ((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
      ‖∑ n ∈ Finset.Ico M (M + N), f n‖ ^ 2 ≤
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ Finset.Ico M (M + N), f n * Ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
  classical
  induction hcard : q.primeFactors.card generalizing q f with
  | zero =>
    have hq1 : q = 1 := by
      have hpf : q.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      rw [hpf, Finset.prod_empty] at hprod
      exact hprod.symm
    subst hq1
    simp [Ex]
  | succ k ih =>
    have hne : q.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨m, rfl⟩ := hpdvd
    have hmpos : 0 < m := Nat.pos_of_mul_pos_left hqpos
    have hmsq : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m p)
    have hnotdvd : ¬ p ∣ m := by
      intro hpm
      have hpp : p * p ∣ p * m := mul_dvd_mul_left p hpm
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
    have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotdvd
    have hpf_eq : (p * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hmpos.ne', hp.primeFactors]
      ext x
      simp
    have hp_not_m : p ∉ m.primeFactors := by
      intro h
      exact hnotdvd (Nat.dvd_of_mem_primeFactors h)
    have hmcard : m.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_m] at hcard
      omega
    have hprod_eq : (∏ r ∈ (p * m).primeFactors, ((avoid r).card : ℝ) / ((r : ℝ) - ((avoid r).card : ℝ))) =
        (((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
          ∏ r ∈ m.primeFactors, ((avoid r).card : ℝ) / ((r : ℝ) - ((avoid r).card : ℝ)) := by
      rw [hpf_eq, Finset.prod_insert hp_not_m]
    let Rp := (Finset.range p).filter (fun a => Nat.Coprime a p)
    let Rm := (Finset.range m).filter (fun a => Nat.Coprime a m)
    let I := Finset.Ico M (M + N)
    rw [crt_sum_eq hp hmpos hcop_pm I f]
    have hstep1 : ∀ a2 ∈ Rm,
        (((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
          ‖∑ n ∈ I, f n * Ex ((n : ℝ) * ((a2 : ℝ) / (m : ℝ)))‖ ^ 2 ≤
        ∑ a1 ∈ Rp,
          ‖∑ n ∈ I, (f n * Ex ((n : ℝ) * ((a2 : ℝ) / (m : ℝ)))) *
            Ex ((n : ℝ) * ((a1 : ℝ) / (p : ℝ)))‖ ^ 2 := by
      intro a2 _
      apply single_prime_sieve hp (avoid p) (havoid_sub p hp) (havoid_lt p hp_mem)
      intro n hn hav
      rw [hvanish p hp_mem n hn hav, zero_mul]
    have hsum1 : (((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
        ∑ a2 ∈ Rm, ‖∑ n ∈ I, f n * Ex ((n : ℝ) * ((a2 : ℝ) / (m : ℝ)))‖ ^ 2 ≤
        ∑ a2 ∈ Rm, ∑ a1 ∈ Rp,
          ‖∑ n ∈ I, (f n * Ex ((n : ℝ) * ((a2 : ℝ) / (m : ℝ)))) *
            Ex ((n : ℝ) * ((a1 : ℝ) / (p : ℝ)))‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hstep1
    have hih := ih m hmpos hmsq
      (fun r hr => havoid_lt r (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hr))
      f (fun r hr => hvanish r (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hr)) hmcard
    have hfac_nn : (0 : ℝ) ≤ ((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ)) := by
      have hlt : (avoid p).card < p := havoid_lt p hp_mem
      have hsub : (0 : ℝ) < (p : ℝ) - ((avoid p).card : ℝ) := by
        have : ((avoid p).card : ℝ) < (p : ℝ) := by exact_mod_cast hlt
        linarith
      exact div_nonneg (Nat.cast_nonneg _) hsub.le
    rw [hprod_eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hih hfac_nn).trans hsum1

private lemma large_sieve_sifted_card {X Q : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Ico X (2 * X))
    (avoid : ℕ → Finset ℕ)
    (havoid_sub : ∀ p, p.Prime → avoid p ⊆ Finset.range p)
    (hvanish : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ A, Nat.mod n p ∉ avoid p)
    (G : Finset ℕ)
    (hG : ∀ q ∈ G, q ∈ Finset.Icc 1 Q ∧ Squarefree q ∧ ∀ p ∈ q.primeFactors, (avoid p).card < p) :
    (∑ q ∈ G, ∏ p ∈ q.primeFactors, ((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
      (A.card : ℝ) ≤ Real.pi * (X : ℝ) + (Q : ℝ) ^ 2 := by
  classical
  by_cases hA0 : A.card = 0
  · simp [hA0]
    positivity
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
  let c : ℕ → ℂ := fun n => if n ∈ A then 1 else 0
  have hIco : Finset.Ico X (X + X) = Finset.Ico X (2 * X) := by
    rw [two_mul]
  have hS0 : ∑ n ∈ Finset.Ico X (X + X), c n = (A.card : ℂ) := by
    rw [hIco]
    simp only [c, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hS0norm : ‖∑ n ∈ Finset.Ico X (X + X), c n‖ ^ 2 = (A.card : ℝ) ^ 2 := by
    rw [hS0, Complex.norm_natCast]
  have hL2 : ∑ n ∈ Finset.Ico X (X + X), ‖c n‖ ^ 2 = (A.card : ℝ) := by
    rw [hIco]
    have hterm : ∀ n ∈ Finset.Ico X (2 * X), ‖c n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 := by
      intro n _
      dsimp [c]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hA, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hls := Conjectures.Goldbach.AnalyticLargeSieve X X Q c
  dsimp only at hls
  rw [hL2] at hls
  have hlower : (∑ q ∈ G, ∏ p ∈ q.primeFactors, ((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
      (A.card : ℝ) ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ Finset.Ico X (X + X), c n * Ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
    rw [Finset.sum_mul]
    calc ∑ q ∈ G, (∏ p ∈ q.primeFactors, ((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
          (A.card : ℝ) ^ 2
        ≤ ∑ q ∈ G, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ‖∑ n ∈ Finset.Ico X (X + X), c n * Ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro q hq
          obtain ⟨hqI, hsq, hlt⟩ := hG q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
          have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqI).2
          rw [← hS0norm]
          apply squarefree_sieve_lower avoid havoid_sub q (by omega) hsq hlt c
          intro p hp n _ hnav
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hpq : p ≤ Q := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hqQ
          dsimp [c]
          rw [ite_eq_right]
          intro hnA
          exact hvanish p hpp hpq n hnA hnav
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ‖∑ n ∈ Finset.Ico X (X + X), c n * Ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (hG q hq).1)
          intro q _ _
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomb : (∑ q ∈ G, ∏ p ∈ q.primeFactors, ((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) *
      (A.card : ℝ) ^ 2 ≤ (Real.pi * (X : ℝ) + (Q : ℝ) ^ 2) * (A.card : ℝ) := by
    refine hlower.trans ?_
    simpa only [Ex] using hls
  nlinarith only [hcomb, hApos]

/-! ## Section 2: Finite Bernoulli Factorization and k-Tuple Sieve Bound -/

private lemma real_one_le_prod {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, (1 : ℝ) ≤ f x) : (1 : ℝ) ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma real_prod_le_prod {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ s, (0 : ℝ) ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hga := hfg a (Finset.mem_insert_self a t)
    have hft : (0 : ℝ) ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hgt := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hga hgt hft (hfa.trans hga)

private lemma real_prod_le_prod_of_subset_of_one_le {α : Type*} {s t : Finset α} {f : α → ℝ}
    (hst : s ⊆ t) (hf0 : ∀ x ∈ s, (0 : ℝ) ≤ f x) (hf1 : ∀ x ∈ t, x ∉ s → (1 : ℝ) ≤ f x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ t, f x := by
  classical
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℝ) ≤ ∏ x ∈ t \ s, f x :=
    real_one_le_prod (fun x hx => hf1 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
  have h0 : (0 : ℝ) ≤ ∏ x ∈ s, f x := Finset.prod_nonneg hf0
  nlinarith

private lemma harmonic_ge_log (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
  have hstep : ∀ n ∈ Finset.Icc 1 M, Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
      (Real.log_div (by linarith) hn0.ne').symm
    rw [hdiv]
    have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hn0)
    have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by field_simp [hn0.ne']; ring
    linarith
  have htel_aux : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Icc 1 m, (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) = Real.log ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih hm1]
        push_cast
        ring
  have htel := htel_aux M hM
  have h1 : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hM) (by linarith)
  exact h1.trans (htel ▸ Finset.sum_le_sum hstep)

private lemma bernoulli_inv_pow (k p : ℕ) (hk : 1 ≤ k) (hpk : k < p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ k - 1 ≤ (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp_sub1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_subk : (0 : ℝ) < (p : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (p : ℝ) := by exact_mod_cast hpk
    linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hbern : 1 - (k : ℝ) / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ k := by
    have hx : (-2 : ℝ) ≤ -(1 / (p : ℝ)) := by
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1.le hp0.le
      linarith
    have h := one_add_mul_le_pow hx k
    have h1 : 1 + (k : ℝ) * -(1 / (p : ℝ)) = 1 - (k : ℝ) / (p : ℝ) := by ring
    have h2 : 1 + -(1 / (p : ℝ)) = 1 - 1 / (p : ℝ) := by ring
    rw [h1, h2] at h
    exact h
  have hlhs : ((p : ℝ) - (k : ℝ)) / (p : ℝ) = 1 - (k : ℝ) / (p : ℝ) := by field_simp [hp0.ne']
  have hrhs : (((p : ℝ) - 1) / (p : ℝ)) ^ k = (1 - 1 / (p : ℝ)) ^ k := by
    congr 1; field_simp [hp0.ne']
  have hmain : ((p : ℝ) / ((p : ℝ) - 1)) ^ k ≤ (p : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hp_sub1 k) hp_subk]
    have hstep : ((p : ℝ) - (k : ℝ)) / (p : ℝ) ≤ (((p : ℝ) - 1) / (p : ℝ)) ^ k := by
      rw [hlhs, hrhs]; exact hbern
    rw [div_pow, div_le_div_iff₀ hp0 (pow_pos hp0 k)] at hstep
    nlinarith [hp0]
  have heq : (p : ℝ) / ((p : ℝ) - (k : ℝ)) - 1 = (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    field_simp [hp_subk.ne']; ring
  linarith

private lemma geom_inv_le (p M : ℕ) (hp : 2 ≤ p) :
    (∑ e ∈ Finset.range (M + 1), ((p : ℝ) ^ e)⁻¹) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hr_ne : (p : ℝ)⁻¹ ≠ 1 := hr_lt.ne
  have hsum : (∑ e ∈ Finset.range (M + 1), ((p : ℝ) ^ e)⁻¹) =
      ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e := by
    apply Finset.sum_congr rfl
    intro e _
    rw [inv_pow]
  rw [hsum, geom_sum_eq hr_ne]
  have hpos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by linarith
  have hdiv : ((p : ℝ)⁻¹ ^ (M + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - (p : ℝ)⁻¹ ^ (M + 1)) / (1 - (p : ℝ)⁻¹) := by
    rw [← neg_sub 1 ((p : ℝ)⁻¹ ^ (M + 1)), ← neg_sub 1 (p : ℝ)⁻¹, neg_div_neg_eq]
  have hle : (1 - (p : ℝ)⁻¹ ^ (M + 1)) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hp0.le) (M + 1)]) hpos.le
  have heq : (1 : ℝ) / (1 - (p : ℝ)⁻¹) = (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : 1 - (p : ℝ)⁻¹ ≠ 0 := hpos.ne'
    rw [div_eq_div_iff h2 h1]
    field_simp [hp0.ne']
  linarith

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have hap : a.Prime := hs a (Finset.mem_insert_self a t)
    have htp : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpp := htp p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes hap hpp).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hap.squarefree, ih htp⟩

private lemma sieve_denom_lower {k M Q : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hMQ : M ^ k ≤ Q)
    (Pbad : Finset ℕ) (hPbad_prime : ∀ p ∈ Pbad, p.Prime)
    (hPbad_small : ∀ p, p.Prime → p ≤ k → p ∈ Pbad) :
    let G := (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, p ∉ Pbad)
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) ^ k ≤
      (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) *
        ∑ q ∈ G, ∏ p ∈ q.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  classical
  intro G
  let T : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 M)
  have hTsum : (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) ^ k =
      ∑ v ∈ T, ∏ i : Fin k, (1 : ℝ) / (v i : ℝ) := by
    have h1 : (∏ _ : Fin k, ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) =
        ∑ v ∈ T, ∏ i : Fin k, (1 : ℝ) / (v i : ℝ) := by
      rw [Finset.prod_univ_sum]
    simpa [Finset.prod_const, Fintype.card_fin] using h1
  let radG (v : Fin k → ℕ) : Finset ℕ := (∏ i : Fin k, v i).primeFactors \ Pbad
  let qOf (v : Fin k → ℕ) : ℕ := ∏ p ∈ radG v, p
  have hqOf_mem : ∀ v ∈ T, qOf v ∈ G := by
    intro v hv
    have hv_mem : ∀ i : Fin k, 1 ≤ v i ∧ v i ≤ M := fun i =>
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)
    have hNpos : 0 < ∏ i : Fin k, v i :=
      Finset.prod_pos fun i _ => by have := (hv_mem i).1; omega
    have hNle : (∏ i : Fin k, v i) ≤ M ^ k := by
      calc (∏ i : Fin k, v i) ≤ ∏ _ : Fin k, M :=
            Finset.prod_le_prod fun i _ => (hv_mem i).2
        _ = M ^ k := by simp
    have hrad_prime : ∀ p ∈ radG v, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hq_pos : 1 ≤ qOf v := by
      have : 0 < qOf v := Finset.prod_pos fun p hp => (hrad_prime p hp).pos
      omega
    have hq_dvd : qOf v ∣ ∏ i : Fin k, v i := by
      have h1 : qOf v ∣ ∏ p ∈ (∏ i : Fin k, v i).primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
      exact h1.trans (Nat.prod_primeFactors_dvd _)
    have hq_le : qOf v ≤ Q := (Nat.le_of_dvd hNpos hq_dvd).trans (hNle.trans hMQ)
    have hq_sq : Squarefree (qOf v) := squarefree_prod_primes (radG v) hrad_prime
    have hq_pf : (qOf v).primeFactors = radG v := Nat.primeFactors_prod hrad_prime
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hq_sq, ?_⟩
    rw [hq_pf]
    intro p hp
    exact (Finset.mem_sdiff.mp hp).2
  rw [hTsum, ← Finset.sum_fiberwise_of_maps_to hqOf_mem]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hqI, hqsq, hqnotbad⟩ := Finset.mem_filter.mp hq
  let Fq := T.filter (fun v => qOf v = q)
  let B := Pbad.filter (fun p => p ≤ M)
  let gq := q.primeFactors
  have hdisj : Disjoint B gq := by
    rw [Finset.disjoint_left]
    intro p hpB hpg
    exact hqnotbad p hpg (Finset.mem_filter.mp hpB).1
  let U := B ∪ gq
  let dom (p : ℕ) : Finset (Fin k → ℕ) :=
    if p ∈ gq then (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))).erase (fun _ => 0)
    else Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))
  let D : Finset ((p : U) → (Fin k → ℕ)) := Fintype.piFinset (fun p : U => dom p.1)
  let enc (v : Fin k → ℕ) : (p : U) → (Fin k → ℕ) := fun p i => (v i).factorization p.1
  have hv_pf_sub : ∀ v ∈ Fq, ∀ i : Fin k, (v i).primeFactors ⊆ U := by
    intro v hv i p hp
    obtain ⟨hvT, hqv⟩ := Finset.mem_filter.mp hv
    have hv_mem : ∀ j : Fin k, 1 ≤ v j ∧ v j ≤ M := fun j =>
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hvT j)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ v i := Nat.dvd_of_mem_primeFactors hp
    have hpM : p ≤ M := (Nat.le_of_dvd (by have := (hv_mem i).1; omega) hpdvd).trans (hv_mem i).2
    by_cases hpb : p ∈ Pbad
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpb, hpM⟩)
    · apply Finset.mem_union_right
      have hNpos : ∏ j : Fin k, v j ≠ 0 :=
        (Finset.prod_pos fun j _ => by have := (hv_mem j).1; omega).ne'
      have hpN : p ∈ (∏ j : Fin k, v j).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, hpdvd.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)), hNpos⟩
      have hprad : p ∈ radG v := Finset.mem_sdiff.mpr ⟨hpN, hpb⟩
      have hrad_prime : ∀ r ∈ radG v, r.Prime := fun r hr =>
        Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
      have hqpf : q.primeFactors = radG v := by
        rw [← hqv]
        exact Nat.primeFactors_prod hrad_prime
      dsimp [gq]
      rwa [hqpf]
  have henc_mem : ∀ v ∈ Fq, enc v ∈ D := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro ⟨p, hpU⟩
    obtain ⟨hvT, hqv⟩ := Finset.mem_filter.mp hv
    have hv_mem : ∀ j : Fin k, 1 ≤ v j ∧ v j ≤ M := fun j =>
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hvT j)
    have hrange : (fun i : Fin k => (v i).factorization p) ∈
        Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) := by
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_range.mpr
      have hle : (v i).factorization p ≤ v i := by
        by_cases hpp : p.Prime
        · have h1 : p ^ ((v i).factorization p) ∣ v i := Nat.ordProj_dvd (v i) p
          have h2 : p ^ ((v i).factorization p) ≤ v i :=
            Nat.le_of_dvd (by have := (hv_mem i).1; omega) h1
          have h3 : (v i).factorization p < p ^ ((v i).factorization p) :=
            Nat.lt_pow_self hpp.one_lt
          omega
        · rw [Nat.factorization_eq_zero_of_not_prime (v i) hpp]
          exact Nat.zero_le _
      have := (hv_mem i).2
      omega
    dsimp [dom, enc]
    by_cases hpg : p ∈ gq
    · rw [ite_eq_left hpg]
      refine Finset.mem_erase.mpr ⟨?_, hrange⟩
      intro hzero
      have hrad_prime : ∀ r ∈ radG v, r.Prime := fun r hr =>
        Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
      have hqpf : q.primeFactors = radG v := by
        rw [← hqv]
        exact Nat.primeFactors_prod hrad_prime
      have hprad : p ∈ radG v := hqpf ▸ hpg
      have hpN : p ∈ (∏ j : Fin k, v j).primeFactors := (Finset.mem_sdiff.mp hprad).1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpN
      have hpdvdN : p ∣ ∏ j : Fin k, v j := Nat.dvd_of_mem_primeFactors hpN
      obtain ⟨i, _, hpdvdi⟩ := hpp.prime.exists_mem_finset_dvd hpdvdN
      have hne0 : (v i).factorization p ≠ 0 := by
        have hmem : p ∈ (v i).factorization.support := by
          rw [Nat.support_factorization]
          exact Nat.mem_primeFactors.mpr ⟨hpp, hpdvdi, by have := (hv_mem i).1; omega⟩
        exact Finsupp.mem_support_iff.mp hmem
      have hz := congrFun hzero i
      exact hne0 hz
    · rw [ite_eq_right hpg]
      exact hrange
  have henc_inj : Set.InjOn enc (Fq : Set (Fin k → ℕ)) := by
    intro v1 hv1 v2 hv2 heq
    ext i
    have hrec : ∀ v ∈ Fq, v i = ∏ p ∈ U, p ^ ((v i).factorization p) := by
      intro v hv
      obtain ⟨hvT, _⟩ := Finset.mem_filter.mp hv
      have hpos : v i ≠ 0 := by have := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hvT i)).1; omega
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hpos]
      apply Finset.prod_subset (hv_pf_sub v hv i)
      intro p _ hpnot
      have h0 : (v i).factorization p = 0 := by
        by_contra h
        exact hpnot (Nat.support_factorization (v i) ▸ Finsupp.mem_support_iff.mpr h)
      rw [h0, pow_zero]
    rw [hrec v1 hv1, hrec v2 hv2]
    apply Finset.prod_congr rfl
    intro p hp
    have h := congrFun (congrFun heq ⟨p, hp⟩) i
    dsimp [enc] at h
    rw [h]
  have hval : ∀ v ∈ Fq, (∏ i : Fin k, (1 : ℝ) / (v i : ℝ)) =
      ∏ p : U, ∏ i : Fin k, ((p.1 : ℝ) ^ (enc v p i))⁻¹ := by
    intro v hv
    obtain ⟨hvT, _⟩ := Finset.mem_filter.mp hv
    have hrec : ∀ i : Fin k, (v i : ℝ) = ∏ p ∈ U, (p : ℝ) ^ ((v i).factorization p) := by
      intro i
      have hpos : v i ≠ 0 := by have := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hvT i)).1; omega
      have hprod : v i = ∏ p ∈ U, p ^ ((v i).factorization p) := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hpos]
        apply Finset.prod_subset (hv_pf_sub v hv i)
        intro p _ hpnot
        have h0 : (v i).factorization p = 0 := by
          by_contra h
          exact hpnot (Nat.support_factorization (v i) ▸ Finsupp.mem_support_iff.mpr h)
        rw [h0, pow_zero]
      exact_mod_cast hprod
    calc (∏ i : Fin k, (1 : ℝ) / (v i : ℝ))
        = ∏ i : Fin k, (∏ p ∈ U, (p : ℝ) ^ ((v i).factorization p))⁻¹ := by
          apply Finset.prod_congr rfl
          intro i _
          rw [one_div, hrec i]
      _ = ∏ i : Fin k, ∏ p ∈ U, ((p : ℝ) ^ ((v i).factorization p))⁻¹ := by
          apply Finset.prod_congr rfl
          intro i _
          rw [Finset.prod_inv_distrib]
      _ = ∏ p ∈ U, ∏ i : Fin k, ((p : ℝ) ^ ((v i).factorization p))⁻¹ := Finset.prod_comm
      _ = ∏ p : U, ∏ i : Fin k, ((p.1 : ℝ) ^ (enc v p i))⁻¹ := by
          rw [← Finset.prod_attach U]
          rfl
  have hfiber_le : (∑ v ∈ Fq, ∏ i : Fin k, (1 : ℝ) / (v i : ℝ)) ≤
      ∏ p : U, ∑ e ∈ dom p.1, ∏ i : Fin k, ((p.1 : ℝ) ^ (e i))⁻¹ := by
    calc (∑ v ∈ Fq, ∏ i : Fin k, (1 : ℝ) / (v i : ℝ))
        = ∑ v ∈ Fq, ∏ p : U, ∏ i : Fin k, ((p.1 : ℝ) ^ (enc v p i))⁻¹ := Finset.sum_congr rfl hval
      _ = ∑ E ∈ Fq.image enc, ∏ p : U, ∏ i : Fin k, ((p.1 : ℝ) ^ (E p i))⁻¹ :=
          (Finset.sum_image (f := fun E : (p : U) → (Fin k → ℕ) =>
            ∏ p : U, ∏ i : Fin k, ((p.1 : ℝ) ^ (E p i))⁻¹) henc_inj).symm
      _ ≤ ∑ E ∈ D, ∏ p : U, ∏ i : Fin k, ((p.1 : ℝ) ^ (E p i))⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr henc_mem)
          intro E _ _
          exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p : U, ∑ e ∈ dom p.1, ∏ i : Fin k, ((p.1 : ℝ) ^ (e i))⁻¹ := by
          rw [Finset.prod_univ_sum]
  have hprod_split : (∏ p : U, ∑ e ∈ dom p.1, ∏ i : Fin k, ((p.1 : ℝ) ^ (e i))⁻¹) =
      (∏ p ∈ B, ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
          ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹) *
        (∏ p ∈ gq, ∑ e ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))).erase (fun _ => 0),
          ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹) := by
    have hattach : (∏ p : U, ∑ e ∈ dom p.1, ∏ i : Fin k, ((p.1 : ℝ) ^ (e i))⁻¹) =
        ∏ p ∈ U, ∑ e ∈ dom p, ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹ := by
      rw [← Finset.prod_attach U]
      rfl
    rw [hattach, Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hpB
      have hnot : p ∉ gq := Finset.disjoint_left.mp hdisj hpB
      simp [dom, hnot]
    · apply Finset.prod_congr rfl
      intro p hpg
      simp [dom, hpg]
  have hpi_sum : ∀ p : ℕ,
      (∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
        ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹) =
      (∑ e ∈ Finset.range (M + 1), ((p : ℝ) ^ e)⁻¹) ^ k := by
    intro p
    have h1 : (∏ _ : Fin k, ∑ e ∈ Finset.range (M + 1), ((p : ℝ) ^ e)⁻¹) =
        ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
          ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹ := by
      rw [Finset.prod_univ_sum]
    simpa [Finset.prod_const, Fintype.card_fin] using h1.symm
  have hB_le : (∏ p ∈ B, ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
        ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹) ≤
      ∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
    have hle1 : (∏ p ∈ B, ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
          ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹) ≤
        ∏ p ∈ B, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
      apply real_prod_le_prod
      · intro p _
        exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
      · intro p hpB
        rw [hpi_sum p]
        have hpp : p.Prime := hPbad_prime p (Finset.mem_filter.mp hpB).1
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        have heq : (p : ℝ) / ((p : ℝ) - 1) = 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [this]; ring
        rw [← heq]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (geom_inv_le p M hpp.two_le) k
    have hle2 : (∏ p ∈ B, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
        ∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
      apply real_prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      · intro p hp
        have hpp : p.Prime := hPbad_prime p (Finset.mem_filter.mp hp).1
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · intro p hp _
        have hpp : p.Prime := hPbad_prime p hp
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        have h1 : (1 : ℝ) ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          linarith [div_pos one_pos this]
        exact one_le_pow₀ h1
    exact hle1.trans hle2
  have hG_le : (∏ p ∈ gq, ∑ e ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))).erase (fun _ => 0),
        ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹) ≤
      ∏ p ∈ q.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    apply real_prod_le_prod
    · intro p _
      exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    · intro p hpg
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpg
      have hpk : k < p := by
        by_contra hle
        exact hqnotbad p hpg (hPbad_small p hpp (by omega))
      have hzero_mem : (fun _ : Fin k => (0 : ℕ)) ∈
          Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) := by
        apply Fintype.mem_piFinset.mpr
        intro _
        exact Finset.mem_range.mpr (by omega)
      have herase : (∑ e ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))).erase (fun _ => 0),
            ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹) =
          (∑ e ∈ Finset.range (M + 1), ((p : ℝ) ^ e)⁻¹) ^ k - 1 := by
        rw [← hpi_sum p, Finset.sum_erase_eq_sub hzero_mem]
        simp
      rw [herase]
      have hpow : (∑ e ∈ Finset.range (M + 1), ((p : ℝ) ^ e)⁻¹) ^ k ≤
          ((p : ℝ) / ((p : ℝ) - 1)) ^ k :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (geom_inv_le p M hpp.two_le) k
      linarith [bernoulli_inv_pow k p hk hpk]
  have hB_nn : (0 : ℝ) ≤ ∏ p ∈ B, ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
      ∏ i : Fin k, ((p : ℝ) ^ (e i))⁻¹ :=
    Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have hG_nn : (0 : ℝ) ≤ ∏ p ∈ q.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hpg
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpg
    have hpk : k < p := by
      by_contra hle
      exact hqnotbad p hpg (hPbad_small p hpp (by omega))
    have hsub : (0 : ℝ) < (p : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (p : ℝ) := by exact_mod_cast hpk
      linarith
    exact div_nonneg (Nat.cast_nonneg k) hsub.le
  refine hfiber_le.trans ?_
  rw [hprod_split]
  exact mul_le_mul hB_le hG_le (Finset.prod_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun p hp => by
      have hpp := hPbad_prime p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)

/-! ## Section 3: Power-24 Binary Shift Sieve Cost Average (adapted from BinaryShiftSieveCost) -/

private lemma prime_log_sum_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
  let S := n.factorial.primeFactors
  have sub : n.primesLE ⊆ S := by
    intro p h
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_factorial hp.pos hle, n.factorial_ne_zero⟩
  have logfac : ∑ p ∈ S, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) =
      Real.log (n.factorial : ℝ) := by
    have hnat := Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
    have hreal := congrArg (fun k : ℕ => Real.log (k : ℝ)) hnat
    push_cast at hreal
    rw [Real.log_prod] at hreal
    · simpa [S, Real.log_pow] using hreal.symm
    · intro p h
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors h).ne')
  have bound (p : ℕ) (h : p ∈ n.primesLE) :
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * ((n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp h
    have hdiv : 0 < n / p := Nat.div_pos hle hp.pos
    have hrem := Nat.mod_lt n hp.pos
    have he := Nat.mod_add_div n p
    have hsize : n ≤ (2 * (n / p)) * p := by nlinarith [Nat.mul_le_mul_left p hdiv]
    have hfac : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hp (show p.log n < p.log n + 2 by omega)]
      simpa using (Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _)
        (show 1 ∈ Finset.Ico 1 (p.log n + 2) by simp))
    have hnr : (n : ℝ) ≤ 2 * (n.factorial.factorization p : ℝ) * (p : ℝ) := by
      exact_mod_cast hsize.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hfac))
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [← mul_div_assoc, div_le_iff₀ hpr]
    nlinarith [mul_le_mul_of_nonneg_right hnr (Real.log_natCast_nonneg p)]
  have hl : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  have ht : (n : ℝ) * (∑ p ∈ n.primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) := by
    calc _ = _ := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum bound
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ 2 * (∑ p ∈ S, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by gcongr
      _ ≤ _ := by rw [logfac]; linarith
  exact le_of_mul_le_mul_left ht (by exact_mod_cast hn)

private def shiftPrimes (h : ℕ) : Finset ℕ :=
  (2 ^ h - 1 : ℕ).primeFactors.filter (fun p => 2 < p)

private def shiftPool (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).biUnion shiftPrimes

private noncomputable def w24 (p : ℕ) : ℝ :=
  (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ 24 - 1

private noncomputable def weight24 (s : Finset ℕ) : ℝ := ∏ p ∈ s, w24 p

private noncomputable def mass24 (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + w24 p)

private noncomputable def ord2 (p : ℕ) : ℕ := orderOf (2 : ZMod p)

private noncomputable def period2 (s : Finset ℕ) : ℕ := s.lcm ord2

private lemma shiftInfo {m p : ℕ} (h : p ∈ shiftPool m) : p.Prime ∧ 2 < p := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩

private lemma powpred2 (p h : ℕ) : ord2 p ∣ h ↔ p ∣ 2 ^ h - 1 := by
  have h1 : 1 ≤ (2 : ℕ) ^ h := Nat.one_le_pow _ _ (by decide)
  rw [ord2, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  simp [sub_eq_zero]

private lemma mem_shiftPrimes {L p h : ℕ} (hp : p ∈ shiftPool L) (hh : 0 < h) :
    p ∈ shiftPrimes h ↔ ord2 p ∣ h := by
  have hpos : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) (by omega)
  simp only [shiftPrimes, Finset.mem_filter, Nat.mem_primeFactors, powpred2]
  have hi := shiftInfo hp
  have : (2 : ℕ) ^ h - 1 ≠ 0 := by omega
  tauto

private lemma ord2_pos {L p : ℕ} (hp : p ∈ shiftPool L) : 0 < ord2 p := by
  obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp hp
  have h1 := (Finset.mem_Icc.mp hj).1
  exact Nat.pos_of_dvd_of_pos ((mem_shiftPrimes hp h1).mp hm) h1

private lemma shiftPool_card (m : ℕ) : (shiftPool m).card ≤ m * m := by
  apply Finset.card_biUnion_le.trans
  calc _ ≤ ∑ _h ∈ Finset.Icc 1 m, m := by
        apply Finset.sum_le_sum
        intro h hh
        have h1 := (Finset.mem_Icc.mp hh).1
        let n : ℕ := 2 ^ h - 1
        have hpow : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) (by omega)
        have hprod := Nat.le_of_dvd (show 0 < n by dsimp [n]; omega) (Nat.prod_primeFactors_dvd n)
        have h2 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
          calc _ = ∏ _p ∈ n.primeFactors, 2 := by simp
            _ ≤ _ := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        have hpow' : 2 ^ n.primeFactors.card ≤ (2 : ℕ) ^ h := (h2.trans hprod).trans (Nat.sub_le ..)
        exact (Finset.card_filter_le ..).trans
          (((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow').trans (Finset.mem_Icc.mp hh).2)
    _ = _ := by simp [Nat.card_Icc]

private lemma w24_nonneg {m p : ℕ} (hp : p ∈ shiftPool m) : 0 ≤ w24 p := by
  have h : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (shiftInfo hp).2
  have h1 : (1 : ℝ) ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    linarith [div_pos one_pos this]
  dsimp [w24]
  linarith [one_le_pow₀ (n := 24) h1]

private lemma w24_le_div {p : ℕ} (hp : 100 ≤ p) : w24 p ≤ 50 / (p : ℝ) := by
  have hpr : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set x : ℝ := (1 : ℝ) / ((p : ℝ) - 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have h24x : 24 * x ≤ 1 / 2 := by
    rw [hx]
    rw [mul_one_div, div_le_div_iff₀ hp1 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hexp1 : (1 + x) ^ 24 ≤ Real.exp (24 * x) := by
    have h1 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) 24
    rw [← Real.exp_nat_mul] at h1
    simpa [add_comm, mul_comm] using h1
  have hexp2 : Real.exp (24 * x) ≤ 1 + 48 * x := by
    have hu : 1 - 24 * x ≤ Real.exp (-(24 * x)) := by
      have h := Real.add_one_le_exp (-(24 * x))
      linarith
    have hpos : (0 : ℝ) < 1 - 24 * x := by linarith
    have hmul : (1 - 24 * x) * Real.exp (24 * x) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hu (Real.exp_pos (24 * x)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    have hle : Real.exp (24 * x) ≤ 1 / (1 - 24 * x) := (le_div_iff₀' hpos).mpr hmul
    have hlin : 1 / (1 - 24 * x) ≤ 1 + 48 * x := by
      rw [div_le_iff₀ hpos]
      nlinarith [hx0, h24x]
    exact hle.trans hlin
  have h48 : 48 * x ≤ 50 / (p : ℝ) := by
    rw [hx, mul_one_div, div_le_div_iff₀ hp1 hp0]
    linarith
  dsimp [w24]
  rw [← hx]
  linarith

private lemma pool24_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, mass24 (shiftPool (4 ^ k)) ≤ C * 2 ^ k := by
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp 400 + 100)
  let D := ∑ p ∈ K.primesLE, |w24 p|
  refine ⟨Real.exp (D + 50) * 2, by positivity, ?_⟩
  intro k
  let m : ℕ := 4 ^ k
  let y : ℕ := 16 ^ (k + 1)
  let S := shiftPool m
  have hy : 0 < y := by dsimp [y]; positivity
  have hYr : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hm : m * m ≤ y := by
    dsimp [m, y]; rw [← mul_pow, pow_succ]; norm_num
  have point (p : ℕ) (_hp : p ∈ S) : w24 p ≤
      (if p ≤ K then |w24 p| else 0) +
      (if p ≤ y then Real.log (p : ℝ) / (p : ℝ) / 8 else 0) + 50 / (y : ℝ) := by
    by_cases h : p ≤ K
    · rw [ite_eq_left h]
      apply (le_abs_self _).trans
      apply (le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right (by positivity))
      split_ifs <;> positivity
    rw [ite_eq_right h, zero_add]
    have hpr : (K : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_not_ge h)
    have hp100r : (100 : ℝ) < (p : ℝ) := by linarith [Real.exp_pos 400]
    have hp100 : 100 ≤ p := by
      have : (100 : ℝ) ≤ (p : ℝ) := hp100r.le
      exact_mod_cast this
    have hw : w24 p ≤ 50 / (p : ℝ) := w24_le_div hp100
    by_cases hpy : p ≤ y
    · rw [ite_eq_left hpy]
      have hlog : 400 ≤ Real.log (p : ℝ) := by
        rw [← Real.exp_le_exp, Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ))]
        linarith
      apply hw.trans
      have hterm : (50 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (p : ℝ) / 8 := by
        rw [div_div]
        apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ)) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) p)]
      exact hterm.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hpy, zero_add]
      exact hw.trans (div_le_div_of_nonneg_left (by norm_num) hYr (by exact_mod_cast (le_of_not_ge hpy)))
  have hs := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div] at hs
  have hD : (∑ p ∈ S.filter (fun p => p ≤ K), |w24 p|) ≤ D :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
      ⟨(Finset.mem_filter.mp hp).2, (shiftInfo (Finset.mem_filter.mp hp).1).1⟩)
      (fun _ _ _ => abs_nonneg _)
  have hY : (∑ p ∈ S.filter (fun p => p ≤ y), Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (y : ℝ) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (t := y.primesLE) ?_ (by intros; positivity)).trans
      (prime_log_sum_le hy)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2, (shiftInfo (Finset.mem_filter.mp hp).1).1⟩
  have hc : (S.card : ℝ) ≤ (y : ℝ) := by exact_mod_cast (shiftPool_card m).trans hm
  have hc' : (S.card : ℝ) * (50 / (y : ℝ)) ≤ 50 := by
    rw [← mul_div_assoc, div_le_iff₀ hYr]; linarith
  have hprod : mass24 S ≤ Real.exp (∑ p ∈ S, w24 p) := by
    rw [Real.exp_sum]
    exact real_prod_le_prod (fun p hp => by linarith [w24_nonneg hp])
      (fun p _ => by linarith [Real.add_one_le_exp (w24 p)])
  have hly : Real.log (y : ℝ) = (k + 1 : ℕ) * 4 * Real.log 2 := by
    dsimp [y]
    push_cast
    rw [Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast
    ring
  apply hprod.trans
  calc _ ≤ Real.exp (D + 50 + ((k + 1 : ℕ) : ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr (by linarith only [hs, hD, hY, hc', hly])
    _ = _ := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_succ]
        ring

private lemma period2_pos {s : Finset ℕ} {L : ℕ} (h : s ⊆ shiftPool L) : 0 < period2 s :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ hp => (ord2_pos (h hp)).ne'))

private lemma contained2 {s : Finset ℕ} {L h : ℕ} (hs : s ⊆ shiftPool L) (hh : 0 < h) :
    s ⊆ shiftPrimes h ↔ period2 s ∣ h := by
  rw [period2, Finset.lcm_dvd_iff]
  exact ⟨fun h p hp => (mem_shiftPrimes (hs hp) hh).mp (h hp),
    fun h p hp => (mem_shiftPrimes (hs hp) hh).mpr (h p hp)⟩

private lemma hits2 (L d : ℕ) : ((Finset.Icc 1 L).filter (fun h => d ∣ h)).card = L / d := by
  rw [← Nat.card_multiples' L d]
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma count_identity24 (L : ℕ) :
    ∑ h ∈ Finset.Icc 1 L, mass24 (shiftPrimes h) =
      ∑ s ∈ (shiftPool L).powerset, ((L / period2 s : ℕ) : ℝ) * weight24 s := by
  classical
  let P := (shiftPool L).powerset
  have row (h : ℕ) (hh : h ∈ Finset.Icc 1 L) : mass24 (shiftPrimes h) =
      ∑ s ∈ P, if period2 s ∣ h then weight24 s else 0 := by
    rw [mass24, Finset.prod_one_add, ← Finset.sum_filter]
    congr 1
    ext s
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    have hsub : shiftPrimes h ⊆ shiftPool L := fun p hp => Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
    constructor
    · intro hs
      exact ⟨hs.trans hsub, (contained2 (hs.trans hsub) (Finset.mem_Icc.mp hh).1).mp hs⟩
    · rintro ⟨hs, hd⟩
      exact (contained2 hs (Finset.mem_Icc.mp hh).1).mpr hd
  rw [Finset.sum_congr rfl row, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hits2]

private lemma power24_sieve_cost_average :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ,
      (∑ h ∈ Finset.Icc 1 L,
        ∏ p ∈ (2 ^ h - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
          (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ 24) ≤ A * (L : ℝ) := by
  classical
  obtain ⟨C, hC, growth⟩ := pool24_growth
  refine ⟨5 * C, by positivity, ?_⟩
  intro L
  have hmass_eq : ∀ h ∈ Finset.Icc 1 L,
      (∏ p ∈ (2 ^ h - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
        (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ 24) = mass24 (shiftPrimes h) := by
    intro h _
    apply Finset.prod_congr rfl
    intro p _
    dsimp [w24]
    ring
  rw [Finset.sum_congr rfl hmass_eq]
  let P := (shiftPool L).powerset
  let U (k : ℕ) := P.filter (fun s => period2 s ≤ 4 ^ k)
  let v (s : Finset ℕ) := ((L / period2 s : ℕ) : ℝ) * weight24 s
  have wt {m : ℕ} {s : Finset ℕ} (hs : s ⊆ shiftPool m) : 0 ≤ weight24 s :=
    Finset.prod_nonneg fun p hp => w24_nonneg (hs hp)
  have band {S : Finset (Finset ℕ)} {b k : ℕ} (hb : 0 < b) (hS : S ⊆ U k)
      (hlo : ∀ s ∈ S, b ≤ period2 s) :
      ∑ s ∈ S, v s ≤ ((L : ℝ) / (b : ℝ)) * (C * (2 : ℝ) ^ k) := by
    have sub (s : Finset ℕ) (hs : s ∈ S) : s ⊆ shiftPool L :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (hS hs)).1
    have sub' : S ⊆ (shiftPool (4 ^ k)).powerset := by
      intro s hs
      apply Finset.mem_powerset.mpr
      have hp := period2_pos (sub s hs)
      have hupper := (Finset.mem_filter.mp (hS hs)).2
      have hin := (contained2 (sub s hs) hp).mpr (dvd_refl (period2 s))
      intro p hps
      exact Finset.mem_biUnion.mpr ⟨period2 s, Finset.mem_Icc.mpr ⟨hp, hupper⟩, hin hps⟩
    calc _ ≤ ∑ s ∈ S, ((L : ℝ) / (b : ℝ)) * weight24 s := by
          apply Finset.sum_le_sum
          intro s hs
          apply mul_le_mul_of_nonneg_right _ (wt (sub s hs))
          exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg L)
            (by exact_mod_cast hb) (by exact_mod_cast hlo s hs))
      _ = ((L : ℝ) / (b : ℝ)) * ∑ s ∈ S, weight24 s := (Finset.mul_sum ..).symm
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (Finset.sum_le_sum_of_subset_of_nonneg sub'
            (fun s hs _ => wt (Finset.mem_powerset.mp hs))).trans
          have hexp : mass24 (shiftPool (4 ^ k)) = ∑ t ∈ (shiftPool (4 ^ k)).powerset, weight24 t :=
            Finset.prod_one_add (shiftPool (4 ^ k))
          rw [← hexp]
          exact growth k
  have cumulative (k : ℕ) : ∑ s ∈ U k, v s ≤ C * (L : ℝ) * (5 - 4 / (2 : ℝ) ^ k) := by
    induction k with
    | zero =>
      have h := band (k := 0) (b := 1) (S := U 0) (by decide) (fun _ h => h)
        (fun s hs => period2_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1))
      norm_num [mul_comm] at h ⊢
      exact h
    | succ k ih =>
      let T := U (k + 1) \ U k
      have hu : U k ⊆ U (k + 1) := by
        intro s hs
        obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hp, hl.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have h := band (k := k + 1) (b := 4 ^ k) (S := T) (by positivity) Finset.sdiff_subset (by
        intro s hs
        obtain ⟨hmem, hn⟩ := Finset.mem_sdiff.mp hs
        have hP := (Finset.mem_filter.mp hmem).1
        exact le_of_lt (lt_of_not_ge fun hle => hn (Finset.mem_filter.mpr ⟨hP, hle⟩)))
      have he : (∑ s ∈ T, v s) + (∑ s ∈ U k, v s) = ∑ s ∈ U (k + 1), v s := Finset.sum_sdiff hu
      rw [← he]
      apply (add_le_add h ih).trans_eq
      push_cast
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num, pow_succ]
      field_simp
      ring
  rw [count_identity24]
  change (∑ s ∈ P, v s) ≤ _
  have eq : ∑ s ∈ U L, v s = ∑ s ∈ P, v s := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro s hs hnot
    have hlt : 4 ^ L < period2 s := lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
    have hL := L.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) L)
    simp [v, Nat.div_eq_of_lt (hL.trans hlt)]
  rw [← eq]
  have hrem := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) L))
    (show (0 : ℝ) ≤ 4 / (2 : ℝ) ^ L by positivity)
  exact (cumulative L).trans (by linarith only [hrem])

/-! ## Section 4: Tuple Sieve Application and Final Assembly -/

private noncomputable def shiftFactor24 (h : ℕ) : ℝ :=
  ∏ p ∈ (2 ^ h - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
    (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ 24

private lemma shiftFactor24_ge_one (h : ℕ) : (1 : ℝ) ≤ shiftFactor24 h := by
  apply real_one_le_prod
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  exact one_le_pow₀ (by linarith [div_pos one_pos hsub])

private lemma prod_le_sum_pow {α : Type*} (s : Finset α) (f : α → ℝ) (m : ℕ)
    (hf : ∀ x ∈ s, (1 : ℝ) ≤ f x) (hm : s.card ≤ m) (hne : s.Nonempty) :
    (∏ x ∈ s, f x) ≤ ∑ x ∈ s, (f x) ^ m := by
  obtain ⟨x0, hx0, hmax⟩ := s.exists_max_image f hne
  have h1 : (∏ x ∈ s, f x) ≤ (f x0) ^ s.card := by
    calc (∏ x ∈ s, f x) ≤ ∏ _x ∈ s, f x0 :=
          real_prod_le_prod (fun x hx => by linarith [hf x hx]) hmax
      _ = (f x0) ^ s.card := by rw [Finset.prod_const]
  have h2 : (f x0) ^ s.card ≤ (f x0) ^ m :=
    pow_le_pow_right₀ (hf x0 hx0) hm
  have h3 : (f x0) ^ m ≤ ∑ x ∈ s, (f x) ^ m :=
    Finset.single_le_sum (f := fun x => (f x) ^ m) (fun x hx => by have := hf x hx; positivity) hx0
  exact h1.trans (h2.trans h3)

private lemma bad_primes_prod_le {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (S : Finset ℕ) (hScard : S.card = k) :
    let pairs := (S ×ˢ S).filter (fun z => z.1 < z.2)
    let Δ : ℕ := ∏ z ∈ pairs, (2 ^ (z.2 - z.1) - 1)
    let Pbad : Finset ℕ := (Finset.Icc 2 4).filter Nat.Prime ∪ Δ.primeFactors.filter (fun p => 2 < p)
    (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
      81 * ∑ z ∈ pairs, shiftFactor24 (z.2 - z.1) := by
  classical
  intro pairs Δ Pbad
  have hsmall_set : (Finset.Icc 2 4).filter Nat.Prime = ({2, 3} : Finset ℕ) := by decide
  have hsmall_prod : (∏ p ∈ (Finset.Icc 2 4).filter Nat.Prime,
      (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤ 81 := by
    rw [hsmall_set]
    have h23 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
    rw [Finset.prod_insert h23, Finset.prod_singleton]
    push_cast
    have h1 : (1 + (1 : ℝ) / ((2 : ℝ) - 1)) ^ k * (1 + (1 : ℝ) / ((3 : ℝ) - 1)) ^ k = (3 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [h1]
    calc (3 : ℝ) ^ k ≤ (3 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk4
      _ = 81 := by norm_num
  have hge1 : ∀ (p : ℕ), 2 < p → (1 : ℝ) ≤ (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
    intro p hp2
    have hp2r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    exact one_le_pow₀ (by linarith [div_pos one_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith)])
  have hΔ_prod : (∏ p ∈ Δ.primeFactors.filter (fun p => 2 < p),
      (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
      ∑ z ∈ pairs, shiftFactor24 (z.2 - z.1) := by
    have hsub : Δ.primeFactors.filter (fun p => 2 < p) ⊆
        pairs.biUnion (fun z => (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p)) := by
      intro p hp
      obtain ⟨hpΔ, hp2⟩ := Finset.mem_filter.mp hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpΔ
      have hpdvd : p ∣ Δ := Nat.dvd_of_mem_primeFactors hpΔ
      obtain ⟨z, hz, hpz⟩ := hpp.prime.exists_mem_finset_dvd hpdvd
      have hlt : z.1 < z.2 := (Finset.mem_filter.mp hz).2
      have hpos : (2 : ℕ) ^ (z.2 - z.1) - 1 ≠ 0 := by
        have : 1 < (2 : ℕ) ^ (z.2 - z.1) := one_lt_pow₀ (by decide) (by omega)
        omega
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpz, hpos⟩, hp2⟩⟩
    have hstep1 : (∏ p ∈ Δ.primeFactors.filter (fun p => 2 < p),
        (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
        ∏ z ∈ pairs, ∏ p ∈ (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
          (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
      have h1 : (∏ p ∈ Δ.primeFactors.filter (fun p => 2 < p), (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
          ∏ p ∈ pairs.biUnion (fun z => (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p)),
            (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
        apply real_prod_le_prod_of_subset_of_one_le hsub
        · intro p hp
          linarith [hge1 p (Finset.mem_filter.mp hp).2]
        · intro p hp _
          obtain ⟨z, _, hpz⟩ := Finset.mem_biUnion.mp hp
          exact hge1 p (Finset.mem_filter.mp hpz).2
      have h2 : ∀ (I : Finset (ℕ × ℕ)),
          (∏ p ∈ I.biUnion (fun z => (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p)),
            (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
          ∏ z ∈ I, ∏ p ∈ (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
            (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
        intro I
        induction I using Finset.induction with
        | empty => simp
        | @insert z I hz ih =>
          rw [Finset.biUnion_insert, Finset.prod_insert hz]
          let A1 := (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p)
          let A2 := I.biUnion (fun w => (2 ^ (w.2 - w.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p))
          have hA1 : (∏ p ∈ A1 ∪ A2, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
              (∏ p ∈ A1, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) *
                (∏ p ∈ A2, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) := by
            rw [← Finset.prod_union_inter]
            have hinter : (1 : ℝ) ≤ ∏ p ∈ A1 ∩ A2, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
              apply real_one_le_prod
              intro p hp
              exact hge1 p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
            have hu_nn : (0 : ℝ) ≤ ∏ p ∈ A1 ∪ A2, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
              apply Finset.prod_nonneg
              intro p hp
              rcases Finset.mem_union.mp hp with hp1 | hp2
              · linarith [hge1 p (Finset.mem_filter.mp hp1).2]
              · obtain ⟨w, _, hpw⟩ := Finset.mem_biUnion.mp hp2
                linarith [hge1 p (Finset.mem_filter.mp hpw).2]
            nlinarith
          have hA1_nn : (0 : ℝ) ≤ ∏ p ∈ A1, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
            apply Finset.prod_nonneg
            intro p hp
            linarith [hge1 p (Finset.mem_filter.mp hp).2]
          exact hA1.trans (mul_le_mul_of_nonneg_left ih hA1_nn)
      exact h1.trans (h2 pairs)
    have hpairs_ne : pairs.Nonempty := by
      have h2 : 1 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt⟩⟩
    have hpairs_card : pairs.card ≤ 6 := by
      let rev := (S ×ˢ S).filter (fun z => z.2 < z.1)
      have hdisj_pr : Disjoint pairs rev := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      have hcard_rev : rev.card = pairs.card := by
        apply Finset.card_bij (fun z _ => (z.2, z.1))
        · intro z hz
          obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hz
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
        · intro z1 _ z2 _ heq
          ext <;> simp_all
        · intro z hz
          obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hz
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          exact ⟨(z.2, z.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
      have hunion_sub : pairs ∪ rev ⊆ (S ×ˢ S).filter (fun z => z.1 ≠ z.2) := by
        intro z hz
        rcases Finset.mem_union.mp hz with h | h
        · obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hp, ne_of_lt hlt⟩
        · obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hp, ne_of_gt hlt⟩
      have hdiag_sub : S.image (fun x => (x, x)) ⊆ S ×ˢ S := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_product.mpr ⟨hx, hx⟩
      have hdisj_off : Disjoint ((S ×ˢ S).filter (fun z => z.1 ≠ z.2)) (S.image (fun x => (x, x))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz2
        exact (Finset.mem_filter.mp hz1).2 rfl
      have hcard_tot : pairs.card + rev.card + S.card ≤ S.card * S.card := by
        have h1 : (pairs ∪ rev).card = pairs.card + rev.card := Finset.card_union_of_disjoint hdisj_pr
        have h2 : (S.image (fun x => (x, x))).card = S.card :=
          Finset.card_image_of_injective S (fun _ _ h => (Prod.mk.inj h).1)
        have h3 : ((pairs ∪ rev) ∪ S.image (fun x => (x, x))) ⊆ S ×ˢ S :=
          Finset.union_subset (hunion_sub.trans (Finset.filter_subset _ _)) hdiag_sub
        have hdisj2 : Disjoint (pairs ∪ rev) (S.image (fun x => (x, x))) :=
          Disjoint.mono_left hunion_sub hdisj_off
        have h4 := Finset.card_le_card h3
        rw [Finset.card_union_of_disjoint hdisj2, h1, h2, Finset.card_product] at h4
        exact h4
      rw [hcard_rev, hScard] at hcard_tot
      have hk16 : k * k - k ≤ 12 := by
        have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      omega
    have hstep2 : (∏ z ∈ pairs, ∏ p ∈ (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
        (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
        ∑ z ∈ pairs, (∏ p ∈ (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
          (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ^ 6 := by
      apply prod_le_sum_pow pairs _ 6 _ hpairs_card hpairs_ne
      intro z _
      apply real_one_le_prod
      intro p hp
      exact hge1 p (Finset.mem_filter.mp hp).2
    have hstep3 : (∑ z ∈ pairs, (∏ p ∈ (2 ^ (z.2 - z.1) - 1 : ℕ).primeFactors.filter (fun p => 2 < p),
        (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ^ 6) ≤
        ∑ z ∈ pairs, shiftFactor24 (z.2 - z.1) := by
      apply Finset.sum_le_sum
      intro z _
      dsimp [shiftFactor24]
      rw [← Finset.prod_pow]
      apply real_prod_le_prod
      · intro p hp
        have := hge1 p (Finset.mem_filter.mp hp).2
        positivity
      · intro p hp
        rw [← pow_mul]
        have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        have hbase : (1 : ℝ) ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
          linarith [div_pos one_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith)]
        exact pow_le_pow_right₀ hbase (by omega)
    exact hstep1.trans (hstep2.trans hstep3)
  have hPbad_split : (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
      (∏ p ∈ (Finset.Icc 2 4).filter Nat.Prime, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) *
        (∏ p ∈ Δ.primeFactors.filter (fun p => 2 < p), (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) := by
    dsimp [Pbad]
    rw [← Finset.prod_union_inter]
    have hinter : (1 : ℝ) ≤ ∏ p ∈ ((Finset.Icc 2 4).filter Nat.Prime ∩
        Δ.primeFactors.filter (fun p => 2 < p)), (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
      apply real_one_le_prod
      intro p hp
      have hpp := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
      exact one_le_pow₀ (by linarith [div_pos one_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith)])
    have hu_nn : (0 : ℝ) ≤ ∏ p ∈ ((Finset.Icc 2 4).filter Nat.Prime ∪
        Δ.primeFactors.filter (fun p => 2 < p)), (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
      apply Finset.prod_nonneg
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · have hpp := (Finset.mem_filter.mp h).2
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · linarith [hge1 p (Finset.mem_filter.mp h).2]
    nlinarith
  have hΔ_nn : (0 : ℝ) ≤ ∏ p ∈ Δ.primeFactors.filter (fun p => 2 < p),
      (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
    apply Finset.prod_nonneg
    intro p hp
    linarith [hge1 p (Finset.mem_filter.mp hp).2]
  exact hPbad_split.trans (mul_le_mul hsmall_prod hΔ_prod hΔ_nn (by norm_num))

private lemma tuple_sieve_bound {X k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hX : 2 ^ 64 ≤ X)
    (S : Finset ℕ) (hSsub : S ⊆ Finset.Icc 1 (Nat.log 2 X / 2)) (hScard : S.card = k) :
    let U := (Finset.Ico X (2 * X)).filter Odd
    let A := U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))
    let pairs := (S ×ˢ S).filter (fun z => z.1 < z.2)
    (A.card : ℝ) ≤ (405 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
      ∑ z ∈ pairs, shiftFactor24 (z.2 - z.1) := by
  classical
  intro U A pairs
  let L := Nat.log 2 X / 2
  let Q := Nat.sqrt (Nat.sqrt X)
  let M := Nat.sqrt (Nat.sqrt Q)
  have hQ2 : Q ^ 2 ≤ Nat.sqrt X := by
    dsimp [Q]; rw [sq]; exact Nat.sqrt_le (Nat.sqrt X)
  have hQ4 : Q ^ 4 ≤ X := by
    have h1 : (Q ^ 2) ^ 2 ≤ (Nat.sqrt X) ^ 2 := Nat.pow_le_pow_left hQ2 2
    have h2 : (Nat.sqrt X) ^ 2 ≤ X := by rw [sq]; exact Nat.sqrt_le X
    simpa [← pow_mul] using h1.trans h2
  have hQ2X : Q ^ 2 ≤ X := hQ2.trans (Nat.sqrt_le_self X)
  have hM4 : M ^ 4 ≤ Q := by
    have h1 : (M ^ 2) ^ 2 ≤ (Nat.sqrt Q) ^ 2 := by
      apply Nat.pow_le_pow_left
      dsimp [M]; rw [sq]; exact Nat.sqrt_le (Nat.sqrt Q)
    have h2 : (Nat.sqrt Q) ^ 2 ≤ Q := by rw [sq]; exact Nat.sqrt_le Q
    simpa [← pow_mul] using h1.trans h2
  have hMk : M ^ k ≤ Q := by
    by_cases hM0 : M = 0
    · rw [hM0, zero_pow (by omega)]; exact Nat.zero_le Q
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM0) hk4).trans hM4
  have hQ_ge : 2 ^ 16 ≤ Q := by
    have h1 : 2 ^ 32 ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      exact (show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by norm_num).symm ▸ hX
    rw [Nat.le_sqrt]
    exact (show 2 ^ 16 * 2 ^ 16 = 2 ^ 32 by norm_num).symm ▸ h1
  have hM_ge : 2 ^ 4 ≤ M := by
    have h1 : 2 ^ 8 ≤ Nat.sqrt Q := by
      rw [Nat.le_sqrt]
      exact (show 2 ^ 8 * 2 ^ 8 = 2 ^ 16 by norm_num).symm ▸ hQ_ge
    rw [Nat.le_sqrt]
    exact (show 2 ^ 4 * 2 ^ 4 = 2 ^ 8 by norm_num).symm ▸ h1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hM1 : 1 ≤ M := by omega
  have hlogM_ge : Real.log (X : ℝ) / 20 ≤ Real.log (M : ℝ) := by
    have hM16 : (X : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 16 := by
      have h1 : Nat.sqrt Q < M ^ 2 + 1 ∨ True := Or.inr trivial
      have hsq : ∀ n : ℕ, n < (Nat.sqrt n + 1) ^ 2 := fun n => by
        rw [sq]; exact Nat.lt_succ_sqrt n
      have hMQ1 : Q < (M + 1) ^ 4 := by
        have ha : Nat.sqrt Q < (M + 1) ^ 2 := by
          have := hsq (Nat.sqrt Q); exact this
        have hb : Q < (Nat.sqrt Q + 1) ^ 2 := hsq Q
        have hc : Nat.sqrt Q + 1 ≤ (M + 1) ^ 2 := by omega
        calc Q < (Nat.sqrt Q + 1) ^ 2 := hb
          _ ≤ ((M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hc 2
          _ = (M + 1) ^ 4 := by rw [← pow_mul]
      have hQX1 : X < (Q + 1) ^ 4 := by
        have ha : Nat.sqrt X < (Q + 1) ^ 2 := hsq (Nat.sqrt X)
        have hb : X < (Nat.sqrt X + 1) ^ 2 := hsq X
        have hc : Nat.sqrt X + 1 ≤ (Q + 1) ^ 2 := by omega
        calc X < (Nat.sqrt X + 1) ^ 2 := hb
          _ ≤ ((Q + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hc 2
          _ = (Q + 1) ^ 4 := by rw [← pow_mul]
      have hQle : Q + 1 ≤ (M + 1) ^ 4 := by omega
      have hXle : X ≤ (M + 1) ^ 16 := by
        calc X ≤ (Q + 1) ^ 4 := hQX1.le
          _ ≤ ((M + 1) ^ 4) ^ 4 := Nat.pow_le_pow_left hQle 4
          _ = (M + 1) ^ 16 := by rw [← pow_mul]
      exact_mod_cast hXle
    have hM20 : ((M + 1 : ℕ) : ℝ) ^ 16 ≤ (M : ℝ) ^ 20 := by
      have hM16' : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      have h1 : ((M + 1 : ℕ) : ℝ) ^ 4 ≤ (M : ℝ) ^ 5 := by
        push_cast
        have hstep : (M : ℝ) + 1 ≤ (17 / 16 : ℝ) * (M : ℝ) := by linarith
        have h4 : ((M : ℝ) + 1) ^ 4 ≤ ((17 / 16 : ℝ) * (M : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hstep 4
        have hc : ((17 / 16 : ℝ) ^ 4) ≤ 16 := by norm_num
        calc ((M : ℝ) + 1) ^ 4 ≤ ((17 / 16 : ℝ) * (M : ℝ)) ^ 4 := h4
          _ = (17 / 16 : ℝ) ^ 4 * (M : ℝ) ^ 4 := by rw [mul_pow]
          _ ≤ 16 * (M : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hc (by positivity)
          _ ≤ (M : ℝ) * (M : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hM16' (by positivity)
          _ = (M : ℝ) ^ 5 := by ring
      calc ((M + 1 : ℕ) : ℝ) ^ 16 = (((M + 1 : ℕ) : ℝ) ^ 4) ^ 4 := by rw [← pow_mul]
        _ ≤ ((M : ℝ) ^ 5) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = (M : ℝ) ^ 20 := by rw [← pow_mul]
    have hlog := Real.log_le_log hXpos (hM16.trans hM20)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogX_pos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  -- Define forbidden residue classes and bad primes
  let avoid (p : ℕ) : Finset ℕ := S.image (fun e => Nat.mod (2 ^ e) p)
  have havoid_sub : ∀ p, p.Prime → avoid p ⊆ Finset.range p := by
    intro p hp r hr
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hvanish : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ A, Nat.mod n p ∉ avoid p := by
    intro p hp hpQ n hn hav
    obtain ⟨e, heS, hmod⟩ := Finset.mem_image.mp hav
    obtain ⟨hnU, hprimes⟩ := Finset.mem_filter.mp hn
    have hprime : Nat.Prime (n - 2 ^ e) := hprimes e heS
    have hnX : X ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnU).1).1
    have heL : e ≤ L := (Finset.mem_Icc.mp (hSsub heS)).2
    have h2e : 2 ^ e ≤ Nat.sqrt X := by
      have h1 : 2 ^ (2 * e) ≤ 2 ^ (Nat.log 2 X) :=
        Nat.pow_le_pow_right (by decide) (by dsimp [L] at heL; omega)
      have h2 : 2 ^ (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 (by omega)
      rw [Nat.le_sqrt, ← sq, ← pow_mul, mul_comm]
      exact h1.trans h2
    have hsub_gt : Q < n - 2 ^ e := by
      have hsq : Nat.sqrt X ≤ X / 2 := by
        have h2 : (Nat.sqrt X) ^ 2 ≤ X := by rw [sq]; exact Nat.sqrt_le X
        have hlt : 2 * Nat.sqrt X ≤ X := by nlinarith [h2, hX]
        omega
      have hQle : Q < X / 2 := by
        have h2 : Q ^ 2 ≤ X := hQ2X
        have hlt : 2 * Q + 2 ≤ X := by nlinarith [h2, hQ_ge, hX]
        omega
      omega
    have hle : 2 ^ e ≤ n := by omega
    have hdvd : p ∣ n - 2 ^ e := by
      rw [← Nat.modEq_iff_dvd' hle]
      exact hmod
    rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega
  let Δ : ℕ := ∏ z ∈ pairs, (2 ^ (z.2 - z.1) - 1)
  have hΔpos : 0 < Δ := by
    apply Finset.prod_pos
    intro z hz
    have hlt : z.1 < z.2 := (Finset.mem_filter.mp hz).2
    have h1 : 1 < (2 : ℕ) ^ (z.2 - z.1) := one_lt_pow₀ (by decide) (by omega)
    omega
  let Pbad : Finset ℕ := (Finset.Icc 2 4).filter Nat.Prime ∪ Δ.primeFactors.filter (fun p => 2 < p)
  have hPbad_prime : ∀ p ∈ Pbad, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hPbad_small : ∀ p, p.Prime → p ≤ k → p ∈ Pbad := by
    intro p hp hpk
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, hp⟩)
  have havoid_card_eq : ∀ p, p.Prime → p ∉ Pbad → (avoid p).card = k := by
    intro p hp hpnb
    have hp2 : 2 < p := by
      by_contra h
      exact hpnb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, hp⟩))
    have hpndvd : ¬ p ∣ Δ := by
      intro hdvd
      exact hpnb (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hΔpos.ne'⟩, hp2⟩))
    rw [← hScard]
    apply Finset.card_image_of_injOn
    have hne_lt : ∀ e1 ∈ S, ∀ e2 ∈ S, e1 < e2 → Nat.mod (2 ^ e1) p ≠ Nat.mod (2 ^ e2) p := by
      intro e1 he1 e2 he2 hlt heq
      have hpow_le : 2 ^ e1 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) hlt.le
      have hpdvd_sub : p ∣ 2 ^ e2 - 2 ^ e1 := (Nat.modEq_iff_dvd' hpow_le).mp heq
      have hfact : 2 ^ e2 - 2 ^ e1 = 2 ^ e1 * (2 ^ (e2 - e1) - 1) := by
        have hsub : 2 ^ e1 * 2 ^ (e2 - e1) = 2 ^ e2 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [Nat.mul_sub_left_distrib, mul_one, hsub]
      rw [hfact] at hpdvd_sub
      have hcop2 : Nat.Coprime p (2 ^ e1) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right e1
      have hpdvd_diff : p ∣ 2 ^ (e2 - e1) - 1 := hcop2.dvd_of_dvd_mul_left hpdvd_sub
      have hmem_pairs : (e1, e2) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1, he2⟩, hlt⟩
      exact hpndvd (hpdvd_diff.trans (Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => 2 ^ (z.2 - z.1) - 1) hmem_pairs))
    intro e1 he1 e2 he2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hne_lt e1 he1 e2 he2 hlt heq
    · exact hne_lt e2 he2 e1 he1 hgt heq.symm
  let G := (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, p ∉ Pbad)
  have hG_ok : ∀ q ∈ G, q ∈ Finset.Icc 1 Q ∧ Squarefree q ∧ ∀ p ∈ q.primeFactors, (avoid p).card < p := by
    intro q hq
    obtain ⟨hqI, hqsq, hqnb⟩ := Finset.mem_filter.mp hq
    refine ⟨hqI, hqsq, ?_⟩
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [havoid_card_eq p hpp (hqnb p hp)]
    by_contra hle
    exact hqnb p hp (hPbad_small p hpp (by omega))
  have hls := large_sieve_sifted_card A
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    avoid havoid_sub hvanish G hG_ok
  have hsum_eq : (∑ q ∈ G, ∏ p ∈ q.primeFactors, ((avoid p).card : ℝ) / ((p : ℝ) - ((avoid p).card : ℝ))) =
      ∑ q ∈ G, ∏ p ∈ q.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqnb := (Finset.mem_filter.mp hq).2.2
    apply Finset.prod_congr rfl
    intro p hp
    rw [havoid_card_eq p (Nat.prime_of_mem_primeFactors hp) (hqnb p hp)]
  rw [hsum_eq] at hls
  have hden := sieve_denom_lower (by omega : 1 ≤ k) hM1 hMk Pbad hPbad_prime hPbad_small
  dsimp only at hden
  have hharm : (Real.log (X : ℝ) / 20) ^ k ≤ (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) (hlogM_ge.trans (harmonic_ge_log M hM1)) k
  have hden' : (Real.log (X : ℝ) / 20) ^ k ≤
      (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) *
        ∑ q ∈ G, ∏ p ∈ q.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := hharm.trans hden
  have hpiQ : Real.pi * (X : ℝ) + (Q : ℝ) ^ 2 ≤ 5 * (X : ℝ) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hQ2r : (Q : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hQ2X
    nlinarith [hXpos]
  have hPbad_pos : (0 : ℝ) < ∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k := by
    apply Finset.prod_pos
    intro p hp
    have hpp := hPbad_prime p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hH_ge : (Real.log (X : ℝ) / 20) ^ k / (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
      ∑ q ∈ G, ∏ p ∈ q.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) :=
    (div_le_iff₀' hPbad_pos).mpr hden'
  have hH_pos : (0 : ℝ) < (Real.log (X : ℝ) / 20) ^ k /
      (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) :=
    div_pos (pow_pos (by positivity) k) hPbad_pos
  have hA_le1 : ((Real.log (X : ℝ) / 20) ^ k / (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k)) *
      (A.card : ℝ) ≤ 5 * (X : ℝ) := by
    exact (mul_le_mul_of_nonneg_right hH_ge (Nat.cast_nonneg _)).trans (hls.trans hpiQ)
  have hA_le2 : (A.card : ℝ) ≤
      (5 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
        (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) := by
    have hlogk_pos : (0 : ℝ) < (Real.log (X : ℝ)) ^ k := pow_pos hlogX_pos k
    have h20k_pos : (0 : ℝ) < (20 : ℝ) ^ k := by positivity
    have h1 := (le_div_iff₀' hH_pos).mpr hA_le1
    have h2 : 5 * (X : ℝ) / ((Real.log (X : ℝ) / 20) ^ k /
        ∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) =
        (5 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
          (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) := by
      rw [div_pow]
      field_simp [hlogk_pos.ne', h20k_pos.ne', hPbad_pos.ne']
    linarith [h1, h2]
  have hPbad_le : (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) ≤
      81 * ∑ z ∈ pairs, shiftFactor24 (z.2 - z.1) :=
    bad_primes_prod_le hk2 hk4 S hScard
  calc (A.card : ℝ) ≤ (5 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
        (∏ p ∈ Pbad, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ^ k) := hA_le2
    _ ≤ (5 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
        (81 * ∑ z ∈ pairs, shiftFactor24 (z.2 - z.1)) :=
      mul_le_mul_of_nonneg_left hPbad_le (by positivity)
    _ = (405 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
        ∑ z ∈ pairs, shiftFactor24 (z.2 - z.1) := by ring

private lemma powersetCard_sieve_sum_bound (k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 2 ^ 64 ≤ X →
      let L := Nat.log 2 X / 2
      let U := (Finset.Ico X (2 * X)).filter Odd
      ((∑ S ∈ (Finset.Icc 1 L).powersetCard k,
        (U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))).card : ℕ) : ℝ) ≤ D * (X : ℝ) := by
  classical
  obtain ⟨A, hApos, hA⟩ := power24_sieve_cost_average
  refine ⟨(405 * (20 : ℝ) ^ k) * A / (Real.log 2) ^ k, by positivity, ?_⟩
  intro X hX L U
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    have hL1 : (L : ℝ) ≤ (Nat.log 2 X : ℝ) := by
      exact_mod_cast (Nat.div_le_self (Nat.log 2 X) 2)
    rw [le_div_iff₀ hlog2]
    exact (mul_le_mul_of_nonneg_right hL1 hlog2.le).trans hl
  have hsum1 : ((∑ S ∈ (Finset.Icc 1 L).powersetCard k,
      (U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))).card : ℕ) : ℝ) ≤
      (405 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
        ∑ S ∈ (Finset.Icc 1 L).powersetCard k,
          ∑ z ∈ (S ×ˢ S).filter (fun z => z.1 < z.2), shiftFactor24 (z.2 - z.1) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    exact tuple_sieve_bound hk2 hk4 hX S hSsub hScard
  -- Bound the double sum of shiftFactor24 over S ∈ powersetCard k (Icc 1 L)
  let I := Finset.Icc 1 L
  let allPairs := (I ×ˢ I).filter (fun z => z.1 < z.2)
  have hswap : (∑ S ∈ I.powersetCard k, ∑ z ∈ (S ×ˢ S).filter (fun z => z.1 < z.2), shiftFactor24 (z.2 - z.1)) =
      ∑ z ∈ allPairs,
        (((I.powersetCard k).filter (fun S => z.1 ∈ S ∧ z.2 ∈ S)).card : ℝ) * shiftFactor24 (z.2 - z.1) := by
    have hinner : ∀ S ∈ I.powersetCard k,
        (∑ z ∈ (S ×ˢ S).filter (fun z => z.1 < z.2), shiftFactor24 (z.2 - z.1)) =
        ∑ z ∈ allPairs, if z.1 ∈ S ∧ z.2 ∈ S then shiftFactor24 (z.2 - z.1) else 0 := by
      intro S hS
      have hSsub := (Finset.mem_powersetCard.mp hS).1
      rw [← Finset.sum_filter]
      congr 1
      ext z
      simp only [allPairs, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨h1, h2⟩, hlt⟩
        exact ⟨⟨⟨hSsub h1, hSsub h2⟩, hlt⟩, h1, h2⟩
      · rintro ⟨⟨_, hlt⟩, h1, h2⟩
        exact ⟨⟨h1, h2⟩, hlt⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfiber_card : ∀ z ∈ allPairs,
      ((I.powersetCard k).filter (fun S => z.1 ∈ S ∧ z.2 ∈ S)).card ≤ L ^ (k - 2) := by
    intro z hz
    obtain ⟨hzp, hlt⟩ := Finset.mem_filter.mp hz
    let Fz := (I.powersetCard k).filter (fun S => z.1 ∈ S ∧ z.2 ∈ S)
    let f (S : Finset ℕ) : Finset ℕ := (S.erase z.1).erase z.2
    have hmaps : ∀ S ∈ Fz, f S ∈ I.powersetCard (k - 2) := by
      intro S hS
      obtain ⟨hSp, hz1, hz2⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSp
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hSsub
      · have hz2' : z.2 ∈ S.erase z.1 := Finset.mem_erase.mpr ⟨ne_of_gt hlt, hz2⟩
        rw [Finset.card_erase_of_mem hz2', Finset.card_erase_of_mem hz1, hScard]
        omega
    have hinj : Set.InjOn f (Fz : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp hS1
      obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp hS2
      ext x
      by_cases hx1 : x = z.1
      · subst hx1; simp [h1a, h2a]
      · by_cases hx2 : x = z.2
        · subst hx2; simp [h1b, h2b]
        · have hmem : x ∈ f S1 ↔ x ∈ f S2 := by rw [heq]
          simpa [f, hx1, hx2] using hmem
    have hle1 : Fz.card ≤ (I.powersetCard (k - 2)).card :=
      Finset.card_le_card_of_injOn f hmaps hinj
    have hle2 : (I.powersetCard (k - 2)).card ≤ L ^ (k - 2) := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      have hIcard : L + 1 - 1 = L := by omega
      rw [hIcard]
      exact Nat.choose_le_pow L (k - 2)
    exact hle1.trans hle2
  have hallPairs_sum : (∑ z ∈ allPairs, shiftFactor24 (z.2 - z.1)) ≤ (L : ℝ) * ∑ h ∈ I, shiftFactor24 h := by
    have hmaps : ∀ z ∈ allPairs, z.2 - z.1 ∈ I := by
      intro z hz
      obtain ⟨hzp, hlt⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzp
      have := Finset.mem_Icc.mp h1
      have := Finset.mem_Icc.mp h2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hh
    have hconst : ∑ z ∈ allPairs.filter (fun z => z.2 - z.1 = h), shiftFactor24 (z.2 - z.1) =
        ((allPairs.filter (fun z => z.2 - z.1 = h)).card : ℝ) * shiftFactor24 h := by
      have hcongr : ∑ z ∈ allPairs.filter (fun z => z.2 - z.1 = h), shiftFactor24 (z.2 - z.1) =
          ∑ _z ∈ allPairs.filter (fun z => z.2 - z.1 = h), shiftFactor24 h := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    apply mul_le_mul_of_nonneg_right _ (by linarith [shiftFactor24_ge_one h])
    have hcard_h : (allPairs.filter (fun z => z.2 - z.1 = h)).card ≤ L := by
      have h1 : (allPairs.filter (fun z => z.2 - z.1 = h)).card ≤ I.card := by
        apply Finset.card_le_card_of_injOn (fun z => z.1)
        · intro z hz
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
        · intro z1 hz1 z2 hz2 heq
          dsimp only at heq
          have hd1 := (Finset.mem_filter.mp hz1).2
          have hd2 := (Finset.mem_filter.mp hz2).2
          have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).2
          have hl2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2
          ext
          · exact heq
          · omega
      simpa [I, Nat.card_Icc] using h1
    exact_mod_cast hcard_h
  have hdouble_le : (∑ S ∈ I.powersetCard k,
      ∑ z ∈ (S ×ˢ S).filter (fun z => z.1 < z.2), shiftFactor24 (z.2 - z.1)) ≤
      A * (L : ℝ) ^ k := by
    rw [hswap]
    have h1 : (∑ z ∈ allPairs,
        (((I.powersetCard k).filter (fun S => z.1 ∈ S ∧ z.2 ∈ S)).card : ℝ) * shiftFactor24 (z.2 - z.1)) ≤
        (L : ℝ) ^ (k - 2) * ∑ z ∈ allPairs, shiftFactor24 (z.2 - z.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      apply mul_le_mul_of_nonneg_right _ (by linarith [shiftFactor24_ge_one (z.2 - z.1)])
      exact_mod_cast hfiber_card z hz
    have h2 : (L : ℝ) ^ (k - 2) * ∑ z ∈ allPairs, shiftFactor24 (z.2 - z.1) ≤
        (L : ℝ) ^ (k - 2) * ((L : ℝ) * (A * (L : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hallPairs_sum.trans (mul_le_mul_of_nonneg_left (hA L) (Nat.cast_nonneg L))
    have hpow : (L : ℝ) ^ (k - 2) * ((L : ℝ) * (A * (L : ℝ))) = A * (L : ℝ) ^ k := by
      have hk : k - 2 + 2 = k := by omega
      calc (L : ℝ) ^ (k - 2) * ((L : ℝ) * (A * (L : ℝ)))
          = A * ((L : ℝ) ^ (k - 2) * (L : ℝ) ^ 2) := by ring
        _ = A * (L : ℝ) ^ (k - 2 + 2) := by rw [← pow_add]
        _ = A * (L : ℝ) ^ k := by rw [hk]
    linarith [h1, h2, hpow]
  have hLpow : (L : ℝ) ^ k ≤ (Real.log (X : ℝ)) ^ k / (Real.log 2) ^ k := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le k
  calc ((∑ S ∈ I.powersetCard k,
        (U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))).card : ℕ) : ℝ)
      ≤ (405 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) * (A * (L : ℝ) ^ k) :=
        hsum1.trans (mul_le_mul_of_nonneg_left hdouble_le (by positivity))
    _ ≤ (405 * (20 : ℝ) ^ k) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
        (A * ((Real.log (X : ℝ)) ^ k / (Real.log 2) ^ k)) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLpow hApos.le) (by positivity)
    _ = ((405 * (20 : ℝ) ^ k) * A / (Real.log 2) ^ k) * (X : ℝ) := by
      have hlk : (Real.log (X : ℝ)) ^ k ≠ 0 := (pow_pos hlogX k).ne'
      have hl2k : (Real.log 2) ^ k ≠ 0 := (pow_pos hlog2 k).ne'
      field_simp [hlk, hl2k]

private lemma band_sum_le_powersetCard {L i j : ℕ} (U : Finset ℕ) :
    let x6 := Finset.Icc 1 (L / 2)
    let x7 := Finset.Icc (L / 2 + 1) L
    (∑ s ∈ x6.powersetCard i, ∑ t ∈ x7.powersetCard j,
      (U.filter (fun n => ∀ e ∈ s ∪ t, Nat.Prime (n - 2 ^ e))).card) ≤
    ∑ S ∈ (Finset.Icc 1 L).powersetCard (i + j),
      (U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))).card := by
  classical
  intro x6 x7
  have hdisj : Disjoint x6 x7 := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have := Finset.mem_Icc.mp h1
    have := Finset.mem_Icc.mp h2
    omega
  have hx6_sub : x6 ⊆ Finset.Icc 1 L := Finset.Icc_subset_Icc_right (Nat.div_le_self L 2)
  have hx7_sub : x7 ⊆ Finset.Icc 1 L := Finset.Icc_subset_Icc_left (by omega)
  let P := x6.powersetCard i ×ˢ x7.powersetCard j
  let f (z : Finset ℕ × Finset ℕ) : Finset ℕ := z.1 ∪ z.2
  have hmaps : ∀ z ∈ P, f z ∈ (Finset.Icc 1 L).powersetCard (i + j) := by
    rintro ⟨s, t⟩ hz
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.mp ht
    have hst : Disjoint s t := Disjoint.mono hs_sub ht_sub hdisj
    refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hs_sub.trans hx6_sub) (ht_sub.trans hx7_sub), ?_⟩
    rw [Finset.card_union_of_disjoint hst, hs_card, ht_card]
  have hinj : Set.InjOn f (P : Set (Finset ℕ × Finset ℕ)) := by
    rintro ⟨s1, t1⟩ hz1 ⟨s2, t2⟩ hz2 heq
    have hs1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hz1).1).1
    have ht1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hz1).2).1
    have hs2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hz2).1).1
    have ht2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hz2).2).1
    dsimp [f] at heq
    have hs_eq : s1 = s2 := by
      ext e
      constructor
      · intro he
        have hu : e ∈ s2 ∪ t2 := heq ▸ Finset.mem_union_left t1 he
        rcases Finset.mem_union.mp hu with h | h
        · exact h
        · exact absurd (ht2 h) (Finset.disjoint_left.mp hdisj (hs1 he))
      · intro he
        have hu : e ∈ s1 ∪ t1 := heq.symm ▸ Finset.mem_union_left t2 he
        rcases Finset.mem_union.mp hu with h | h
        · exact h
        · exact absurd (ht1 h) (Finset.disjoint_left.mp hdisj (hs2 he))
    have ht_eq : t1 = t2 := by
      ext e
      constructor
      · intro he
        have hu : e ∈ s2 ∪ t2 := heq ▸ Finset.mem_union_right s1 he
        rcases Finset.mem_union.mp hu with h | h
        · exact absurd (ht1 he) (Finset.disjoint_left.mp hdisj (hs2 h))
        · exact h
      · intro he
        have hu : e ∈ s1 ∪ t1 := heq.symm ▸ Finset.mem_union_right s2 he
        rcases Finset.mem_union.mp hu with h | h
        · exact absurd (ht2 he) (Finset.disjoint_left.mp hdisj (hs1 h))
        · exact h
    exact Prod.ext hs_eq ht_eq
  rw [← Finset.sum_product']
  calc (∑ z ∈ P, (U.filter (fun n => ∀ e ∈ f z, Nat.Prime (n - 2 ^ e))).card)
      = ∑ S ∈ P.image f, (U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))).card :=
        (Finset.sum_image (f := fun S : Finset ℕ =>
          (U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))).card) hinj).symm
    _ ≤ ∑ S ∈ (Finset.Icc 1 L).powersetCard (i + j),
        (U.filter (fun n => ∀ e ∈ S, Nat.Prime (n - 2 ^ e))).card :=
      Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)

end Taskee85e325Aux

theorem Conjectures.Cuts.Taskee85e3257901bf23d97e2498 : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := Nat.log (2 : ℕ) x3 / (2 : ℕ);         have x6 : Finset ℕ := Finset.Icc (1 : ℕ) (x5 / (2 : ℕ));         have x7 : Finset ℕ := Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) x5;         have x8 : Finset ℕ := Finset.filter Odd (Finset.Ico x3 ((2 : ℕ) * x3));         have x9 : ℕ → ℕ → ℕ := fun (x9 x10 : ℕ) => ∑ x11 ∈ Finset.powersetCard x9 x6, ∑ x12 ∈ Finset.powersetCard x10 x7, {x13 ∈ x8 | ∀ x14 ∈ x11 ∪ x12, Nat.Prime (x13 - (2 : ℕ) ^ x14)}.card;         ↑(x9 (1 : ℕ) (1 : ℕ) + (2 : ℕ) * x9 (2 : ℕ) (1 : ℕ) + (2 : ℕ) * x9 (1 : ℕ) (2 : ℕ) + (4 : ℕ) * x9 (2 : ℕ) (2 : ℕ)) ≤ x1 * ↑x3) := by
  obtain ⟨D2, hD2, h2⟩ := Taskee85e325Aux.powersetCard_sieve_sum_bound 2 (by omega) (by omega)
  obtain ⟨D3, hD3, h3⟩ := Taskee85e325Aux.powersetCard_sieve_sum_bound 3 (by omega) (by omega)
  obtain ⟨D4, hD4, h4⟩ := Taskee85e325Aux.powersetCard_sieve_sum_bound 4 (by omega) (by omega)
  refine ⟨D2 + 4 * D3 + 4 * D4, by positivity, 2 ^ 64, ?_⟩
  intro X hX
  dsimp only
  let L := Nat.log 2 X / 2
  let U := Finset.filter Odd (Finset.Ico X (2 * X))
  have hb11 : ((∑ x11 ∈ Finset.powersetCard 1 (Finset.Icc 1 (L / 2)),
      ∑ x12 ∈ Finset.powersetCard 1 (Finset.Icc (L / 2 + 1) L),
        {x13 ∈ U | ∀ x14 ∈ x11 ∪ x12, Nat.Prime (x13 - 2 ^ x14)}.card : ℕ) : ℝ) ≤ D2 * (X : ℝ) := by
    exact (Nat.cast_le.mpr (Taskee85e325Aux.band_sum_le_powersetCard (L := L) (i := 1) (j := 1) U)).trans (h2 X hX)
  have hb21 : ((∑ x11 ∈ Finset.powersetCard 2 (Finset.Icc 1 (L / 2)),
      ∑ x12 ∈ Finset.powersetCard 1 (Finset.Icc (L / 2 + 1) L),
        {x13 ∈ U | ∀ x14 ∈ x11 ∪ x12, Nat.Prime (x13 - 2 ^ x14)}.card : ℕ) : ℝ) ≤ D3 * (X : ℝ) := by
    exact (Nat.cast_le.mpr (Taskee85e325Aux.band_sum_le_powersetCard (L := L) (i := 2) (j := 1) U)).trans (h3 X hX)
  have hb12 : ((∑ x11 ∈ Finset.powersetCard 1 (Finset.Icc 1 (L / 2)),
      ∑ x12 ∈ Finset.powersetCard 2 (Finset.Icc (L / 2 + 1) L),
        {x13 ∈ U | ∀ x14 ∈ x11 ∪ x12, Nat.Prime (x13 - 2 ^ x14)}.card : ℕ) : ℝ) ≤ D3 * (X : ℝ) := by
    exact (Nat.cast_le.mpr (Taskee85e325Aux.band_sum_le_powersetCard (L := L) (i := 1) (j := 2) U)).trans (h3 X hX)
  have hb22 : ((∑ x11 ∈ Finset.powersetCard 2 (Finset.Icc 1 (L / 2)),
      ∑ x12 ∈ Finset.powersetCard 2 (Finset.Icc (L / 2 + 1) L),
        {x13 ∈ U | ∀ x14 ∈ x11 ∪ x12, Nat.Prime (x13 - 2 ^ x14)}.card : ℕ) : ℝ) ≤ D4 * (X : ℝ) := by
    exact (Nat.cast_le.mpr (Taskee85e325Aux.band_sum_le_powersetCard (L := L) (i := 2) (j := 2) U)).trans (h4 X hX)
  push_cast at hb11 hb21 hb12 hb22 ⊢
  linarith
