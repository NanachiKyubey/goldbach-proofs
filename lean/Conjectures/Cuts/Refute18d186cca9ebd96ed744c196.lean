import Mathlib

/-!
# Refutation of L-goldbach-cut-d1675c8c355d6a5c8169b687

The assigned statement bounds the mean square of the Goldbach representation count G(m) over the
window of even numbers in [n-h, n] by card * (n / (log n)^2)^2 * h^(-x7), for some 0 < x7 < 1 and
all n >= x8, h in the range n^(7/120 + x1) <= h <= n.  With x1 = 1/2 the range allows h = n, so
the window is every even m <= n; there the deviation of G(m) from the window mean is of the order
of the mean itself, and no factor n^(-x7) with x7 > 0 can be gained.  The statement is therefore
false, and this file proves its negation.

Outline of the counterexample (x1 = 1/2, x9 = x10 = n, n above an explicit threshold that covers
every x7 and every x8):

* pair_count and pair_lower: Chebyshev's bound pi b >= b log 2 / log b gives at least
  c n^2 / (log n)^2 pairs of primes p <= n/4, q <= 3n/4, each counted by some G(p+q) with
  p + q <= n even, so the window mean mu is at least kappa n / (log n)^2.
* lhs_lower: every even m <= mu/2 - 1 has G m <= m + 1 <= mu/2, hence (G m - mu)^2 >= (mu/2)^2,
  and there are at least mu/8 such m, so the left side is at least mu^3 / 32.
* rhs_upper: the right side is at most 2 n^3 / ((log n)^4 * n^x7).
* Since n^x7 beats (log n)^2 eventually, the two bounds cross.

Adapted from the earlier attempts of workers w323 and w387 on this lemma
(their scratch/refute.lean and scratch/refutation.lean); the helpers are unchanged, the final
theorem is stated against the recorded statement copied verbatim and under the module name, so
the file can be judged in refute mode as it stands.
-/

namespace Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux

/-! Definitions mirroring the `have` bindings of the lemma statement. -/

def Sset (n h : ℕ) : Finset ℕ := (Finset.Icc (n - h) n).filter Even

def Gc (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

noncomputable def Tsum (n h : ℕ) : ℝ := ∑ m ∈ Sset n h, (Gc m : ℝ)

noncomputable def Lhs (n h : ℕ) : ℝ :=
  ∑ m ∈ Sset n h, ((Gc m : ℝ) - Tsum n h / ((Sset n h).card : ℝ)) ^ (2 : ℕ)

noncomputable def Rhs (n h : ℕ) (x7 : ℝ) : ℝ :=
  ((Sset n h).card : ℝ) * (((n : ℝ) / Real.log (n : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ)) *
    (h : ℝ) ^ (-x7)

/-! Basic facts. -/

lemma Sset_self (n : ℕ) : Sset n n = (Finset.Icc 0 n).filter Even := by
  simp [Sset]

lemma Gc_le (m : ℕ) : Gc m ≤ m + 1 := by
  calc Gc m ≤ (Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = m + 1 := Finset.card_range _

lemma mem_Sset_le {n m : ℕ} (hm : m ∈ Sset n n) : m ≤ n := by
  rw [Sset_self, Finset.mem_filter, Finset.mem_Icc] at hm
  exact hm.1.2

lemma card_le (n : ℕ) : (Sset n n).card ≤ n + 1 := by
  rw [Sset_self]
  calc ((Finset.Icc 0 n).filter Even).card ≤ (Finset.Icc 0 n).card := Finset.card_filter_le _ _
    _ = n + 1 := by simp

lemma card_pos (n : ℕ) : 0 < (Sset n n).card := by
  rw [Sset_self]
  have : (0 : ℕ) ∈ (Finset.Icc 0 n).filter Even :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, ⟨0, rfl⟩⟩
  exact Finset.card_pos.mpr ⟨0, this⟩

lemma mu_upper (n : ℕ) : Tsum n n / ((Sset n n).card : ℝ) ≤ (n : ℝ) + 1 := by
  have hpos : (0 : ℝ) < ((Sset n n).card : ℝ) := by exact_mod_cast card_pos n
  have hsum : Tsum n n ≤ ((Sset n n).card : ℝ) * ((n : ℝ) + 1) := by
    calc Tsum n n = ∑ m ∈ Sset n n, (Gc m : ℝ) := rfl
      _ ≤ ∑ _m ∈ Sset n n, ((n : ℝ) + 1) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have : Gc m ≤ n + 1 := le_trans (Gc_le m) (by have := mem_Sset_le hm; omega)
          exact_mod_cast this
      _ = ((Sset n n).card : ℝ) * ((n : ℝ) + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [div_le_iff₀ hpos]
  linarith

/-! The number of prime pairs with sum at most `n` is of order `n^2 / (log n)^2`. -/

lemma cheb (b : ℕ) (hb : 7 ≤ b) :
    (b : ℝ) * Real.log 2 / Real.log (b : ℝ) ≤ (Nat.primeCounting b : ℝ) := by
  have h1 : (b : ℝ) * Real.log 2 ≤ Chebyshev.psi (b : ℝ) :=
    Chebyshev.psi_ge_of_seven_le hb
  have h2 : Chebyshev.psi (b : ℝ) ≤ (Nat.primeCounting b : ℝ) * Real.log (b : ℝ) :=
    Chebyshev.psi_le_primeCounting_mul_log b
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  rw [div_le_iff₀ hlog]
  linarith

lemma primeCounting_eq_card (b : ℕ) :
    Nat.primeCounting b = ((Finset.range (b + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma card_primes_Icc_ge (b : ℕ) (hb : 3 ≤ b) :
    (Nat.primeCounting b : ℝ) - 1 ≤ (((Finset.Icc 3 b).filter Nat.Prime).card : ℝ) := by
  have h2 : (2 : ℕ) ∉ (Finset.Icc 3 b).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Icc]; omega
  have hsub : (Finset.range (b + 1)).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc 3 b).filter Nat.Prime) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · refine Or.inr ⟨⟨?_, ?_⟩, hp.2⟩
      · have := Nat.Prime.two_le hp.2; omega
      · omega
  have hc : Nat.primeCounting b ≤ ((Finset.Icc 3 b).filter Nat.Prime).card + 1 := by
    rw [primeCounting_eq_card]
    calc ((Finset.range (b + 1)).filter Nat.Prime).card
        ≤ (insert 2 ((Finset.Icc 3 b).filter Nat.Prime)).card := Finset.card_le_card hsub
      _ = ((Finset.Icc 3 b).filter Nat.Prime).card + 1 := by
          rw [Finset.card_insert_of_notMem h2]
  have hc' : (Nat.primeCounting b : ℝ) ≤ (((Finset.Icc 3 b).filter Nat.Prime).card : ℝ) + 1 := by
    exact_mod_cast hc
  linarith

lemma mul4_le_of_le_div4 {a n : ℕ} (h : a ≤ n / 4) : 4 * a ≤ n := by omega

lemma mul4_le_of_le_div34 {a n : ℕ} (h : a ≤ 3 * n / 4) : 4 * a ≤ 3 * n := by omega

lemma add_le_of_mul4 {a b n : ℕ} (h1 : 4 * a ≤ n) (h2 : 4 * b ≤ 3 * n) : a + b ≤ n := by
  have h : 4 * (a + b) ≤ 4 * n := by omega
  exact Nat.le_of_mul_le_mul_left h (by decide)

lemma pair_count (n : ℕ) :
    (((Finset.Icc 3 (n / 4)).filter Nat.Prime).card : ℝ) *
      (((Finset.Icc 3 (3 * n / 4)).filter Nat.Prime).card : ℝ) ≤ Tsum n n := by
  set P1 := (Finset.Icc 3 (n / 4)).filter Nat.Prime
  set P2 := (Finset.Icc 3 (3 * n / 4)).filter Nat.Prime
  set D := (Sset n n).sigma
    (fun m => (Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p)))
  set f : ℕ × ℕ → Σ _ : ℕ, ℕ := fun pq => ⟨pq.1 + pq.2, pq.1⟩
  have hD : (D.card : ℝ) = Tsum n n := by
    unfold Tsum
    rw [Finset.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rfl
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a.1 + a.2 = b.1 + b.2 := congrArg (fun x : Σ _ : ℕ, ℕ => x.1) hab
    have h2 : a.1 = b.1 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) hab
    have h3 : a.2 = b.2 := by omega
    exact Prod.ext h2 h3
  have himg : (P1 ×ˢ P2).image f ⊆ D := by
    intro x hx
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_product] at hpq
    have hp := (Finset.mem_filter.mp hpq.1).2
    have hq := (Finset.mem_filter.mp hpq.2).2
    have hp1 := (Finset.mem_filter.mp hpq.1).1
    have hq1 := (Finset.mem_filter.mp hpq.2).1
    rw [Finset.mem_Icc] at hp1 hq1
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · rw [Sset_self, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
      · exact add_le_of_mul4 (mul4_le_of_le_div4 hp1.2) (mul4_le_of_le_div34 hq1.2)
      · have hodd1 : Odd pq.1 := Nat.Prime.odd_of_ne_two hp (by omega)
        have hodd2 : Odd pq.2 := Nat.Prime.odd_of_ne_two hq (by omega)
        exact hodd1.add_odd hodd2
    · rw [Finset.mem_filter, Finset.mem_range]
      dsimp [f]
      refine ⟨by omega, hp, ?_⟩
      have : pq.1 + pq.2 - pq.1 = pq.2 := by omega
      rw [this]; exact hq
  have hle : (P1 ×ˢ P2).card ≤ D.card := by
    calc (P1 ×ˢ P2).card = ((P1 ×ˢ P2).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ D.card := Finset.card_le_card himg
  have hprod : (P1.card : ℝ) * (P2.card : ℝ) = ((P1 ×ˢ P2).card : ℝ) := by
    rw [Finset.card_product]; push_cast; rfl
  rw [hprod, ← hD]
  exact_mod_cast hle

/-! Casts of natural divisions. -/

lemma div4_cast (n : ℕ) (hn : 20 ≤ n) : (n : ℝ) / 5 ≤ ((n / 4 : ℕ) : ℝ) := by
  have h := Nat.div_add_mod n 4
  have hm : n % 4 ≤ 3 := by have := Nat.mod_lt n (by decide : (0 : ℕ) < 4); omega
  have h1 : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
  have h2 : ((n % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hm
  have h3 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma div34_cast (n : ℕ) (hn : 4 ≤ n) : (n : ℝ) / 2 ≤ ((3 * n / 4 : ℕ) : ℝ) := by
  have h := Nat.div_add_mod (3 * n) 4
  have hm : (3 * n) % 4 ≤ 3 := by have := Nat.mod_lt (3 * n) (by decide : (0 : ℕ) < 4); omega
  have h1 : (4 : ℝ) * ((3 * n / 4 : ℕ) : ℝ) + (((3 * n) % 4 : ℕ) : ℝ) = (3 * n : ℝ) := by
    exact_mod_cast h
  have h2 : (((3 * n) % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hm
  have h3 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma log_le_rpow_half (n : ℕ) : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hε : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
  have h := Real.log_le_rpow_div (Nat.cast_nonneg n) hε
  linarith

lemma log_le_rpow_div' (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε :=
  Real.log_le_rpow_div (Nat.cast_nonneg n) hε

/-! Order of magnitude of the prime-pair count. -/

lemma pair_lower (n : ℕ) (hn : 1000 ≤ n) (hE : (n : ℝ) ^ ((3 : ℝ) / 4) ≥ 40 / Real.log 2) :
    (Real.log 2) ^ 2 * (n : ℝ) ^ 2 / (40 * (Real.log (n : ℝ)) ^ 2) ≤ Tsum n n := by
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb1 : (7 : ℕ) ≤ n / 4 := by omega
  have hb2 : (7 : ℕ) ≤ 3 * n / 4 := by omega
  have hc1 := cheb (n / 4) hb1
  have hc2 := cheb (3 * n / 4) hb2
  have hd1 : (n : ℝ) / 5 ≤ ((n / 4 : ℕ) : ℝ) := div4_cast n (by omega)
  have hd2 : (n : ℝ) / 2 ≤ ((3 * n / 4 : ℕ) : ℝ) := div34_cast n (by omega)
  have hl1 : Real.log ((n / 4 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self n 4)
  have hl2 : Real.log ((3 * n / 4 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 3 * n / 4 ≤ n))
  have hb1r : (1 : ℝ) < ((n / 4 : ℕ) : ℝ) := by rw [Nat.one_lt_cast]; omega
  have hb2r : (1 : ℝ) < ((3 * n / 4 : ℕ) : ℝ) := by rw [Nat.one_lt_cast]; omega
  have hl1pos : 0 < Real.log ((n / 4 : ℕ) : ℝ) := Real.log_pos hb1r
  have hl2pos : 0 < Real.log ((3 * n / 4 : ℕ) : ℝ) := Real.log_pos hb2r
  -- lower bounds in terms of log n
  have key1 : (n : ℝ) / 5 * Real.log 2 / Real.log (n : ℝ) ≤
      ((n / 4 : ℕ) : ℝ) * Real.log 2 / Real.log ((n / 4 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hlogn hl1pos]
    have hA : (n : ℝ) / 5 * Real.log ((n / 4 : ℕ) : ℝ) ≤
        ((n / 4 : ℕ) : ℝ) * Real.log ((n / 4 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hd1 hl1pos.le
    have hB : ((n / 4 : ℕ) : ℝ) * Real.log ((n / 4 : ℕ) : ℝ) ≤
        ((n / 4 : ℕ) : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hl1 (by positivity)
    have hC : (n : ℝ) / 5 * Real.log 2 * Real.log ((n / 4 : ℕ) : ℝ) ≤
        (n : ℝ) / 5 * Real.log ((n / 4 : ℕ) : ℝ) * Real.log 2 := by
      nlinarith [hlog2, hl1pos]
    nlinarith [hA, hB, hC]
  have key2 : (n : ℝ) / 2 * Real.log 2 / Real.log (n : ℝ) ≤
      ((3 * n / 4 : ℕ) : ℝ) * Real.log 2 / Real.log ((3 * n / 4 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hlogn hl2pos]
    have hA : (n : ℝ) / 2 * Real.log ((3 * n / 4 : ℕ) : ℝ) ≤
        ((3 * n / 4 : ℕ) : ℝ) * Real.log ((3 * n / 4 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hd2 hl2pos.le
    have hB : ((3 * n / 4 : ℕ) : ℝ) * Real.log ((3 * n / 4 : ℕ) : ℝ) ≤
        ((3 * n / 4 : ℕ) : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hl2 (by positivity)
    have hC : (n : ℝ) / 2 * Real.log 2 * Real.log ((3 * n / 4 : ℕ) : ℝ) ≤
        (n : ℝ) / 2 * Real.log ((3 * n / 4 : ℕ) : ℝ) * Real.log 2 := by
      nlinarith [hlog2, hl2pos]
    nlinarith [hA, hB, hC]
  -- absorb the `- 1`
  have hE' : (n : ℝ) * Real.log 2 ≥ 10 * Real.log (n : ℝ) := by
    have hlog := log_le_rpow_half n
    have h4 : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have hpos4 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
    have hE' : 40 / Real.log 2 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := hE
    have h40 : 40 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log 2 := by
      rw [div_le_iff₀ hlog2] at hE'; linarith
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 4) * 40 ≤
        (n : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ ((3 : ℝ) / 4) * Real.log 2) :=
      mul_le_mul_of_nonneg_left h40 hpos4.le
    have hkey : 40 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) * Real.log 2 := by
      calc 40 * (n : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ ((3 : ℝ) / 4) * Real.log 2) := by linarith
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)) * Real.log 2 := by ring
        _ = (n : ℝ) * Real.log 2 := by rw [h4]
    linarith
  have hrel1 : (n : ℝ) / 5 * Real.log 2 / Real.log (n : ℝ) =
      2 * ((n : ℝ) / 10 * Real.log 2 / Real.log (n : ℝ)) := by ring
  have hrel2 : (n : ℝ) / 2 * Real.log 2 / Real.log (n : ℝ) =
      2 * ((n : ℝ) / 4 * Real.log 2 / Real.log (n : ℝ)) := by ring
  have ha1 : (n : ℝ) / 10 * Real.log 2 / Real.log (n : ℝ) ≤
      (Nat.primeCounting (n / 4) : ℝ) - 1 := by
    have hc1' : (n : ℝ) / 5 * Real.log 2 / Real.log (n : ℝ) ≤
        (Nat.primeCounting (n / 4) : ℝ) := le_trans key1 hc1
    have h10 : 1 ≤ (n : ℝ) / 10 * Real.log 2 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogn]
      linarith
    linarith
  have ha2 : (n : ℝ) / 4 * Real.log 2 / Real.log (n : ℝ) ≤
      (Nat.primeCounting (3 * n / 4) : ℝ) - 1 := by
    have hc2' : (n : ℝ) / 2 * Real.log 2 / Real.log (n : ℝ) ≤
        (Nat.primeCounting (3 * n / 4) : ℝ) := le_trans key2 hc2
    have h10 : 1 ≤ (n : ℝ) / 4 * Real.log 2 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogn]
      linarith
    linarith
  have hX1 : 0 ≤ (n : ℝ) / 10 * Real.log 2 / Real.log (n : ℝ) :=
    div_nonneg (by nlinarith [hlog2]) hlogn.le
  have hX2 : 0 ≤ (n : ℝ) / 4 * Real.log 2 / Real.log (n : ℝ) :=
    div_nonneg (by nlinarith [hlog2]) hlogn.le
  have hprod : (n : ℝ) / 10 * Real.log 2 / Real.log (n : ℝ) *
      ((n : ℝ) / 4 * Real.log 2 / Real.log (n : ℝ)) ≤
      ((Nat.primeCounting (n / 4) : ℝ) - 1) * ((Nat.primeCounting (3 * n / 4) : ℝ) - 1) :=
    mul_le_mul ha1 ha2 hX2 (by linarith [ha1, hX1])
  have hpc := pair_count n
  have hcards : ((Nat.primeCounting (n / 4) : ℝ) - 1) * ((Nat.primeCounting (3 * n / 4) : ℝ) - 1) ≤
      (((Finset.Icc 3 (n / 4)).filter Nat.Prime).card : ℝ) *
        (((Finset.Icc 3 (3 * n / 4)).filter Nat.Prime).card : ℝ) := by
    have c1 := card_primes_Icc_ge (n / 4) (by omega)
    have c2 := card_primes_Icc_ge (3 * n / 4) (by omega)
    exact mul_le_mul c1 c2 (by linarith [ha2, hX2]) (by positivity)
  have hfinal : (n : ℝ) / 10 * Real.log 2 / Real.log (n : ℝ) *
      ((n : ℝ) / 4 * Real.log 2 / Real.log (n : ℝ)) =
      (Real.log 2) ^ 2 * (n : ℝ) ^ 2 / (40 * (Real.log (n : ℝ)) ^ 2) := by
    field_simp
    ring
  linarith

/-! The window mean and the variance. -/

noncomputable def κ : ℝ := (Real.log 2) ^ 2 / 80

lemma κ_pos : 0 < κ := by unfold κ; positivity

lemma mu_lower (n : ℕ) (hn : 1000 ≤ n) (hE : (n : ℝ) ^ ((3 : ℝ) / 4) ≥ 40 / Real.log 2) :
    κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ Tsum n n / ((Sset n n).card : ℝ) := by
  have hpair := pair_lower n hn hE
  have hcard : ((Sset n n).card : ℝ) ≤ 2 * (n : ℝ) := by
    have h := card_le n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : ((Sset n n).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hpos : (0 : ℝ) < ((Sset n n).card : ℝ) := by exact_mod_cast card_pos n
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hpos]
  have h2 : κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * ((Sset n n).card : ℝ) ≤
      κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ)) := by
    have : 0 ≤ κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
      div_nonneg (by unfold κ; positivity) (by positivity)
    nlinarith
  have h3 : κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ)) =
      (Real.log 2) ^ 2 * (n : ℝ) ^ 2 / (40 * (Real.log (n : ℝ)) ^ 2) := by
    unfold κ; field_simp; ring
  linarith

lemma lhs_lower (n : ℕ) (hμ : 12 ≤ Tsum n n / ((Sset n n).card : ℝ)) :
    (Tsum n n / ((Sset n n).card : ℝ)) ^ 3 / 32 ≤ Lhs n n := by
  set μ := Tsum n n / ((Sset n n).card : ℝ) with hμdef
  have hμpos : 0 < μ := by linarith
  have hμ12 : 12 ≤ μ := hμ
  have hμup : μ ≤ (n : ℝ) + 1 := mu_upper n
  set A := (Sset n n).filter (fun m : ℕ => (m : ℝ) + 1 ≤ μ / 2)
  have hAsub : A ⊆ Sset n n := Finset.filter_subset _ _
  have hterm : ∀ m ∈ A, (μ / 2) ^ 2 ≤ ((Gc m : ℝ) - μ) ^ 2 := by
    intro m hm
    rw [Finset.mem_filter] at hm
    have hG : (Gc m : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Gc_le m
    have hle : (Gc m : ℝ) ≤ μ / 2 := by linarith
    nlinarith
  have hsumA : (A.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ m ∈ A, ((Gc m : ℝ) - μ) ^ 2 := by
    calc (A.card : ℝ) * (μ / 2) ^ 2 = ∑ _m ∈ A, (μ / 2) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ A, ((Gc m : ℝ) - μ) ^ 2 := Finset.sum_le_sum hterm
  have hsumle : ∑ m ∈ A, ((Gc m : ℝ) - μ) ^ 2 ≤ ∑ m ∈ Sset n n, ((Gc m : ℝ) - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun _ _ _ => sq_nonneg _)
  -- the small elements of the window
  set K := ⌊μ / 2 - 1⌋₊
  have hKle : K ≤ n := by
    have h1 : μ / 2 - 1 ≤ (n : ℝ) := by linarith
    have h2 : ⌊μ / 2 - 1⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono h1
    rw [Nat.floor_natCast] at h2
    exact h2
  have hKge : (μ : ℝ) / 2 - 2 ≤ (K : ℝ) := by
    have h := Nat.lt_floor_add_one (μ / 2 - 1)
    push_cast
    linarith
  have hsub : (Finset.Icc 0 K).filter Even ⊆ A := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Sset_self, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm.1.1, le_trans hm.1.2 hKle⟩, hm.2⟩
    · have : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm.1.2
      have h2 : (K : ℝ) ≤ μ / 2 - 1 := Nat.floor_le (by linarith)
      linarith
  have hcardK : K / 2 + 1 ≤ ((Finset.Icc 0 K).filter Even).card := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
      intro a b h; dsimp at h; omega
    have himg : (Finset.range (K / 2 + 1)).image (fun k => 2 * k) ⊆
        (Finset.Icc 0 K).filter Even := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
      exact ⟨k, by ring⟩
    calc K / 2 + 1 = (Finset.range (K / 2 + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (K / 2 + 1)).image (fun k => 2 * k)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.Icc 0 K).filter Even).card := Finset.card_le_card himg
  have hcardA : (μ : ℝ) / 8 ≤ (A.card : ℝ) := by
    have h2 : (K / 2 + 1 : ℕ) ≤ A.card := le_trans hcardK (Finset.card_le_card hsub)
    have h3 : ((K / 2 : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : K / 2 ≤ A.card)
    have hdiv : (2 : ℝ) * ((K / 2 : ℕ) : ℝ) + ((K % 2 : ℕ) : ℝ) = (K : ℝ) := by
      exact_mod_cast Nat.div_add_mod K 2
    have hmod : ((K % 2 : ℕ) : ℝ) ≤ 1 := by
      have := Nat.mod_lt K (by decide : (0 : ℕ) < 2)
      exact_mod_cast (by omega : K % 2 ≤ 1)
    linarith
  calc μ ^ 3 / 32 = (μ / 8) * (μ / 2) ^ 2 := by ring
    _ ≤ (A.card : ℝ) * (μ / 2) ^ 2 := mul_le_mul_of_nonneg_right hcardA (sq_nonneg _)
    _ ≤ ∑ m ∈ A, ((Gc m : ℝ) - μ) ^ 2 := hsumA
    _ ≤ ∑ m ∈ Sset n n, ((Gc m : ℝ) - μ) ^ 2 := hsumle
    _ = Lhs n n := rfl

lemma rhs_upper (n : ℕ) (x7 : ℝ) (hn : 2 ≤ n) :
    Rhs n n x7 ≤ 2 * (n : ℝ) ^ 3 / ((Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ x7) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcard : ((Sset n n).card : ℝ) ≤ 2 * (n : ℝ) := by
    have h := card_le n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : ((Sset n n).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hrpow : (n : ℝ) ^ (-x7) = ((n : ℝ) ^ x7)⁻¹ := Real.rpow_neg hnpos.le x7
  have hsq : ((n : ℝ) / Real.log (n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4 := by ring
  have hnn : 0 ≤ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4 := by positivity
  have hinv : 0 ≤ ((n : ℝ) ^ x7)⁻¹ := by positivity
  unfold Rhs
  rw [hrpow, hsq]
  calc ((Sset n n).card : ℝ) * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4) * ((n : ℝ) ^ x7)⁻¹
      ≤ 2 * (n : ℝ) * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4) * ((n : ℝ) ^ x7)⁻¹ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hnn) hinv
        linarith
    _ = 2 * (n : ℝ) ^ 3 / ((Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ x7) := by
        have hP : (n : ℝ) ^ x7 ≠ 0 := (Real.rpow_pos_of_pos hnpos x7).ne'
        have hL : Real.log (n : ℝ) ≠ 0 := hlogn.ne'
        field_simp

lemma eventually_rpow_ge (a : ℝ) (ha : 0 < a) (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ (n : ℝ) ^ a := by
  have h : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ a)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (h.eventually_ge_atTop C)

/-! The refutation. -/

theorem refutation_half (x7 : ℝ) (hx7 : 0 < x7) (_hx7' : x7 < 1) (x8 : ℕ) :
    ∃ x9 x10 : ℕ, x8 ≤ x9 ∧ x10 ≤ x9 ∧
      (x9 : ℝ) ^ ((7 / 120 : ℝ) + 1 / 2) ≤ (x10 : ℝ) ∧
      (x9 : ℝ) ^ (1 / 2 : ℝ) ≤ (x10 : ℝ) ∧
      ¬ (Lhs x9 x10 ≤ Rhs x9 x10 x7) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 < κ := κ_pos
  obtain ⟨N1, hN1⟩ := eventually_rpow_ge ((3 : ℝ) / 4) (by norm_num) (40 / Real.log 2)
  obtain ⟨N2, hN2⟩ := eventually_rpow_ge ((1 : ℝ) / 2) (by norm_num) (256 / κ)
  obtain ⟨N3, hN3⟩ := eventually_rpow_ge (x7 / 2) (by positivity) (2048 / (κ ^ 3 * x7 ^ 2))
  set n := max (max (max N1 N2) N3) (max 1000 x8)
  have hn1000 : 1000 ≤ n := le_trans (le_max_left 1000 x8) (le_max_right _ _)
  have hnx8 : x8 ≤ n := le_trans (le_max_right 1000 x8) (le_max_right _ _)
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left N1 N2) (le_max_left _ N3)) (le_max_left _ _)
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right N1 N2) (le_max_left _ N3)) (le_max_left _ _)
  have hnN3 : N3 ≤ n := le_trans (le_max_right _ N3) (le_max_left _ _)
  have hE : 40 / Real.log 2 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := hN1 n hnN1
  have hsqrt : 256 / κ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hN2 n hnN2
  have hpx : 2048 / (κ ^ 3 * x7 ^ 2) ≤ (n : ℝ) ^ (x7 / 2) := hN3 n hnN3
  have hn1000r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  -- the window mean is of order `n / (log n)^2`
  have hmu : κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ Tsum n n / ((Sset n n).card : ℝ) :=
    mu_lower n hn1000 hE
  have hlog4 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := log_le_rpow_half n
  have hsqhalf : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
    rw [h, ← Real.rpow_mul hnpos.le]
    congr 1
    push_cast
    ring
  have hlogsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      have hA : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hnpos.le _
      nlinarith [hlog4, Real.log_nonneg hn1]
    have h2 : (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
    linarith
  have hnhalf : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hnpos]; norm_num
  have hμ12 : 12 ≤ Tsum n n / ((Sset n n).card : ℝ) := by
    have hpos1 : 0 < 16 * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    have hpos2 : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
    have h2 : κ * (n : ℝ) / (16 * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤
        κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hpos2 hlogsq
    have h3 : κ * (n : ℝ) / (16 * (n : ℝ) ^ ((1 : ℝ) / 2)) =
        κ * (n : ℝ) ^ ((1 : ℝ) / 2) / 16 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc κ * (n : ℝ) * 16 = κ * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) * 16 := by
            linear_combination κ * 16 * hnhalf
        _ = κ * (n : ℝ) ^ ((1 : ℝ) / 2) * (16 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
    have h4 : 256 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * κ := by
      rw [div_le_iff₀ hκ] at hsqrt; linarith
    linarith
  -- the variance is at least a constant times `n^3 / (log n)^6`
  have hL := lhs_lower n hμ12
  have hL' : κ ^ 3 * (n : ℝ) ^ 3 / (32 * (Real.log (n : ℝ)) ^ 6) ≤ Lhs n n := by
    have hμnonneg : 0 ≤ Tsum n n / ((Sset n n).card : ℝ) := by
      have : 0 ≤ κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by positivity
      linarith
    calc κ ^ 3 * (n : ℝ) ^ 3 / (32 * (Real.log (n : ℝ)) ^ 6) =
          (κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ 3 / 32 := by ring
      _ ≤ (Tsum n n / ((Sset n n).card : ℝ)) ^ 3 / 32 := by
          gcongr
      _ ≤ Lhs n n := hL
  -- the right-hand side is smaller
  have hR := rhs_upper n x7 (by omega)
  have hkey : 64 * (Real.log (n : ℝ)) ^ 2 < κ ^ 3 * (n : ℝ) ^ x7 := by
    have hε : 0 < x7 / 4 := by positivity
    have hlogx : Real.log (n : ℝ) ≤ (n : ℝ) ^ (x7 / 4) / (x7 / 4) := log_le_rpow_div' n hε
    have hsqx : ((n : ℝ) ^ (x7 / 4)) ^ 2 = (n : ℝ) ^ (x7 / 2) := by
      have h : ((n : ℝ) ^ (x7 / 4)) ^ 2 = ((n : ℝ) ^ (x7 / 4)) ^ ((2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      rw [h, ← Real.rpow_mul hnpos.le]
      congr 1
      ring
    have hlogsqx : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (x7 / 2) / x7 ^ 2 := by
      have hA : 0 ≤ (n : ℝ) ^ (x7 / 4) := Real.rpow_nonneg hnpos.le _
      have hB : (Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ (x7 / 4) / (x7 / 4)) ^ 2 := by
        nlinarith [hlogx, Real.log_nonneg hn1]
      have hC : ((n : ℝ) ^ (x7 / 4) / (x7 / 4)) ^ 2 = 16 * (n : ℝ) ^ (x7 / 2) / x7 ^ 2 := by
        rw [div_pow, hsqx]; ring
      linarith
    have hpxpos : 0 < (n : ℝ) ^ (x7 / 2) := Real.rpow_pos_of_pos hnpos _
    have hκ3 : 0 < κ ^ 3 * x7 ^ 2 := by positivity
    have hpx' : 2048 ≤ (n : ℝ) ^ (x7 / 2) * (κ ^ 3 * x7 ^ 2) := by
      rw [div_le_iff₀ hκ3] at hpx; linarith
    have hsqx2 : (n : ℝ) ^ x7 = ((n : ℝ) ^ (x7 / 2)) ^ 2 := by
      have h : ((n : ℝ) ^ (x7 / 2)) ^ 2 = ((n : ℝ) ^ (x7 / 2)) ^ ((2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      rw [h, ← Real.rpow_mul hnpos.le]
      congr 1
      ring
    have hx7sq : 0 < x7 ^ 2 := by positivity
    have h1 : (Real.log (n : ℝ)) ^ 2 * x7 ^ 2 ≤ 16 * (n : ℝ) ^ (x7 / 2) := by
      have h := hlogsqx
      rw [le_div_iff₀ hx7sq] at h
      linarith
    have hA : 2048 * (n : ℝ) ^ (x7 / 2) ≤
        ((n : ℝ) ^ (x7 / 2) * (κ ^ 3 * x7 ^ 2)) * (n : ℝ) ^ (x7 / 2) :=
      mul_le_mul_of_nonneg_right hpx' hpxpos.le
    have hB : ((n : ℝ) ^ (x7 / 2) * (κ ^ 3 * x7 ^ 2)) * (n : ℝ) ^ (x7 / 2) =
        κ ^ 3 * x7 ^ 2 * ((n : ℝ) ^ (x7 / 2)) ^ 2 := by ring
    have hC : 64 * (Real.log (n : ℝ)) ^ 2 * x7 ^ 2 ≤ 1024 * (n : ℝ) ^ (x7 / 2) := by linarith
    have hD2 : 64 * (Real.log (n : ℝ)) ^ 2 * x7 ^ 2 <
        κ ^ 3 * ((n : ℝ) ^ (x7 / 2)) ^ 2 * x7 ^ 2 := by linarith
    have hE2 : 64 * (Real.log (n : ℝ)) ^ 2 < κ ^ 3 * ((n : ℝ) ^ (x7 / 2)) ^ 2 := by
      by_contra hle
      have hle' : κ ^ 3 * ((n : ℝ) ^ (x7 / 2)) ^ 2 ≤ 64 * (Real.log (n : ℝ)) ^ 2 := not_lt.mp hle
      have : κ ^ 3 * ((n : ℝ) ^ (x7 / 2)) ^ 2 * x7 ^ 2 ≤
          64 * (Real.log (n : ℝ)) ^ 2 * x7 ^ 2 :=
        mul_le_mul_of_nonneg_right hle' hx7sq.le
      linarith
    have hE3 : κ ^ 3 * (n : ℝ) ^ x7 = κ ^ 3 * ((n : ℝ) ^ (x7 / 2)) ^ 2 := by rw [hsqx2]
    linarith
  have hmain : 2 * (n : ℝ) ^ 3 / ((Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ x7) <
      κ ^ 3 * (n : ℝ) ^ 3 / (32 * (Real.log (n : ℝ)) ^ 6) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hkey
      (by positivity : (0 : ℝ) < (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 4)
    have e1 : 2 * (n : ℝ) ^ 3 * (32 * (Real.log (n : ℝ)) ^ 6) =
        64 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 4) := by ring
    have e2 : κ ^ 3 * (n : ℝ) ^ 3 * ((Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ x7) =
        κ ^ 3 * (n : ℝ) ^ x7 * ((n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 4) := by ring
    linarith
  refine ⟨n, n, hnx8, le_rfl, ?_, ?_, ?_⟩
  · calc (n : ℝ) ^ ((7 / 120 : ℝ) + 1 / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  · calc (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  · linarith

theorem refutation :
    ∃ x1 : ℝ, (0 : ℝ) < x1 ∧ ∀ x7 : ℝ, (0 : ℝ) < x7 → x7 < 1 → ∀ x8 : ℕ,
      ∃ x9 x10 : ℕ, x8 ≤ x9 ∧ x10 ≤ x9 ∧
        (x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (x10 : ℝ) ∧
        (x9 : ℝ) ^ (1 / 2 : ℝ) ≤ (x10 : ℝ) ∧
        ¬ (Lhs x9 x10 ≤ Rhs x9 x10 x7) :=
  ⟨1 / 2, by norm_num, fun x7 h1 h2 x8 => refutation_half x7 h1 h2 x8⟩


end Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux

/-- The negation of the recorded statement, copied verbatim.  Nothing of this file is in scope
here: no open and no declaration of this file, so the statement reads as the checker reads it. -/
theorem Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687 :
    ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x10 : ℝ) → (↑x9 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x10 : ℝ) → ∑ x15 ∈ x3 x9 x10, ((↑(x4 x15) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  intro h
  obtain ⟨x7, hx7pos, hx7lt, x8, hx8⟩ := h (1 / 2) (by norm_num)
  obtain ⟨x9, x10, h1, h2, h3, h4, h5⟩ :=
    Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.refutation_half x7 hx7pos hx7lt x8
  exact h5 (hx8 x9 x10 h1 h2 h3 h4)

open Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux in
theorem Conjectures.Cuts.Refute18d186cca9ebd96ed744c196 : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x10 : ℝ) → (↑x9 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x10 : ℝ) → ∑ x15 ∈ x3 x9 x10, ((↑(x4 x15) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  first
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.refutation
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.refutation_half
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.eventually_rpow_ge
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.rhs_upper
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.lhs_lower
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.mu_lower
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.κ_pos
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.pair_lower
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.log_le_rpow_div'
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.log_le_rpow_half
  | exact Conjectures.Cuts.Taskd1675c8c355d6a5c8169b687_aux.div34_cast
