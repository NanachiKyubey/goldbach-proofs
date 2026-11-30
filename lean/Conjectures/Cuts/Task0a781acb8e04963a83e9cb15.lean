import Mathlib

open Finset ArithmeticFunction

theorem Conjectures.Cuts.Task0a781acb8e04963a83e9cb15 :
    let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    let F := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ 1 < t.2 ∧ t.1 ≤ t.2.minFac ∧ N < t.1^5 ∧ t.1^3 ≤ N ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    ∀ N : ℕ, (C N).sum (fun p => (liouville (N-p) : ℝ)) =
      ((H N).card : ℝ) - (((C N).filter (fun p => (N-p).Prime)).card : ℝ) -
        (F N).sum (fun t => (liouville t.2 : ℝ)) := by
  classical
  intro C H F N
  let sign := fun n : ℕ => (liouville n : ℝ)
  have primeSign (q : ℕ) (hq : q.Prime) : sign q = -1 := by
    change ((liouville q : ℤ) : ℝ) = -1
    rw [liouville_apply hq.ne_zero, cardFactors_apply_prime hq, pow_one]
    norm_num
  have peelSign (q r : ℕ) (hq : q.Prime) : sign (q*r) = -sign r := by
    change ((liouville (q*r) : ℤ) : ℝ) = -sign r
    rw [liouville_apply_mul, Int.cast_mul]
    change sign q * sign r = -sign r
    rw [primeSign q hq, neg_one_mul]
  let P := (C N).filter (fun p => (N-p).Prime)
  let D := (C N).filter (fun p => ¬(N-p).Prime)
  let U := ((range N).product (range N)).filter (fun t =>
    t.1.Prime ∧ 1 < t.2 ∧ t.1 ≤ t.2.minFac ∧ N < t.1^5 ∧
    N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
  let factors := fun p : ℕ => ((N-p).minFac,(N-p)/(N-p).minFac)
  let reflect := fun t : ℕ × ℕ => N-t.1*t.2
  have prodGt {q r : ℕ} (hq : q.Prime) (hr : 1 < r) : 1 < q*r := calc
    1 < q := hq.one_lt
    _ = q*1 := (Nat.mul_one q).symm
    _ ≤ q*r := Nat.mul_le_mul_left _ hr.le
  have least {q r : ℕ} (hq : q.Prime) (hr : 1 < r) (ho : q ≤ r.minFac) :
      (q*r).minFac = q := by
    have hm := Nat.minFac_prime (ne_of_gt (prodGt hq hr))
    apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (show q ∣ q*r from ⟨r,rfl⟩))
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (q*r)) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hm hq).mp h).ge
    · exact ho.trans (Nat.minFac_le_of_dvd hm.two_le h)
  -- Divide each composite complement by its least prime.
  have forward (p : ℕ) (hp : p ∈ D) :
      factors p ∈ U ∧ reflect (factors p) = p ∧ sign (N-p) = -sign (factors p).2 := by
    obtain ⟨hpC,hnp⟩ := mem_filter.mp hp
    obtain ⟨hpr,hprime,hlo,hhi,hgt,hrough⟩ := mem_filter.mp hpC
    have hpN : p < N := mem_range.mp hpr
    let m := N-p
    let q := m.minFac
    let r := m/q
    have hm : 1 < m := hgt
    have hmN : m < N := by dsimp [m]; have := hprime.pos; omega
    have hq : q.Prime := Nat.minFac_prime (ne_of_gt hm)
    have hprod : q*r = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hr : 1 < r := hq.one_lt.trans_le (Nat.minFac_le_div (by omega) hnp)
    have hrd : r ∣ m := ⟨q,hprod.symm.trans (Nat.mul_comm _ _)⟩
    have ho : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (ne_of_gt hr)).two_le
      ((Nat.minFac_dvd r).trans hrd)
    have hqN : q < N := (Nat.le_of_dvd (Nat.zero_lt_one.trans hm) (Nat.minFac_dvd m)).trans_lt hmN
    have hrN : r < N := (Nat.div_le_self m q).trans_lt hmN
    have hback : N-m = p := Nat.sub_sub_self hpN.le
    have low : N < 3*m := by dsimp [m]; omega
    have high : 3*m < 2*N := by dsimp [m]; omega
    have hu : (q,r) ∈ U := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr hqN, mem_range.mpr hrN⟩, hq,hr,ho,hrough,?_,?_,?_⟩
      · change N < 3*(q*r)
        rwa [hprod]
      · change 3*(q*r) < 2*N
        rwa [hprod]
      · change (N-q*r).Prime
        rwa [hprod,hback]
    refine ⟨hu,?_,?_⟩
    · change N-q*r = p
      rwa [hprod]
    · change sign m = -sign r
      calc
        sign m = sign (q*r) := congrArg sign hprod.symm
        _ = -sign r := peelSign q r hq
  -- The condition on the cofactor's least prime makes this factorization unique.
  have backward (t : ℕ × ℕ) (ht : t ∈ U) :
      reflect t ∈ D ∧ factors (reflect t) = t := by
    rcases t with ⟨q,r⟩
    obtain ⟨_,hq,hr,ho,hfive,hlo,hhi,hprime⟩ := mem_filter.mp ht
    dsimp only at hq hr ho hfive hlo hhi hprime
    have hN : q*r ≤ N := by omega
    have hgt := prodGt hq hr
    let p := N-q*r
    have hm : N-p = q*r := Nat.sub_sub_self hN
    have hpN : p < N := by dsimp [p]; omega
    have hlow : N < 3*p := by dsimp [p]; omega
    have hhigh : 3*p < 2*N := by dsimp [p]; omega
    have hmin := least hq hr ho
    have hpC : p ∈ C N := mem_filter.mpr ⟨mem_range.mpr hpN,hprime,hlow,hhigh,
      hm.symm ▸ hgt,by rwa [hm,hmin]⟩
    have hn : ¬(N-p).Prime := by rw [hm]; exact Nat.not_prime_mul hq.ne_one (ne_of_gt hr)
    refine ⟨mem_filter.mpr ⟨hpC,hn⟩,?_⟩
    change ((N-p).minFac,(N-p)/(N-p).minFac) = (q,r)
    rw [hm,hmin,Nat.mul_div_cancel_left r hq.pos]
  have compSum : D.sum (fun p => sign (N-p)) = U.sum (fun t => -sign t.2) :=
    sum_nbij' factors reflect (fun p hp => (forward p hp).1) (fun t ht => (backward t ht).1)
      (fun p hp => (forward p hp).2.1) (fun t ht => (backward t ht).2)
      (fun p hp => (forward p hp).2.2)
  have lowSet : U.filter (fun t => t.1^3 ≤ N) = F N := by
    ext t
    constructor
    · intro ht
      obtain ⟨hu,hcut⟩ := mem_filter.mp ht
      obtain ⟨hb,hq,hr,ho,hf,hl,hh,hp⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hb,hq,hr,ho,hf,hcut,hl,hh,hp⟩
    · intro ht
      obtain ⟨hb,hq,hr,ho,hf,hcut,hl,hh,hp⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hq,hr,ho,hf,hl,hh,hp⟩,hcut⟩
  have highSet : U.filter (fun t => ¬t.1^3 ≤ N) = H N := by
    ext ⟨q,r⟩
    constructor
    · intro ht
      obtain ⟨hu,hcut⟩ := mem_filter.mp ht
      obtain ⟨hb,hq,hr,ho,_,hl,hh,hp⟩ := mem_filter.mp hu
      dsimp only at hq hr ho hl hh hp hcut
      have hprime : r.Prime := by
        by_contra hn
        have hs := (Nat.pow_le_pow_left ho 2).trans (Nat.minFac_sq_le_self (by omega) hn)
        have hc : q^3 ≤ q*r := calc
          q^3 = q*q^2 := by ring
          _ ≤ q*r := Nat.mul_le_mul_left q hs
        omega
      exact mem_filter.mpr ⟨hb,hq,hprime,hprime.minFac_eq ▸ ho,lt_of_not_ge hcut,hl,hh,hp⟩
    · intro ht
      obtain ⟨hb,hq,hr,ho,hcut,hl,hh,hp⟩ := mem_filter.mp ht
      dsimp only at hq hr ho hcut hl hh hp
      have hf : N < q^5 := hcut.trans_le (Nat.pow_le_pow_right hq.pos (by decide : 3 ≤ 5))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hq,hr.one_lt,?_,hf,hl,hh,hp⟩,not_le.mpr hcut⟩
      rwa [hr.minFac_eq]
  have primeSum : P.sum (fun p => sign (N-p)) = -(P.card : ℝ) := calc
    _ = ∑ _p ∈ P, (-1:ℝ) := sum_congr rfl (fun p hp => primeSign _ (mem_filter.mp hp).2)
    _ = _ := by simp
  have highSum : (H N).sum (fun t => -sign t.2) = ((H N).card : ℝ) := calc
    _ = ∑ _t ∈ H N, (1:ℝ) := by
      apply sum_congr rfl
      intro t ht
      have hr : t.2.Prime := (mem_filter.mp ht).2.2.1
      rw [primeSign _ hr, neg_neg]
    _ = _ := by simp
  have partition := sum_filter_add_sum_filter_not (C N) (fun p => (N-p).Prime)
    (fun p => sign (N-p))
  change P.sum _ + D.sum _ = (C N).sum (fun p => sign (N-p)) at partition
  have factorsPartition := sum_filter_add_sum_filter_not U (fun t => t.1^3 ≤ N)
    (fun t => -sign t.2)
  rw [lowSet, highSet] at factorsPartition
  change (C N).sum (fun p => sign (N-p)) = ((H N).card : ℝ) - (P.card : ℝ) -
    (F N).sum (fun t => sign t.2)
  rw [← partition, primeSum, compSum, ← factorsPartition, highSum, sum_neg_distrib]
  ring
