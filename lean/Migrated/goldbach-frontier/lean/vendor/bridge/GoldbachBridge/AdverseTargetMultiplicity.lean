import GoldbachBridge.AdversePrimeTargets
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Combinatorics.Pigeonhole

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Actual central prime summands whose reflected integer passes the uniformly
positive rank-seven arithmetic test. Each prime at a fixed target is counted once. -/
noncomputable def adversePrimeSummands (Y : ℕ) : Finset ℕ :=
  (central Y).filter (fun p => AdverseSeventhPair p (Y-p))

private def primeBand (R j : ℕ) := Nat.primesLE (R^(j+1)) \ Nat.primesLE (R^j)

private theorem mem_primeBand {p R j : ℕ} :
    p ∈ primeBand R j ↔ R^j < p ∧ p ≤ R^(j+1) ∧ Nat.Prime p := by
  simp only [primeBand, mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hu, hp⟩, hn⟩
    exact ⟨lt_of_not_ge (fun h => hn ⟨h,hp⟩), hu, hp⟩
  · rintro ⟨hl, hu, hp⟩
    exact ⟨⟨hu,hp⟩, fun h => hl.not_ge h.1⟩

private theorem primeBand_card {R j : ℕ} (hR : 1 < R)
    (hlevel : 8*((j:ℝ)+1)*Real.log R + 4 ≤ R) :
    R^j ≤ (primeBand R j).card := by
  let A := R^j
  let n := R^(j+1)
  let L := Real.log n
  have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hn : 1 < n := one_lt_pow₀ hR (Nat.succ_ne_zero _)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hlevel' : 8*L+4 ≤ R := by
    dsimp [L, n]; rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    linarith
  have hmul : (n:ℝ) = A*(R:ℝ) := by
    exact_mod_cast (pow_succ R j)
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1)
    norm_num at h
    linarith
  have hlog2' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hlogn1 : Real.log ((n:ℝ)+1) ≤ L+1 := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn.le
    have h := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ 2*(n:ℝ))
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    dsimp [L]; linarith
  have hcheb := (div_le_iff₀ hL).mp (Chebyshev.pi_ge n)
  have hAA : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hnum : 2*(A:ℝ)+1 ≤ (n.primeCounting:ℝ) := by
    apply le_of_mul_le_mul_right (a := L) _ hL
    nlinarith only [hcheb, hlogn1, hmul, hAA,
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hlevel' (Nat.cast_nonneg A),
      mul_le_mul_of_nonneg_right hAA hL.le]
  have hnum' : 2*A+1 ≤ n.primeCounting := by exact_mod_cast hnum
  have hlow : (Nat.primesLE A).card ≤ A+1 := by
    calc
      _ ≤ (range (A+1)).card := card_le_card fun p hp =>
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp))
      _ = _ := card_range _
  have hc := card_le_card_sdiff_add_card (s := Nat.primesLE n) (t := Nat.primesLE A)
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  change A ≤ (Nat.primesLE n \ Nat.primesLE A).card
  omega

private theorem bands_supply_partner {R p a : ℕ} (hR : 3 ≤ Real.log R)
    (hp : p ∈ primeBand R 14724) (ha : a ∈ primeBand R 217) :
    ∃ m, p < m ∧ m ≤ 2*p ∧ m.minFac = a ∧ AdverseSeventhPair p m := by
  obtain ⟨hp₁,hp₂,hpp⟩ := mem_primeBand.mp hp
  obtain ⟨ha₁,ha₂,hap⟩ := mem_primeBand.mp ha
  have hRpos : 0 < R := by
    by_contra! h; have : R = 0 := by omega
    norm_num [this] at hR
  have lower {k x : ℕ} (h : R^k < x) : (k:ℝ)*Real.log R < Real.log x := by
    have hr : (0:ℝ) < (R:ℝ) := Nat.cast_pos.mpr hRpos
    have H := Real.log_lt_log (pow_pos hr k) (by exact_mod_cast h : (R:ℝ)^k < x)
    rwa [Real.log_pow] at H
  have upper {k x : ℕ} (hx : Nat.Prime x) (h : x ≤ R^k) :
      Real.log x ≤ (k:ℝ)*Real.log R := by
    have H := Real.log_le_log (Nat.cast_pos.mpr hx.pos) (by exact_mod_cast h : (x:ℝ) ≤ (R:ℝ)^k)
    rwa [Real.log_pow] at H
  have hlp := lower hp₁
  have hup := upper hpp hp₂
  have hla := lower ha₁
  have hua := upper hap ha₂
  norm_num at hlp hup hla hua
  apply prescribed_prime_and_least_factor hpp hap (t := 2*Real.log p/3681)
    <;> linarith

/-- At each sufficiently large integer scale B, one even target in the
displayed range has more than B^430 *distinct prime summands* with positive
rank-seven reflections. The weight and the primorial are evaluated at this Y. -/
theorem many_adverse_summands_at_one_target (B : ℕ) (hB : 300000 ≤ B) :
    ∃ Y : ℕ, 2*B^29448 < Y ∧ Y ≤ 3*B^29450 ∧ Even Y ∧
      B^430 < (adversePrimeSummands Y).card ∧ Y ≤ (adversePrimeSummands Y).card^69 := by
  let R := B^2
  have hR : 3 < R := by dsimp [R]; nlinarith
  have hBpos : 0 < B := by omega
  have hlogR : 3 ≤ Real.log R := by
    have hh : 64 ≤ R := by dsimp [R]; nlinarith
    have H := Real.log_le_log (by norm_num : (0:ℝ)<(2:ℝ)^6)
      (by exact_mod_cast hh : (2:ℝ)^6 ≤ R)
    rw [Real.log_pow] at H
    have h := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1)
    norm_num at h H
    linarith
  have hlev (j : ℕ) (hj : j ≤ 14724) : 8*((j:ℝ)+1)*Real.log R+4 ≤ R := by
    have hcast : (14724:ℝ) ≥ j := by exact_mod_cast hj
    have hlog := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hBpos)
    have hB' : (300000:ℝ) ≤ B := by exact_mod_cast hB
    dsimp [R] at *
    rw [Nat.cast_pow, Real.log_pow] at hlogR ⊢
    push_cast
    nlinarith only [hcast, hlog, hlogR, hB',
      mul_nonneg (sub_nonneg.mpr hcast) (Real.log_natCast_nonneg B),
      mul_nonneg (sub_nonneg.mpr hB') (Nat.cast_nonneg (α := ℝ) B)]
  let P := primeBand R 14724
  let A := primeBand R 217
  let edges := P ×ˢ A
  have hP : R^14724 ≤ P.card := primeBand_card (by omega) (hlev _ le_rfl)
  have hA : R^217 ≤ A.card := primeBand_card (by omega) (hlev _ (by decide))
  have H (x : ℕ × ℕ) (hx : x ∈ edges) :
      ∃ m, x.1 < m ∧ m ≤ 2*x.1 ∧ m.minFac = x.2 ∧ AdverseSeventhPair x.1 m :=
    bands_supply_partner hlogR (mem_product.mp hx).1 (mem_product.mp hx).2
  let M (x : ℕ × ℕ) := if h : x ∈ edges then (H x h).choose else 0
  have spec (x) (h : x ∈ edges) : x.1 < M x ∧ M x ≤ 2*x.1 ∧
      (M x).minFac = x.2 ∧ AdverseSeventhPair x.1 (M x) := by
    simpa [M, h] using (H x h).choose_spec
  let target (x : ℕ × ℕ) := x.1 + M x
  let targets := Ioc (2*R^14724) (3*R^14725)
  have maps (x : ℕ × ℕ) (hx : x ∈ edges) : target x ∈ targets := by
    have hs := spec x hx
    obtain ⟨hl,hu,_⟩ := mem_primeBand.mp (show x.1 ∈ P from (mem_product.mp hx).1)
    apply mem_Ioc.mpr
    change 2*R^14724 < x.1+M x ∧ x.1+M x ≤ 3*R^14725
    simp only [Nat.reduceAdd] at hu
    omega
  have more : targets.card * R^215 < edges.card := by
    have ht : targets.card ≤ 3*R^14725 := by simp [targets, Nat.card_Ioc]
    calc
      _ ≤ (3*R^14725)*R^215 := Nat.mul_le_mul_right _ ht
      _ = 3*R^14940 := by rw [mul_assoc, ← pow_add]
      _ < R^14940*R := by rw [mul_comm 3]; exact Nat.mul_lt_mul_of_pos_left hR (by positivity)
      _ = R^14724 * R^217 := by rw [← pow_succ, ← pow_add]
      _ ≤ _ := by simpa [edges, card_product] using Nat.mul_le_mul hP hA
  obtain ⟨Y, hY, hcount⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps more
  let fiber := edges.filter (fun x => target x = Y)
  have pairAt {x : ℕ × ℕ} (hx : x ∈ fiber) : AdverseSeventhPair x.1 (Y-x.1) := by
    obtain ⟨he, hy⟩ := mem_filter.mp hx
    have hm := (spec x he).2.2.2
    simpa [← hy, target] using hm
  have hinj : fiber.card ≤ (adversePrimeSummands Y).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      obtain ⟨_,hy⟩ := mem_filter.mp hx
      have hxy : x.1+(Y-x.1) = Y := by rw [← hy]; simp [target]
      exact mem_filter.mpr ⟨hxy ▸ (pairAt hx).2.2.1, pairAt hx⟩
    · intro x hx y hy hxy
      obtain ⟨hxe,hxt⟩ := mem_filter.mp hx
      obtain ⟨hye,hyt⟩ := mem_filter.mp hy
      have h₁ := (spec x hxe).2.2.1
      have h₂ := (spec y hye).2.2.1
      have hM : M x = M y := by change x.1 = y.1 at hxy; dsimp [target] at hxt hyt; omega
      exact Prod.ext hxy (h₁.symm.trans ((congrArg Nat.minFac hM).trans h₂))
  have hc : R^215 < (adversePrimeSummands Y).card := hcount.trans_le hinj
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (show R^215 < fiber.card from hcount))
  have hxY : target x = Y := (mem_filter.mp hx).2
  have heven := (spec x (mem_filter.mp hx).1).2.2.2.2.1
  change Even (target x) at heven
  rw [hxY] at heven
  have hYY := mem_Ioc.mp hY
  refine ⟨Y, ?_, ?_, heven, ?_, ?_⟩
  · simpa [R, ← pow_mul] using hYY.1
  · simpa [R, ← pow_mul] using hYY.2
  · simpa [R, ← pow_mul] using hc
  · calc
      Y ≤ 3*R^14725 := hYY.2
      _ ≤ R*R^14725 := Nat.mul_le_mul_right _ hR.le
      _ = R^(14725+1) := (pow_succ' R 14725).symm
      _ ≤ R^(215*69) := pow_le_pow_right' (by omega : 1 ≤ R) (by decide)
      _ = (R^215)^69 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hc.le _

end GoldbachBridge.RoughReflection
