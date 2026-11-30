import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6
import Conjectures.Cuts.Task1ab74a857aa064cb6062d8b5
import Mathlib.Tactic.Positivity

namespace Gold20

private def primeCover (a b w : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps => decide (a < p+3 ∧ p+3 ≤ a+w) &&
      (decide (b < p+3) || primeCover (p+3) b w ps)

private theorem primeCover_spec {b w n : ℕ} {ps : List ℕ}
    (primes : ∀ p ∈ ps, Nat.Prime p ∧ 2 < p)
    {a : ℕ} (covered : primeCover a b w ps = true)
    (hl : a ≤ n) (hu : n ≤ b) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ n < p+3 ∧ p+3 ≤ n+w := by
  induction ps generalizing a with
  | nil => simp [primeCover] at covered
  | cons p ps ih =>
    simp only [primeCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at covered
    by_cases ht : n < p+3
    · obtain ⟨hprime, hlarge⟩ := primes p (by simp)
      exact ⟨p,hprime,hlarge,ht,by omega⟩
    · have hrest : primeCover (p+3) b w ps = true := covered.2.resolve_left (by omega)
      exact ih (fun q hq => primes q (List.mem_cons_of_mem p hq)) hrest (by omega) 

private def primes2 : List ℕ := [47, 97, 139, 181, 229, 277, 317, 367, 409, 457, 503, 547, 593, 643, 691, 739, 787, 829, 877, 919, 967, 1013, 1063]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem cover2 {n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 1024) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ n < p+3 ∧ p+3 ≤ n+50 := by
  apply primeCover_spec (ps := primes2) (a := 2) (b := 1024) (w := 50) (n := n) _ _ hlo hhi
  · intro p hp
    simp only [primes2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

private def primes1024 : List ℕ := [6719, 12413, 18097, 23789, 29483, 35171, 40867, 46567, 52267, 57947, 63647, 69341]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem cover1024 {n : ℕ} (hlo : 1024 ≤ n) (hhi : n ≤ 65536) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ n < p+3 ∧ p+3 ≤ n+5700 := by
  apply primeCover_spec (ps := primes1024) (a := 1024) (b := 65536) (w := 5700) (n := n) _ _ hlo hhi
  · intro p hp
    simp only [primes1024, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

private def primes65536 : List ℕ := [79531, 93529, 107509, 121507, 135497, 149497, 163487, 177487, 191473, 205463, 219463, 233437, 247433, 261433, 275423, 289423, 303421, 317419, 331399, 345379, 359377, 373363, 387341, 401341, 415319, 429283, 443281, 457279, 471277, 485263, 499253, 513239, 527237, 541237, 555221, 569213, 583213, 597209, 611207, 625199, 639181, 653153, 667141, 681137, 695131, 709123, 723119, 737119, 751103, 765103, 779101, 793099, 807097, 821089, 835039, 849019, 863017, 877003, 891001, 904999, 918989, 932983, 946969, 960961, 974959, 988951, 1002931]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem cover65536 {n : ℕ} (hlo : 65536 ≤ n) (hhi : n ≤ 1000000) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ n < p+3 ∧ p+3 ≤ n+14000 := by
  apply primeCover_spec (ps := primes65536) (a := 65536) (b := 1000000) (w := 14000) (n := n) _ _ hlo hhi
  · intro p hp
    simp only [primes65536, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide


private theorem logWidth {n k w : ℕ} (hk : 2^k ≤ n)
    (hs : (w : ℝ) ≤ 123 * ((k : ℝ) * (69/100))^2) :
    (w : ℝ) ≤ 123 * Real.log (n : ℝ)^2 := by
  have hc : (2 : ℝ)^k ≤ (n : ℝ) := by exact_mod_cast hk
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at h
  have hl : (69/100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul : (k : ℝ)*(69/100) ≤ Real.log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)).trans h
  exact hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hmul 2) (by norm_num))

theorem smallWitness (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 1000000) :
    ∃ m ∈ Finset.Ioc n ⌊(n:ℝ)+123*Real.log (n:ℝ)^2⌋₊,
      ∃ p : ℕ, p ≤ m ∧ p.Prime ∧ Odd p ∧ (m-p).Prime ∧ Odd (m-p) := by
  have liftWitness (w : ℕ)
      (hp : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ n < p+3 ∧ p+3 ≤ n+w)
      (hw : (w : ℝ) ≤ 123 * Real.log (n : ℝ)^2) :
      ∃ m ∈ Finset.Ioc n ⌊(n:ℝ)+123*Real.log (n:ℝ)^2⌋₊,
        ∃ p : ℕ, p ≤ m ∧ p.Prime ∧ Odd p ∧ (m-p).Prime ∧ Odd (m-p) := by
    obtain ⟨p,hp,h2,hlo,hhi⟩ := hp
    refine ⟨p+3, Finset.mem_Ioc.mpr ⟨hlo,Nat.le_floor ?_⟩,
      p, by omega, hp, hp.odd_of_ne_two (by omega), ?_, ?_⟩ 
    · have hc : (↑(p+3) : ℝ) ≤ (n:ℝ) + (w:ℝ) := by exact_mod_cast hhi
      exact hc.trans (add_le_add_right hw _)
    · simpa using (show Nat.Prime 3 by decide)
    · simpa using (show Odd (3 : ℕ) from ⟨1, rfl⟩)
  by_cases hl : n ≤ 1024
  · exact liftWitness 50 (cover2 hn hl) (logWidth (k := 1) (by simpa using hn) (by norm_num))
  by_cases hm : n ≤ 65536
  · exact liftWitness 5700 (cover1024 (by omega) hm)
      (logWidth (k := 10) (by norm_num; omega) (by norm_num))
  · exact liftWitness 14000 (cover65536 (by omega) hN)
      (logWidth (k := 16) (by norm_num; omega) (by norm_num))

end Gold20

namespace Gold20Witness

theorem witness (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 10^12) :
    ∃ m ∈ Finset.Ioc n ⌊(n : ℝ) + 123 * Real.log (n : ℝ)^2⌋₊,
      ∃ p, p ≤ m ∧ p.Prime ∧ Odd p ∧ (m-p).Prime ∧ Odd (m-p) := by
  classical
  by_cases hsmall : n ≤ 1000000
  · exact Gold20.smallWitness n hn hsmall
  let hits (m : ℕ) := (Finset.range (m + 1)).filter
    (fun p => p.Prime ∧ Odd p ∧ (m-p).Prime ∧ Odd (m-p))
  let good := (Finset.Ioc n ⌊(n : ℝ) + 123 * Real.log (n : ℝ)^2⌋₊).filter
    (fun m => 0 < (hits m).card)
  have hgood : 0 < good.card := by
    by_cases hmid : n ≤ 10^9
    · obtain ⟨c, _, h⟩ := Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6
      have hcount : 1 + ⌊c * Real.log (n : ℝ)^2⌋₊ ≤ good.card := h n (by omega) hmid
      omega
    · obtain ⟨c, _, h⟩ := Conjectures.Cuts.Task1ab74a857aa064cb6062d8b5
      have hcount : 1 + ⌊c * Real.log (n : ℝ)^2⌋₊ ≤ good.card := h n (by omega) hN
      omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hgood
  obtain ⟨hmwin, hmpos⟩ := Finset.mem_filter.mp hm
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hmpos
  obtain ⟨hprange, hppair⟩ := Finset.mem_filter.mp hp
  exact ⟨m, hmwin, p, Nat.le_of_lt_succ (Finset.mem_range.mp hprange), hppair⟩

end Gold20Witness

namespace Gold20Weight

private lemma prime_log_half {p : ℕ} (hp : p.Prime) : (1 / 2 : ℝ) ≤ Real.log p := by
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) htwo
  linarith [Real.log_two_gt_d9]

lemma contribution (m p : ℕ) (hm : 0 < m) (hupper : m ≤ 2000000000000)
    (hp : p ≤ m) (hprim : p.Prime) (ho : Odd p)
    (hq : (m - p).Prime) (hoq : Odd (m - p)) :
    (10 : ℝ) ^ (-14 : ℤ) ≤
      (∑ q ∈ (Finset.range (m + 1)).filter
        (fun q => q.Prime ∧ Odd q ∧ (m - q).Prime ∧ Odd (m - q)),
        Real.log (q : ℝ) * Real.log ((m - q : ℕ) : ℝ)) / (m : ℝ) := by
  let S := (Finset.range (m + 1)).filter
    (fun q => q.Prime ∧ Odd q ∧ (m - q).Prime ∧ Odd (m - q))
  have hpS : p ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp), hprim, ho, hq, hoq⟩
  have hrow := Finset.single_le_sum
    (f := fun q : ℕ => Real.log (q : ℝ) * Real.log ((m - q : ℕ) : ℝ))
    (fun q (hqS : q ∈ S) => by
      obtain ⟨_, hq₁, _, hq₂, _⟩ := Finset.mem_filter.mp hqS
      exact mul_nonneg (le_trans (by norm_num) (prime_log_half hq₁))
        (le_trans (by norm_num) (prime_log_half hq₂))) hpS
  have hprod : (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ Real.log p * Real.log (m - p : ℕ) :=
    mul_le_mul (prime_log_half hprim) (prime_log_half hq) (by norm_num)
      (le_trans (by norm_num) (prime_log_half hprim))
  apply (le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
  have hm' : (m : ℝ) ≤ 2000000000000 := by exact_mod_cast hupper
  have hsmall : (10 : ℝ) ^ (-14 : ℤ) * (m : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
    norm_num
    linarith
  exact hsmall.trans (hprod.trans hrow)

end Gold20Weight

namespace Gold20Embed

theorem lift_window {x : ℝ} (hx : 2 ≤ x) {m : ℕ}
    (hm : m ∈ Finset.Ioc ⌊x⌋₊ ⌊(⌊x⌋₊ : ℝ) + 123 * Real.log (⌊x⌋₊ : ℝ) ^ 2⌋₊) :
    m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + 123 * Real.log x ^ 2⌋₊ := by
  have hx0 : 0 ≤ x := by linarith
  have hf1 : (1 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).2 (by norm_num; linarith)
  have hfc : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hf1
  have hf := Nat.floor_le hx0
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < ⌊x⌋₊) hf
  have hs := pow_le_pow_left₀ (Real.log_nonneg hfc) hlog 2
  exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,
    (Finset.mem_Ioc.mp hm).2.trans (Nat.floor_mono (by linarith))⟩

theorem log_le {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 10 ^ 12) :
    Real.log x ≤ 40 := by
  have h := Real.log_le_log (by linarith : 0 < x) (hx'.trans (by norm_num : (10 : ℝ) ^ 12 ≤ 2 ^ 40))
  rw [Real.log_pow] at h
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h htwo ⊢
  linarith

theorem member_le {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 10 ^ 12) {m : ℕ}
    (hm : m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + 123 * Real.log x ^ 2⌋₊) :
    m ≤ 2000000000000 := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 := log_le hx hx'
  have h2 := pow_le_pow_left₀ h0 h1 2
  apply (Finset.mem_Ioc.mp hm).2.trans
  apply Nat.floor_le_of_le
  norm_num at h2 ⊢
  linarith

end Gold20Embed

namespace Gold20Mass

noncomputable def weight (m : ℕ) : ℝ :=
  (∑ p ∈ (Finset.range (m+1)).filter (fun p =>
    p.Prime ∧ Odd p ∧ (m-p).Prime ∧ Odd (m-p)),
    Real.log (p : ℝ) * Real.log ((m-p : ℕ) : ℝ)) / (m : ℝ)

theorem nonneg (m : ℕ) : 0 ≤ weight m := by
  unfold weight
  exact div_nonneg (Finset.sum_nonneg fun p _ =>
    mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg (m-p))) (Nat.cast_nonneg m)

theorem lower {x : ℝ} {m : ℕ} {window : Finset ℕ}
    (hx : 2 ≤ x) (hlog : Real.log x ≤ 40) (hm : m ∈ window)
    (hmass : (10 : ℝ) ^ (-14 : ℤ) ≤ weight m) :
    (1 / 10^20 : ℝ) * Real.log x ^ 2 ≤ ∑ j ∈ window, weight j := by
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : Real.log x ^ 2 ≤ 40 ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ 40 + Real.log x by linarith)]
  calc
    (1 / 10^20 : ℝ) * Real.log x ^ 2 ≤ (1 / 10^20 : ℝ) * 40 ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ ≤ (10 : ℝ) ^ (-14 : ℤ) := by norm_num
    _ ≤ weight m := hmass
    _ ≤ ∑ j ∈ window, weight j := Finset.single_le_sum (fun j _ => nonneg j) hm
end Gold20Mass

theorem Conjectures.Cuts.Taskd04338da64f2ba8ed50a428d : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         x3 ≤ (10 : ℝ) ^ (12 : ℕ) →           have x6 : ℝ := Real.log x3 ^ (2 : ℕ);           have x7 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x6⌋₊;           x2 * x6 ≤ ∑ x8 ∈ x7, x1 x8 ∧ (0 : ℝ) < x2) := by
  dsimp only
  refine ⟨(1 / 10^20 : ℝ), by norm_num, ?_⟩
  intro x hx hX
  have hx0 : 0 ≤ x := by linarith
  have hn : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hN : ⌊x⌋₊ ≤ 10^12 := by
    exact_mod_cast (Nat.floor_le hx0).trans hX
  obtain ⟨m, hm, p, hp, hprime, hodd, hq, hoddq⟩ := Gold20Witness.witness ⌊x⌋₊ hn hN
  have hw := Gold20Embed.lift_window hx hm
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hw).1
  have hmass := Gold20Weight.contribution m p hm0 (Gold20Embed.member_le hx hX hw) hp hprime hodd hq hoddq
  exact ⟨Gold20Mass.lower hx (Gold20Embed.log_le hx hX) hw hmass, by norm_num⟩
