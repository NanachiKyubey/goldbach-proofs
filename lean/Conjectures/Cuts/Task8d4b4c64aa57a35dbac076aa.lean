import Mathlib

/-! Exact finite-modulus admissibility for two primes of quadratic norm plus one. -/

namespace Conjectures.Goldbach.GaussianLocal

def shift (a b : ℕ) : ℕ := a^2 + b^2 + 1

/-- Both polynomial values are units modulo w and their sum is the target modulo w. -/
def localAt (w n : ℕ) : Prop := ∃ a b c d : ℕ,
  shift a b + shift c d ≡ n [MOD w] ∧ (shift a b).Coprime w ∧ (shift c d).Coprime w

private theorem shift_congr {w a b c d : ℕ} (ha : a ≡ c [MOD w]) (hb : b ≡ d [MOD w]) :
    shift a b ≡ shift c d [MOD w] := ((ha.pow 2).add (hb.pow 2)).add_right 1

private theorem coprime_of_congr {w a b : ℕ} (h : a ≡ b [MOD w]) (hc : b.Coprime w) :
    a.Coprime w := by
  change a.gcd w = 1
  rw [h.gcd_eq]
  exact hc

theorem glue {w v n : ℕ} (h : w.Coprime v) (hw : localAt w n) (hv : localAt v n) :
    localAt (w*v) n := by
  obtain ⟨a,b,c,d,hn,hp,hq⟩ := hw
  obtain ⟨a',b',c',d',hn',hp',hq'⟩ := hv
  let f := Nat.chineseRemainder h
  have pair (x x' y y' : ℕ) :
      (shift (f x x') (f y y') ≡ shift x y [MOD w]) ∧
      (shift (f x x') (f y y') ≡ shift x' y' [MOD v]) :=
    ⟨shift_congr (f x x').property.1 (f y y').property.1,
     shift_congr (f x x').property.2 (f y y').property.2⟩
  obtain ⟨hl,hl'⟩ := pair a a' b b'
  obtain ⟨hr,hr'⟩ := pair c c' d d'
  exact ⟨f a a',f b b',f c c',f d d',
    (Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨(hl.add hr).trans hn,(hl'.add hr').trans hn'⟩,
    (coprime_of_congr hl hp).mul_right (coprime_of_congr hl' hp'),
    (coprime_of_congr hr hq).mul_right (coprime_of_congr hr' hq')⟩

/-- A unit modulo an odd positive integer is a sum of two squares modulo that power.
Dirichlet supplies one prime representative that is also one modulo four. -/
theorem norm_of_odd_unit {w t : ℕ} (hw : 0 < w) (h4 : w.Coprime 4) (ht : t.Coprime w) :
    ∃ a b : ℕ, a^2+b^2 ≡ t [MOD w] := by
  let r := Nat.chineseRemainder h4 t 1
  have hc : r.val.Coprime (w*4) :=
    (coprime_of_congr r.property.1 ht).mul_right (coprime_of_congr r.property.2 (by decide))
  obtain ⟨p,_,hp,hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by positivity) hc
  have hq := (hpmod.of_dvd (dvd_mul_right w 4)).trans r.property.1
  have h1 := (hpmod.of_dvd (dvd_mul_left 4 w)).trans r.property.2
  have hd : p % 4 ≠ 3 := by change p % 4 = 1 % 4 at h1; omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq (p := p) hd
  exact ⟨a,b,he ▸ hq⟩

private theorem odd_modulus {p : ℕ} (hp : p.Prime) (h : p ≠ 2) (e : ℕ) :
    (p^e).Coprime 4 := by
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
    intro hh
    exact h ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hp.ne_one))
  simpa only [show (4:ℕ) = 2^2 by decide] using (hc.pow_left e).pow_right 2

private theorem units_give_pair {p e m u v : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hs : u+v=m) (hu : ¬p ∣ u) (hv : ¬p ∣ v)
    (hu' : ¬p ∣ u+1) (hv' : ¬p ∣ v+1) : localAt (p^e) (m+2) := by
  have unit (x : ℕ) (h : ¬p ∣ x) := ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right e
  have hpos : 0 < p^e := pow_pos hp.pos _
  have h4 := odd_modulus hp hodd e
  obtain ⟨a,b,hab⟩ := norm_of_odd_unit hpos h4 (unit u hu)
  obtain ⟨c,d,hcd⟩ := norm_of_odd_unit hpos h4 (unit v hv)
  have hl : shift a b ≡ u+1 [MOD p^e] := hab.add_right 1
  have hr : shift c d ≡ v+1 [MOD p^e] := hcd.add_right 1
  exact ⟨a,b,c,d,by simpa only [show (u+1)+(v+1)=m+2 by omega] using hl.add hr,
    coprime_of_congr hl (unit _ hu'),coprime_of_congr hr (unit _ hv')⟩

private theorem small_gap {p x y : ℕ} (hx : p ∣ x) (hy : p ∣ y)
    (hlt : y < x) (hgap : x-y < p) : False :=
  (Nat.le_of_dvd (by omega) (Nat.dvd_sub hx hy)).not_gt hgap

private theorem at_large {m w : ℕ} (hm : 4 ≤ m) (ev : Even m) (h3 : m % 9 ≠ 3)
    (h6 : m % 9 ≠ 6) (hw : 0 < w) : localAt w (m+2) := by
  have powers (p e : ℕ) (hp : p.Prime) : localAt (p^e) (m+2) := by
    by_cases htwo : p=2
    · subst p
      obtain ⟨t,hm'⟩ := ev
      obtain ⟨a,b,c,d,hh⟩ := Nat.sum_four_squares t
      obtain ⟨A,B,hAB⟩ := Nat.sq_add_sq_mul (show 2=1^2+1^2 by decide) (rfl : a^2+b^2 = _)
      obtain ⟨C,D,hCD⟩ := Nat.sq_add_sq_mul (show 2=1^2+1^2 by decide) (rfl : c^2+d^2 = _)
      have ha : shift A B = 2*(a^2+b^2)+1 := by rw [shift,←hAB]
      have hc : shift C D = 2*(c^2+d^2)+1 := by rw [shift,←hCD]
      have unit (q : ℕ) : (2*q+1).Coprime (2^e) := (Nat.coprime_two_right.mpr ⟨q,rfl⟩).pow_right e
      refine ⟨A,B,C,D,?_,ha ▸ unit _,hc ▸ unit _⟩
      rw [show shift A B + shift C D = m+2 by rw [ha,hc,hm',←hh]; ring]
    by_cases hthree : p=3
    · subst p
      have hpos : 0 < (3:ℕ)^e := by positivity
      have h4 := odd_modulus Nat.prime_three (by decide) e
      have unit (z : ℕ) (hn : ¬3 ∣ z) : z.Coprime (3^e) :=
        ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm).pow_right e
      by_cases h0 : m % 3 = 0
      · have he : 9 ∣ m := by omega
        obtain ⟨t,ht⟩ := he
        obtain ⟨a,b,c,d,hh⟩ := Nat.sum_four_squares t
        have val (i j : ℕ) : shift (3*i) (3*j) = 9*(i^2+j^2)+1 := by unfold shift; ring
        have hc (i j : ℕ) : (shift (3*i) (3*j)).Coprime (3^e) := by
          rw [val]
          exact unit _ (by omega)
        refine ⟨3*a,3*b,3*c,3*d,?_,hc a b,hc c d⟩
        rw [show shift (3*a) (3*b) + shift (3*c) (3*d) = m+2 by rw [val,val,ht,←hh]; ring]
      by_cases h1 : m % 3 = 1
      · obtain ⟨c,d,hcd⟩ := norm_of_odd_unit hpos h4 (unit m (by omega))
        have hv : shift c d ≡ m+1 [MOD 3^e] := hcd.add_right 1
        refine ⟨0,0,c,d,?_,by simp [shift],coprime_of_congr hv (unit _ (by omega))⟩
        simpa only [show shift 0 0 = 1 by decide,show 1+(m+1)=m+2 by omega] using hv.add_left 1
      exact units_give_pair (u:=1) (v:=m-1) Nat.prime_three (by decide) (by omega)
        (by decide) (by omega) (by decide) (by omega)
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    have small (i : ℕ) (hi : 0 < i) (hi' : i < p) : ¬p ∣ i :=
      fun hh => (Nat.le_of_dvd hi hh).not_gt hi'
    by_cases h : (¬p ∣ m-1) ∧ (¬p ∣ m)
    · apply units_give_pair (u:=1) (v:=m-1) hp htwo (by omega)
          (small _ (by decide) (by omega)) h.1 (small _ (by decide) (by omega))
      simpa only [show m-1+1=m by omega] using h.2
    · have away (z : ℕ) (lower : m-3 ≤ z) (upper : z ≤ m-2) : ¬p ∣ z := by
        intro hz
        by_cases hm' : p ∣ m
        · exact small_gap hm' hz (by omega) (by omega)
        · have hm1 : p ∣ m-1 := by by_contra hc; exact h ⟨hc,hm'⟩
          exact small_gap hm1 hz (by omega) (by omega)
      apply units_give_pair (u:=3) (v:=m-3) hp htwo (by omega)
        (small _ (by decide) (by omega)) (away _ (by omega) (by omega))
        (small _ (by decide) (by omega)) (away _ (by omega) (by omega))
  induction w using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp => exact powers p e hp
  | coprime a b ha hb hc ia ib => exact glue hc (ia (by omega)) (ib (by omega))

private theorem shift_residues (a b : ℕ) (h : (shift a b).Coprime 9) :
    shift a b % 9 = 1 ∨ shift a b % 9 = 2 ∨ shift a b % 9 = 5 ∨ shift a b % 9 = 8 := by
  have sq (x : ℕ) : x^2 % 9 = 0 ∨ x^2 % 9 = 1 ∨ x^2 % 9 = 4 ∨ x^2 % 9 = 7 := by
    rw [Nat.pow_mod]
    have hb := Nat.mod_lt x (by decide : 0 < 9)
    interval_cases (x % 9) <;> decide
  have hd : ¬3 ∣ shift a b := Nat.prime_three.coprime_iff_not_dvd.mp
    (h.of_dvd_right (by decide : 3 ∣ 9)).symm
  have heq : shift a b % 9 = ((a^2 % 9+b^2 % 9) % 9+1) % 9 := by
    unfold shift
    simp only [Nat.add_mod, Nat.mod_mod]
  rcases sq a with ha|ha|ha|ha <;> rcases sq b with hb|hb|hb|hb <;> omega

/-- Complete finite-modulus criterion. The two values are required to be units,
as in a local sieve for representations by large primes. -/
theorem all_moduli_iff (n : ℕ) : (∀ w : ℕ, 0 < w → localAt w n) ↔
    Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,h2,hp,hq⟩ := h 2 (by decide)
    have ho := hp.odd_of_right
    have ho' := hq.odd_of_right
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := ho'
    have he : Even n := by rw [Nat.even_iff]; change _ % 2 = n % 2 at h2; omega
    obtain ⟨A,B,C,D,h9,hp',hq'⟩ := h 9 (by decide)
    have hsum : (shift A B % 9 + shift C D % 9) % 9 = n % 9 := by
      rw [← Nat.add_mod]
      exact h9
    refine ⟨he,?_⟩
    rcases shift_residues A B hp' with h1|h1|h1|h1 <;>
      rcases shift_residues C D hq' with h2|h2|h2|h2 <;> omega
  · rintro ⟨hen,h5,h8⟩ w hw
    let m := n+18*w-2
    have hm : 4 ≤ m := by dsimp [m]; omega
    have hs : m+2=n+18*w := by dsimp [m]; omega
    have ev : Even m := by rw [Nat.even_iff] at hen ⊢; omega
    have h3 : m % 9 ≠ 3 := by omega
    have h6 : m % 9 ≠ 6 := by omega
    obtain ⟨a,b,c,d,hv,hl,hr⟩ := at_large hm ev h3 h6 hw
    have hz : 18*w ≡ 0 [MOD w] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left w 18)
    have he : m+2 ≡ n [MOD w] := by rw [hs]; exact (hz.add_left n).trans (by rw [Nat.add_zero])
    exact ⟨a,b,c,d,hv.trans he,hl,hr⟩

theorem scale_mod_nine (k m : ℕ) :
    ((4^k*m+2) % 9 ≠ 5 ∧ (4^k*m+2) % 9 ≠ 8) ↔
      (m % 9 ≠ 3 ∧ m % 9 ≠ 6) := by
  have hs : 4^k % 9 = 1 ∨ 4^k % 9 = 4 ∨ 4^k % 9 = 7 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h|h|h <;> simp [h]
  have hx : (4^k*m+2) % 9 = ((4^k % 9)*(m % 9)+2) % 9 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hx]
  have hb := Nat.mod_lt m (by decide : 0 < 9)
  rcases hs with h|h|h <;> rw [h] <;> omega

theorem layer_iff (k m : ℕ) (he : Even m) :
    (∀ w : ℕ, 0 < w → localAt w (4^k*m+2)) ↔ (m % 9 ≠ 3 ∧ m % 9 ≠ 6) := by
  rw [all_moduli_iff]
  have ev : Even (4^k*m+2) := (he.mul_left _).add (by decide : Even 2)
  rw [and_iff_right ev]
  exact scale_mod_nine k m

theorem progression_localAt (k i w : ℕ) (hw : 0 < w) :
    localAt w (4^k*(72*i+4)+2) := by
  have he : Even (72*i+4) := ⟨36*i+2,by omega⟩
  exact ((layer_iff k _ he).mpr (by constructor <;> omega)) w hw

end Conjectures.Goldbach.GaussianLocal

open Conjectures.Goldbach.GaussianLocal

theorem Conjectures.Cuts.Task8d4b4c64aa57a35dbac076aa : (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : ℕ) (x5 : ℕ) (x6 : ℕ), x3 ^ (2 : ℕ) + x4 ^ (2 : ℕ) + (1 : ℕ) + (x5 ^ (2 : ℕ) + x6 ^ (2 : ℕ) + (1 : ℕ)) ≡ x2 [MOD x1] ∧ (x3 ^ (2 : ℕ) + x4 ^ (2 : ℕ) + (1 : ℕ)).Coprime x1 ∧ (x5 ^ (2 : ℕ) + x6 ^ (2 : ℕ) + (1 : ℕ)).Coprime x1; ∀ (x2 x3 : ℕ), Even x3 → ((∀ (x5 : ℕ), (0 : ℕ) < x5 → x1 x5 ((4 : ℕ) ^ x2 * x3 + (2 : ℕ))) ↔ x3 % (9 : ℕ) ≠ (3 : ℕ) ∧ x3 % (9 : ℕ) ≠ (6 : ℕ))) := by
  intro loc k m he
  exact layer_iff k m he
