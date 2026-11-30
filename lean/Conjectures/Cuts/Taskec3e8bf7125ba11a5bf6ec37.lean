import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

namespace RomanovFour
noncomputable section

/- The order-period expansion follows the verified BinaryShiftSieveCost proof. -/
private def primes (h : ℕ) := (2^h-1 : ℕ).primeFactors.filter (fun p => 2<p)
private def pool (m : ℕ) := (Finset.Icc 1 m).biUnion primes
private noncomputable def w (B : ℝ) (p : ℕ) : ℝ := B/(p:ℝ)
private noncomputable def weight (B : ℝ) (s : Finset ℕ) := ∏ p ∈ s, w B p
private noncomputable def mass (B : ℝ) (s : Finset ℕ) := ∏ p ∈ s, (1+w B p)
private noncomputable def ord (p : ℕ) := orderOf (2 : ZMod p)
private noncomputable def period (s : Finset ℕ) := s.lcm ord

private theorem info {m p : ℕ} (h : p ∈ pool m) : p.Prime ∧ 2 < p := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩

private theorem powpred (p h : ℕ) : ord p ∣ h ↔ p ∣ 2^h-1 := by
  have h1 : 1 ≤ (2:ℕ)^h := Nat.one_le_pow _ _ (by decide)
  rw [ord,orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  simp [sub_eq_zero]

private theorem mem_pr {L p h : ℕ} (hp : p ∈ pool L) (hh : 0 < h) :
    p ∈ primes h ↔ ord p ∣ h := by
  have hpos : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
  simp only [primes,Finset.mem_filter,Nat.mem_primeFactors,powpred]
  have hi := info hp
  have : (2:ℕ)^h-1 ≠ 0 := by omega
  tauto

private theorem ord_pos {L p : ℕ} (hp : p ∈ pool L) : 0 < ord p := by
  obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp hp
  have h1 := (Finset.mem_Icc.mp hj).1
  exact Nat.pos_of_dvd_of_pos ((mem_pr hp h1).mp hm) h1

private theorem pool_card (m : ℕ) : (pool m).card ≤ m*m := by
  apply Finset.card_biUnion_le.trans
  calc _ ≤ ∑ _h ∈ Finset.Icc 1 m, m := by
         apply Finset.sum_le_sum
         intro h hh
         have h1 := (Finset.mem_Icc.mp hh).1
         let n : ℕ := 2^h-1
         have hpow : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
         have hprod := Nat.le_of_dvd (show 0<n by dsimp [n]; omega) (Nat.prod_primeFactors_dvd n)
         have h2 : 2^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors,p := by
           calc _ = ∏ _p ∈ n.primeFactors, 2 := by simp
                _ ≤ _ := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
         have hpow' : 2^n.primeFactors.card ≤ (2:ℕ)^h := (h2.trans hprod).trans (Nat.sub_le ..)
         exact (Finset.card_filter_le ..).trans (((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow').trans (Finset.mem_Icc.mp hh).2)
       _ = _ := by simp [Nat.card_Icc]

variable {B : ℝ}

private theorem wpos (hB : 0 ≤ B) {m p : ℕ} (hp : p ∈ pool m) : 0 ≤ w B p := by
  have h : (2:ℝ)<p := by exact_mod_cast (info hp).2
  exact div_nonneg hB (Nat.cast_nonneg _)

/-- Up to exponent 4^k the union has at most 16^k primes. The small primes
cost at most a fixed constant times 2^k; the rest cost a bounded factor. -/
private theorem pool_growth (hB : 0 < B) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, mass B (pool (4^k)) ≤ C*2^k := by
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp (8*B)+4)
  let D := ∑ p ∈ K.primesLE, |w B p|
  refine ⟨Real.exp (D+B)*2,by positivity,?_⟩
  intro k
  let m : ℕ := 4^k
  let y : ℕ := 16^(k+1)
  let S := pool m
  have hy : 0<y := by dsimp [y]; positivity
  have hYr : (0:ℝ) < y := by exact_mod_cast hy
  have hm : m*m ≤ y := by
    dsimp [m,y]; rw [← mul_pow, pow_succ]; norm_num
  have point (p : ℕ) (_hp : p ∈ S) : w B p ≤
      (if p ≤ K then |w B p| else 0) +
      (if p ≤ y then Real.log p / p / 8 else 0) + B/(y:ℝ) := by
    by_cases h : p ≤ K
    · rw [ite_eq_left h]
      apply (le_abs_self _).trans
      apply (le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right (by positivity))
      split_ifs <;> positivity
    rw [ite_eq_right h,zero_add]
    have hpr : (K:ℝ) < p := by exact_mod_cast (lt_of_not_ge h)
    have h4 : (4:ℝ)<p := by linarith [Real.exp_pos (8*B)]
    have hw : w B p ≤ B/p := by
      exact le_rfl
    by_cases hpy : p ≤ y
    · rw [ite_eq_left hpy]
      have hlog : 8*B ≤ Real.log p := by
        rw [← Real.exp_le_exp,Real.exp_log (by positivity : (0:ℝ)<p)]
        linarith
      apply hw.trans
      have hterm : B/p ≤ Real.log p / p /8 := by
        rw [div_div]; apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) p)]
      exact hterm.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hpy,zero_add]
      exact hw.trans (div_le_div_of_nonneg_left hB.le hYr (by exact_mod_cast (le_of_not_ge hpy)))
  have hs := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div] at hs
  have hD : (∑ p ∈ S.filter (fun p => p ≤ K), |w B p|) ≤ D :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
      ⟨(Finset.mem_filter.mp hp).2,(info (Finset.mem_filter.mp hp).1).1⟩) (fun _ _ _ => abs_nonneg _)
  have hY : (∑ p ∈ S.filter (fun p => p ≤ y), Real.log p / p) ≤ 2*Real.log y := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (t:=y.primesLE) ?_ (by intros; positivity)).trans (Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.weighted_harmonic y hy)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2,(info (Finset.mem_filter.mp hp).1).1⟩
  have hc : (S.card:ℝ) ≤ y := by exact_mod_cast (pool_card m).trans hm
  have hc' : (S.card:ℝ)*(B/y) ≤ B := by rw [← mul_div_assoc,div_le_iff₀ hYr]; nlinarith only [mul_le_mul_of_nonneg_right hc hB.le]
  have hprod : mass B S ≤ Real.exp (∑ p ∈ S,w B p) := by
    rw [Real.exp_sum]; exact Finset.prod_le_prod₀ (fun p hp => by linarith [wpos hB.le hp])
      (fun p _ => by linarith [Real.add_one_le_exp (w B p)])
  have hly : Real.log (y:ℝ) = (k+1:ℕ)*4*Real.log 2 := by
    dsimp [y]; push_cast; rw [Real.log_pow,show (16:ℝ)=2^4 by norm_num,Real.log_pow]; push_cast; ring
  apply hprod.trans
  calc _ ≤ Real.exp (D+B+((k+1:ℕ):ℝ)*Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hs,hD,hY,hc',hly])
       _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),pow_succ]; ring

private theorem expansion (s : Finset ℕ) : mass B s = ∑ t ∈ s.powerset, weight B t :=
  Finset.prod_one_add s

private theorem period_pos {s : Finset ℕ} {L : ℕ} (h : s ⊆ pool L) : 0 < period s :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ hp => (ord_pos (h hp)).ne'))

private theorem contained {s : Finset ℕ} {L h : ℕ} (hs : s ⊆ pool L) (hh : 0<h) :
    s ⊆ primes h ↔ period s ∣ h := by
  rw [period,Finset.lcm_dvd_iff]
  exact ⟨fun h p hp => (mem_pr (hs hp) hh).mp (h hp),
    fun h p hp => (mem_pr (hs hp) hh).mpr (h p hp)⟩

private theorem multiples_card (L d : ℕ) : ((Finset.Icc 1 L).filter (fun h => d ∣ h)).card = L/d := by
  rw [← Nat.card_multiples' L d]
  congr 1
  ext h
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
  omega

/-- Expand before averaging. Each subset occurs precisely at the positive
multiples of its period, including the empty subset with period one. -/
private theorem count_identity (L : ℕ) :
    ∑ h ∈ Finset.Icc 1 L, mass B (primes h) =
      ∑ s ∈ (pool L).powerset, ((L/period s:ℕ):ℝ)*weight B s := by
  classical
  let P := (pool L).powerset
  have row (h : ℕ) (hh : h ∈ Finset.Icc 1 L) : mass B (primes h) =
      ∑ s ∈ P, if period s ∣ h then weight B s else 0 := by
    rw [expansion,← Finset.sum_filter]
    congr 1
    ext s
    simp only [P,Finset.mem_filter,Finset.mem_powerset]
    have hsub : primes h ⊆ pool L := fun p hp => Finset.mem_biUnion.mpr ⟨h,hh,hp⟩
    constructor
    · intro hs
      exact ⟨hs.trans hsub,(contained (hs.trans hsub) (Finset.mem_Icc.mp hh).1).mp hs⟩
    · rintro ⟨hs,hd⟩
      exact (contained hs (Finset.mem_Icc.mp hh).1).mpr hd
  rw [Finset.sum_congr rfl row, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,multiples_card]

private theorem average (hB : 0 < B) : ∃ A : ℝ, 0<A ∧ ∀ L : ℕ,
    ∑ h ∈ Finset.Icc 1 L, mass B (primes h) ≤ A*(L:ℝ) := by
  classical
  obtain ⟨C,hC,growth⟩ := pool_growth hB
  refine ⟨5*C,by positivity,?_⟩
  intro L
  let P := (pool L).powerset
  let U (k : ℕ) := P.filter (fun s => period s ≤ 4^k)
  let v (s : Finset ℕ) := ((L/period s:ℕ):ℝ)*weight B s
  have wt {m : ℕ} {s : Finset ℕ} (hs : s ⊆ pool m) : 0 ≤ weight B s :=
    Finset.prod_nonneg fun p hp => wpos hB.le (hs hp)
  have band {S : Finset (Finset ℕ)} {b k : ℕ} (hb : 0 < b) (hS : S ⊆ U k)
      (hlo : ∀ s ∈ S, b ≤ period s) :
      ∑ s ∈ S, v s ≤ ((L:ℝ)/b)*(C*(2:ℝ)^k) := by
    have sub (s : Finset ℕ) (hs : s ∈ S) : s ⊆ pool L :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (hS hs)).1
    have sub' : S ⊆ (pool (4^k)).powerset := by
      intro s hs
      apply Finset.mem_powerset.mpr
      have hp := period_pos (sub s hs)
      have hupper := (Finset.mem_filter.mp (hS hs)).2
      have hin := (contained (sub s hs) hp).mpr (dvd_refl (period s))
      intro p hps
      exact Finset.mem_biUnion.mpr ⟨period s,Finset.mem_Icc.mpr ⟨hp,hupper⟩,hin hps⟩
    calc _ ≤ ∑ s ∈ S, ((L:ℝ)/b)*weight B s := by
           apply Finset.sum_le_sum
           intro s hs
           apply mul_le_mul_of_nonneg_right _ (wt (sub s hs))
           exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg L)
             (by exact_mod_cast hb) (by exact_mod_cast hlo s hs))
         _ = ((L:ℝ)/b) * ∑ s ∈ S, weight B s := (Finset.mul_sum ..).symm
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           apply (Finset.sum_le_sum_of_subset_of_nonneg sub'
             (fun s hs _ => wt (Finset.mem_powerset.mp hs))).trans
           rw [← expansion]; exact growth k
  have cumulative (k : ℕ) : ∑ s ∈ U k, v s ≤ C*L*(5-4/(2:ℝ)^k) := by
    induction k with
    | zero =>
      have h := band (k:=0) (b:=1) (S:=U 0) (by decide) (fun _ h => h)
        (fun s hs => period_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1))
      norm_num [mul_comm] at h ⊢
      exact h
    | succ k ih =>
      let T := U (k+1) \ U k
      have hu : U k ⊆ U (k+1) := by
        intro s hs
        obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hp,hl.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have h := band (k:=k+1) (b:=4^k) (S:=T) (by positivity) Finset.sdiff_subset (by
        intro s hs
        obtain ⟨hmem,hn⟩ := Finset.mem_sdiff.mp hs
        have hP := (Finset.mem_filter.mp hmem).1
        exact le_of_lt (lt_of_not_ge fun hle => hn (Finset.mem_filter.mpr ⟨hP,hle⟩)))
      have he : (∑ s ∈ T, v s) + (∑ s ∈ U k, v s) = ∑ s ∈ U (k+1), v s := by
        exact Finset.sum_sdiff hu
      rw [← he]
      apply (add_le_add h ih).trans_eq
      push_cast
      rw [show (4:ℝ)^k = (2:ℝ)^k*(2:ℝ)^k by rw [← mul_pow]; norm_num,pow_succ]
      field_simp <;> ring
  rw [count_identity]
  change (∑ s ∈ P, v s) ≤ _
  have eq : ∑ s ∈ U L, v s = ∑ s ∈ P, v s := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro s hs hnot
    have hlt : 4^L < period s := lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hs,h⟩)
    have hL := L.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) L)
    simp [v,Nat.div_eq_of_lt (hL.trans hlt)]
  rw [← eq]
  have hrem := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) L))
    (show 0 ≤ 4/(2:ℝ)^L by positivity)
  exact (cumulative L).trans (by linarith only [hrem])


open Finset
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337

private def reps (L n : ℕ) := ((Icc 1 L).filter (fun a => (n-2^a).Prime)).card

private def hits (X : ℕ) (t : Finset ℕ) :=
  ((Ico X (2*X)).filter (fun n => ∀ a ∈ t, (n-2^a).Prime)).card

/-- Four distinct exponents suffice once there are at least four representations. -/
private theorem fourth_choose (r : ℕ) : r^4 ≤ 81 + 256*r.choose 4 := by
  by_cases h : r < 4
  · exact le_add_right (Nat.pow_le_pow_left (by omega : r ≤ 3) 4)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ r)
  have he := Nat.descFactorial_eq_factorial_mul_choose (4+j) 4
  rw [Nat.add_comm 4 j] at he ⊢
  simp [Nat.descFactorial_succ, Nat.factorial_succ] at he
  nlinarith only [he, Nat.zero_le j, Nat.zero_le (j^2), Nat.zero_le (j^3), Nat.zero_le (j^4)]

private theorem incidence (X L : ℕ) :
    ∑ n ∈ Ico X (2*X), (reps L n).choose 4 =
      ∑ t ∈ (Icc 1 L).powersetCard 4, hits X t := by
  classical
  let I := Icc 1 L
  have row (n : ℕ) : (reps L n).choose 4 =
      ∑ t ∈ I.powersetCard 4, if ∀ a ∈ t, (n-2^a).Prime then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, reps, ← card_powersetCard]
    congr 1
    ext t
    simp only [mem_powersetCard, mem_filter, subset_iff, I]
    constructor
    · rintro ⟨hs,hc⟩
      exact ⟨⟨fun a ha => (hs ha).1,hc⟩,fun a ha => (hs ha).2⟩
    · rintro ⟨⟨hs,hc⟩,hp⟩
      exact ⟨fun a ha => ⟨hs ha,hp a ha⟩,hc⟩
  rw [sum_congr rfl (fun n _ => row n),sum_comm]
  apply sum_congr rfl
  intro t _
  simp [hits, ← sum_filter]

private theorem moment_le (X L : ℕ) :
    ∑ n ∈ Ico X (2*X), (reps L n)^4 ≤
      81*X + 256*∑ t ∈ (Icc 1 L).powersetCard 4, hits X t := by
  calc _ ≤ ∑ n ∈ Ico X (2*X), (81 + 256*(reps L n).choose 4) :=
             sum_le_sum (fun n _ => fourth_choose _)
       _ = _ := by rw [sum_add_distrib,← mul_sum,incidence]; simp [Nat.card_Ico]; omega

private def poly {R : Type*} [CommRing R] (t : Finset ℕ) (x : R) : R :=
  ∏ a ∈ t, (x - (2^a : R))

private theorem map_poly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : Finset ℕ) (x : R) : f (poly t x) = poly t (f x) := by simp [poly, map_ofNat]

private noncomputable def rootCount (t : Finset ℕ) (d : ℕ) := Nat.card {x : ZMod d // poly t x = 0}

private theorem rootCount_mul (t : Finset ℕ) {a b : ℕ} (h : a.Coprime b) :
    rootCount t (a*b) = rootCount t a * rootCount t b := by
  let e := ZMod.chineseRemainder h
  let f := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let g := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  have he (x : ZMod (a*b)) : poly t x = 0 ↔ poly t (e x).1 = 0 ∧ poly t (e x).2 = 0 := by
    have h₁ := map_poly f t x
    have h₂ := map_poly g t x
    change (e (poly t x)).1 = poly t (e x).1 at h₁
    change (e (poly t x)).2 = poly t (e x).2 at h₂
    rw [← h₁, ← h₂]
    constructor
    · rintro h
      simp [h]
    · rintro ⟨u,v⟩
      apply e.injective
      simpa using (Prod.ext u v : e (poly t x) = 0)
  let eqv : {x : ZMod (a*b) // poly t x = 0} ≃
      {x : ZMod a // poly t x = 0} × {x : ZMod b // poly t x = 0} :=
    (Equiv.subtypeEquiv e.toEquiv he).trans Equiv.subtypeProdEquivProd
  exact (Nat.card_congr eqv).trans (Nat.card_prod _ _)

private theorem rootCount_one (t : Finset ℕ) : rootCount t 1 = 1 := by
  let e : {x : ZMod 1 // poly t x = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  exact (Nat.card_congr e).trans (Nat.card_zmod 1)

private noncomputable def density (t : Finset ℕ) : ArithmeticFunction ℝ where
  toFun d := (rootCount t d : ℝ) / d
  map_zero' := by simp

private theorem density_mult (t : Finset ℕ) : (density t).IsMultiplicative := by
  constructor
  · simp [density,rootCount_one]
  · intro a b h
    simp [density,rootCount_mul t h, mul_div_mul_comm]

private theorem count_eq (t : Finset ℕ) (d : ℕ) [NeZero d] :
    rootCount t d = (univ.filter (fun x : ZMod d => poly t x = 0)).card := by
  classical
  simp [rootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem local_roots (t : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    rootCount t p = (t.image (fun a => (2:ZMod p)^a)).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rw [count_eq]
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_image,poly,Finset.prod_eq_zero_iff,sub_eq_zero]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

private def value (t : Finset ℕ) (n : ℕ) := ∏ a ∈ t, (n-2^a)

private theorem rem_interval (t : Finset ℕ) {X d : ℕ} [NeZero d]
    (hX : ∀ a ∈ t, 2^a ≤ X) :
    |(((Ico X (X+X)).filter (fun n => d ∣ value t n)).card : ℝ) -
      (density t d)*X| ≤ rootCount t d := by
  have he : (Ico X (X+X)).filter (fun n => d ∣ value t n) =
      (Ico X (X+X)).filter (fun n : ℕ => poly t (n : ZMod d) = 0) := by
    apply filter_congr
    intro n hn
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [value,poly,Nat.cast_prod]
    apply Eq.congr_left
    apply prod_congr rfl
    intro a ha
    rw [Nat.cast_sub ((hX a ha).trans (mem_Ico.mp hn).1)]
    simp
  have hh := zmod_predicate_Ico_discrepancy d (fun x => poly t x = 0) X X
  rw [← count_eq] at hh
  rw [he]
  convert hh using 2 <;> change _ = _ <;> dsimp [density] <;> ring

private def good (t : Finset ℕ) (y : ℕ) :=
  y.primesLE.filter (fun p => 4 < p ∧ (t.image (fun a => (2:ZMod p)^a)).card = 4)

private def modulus (S : Finset ℕ) := ∏ p ∈ S, p

private theorem modulus_factors {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    (modulus S).primeFactors = S := Nat.primeFactors_prod hs

private theorem modulus_sq {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    Squarefree (modulus S) := by
  have hh := Nat.squarefree_prod_primeFactors (modulus S)
  rwa [modulus_factors hs] at hh

private theorem good_prime {t : Finset ℕ} {y p : ℕ} (hp : p ∈ good t y) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

private theorem good_mem {t : Finset ℕ} {y p : ℕ} (hp : p.Prime) (hd : p ∣ modulus (good t y)) :
    p ∈ good t y := by
  rw [← modulus_factors (fun q hq => good_prime hq)]
  exact Nat.mem_primeFactors.mpr ⟨hp,hd,(modulus_sq (fun q hq => good_prime hq)).ne_zero⟩

private theorem density_good {t : Finset ℕ} {y p : ℕ} (h : p ∈ good t y) :
    density t p = 4/(p:ℝ) := by
  change (rootCount t p : ℝ) / p = _
  rw [local_roots t (good_prime h), (mem_filter.mp h).2.2]
  norm_num

private noncomputable def sieve (X y : ℕ) (t : Finset ℕ) :=
  PrimePairSieve.imageSieve (Ico X (X+X)) (value t) (modulus (good t y))
    (modulus_sq (fun p hp => good_prime hp)) (density t) (density_mult t)
    (fun p hp hd => by rw [density_good (good_mem hp hd)]; exact div_pos (by norm_num) (by exact_mod_cast hp.pos))
    (fun p hp hd => by
      have hm := good_mem hp hd
      rw [density_good hm,div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast (mem_filter.mp hm).2.1)

open SelbergOptimal in
/-- A polynomial remainder suffices at the small cutoff used below. -/
private theorem crude (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hr : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d:ℝ)) :
    s.siftedSum ≤ s.totalMass / SelbergOptimal.normalizer s z + (z:ℝ)^4 := by
    have hw (d : ℕ) (hd : d ∣ s.prodPrimes) : |optimalWeight s z d| ≤ 1 := by
      rw [optimalWeight_formula s z d hd]
      convert abs_normalized_complement_le_one s hz hd using 1
      unfold complementNormalizer
      congr 1
      ring
    have hmass : (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d| * (d:ℝ)) ≤ (z:ℝ)^2 := by
      let F := s.prodPrimes.divisors.filter (fun d => d ≤ z)
      calc _ ≤ ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then (z:ℝ) else 0 := by
                 refine sum_le_sum fun d hd => ?_
                 split_ifs with h
                 · exact (mul_le_mul_of_nonneg_right (hw d (Nat.dvd_of_mem_divisors hd))
                      (Nat.cast_nonneg d)).trans (by simpa using (show (d:ℝ) ≤ z by exact_mod_cast h))
                 · rw [optimalWeight_eq_zero_of_lt s (lt_of_not_ge h)]; simp
           _ = (F.card:ℝ)*z := by simp [F,← sum_filter]
           _ ≤ _ := by
             have hsub : F ⊆ Icc 1 z := fun d hd =>
               mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
             have hh := card_le_card hsub
             simp [Nat.card_Icc] at hh
             rw [sq]
             exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)
    have he := SelbergError.errSum_lambdaSquared_le_sq s (optimalWeight s z) (fun d => (d:ℝ))
      (fun a ha b hb => (hr _ (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))).trans
        (by exact_mod_cast Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)))
    apply (siftedSum_le s hz).trans
    refine add_le_add le_rfl (he.trans ?_)
    exact (pow_le_pow_left₀ (sum_nonneg (by intros; positivity)) hmass 2).trans_eq (by ring)

private theorem sieve_rem {t : Finset ℕ} {X y : ℕ} (hx : ∀ a ∈ t, 2^a ≤ X) :
    ∀ d, d ∣ (sieve X y t).prodPrimes → |(sieve X y t).rem d| ≤ (d:ℝ) := by
  intro d hd
  haveI : NeZero d := ⟨ne_zero_of_dvd_ne_zero (sieve X y t).prodPrimes_ne_zero hd⟩
  have h := rem_interval (d:=d) t hx
  unfold BoundingSieve.rem sieve
  rw [PrimePairSieve.imageSieve_multSum]
  change |_ - density t d * ((Ico X (X+X)).card:ℝ)| ≤ _
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left]
  apply h.trans
  rw [count_eq]
  exact_mod_cast (card_filter_le ..).trans (le_of_eq (ZMod.card d))

private def g (p : ℕ) : ℝ := (4/(p:ℝ)) * (1-4/(p:ℝ))⁻¹

private theorem g_pos {t : Finset ℕ} {y p : ℕ} (hp : p ∈ good t y) : 0 < g p := by
  have hh : (4:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  have hp0 : (0:ℝ) < p := by linarith
  have hlt := (div_lt_one hp0).mpr hh
  unfold g
  positivity

private theorem odds_ratio {t : Finset ℕ} {y p : ℕ} (hp : p ∈ good t y) :
    g p/(1+g p) = 4/(p:ℝ) := by
  have hh : (4:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  unfold g
  field_simp
  ring

private theorem normalizer_sum (t : Finset ℕ) (X y z : ℕ) :
    SelbergOptimal.normalizer (sieve X y t) z =
      ∑ v ∈ (good t y).powerset, if modulus v ≤ z then ∏ p ∈ v, g p else 0 := by
  classical
  let S := good t y
  let P := modulus S
  have prime (v : Finset ℕ) (hv : v ∈ S.powerset) : ∀ p ∈ v, p.Prime :=
    fun p hp => good_prime ((mem_powerset.mp hv) hp)
  have fac (v : Finset ℕ) (hv : v ∈ S.powerset) : (modulus v).primeFactors = v :=
    modulus_factors (prime v hv)
  have hP := modulus_sq (S:=S) (fun p hp => good_prime hp)
  have hmap : P.divisors = S.powerset.image modulus := by
    ext d
    constructor
    · intro hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hs := Nat.primeFactors_mono hdvd hP.ne_zero
      change d.primeFactors ⊆ (modulus S).primeFactors at hs
      rw [modulus_factors (fun p hp => good_prime hp)] at hs
      exact mem_image.mpr ⟨_,mem_powerset.mpr hs,Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hdvd)⟩
    · intro hd
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hv),hP.ne_zero⟩
  unfold SelbergOptimal.normalizer
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap,sum_image (fun a ha b hb h => (fac a ha).symm.trans ((congrArg Nat.primeFactors h).trans (fac b hb)))]
  refine sum_congr rfl fun v hv => ?_
  split_ifs
  · rw [BoundingSieve.selbergTerms_apply]
    change density t (modulus v) * (∏ p ∈ (modulus v).primeFactors, _) = _
    rw [fac v hv,modulus,(density_mult t).map_prod_of_prime v (prime v hv),← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    change density t p * (1-density t p)⁻¹ = g p
    rw [density_good ((mem_powerset.mp hv) hp)]
    rfl
  · rfl

private theorem retained (t : Finset ℕ) (X y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ good t y, (1+g p)) ≤ 2*SelbergOptimal.normalizer (sieve X y t) (y^16) := by
  let S := good t y
  let W (v : Finset ℕ) := ∏ p ∈ v, g p
  let M := ∏ p ∈ S, (1+g p)
  let D := SelbergOptimal.normalizer (sieve X y t) (y^16)
  have wp (v : Finset ℕ) (hv : v ∈ S.powerset) : 0 ≤ W v :=
    prod_nonneg (fun p hp => (g_pos ((mem_powerset.mp hv) hp)).le)
  have total : (∑ v ∈ S.powerset, W v) = M := (prod_one_add _).symm
  have heavy (v : Finset ℕ) (hv : v ∈ S.powerset) :
      (if y^16 < modulus v then W v else 0)*(16*Real.log y) ≤ W v*Real.log (modulus v) := by
    have hip : 0 < modulus v := prod_pos (fun p hp => (good_prime ((mem_powerset.mp hv) hp)).pos)
    split
    · rename_i h
      apply mul_le_mul_of_nonneg_left _ (wp v hv)
      have hh := Real.log_le_log (by positivity : (0:ℝ)<((y^16:ℕ):ℝ))
        (by exact_mod_cast h.le : ((y^16:ℕ):ℝ) ≤ modulus v)
      simpa [Real.log_pow] using hh
    · rw [zero_mul]
      exact mul_nonneg (wp v hv) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := CentralSelberg.powerset_moment S g (fun p => Real.log (p:ℝ))
      (fun p hp => (g_pos hp).le)
  have bound : (∑ p ∈ S, g p/(1+g p)*Real.log p) ≤ 8*Real.log y := by
    calc _ = 4*∑ p ∈ S, Real.log p/p := by
               rw [mul_sum]
               exact sum_congr rfl fun p hp => by rw [odds_ratio hp]; ring
         _ ≤ 4 * ∑ p ∈ y.primesLE, Real.log p/p := by
               apply mul_le_mul_of_nonneg_left _ (by norm_num)
               exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
         _ ≤ _ := by linarith only [CentralSelberg.weighted_harmonic y (by omega)]
  have hm : 0 ≤ M := prod_nonneg fun p hp => by linarith [(g_pos hp).le]
  have moment : (∑ v ∈ S.powerset, W v*Real.log (modulus v)) ≤ M*(8*Real.log y) := by
    calc _ = ∑ v ∈ S.powerset, W v*(∑ p ∈ v, Real.log (p:ℝ)) := by
               refine sum_congr rfl fun v hv => ?_
               rw [modulus,Nat.cast_prod,Real.log_prod]
               intro p hp; exact_mod_cast (good_prime ((mem_powerset.mp hv) hp)).ne_zero
         _ = _ := mean
         _ ≤ _ := mul_le_mul_of_nonneg_left bound hm
  have diff : (∑ v ∈ S.powerset, if y^16 < modulus v then W v else 0) = M - D := by
    rw [← total,show D = _ from normalizer_sum t X y (y^16),← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : modulus v ≤ y^16 <;> simp [h,not_lt.mpr,lt_of_not_ge,W]
  have hh := (sum_le_sum heavy).trans moment
  rw [← sum_mul,diff] at hh
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  change M ≤ 2*D
  apply le_of_mul_le_mul_right (a:=Real.log y) _ hl
  linarith only [hh]

private theorem hits_sifted {X y : ℕ} {t : Finset ℕ} (hx : ∀ a ∈ t, 2^a+y < X) :
    (hits X t:ℝ) ≤ (sieve X y t).siftedSum := by
  unfold sieve
  rw [PrimePairSieve.imageSieve_siftedSum]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨by simpa [two_mul] using hn, ?_⟩
  change (∏ p ∈ good t y, p).Coprime (∏ a ∈ t, (n-2^a))
  apply Nat.Coprime.prod_left
  intro p hpg
  apply Nat.Coprime.prod_right
  intro a ha
  apply (good_prime hpg).coprime_iff_not_dvd.mpr
  intro hd
  have he := ((hp a ha).eq_one_or_self_of_dvd p hd).resolve_left (good_prime hpg).ne_one
  have hpy := (Nat.mem_primesLE.mp (mem_filter.mp hpg).1).1
  have hna := (mem_Ico.mp hn).1
  have := hx a ha
  omega

private theorem raw_bound {X y : ℕ} {t : Finset ℕ} (hy : 2 ≤ y) (hx : ∀ a ∈ t, 2^a+y < X) :
    (hits X t:ℝ) ≤ 2*X / (∏ p ∈ good t y, (1+g p)) + (y:ℝ)^64 := by
  have hz : 1 ≤ y^16 := Nat.one_le_pow _ _ (by omega)
  have hb := crude (sieve X y t) hz (sieve_rem (fun a ha => by have := hx a ha; omega))
  have h := retained t X y hy
  have hn := SelbergOptimal.normalizer_pos (sieve X y t) hz
  have hm : 0 < ∏ p ∈ good t y, (1+g p) := prod_pos fun p hp => by linarith [g_pos hp]
  apply (hits_sifted hx).trans (hb.trans ?_)
  refine add_le_add ?_ (by push_cast; ring_nf; rfl)
  change ((Ico X (X+X)).card:ℝ) / _ ≤ _
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left]
  apply (div_le_div_iff₀ hn hm).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) X)]

open Goldbach.ShortComb

private theorem collision {t : Finset ℕ} (ht : t.card = 4) {y p : ℕ}
    (hp : p ∈ y.primesLE) (hp4 : 4 < p) (hbad : p ∉ good t y) :
    ∃ u ∈ increasing t, p ∈ primes (u.2-u.1) := by
  have hn : ¬Set.InjOn (fun a : ℕ => (2:ZMod p)^a) t := by
    intro h
    exact hbad (mem_filter.mpr ⟨hp,hp4,(card_image_of_injOn h).trans ht⟩)
  simp only [Set.InjOn] at hn
  push_neg at hn
  obtain ⟨a,ha,b,hb,he,hab⟩ := hn
  have aux (a b : ℕ) (ha : a ∈ t) (hb : b ∈ t) (hlt : a < b)
      (he : (2:ZMod p)^a = 2^b) : ∃ u ∈ increasing t, p ∈ primes (u.2-u.1) := by
    refine ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hlt⟩,?_⟩
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primesLE hp⟩
    have h2 : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      exact (ZMod.natCast_eq_zero_iff ..).not.mpr (fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega)
    have hh : (2:ZMod p)^a * 2^(b-a) = 2^a * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, he]
    have hpow := mul_left_cancel₀ (pow_ne_zero a h2) hh
    have hd := (powpred p (b-a)).mp (orderOf_dvd_of_pow_eq_one hpow)
    have hgt : 1 < (2:ℕ)^(b-a) := one_lt_pow₀ (by decide) (by omega)
    change p ∈ primes (b-a)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp,hd,Nat.sub_ne_zero_of_lt hgt⟩,by omega⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact aux a b ha hb h he
  · exact aux b a hb ha h he.symm

private def localCost (p : ℕ) : ℝ := (1+2/(p:ℝ))^4
private def cost (h : ℕ) : ℝ := ∏ p ∈ primes h, localCost p
private def H (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹ ^ 4

private theorem localCost_one (p : ℕ) : 1 ≤ localCost p :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

private theorem H_good {p : ℕ} (hp : 4 < p) : H p ≤ 1+g p := by
  have h : (4:ℝ)<p := by exact_mod_cast hp
  have h0 : (0:ℝ)<p := by linarith
  have h1 : (0:ℝ)<1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have h4 : (0:ℝ)<1-4/(p:ℝ) := sub_pos.mpr ((div_lt_one h0).mpr h)
  have hb := one_add_mul_le_pow (a:= -(p:ℝ)⁻¹) (by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1:ℝ)<p)]) 4
  have hle : 1-4/(p:ℝ) ≤ (1-(p:ℝ)⁻¹)^4 := by convert hb using 1 <;> push_cast <;> ring
  have hc : 1+g p = (1-4/(p:ℝ))⁻¹ := by unfold g; field_simp; ring
  rw [hc,H,inv_pow]
  exact inv_anti₀ h4 hle

private theorem H_bad {p : ℕ} (hp : p.Prime) : H p ≤ localCost p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ)<p := by linarith
  have h1 : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  apply pow_le_pow_left₀ (inv_nonneg.mpr h1.le)
  rw [inv_le_iff_one_le_mul₀ h1]
  field_simp
  nlinarith

/-- Charge each missing local sieve factor to a pair of coincident residues. -/
private theorem euler_comp (t : Finset ℕ) (ht : t.card = 4) (y : ℕ) :
    (Real.log ((y:ℝ)+1))^4 ≤ 16^4 * (∏ p ∈ good t y, (1+g p)) *
      (∏ u ∈ increasing t, cost (u.2-u.1)) := by
  classical
  let F (p : ℕ) := if p ≤ 4 then (16:ℝ) else 1
  let G (p : ℕ) := if p ∈ good t y then 1+g p else 1
  let E (u : ℕ × ℕ) (p : ℕ) := if p ∈ primes (u.2-u.1) then localCost p else 1
  have f1 (p : ℕ) : 1 ≤ F p := by dsimp [F]; split <;> norm_num
  have g1 (p : ℕ) : 1 ≤ G p := by
    dsimp [G]
    split_ifs with hp
    · linarith [g_pos hp]
    · rfl
  have e1 (u : ℕ × ℕ) (p : ℕ) : 1 ≤ E u p := by dsimp [E]; split <;> simp_all [localCost_one]
  have ep1 (p : ℕ) : 1 ≤ ∏ u ∈ increasing t, E u p := one_le_prod₀ (fun u _ => e1 u p)
  have pt (p : ℕ) (hp : p ∈ y.primesLE) : H p ≤ F p*G p*(∏ u ∈ increasing t, E u p) := by
    have hp' := Nat.prime_of_mem_primesLE hp
    by_cases hs : p ≤ 4
    · have h0 : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have hl : localCost p ≤ 16 := by
        change (1+2/(p:ℝ))^4 ≤ 16
        have hh := (div_le_one (by linarith : (0:ℝ)<p)).mpr h0
        exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+2/(p:ℝ) ≤ 2) 4).trans (by norm_num)
      apply ((H_bad hp').trans hl).trans
      rw [show F p=16 by simp [F,hs]]
      nlinarith only [g1 p,ep1 p,mul_nonneg (sub_nonneg.mpr (g1 p)) (sub_nonneg.mpr (ep1 p))]
    · rw [show F p=1 by simp [F,hs],one_mul]
      by_cases hg : p ∈ good t y
      · exact (H_good (lt_of_not_ge hs)).trans ((by simp [G,hg] : 1+g p = G p).le.trans
          (le_mul_of_one_le_right (by linarith [g1 p]) (ep1 p)))
      · obtain ⟨u,hu,hpU⟩ := collision ht hp (lt_of_not_ge hs) hg
        rw [show G p=1 by simp [G,hg],one_mul]
        apply (H_bad hp').trans
        rw [← show E u p = localCost p by simp [E,hpU]]
        simpa using (prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hu)
          (f:= fun v => E v p) (fun v _ => (zero_le_one.trans (e1 v p))) (fun v _ _ => e1 v p))
  have fbound : (∏ p ∈ y.primesLE, F p) ≤ 16^4 := by
    rw [show (∏ p ∈ y.primesLE, F p) = (16:ℝ)^(y.primesLE.filter (· ≤ 4)).card by simp [F,← prod_filter]]
    apply pow_le_pow_right₀ (by norm_num)
    have hsub : y.primesLE.filter (· ≤ 4) ⊆ Icc 1 4 := fun p hp => mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le,(mem_filter.mp hp).2⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have gg : (∏ p ∈ y.primesLE, G p) = ∏ p ∈ good t y, (1+g p) := by
    rw [show (∏ p ∈ y.primesLE, G p) = ∏ p ∈ y.primesLE.filter (· ∈ good t y), (1+g p) by simp [G,prod_filter]]
    congr 1
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
  have eb (u : ℕ × ℕ) : (∏ p ∈ y.primesLE, E u p) ≤ cost (u.2-u.1) := by
    unfold cost
    dsimp only [E]
    rw [← prod_filter]
    exact prod_le_prod_of_subset_of_one_le₀ (fun p hp => (mem_filter.mp hp).2)
      (fun p _ => zero_le_one.trans (localCost_one p)) (fun p _ _ => localCost_one p)
  calc _ ≤ ∏ p ∈ y.primesLE, H p := by
             simpa [H,prod_pow] using pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) y] : (1:ℝ) ≤ y + 1))
               (CentralSelberg.harmonic_product y) 4
       _ ≤ ∏ p ∈ y.primesLE, F p*G p*(∏ u ∈ increasing t,E u p) :=
             prod_le_prod₀ (fun p _ => by unfold H; positivity) pt
       _ = (∏ p ∈ y.primesLE,F p)*(∏ p ∈ good t y,(1+g p))*(∏ u ∈ increasing t,∏ p ∈ y.primesLE,E u p) := by
             rw [prod_mul_distrib,prod_mul_distrib,gg,prod_comm]
       _ ≤ _ := by
             apply mul_le_mul
             · exact mul_le_mul_of_nonneg_right fbound (prod_nonneg (fun p hp => by linarith [g_pos hp]))
             · exact prod_le_prod₀ (fun u _ => prod_nonneg (fun p _ => zero_le_one.trans (e1 u p))) (fun u _ => eb u)
             · exact prod_nonneg (fun u _ => prod_nonneg (fun p _ => zero_le_one.trans (e1 u p)))
             · exact mul_nonneg (by norm_num) (prod_nonneg (fun p hp => by linarith [g_pos hp]))

private theorem power_linear (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    (1+2*x)^k ≤ 1+((3:ℝ)^k-1)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have h₁ : 0 ≤ (3:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have h₂ := mul_nonneg h₁ (mul_nonneg hx (sub_nonneg.mpr h1))
    nlinarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0≤1+2*x),h₂]

private def B₀ : ℝ := 3^64
private def score (h : ℕ) := mass B₀ (primes h)

private theorem score_pos (h : ℕ) : 0 ≤ score h := by
  unfold score mass w B₀
  positivity

private theorem cost_power (h : ℕ) : (cost h)^16 ≤ score h := by
  unfold cost score mass
  rw [← prod_pow]
  refine prod_le_prod₀ (fun p _ => by unfold localCost; positivity) (fun p hp => ?_)
  have hpos := Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1
  have hx : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
  have he := power_linear (p:ℝ)⁻¹ (by positivity) hx 64
  unfold localCost w B₀
  rw [← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  nlinarith only [he,inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)]

private def correction (t : Finset ℕ) := ∏ u ∈ increasing t, cost (u.2-u.1)

private theorem correction_one (t : Finset ℕ) : 1 ≤ correction t :=
  one_le_prod₀ (fun u _ => one_le_prod₀ (fun p _ => localCost_one p))

private theorem largest_pair (t : Finset ℕ) (ht : t.card = 4) :
    correction t ≤ 1 + ∑ u ∈ increasing t, score (u.2-u.1) := by
  classical
  by_cases h : (increasing t).Nonempty
  · obtain ⟨u,hu,hmax⟩ := exists_max_image (increasing t) (fun v => cost (v.2-v.1)) h
    have hnum : (increasing t).card ≤ 16 := (card_filter_le ..).trans (by simp [card_product,ht])
    have hc (v : ℕ × ℕ) : 1 ≤ cost (v.2-v.1) := one_le_prod₀ (fun p _ => localCost_one p)
    have hs := single_le_sum (f:=fun v : ℕ × ℕ => score (v.2-v.1)) (fun v _ => score_pos _) hu
    calc correction t ≤ ∏ _v ∈ increasing t, cost (u.2-u.1) := prod_le_prod₀ (fun v _ => zero_le_one.trans (hc v)) hmax
         _ = _ := prod_const _
         _ ≤ cost (u.2-u.1)^16 := pow_le_pow_right₀ (hc u) hnum
         _ ≤ _ := (cost_power _).trans (by linarith only [hs])
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty,add_zero]
    simp [correction,not_nonempty_iff_eq_empty.mp h]

private theorem pair_fiber (I : Finset ℕ) (u : ℕ × ℕ) (hu : u ∈ increasing I) :
    ((I.powersetCard 4).filter (fun t => u ∈ increasing t)).card ≤ I.card^2 := by
  classical
  let b : Finset ℕ := {u.1,u.2}
  have hlt := (mem_filter.mp hu).2
  have hb : b.card = 2 := by simp [b,ne_of_lt hlt]
  let T := (I.powersetCard 4).filter (fun t => u ∈ increasing t)
  have has (t : Finset ℕ) (h : t ∈ T) : b ⊆ t := by
    obtain ⟨hm,_⟩ := mem_filter.mp (mem_filter.mp h).2
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    exact insert_subset h₁ (singleton_subset_iff.mpr h₂)
  have hinj : Set.InjOn (fun t : Finset ℕ => t \ b) T := by
    intro a ha c hc he
    have hh := congrArg (fun v : Finset ℕ => v ∪ b) he
    simpa [sdiff_union_of_subset (has a ha),sdiff_union_of_subset (has c hc)] using hh
  have hmap : Set.MapsTo (fun t : Finset ℕ => t \ b) T (I.powersetCard 2) := by
    intro t ht
    obtain ⟨htI,ht4⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    exact mem_powersetCard.mpr ⟨sdiff_subset.trans htI,by rw [card_sdiff_of_subset (has t ht),ht4,hb]⟩
  exact (card_le_card_of_injOn _ hmap hinj).trans ((card_powersetCard 2 I).le.trans (Nat.choose_le_pow _ _))

private theorem aggregate : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
    (∑ t ∈ (Icc 1 L).powersetCard 4, correction t) ≤ C*(L:ℝ)^4 := by
  classical
  obtain ⟨A,hA,hm⟩ := average (B:=B₀) (by unfold B₀; positivity)
  refine ⟨1+A,by positivity,?_⟩
  intro L
  let I := Icc 1 L
  let T := I.powersetCard 4
  have hI : I.card = L := by simp [I,Nat.card_Icc]
  have hT : (T.card:ℝ) ≤ (L:ℝ)^4 := by exact_mod_cast (show T.card ≤ L^4 by simp [T,card_powersetCard,hI,Nat.choose_le_pow])
  let f (u : ℕ × ℕ) := score (u.2-u.1)
  have row (t : Finset ℕ) (ht : t ∈ T) :
      (∑ u ∈ increasing t, f u) = ∑ u ∈ increasing I, if u ∈ increasing t then f u else 0 := by
    rw [← sum_filter]
    congr 1
    symm
    apply filter_mem_eq_inter.trans
    apply inter_eq_right.mpr
    intro u hu
    obtain ⟨hp,hlt⟩ := mem_filter.mp hu
    have hs := (mem_powersetCard.mp ht).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hs (mem_product.mp hp).1,hs (mem_product.mp hp).2⟩,hlt⟩
  have col (u : ℕ × ℕ) (hu : u ∈ increasing I) :
      (∑ t ∈ T, if u ∈ increasing t then f u else 0) ≤ (L:ℝ)^2*f u := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (score_pos _)
    exact_mod_cast (pair_fiber I u hu).trans_eq (by rw [hI])
  have hgap := (gap_mass L score score_pos).trans (mul_le_mul_of_nonneg_left (hm L) (Nat.cast_nonneg _))
  have sums : (∑ t ∈ T, ∑ u ∈ increasing t, f u) ≤ (L:ℝ)^2*((L:ℝ)*(A*L)) := by
    rw [sum_congr rfl row,sum_comm]
    apply (sum_le_sum col).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hgap (sq_nonneg _)
  calc _ ≤ ∑ t ∈ T, (1+∑ u ∈ increasing t,f u) := sum_le_sum fun t ht => largest_pair t (mem_powersetCard.mp ht).2
       _ = (T.card:ℝ)+∑ t ∈ T,∑ u ∈ increasing t,f u := by simp [sum_add_distrib]
       _ ≤ _ := (add_le_add hT sums).trans_eq (by ring)

private def K : ℝ := 256 / Real.log 2
private def coeff : ℝ := (2 * 16^4) * K^4

/-- Take a power of two with exponent one 128th of the binary logarithm. -/
private theorem scales {X : ℕ} (hX : 2^128 ≤ X) :
    let L := Nat.log 2 X / 2
    ∃ y : ℕ, 2 ≤ y ∧ 0 < L ∧
      (∀ a ≤ L, 2^a+y < X) ∧ (L:ℝ) ≤ K*Real.log ((y:ℝ)+1) ∧
      (L:ℝ)^4*(y:ℝ)^64 ≤ (256:ℝ)^4*X := by
  let l := Nat.log 2 X
  let j := l/128
  let L := l/2
  have hl : 128 ≤ l := Nat.le_log_of_pow_le (by decide) hX
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hL : L ≤ 256*j := by dsimp [L,j]; omega
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hp : 2^l ≤ X := Nat.pow_log_le_self 2 hx.ne'
  let y : ℕ := 2^j
  have h2 : 2 ≤ y := by simpa [y] using Nat.pow_le_pow_right (n:=2) (by decide) hj
  refine ⟨y,h2,by change 0 < l/2; omega,?_,?_,?_⟩
  · intro a ha
    have ha' : a ≤ L := ha
    have hsmall : j ≤ L := by dsimp [j,L]; omega
    have hle := Nat.pow_le_pow_right (n:=2) (by decide) ha'
    have hle' := Nat.pow_le_pow_right (n:=2) (by decide) hsmall
    have htop := (Nat.pow_le_pow_right (n:=2) (by decide) (show L+2 ≤ l by dsimp [L]; omega)).trans hp
    rw [pow_add] at htop
    change 2^a + 2^j < X
    have hjp := Nat.two_pow_pos L
    omega
  · have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hlog : (j:ℝ)*Real.log 2 ≤ Real.log ((y:ℝ)+1) := by
      calc _ = Real.log (y:ℝ) := by simp [y,Real.log_pow]
           _ ≤ _ := Real.log_le_log (by positivity) (by linarith)
    change (L:ℝ) ≤ (256/Real.log 2)*_
    rw [div_mul_eq_mul_div,le_div_iff₀ hlog2]
    have hLr : (L:ℝ) ≤ 256*j := by exact_mod_cast hL
    nlinarith only [mul_le_mul_of_nonneg_right hLr hlog2.le,hlog]
  · have hly : L ≤ 256*y := hL.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le))
    have hyx : y^68 ≤ X := by
      change (2^j)^68 ≤ X
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (show j*68 ≤ l by dsimp [j]; omega)).trans hp
    have hr : (L:ℝ)^4 ≤ (256*(y:ℝ))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hly) 4
    change (L:ℝ)^4*(y:ℝ)^64 ≤ _
    calc _ ≤ (256*(y:ℝ))^4*(y:ℝ)^64 := mul_le_mul_of_nonneg_right hr (by positivity)
         _ = (256:ℝ)^4 * (y:ℝ)^68 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hyx) (by norm_num)

private theorem hits_bound {X y L : ℕ} {t : Finset ℕ} (ht : t ∈ (Icc 1 L).powersetCard 4)
    (hy : 2 ≤ y) (hL : 0 < L) (hx : ∀ a ≤ L, 2^a+y < X)
    (hlog : (L:ℝ) ≤ K*Real.log ((y:ℝ)+1)) :
    (hits X t:ℝ) ≤ (coeff*X/(L:ℝ)^4)*correction t + (y:ℝ)^64 := by
  obtain ⟨htI,ht4⟩ := mem_powersetCard.mp ht
  have h := raw_bound hy (fun a ha => hx a (mem_Icc.mp (htI ha)).2)
  apply h.trans
  refine add_le_add ?_ le_rfl
  let M := ∏ p ∈ good t y, (1+g p)
  have hm : 0 < M := prod_pos fun p hp => by linarith [g_pos hp]
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hk : 0 < K := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have he := euler_comp t ht4 y
  change _ ≤ 16^4*M*correction t at he
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog 4
  rw [mul_pow] at hp
  have hl := hp.trans (mul_le_mul_of_nonneg_left he (pow_nonneg hk.le _))
  change 2*X/M ≤ (coeff*X/(L:ℝ)^4)*correction t
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hm (pow_pos hL0 _)]
  dsimp only [coeff]
  nlinarith only [mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2*X by positivity)]

private theorem fourth_bound : ∃ C : ℝ, 0 < C ∧ ∀ X ≥ 2^128,
    (∑ n ∈ Ico X (2*X), (reps (Nat.log 2 X/2) n)^4 : ℕ) ≤ C*(X:ℝ) := by
  obtain ⟨A,hA,havg⟩ := aggregate
  have hk : 0 < K := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hc : 0 ≤ coeff := by dsimp [coeff]; positivity
  refine ⟨81+256*(coeff*A+256^4),by positivity,?_⟩
  intro X hX
  let L := Nat.log 2 X/2
  let T := (Icc 1 L).powersetCard 4
  obtain ⟨y,hy,hL,hx,hlog,herr⟩ := scales hX
  have hL0 : 0 < (L:ℝ) := by exact_mod_cast hL
  have hcard : (T.card:ℝ) ≤ (L:ℝ)^4 := by
    exact_mod_cast (show T.card ≤ L^4 by simp [T,card_powersetCard,Nat.card_Icc,Nat.choose_le_pow])
  have htot : (∑ t ∈ T, (hits X t:ℝ)) ≤ (coeff*A+256^4)*(X:ℝ) := by
    calc _ ≤ ∑ t ∈ T, ((coeff*X/(L:ℝ)^4)*correction t + (y:ℝ)^64) :=
               sum_le_sum fun t ht => hits_bound ht hy hL hx hlog
         _ = (coeff*X/(L:ℝ)^4)*(∑ t ∈ T, correction t) + (T.card:ℝ)*(y:ℝ)^64 := by
               rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
         _ ≤ (coeff*X/(L:ℝ)^4)*(A*(L:ℝ)^4)+(256:ℝ)^4*X :=
               (add_le_add (mul_le_mul_of_nonneg_left (havg L) (by positivity))
                 ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans herr))
         _ = _ := by field_simp <;> ring
  have hn := (Nat.cast_le (α:=ℝ)).mpr (moment_le X L)
  push_cast at hn ⊢
  change _ ≤ (81+256*(coeff*A+256^4))*(X:ℝ)
  calc _ ≤ 81*(X:ℝ)+256*∑ t ∈ T, (hits X t:ℝ) := hn
       _ ≤ _ := by linarith only [htot]

end
end RomanovFour

theorem Conjectures.Cuts.Taskec3e8bf7125ba11a5bf6ec37 : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := Nat.log (2 : ℕ) x3 / (2 : ℕ);         have x6 : ℕ → ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Icc (1 : ℕ) x5 | Nat.Prime (x6 - (2 : ℕ) ^ x7)}.card;         ↑(∑ x7 ∈ Finset.Ico x3 ((2 : ℕ) * x3), x6 x7 ^ (4 : ℕ)) ≤ x1 * ↑x3) := by
  obtain ⟨C,hC,h⟩ := RomanovFour.fourth_bound
  exact ⟨C,hC,2^128,h⟩
