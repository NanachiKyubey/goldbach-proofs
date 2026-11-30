import Conjectures.Goldbach.RoughFifthMass

open scoped ComplexConjugate

namespace GoldbachWideMixedRemainder
noncomputable def linnikDiagonalPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ)*Complex.I)
def linnikReducedResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => Nat.Coprime a q)
end GoldbachWideMixedRemainder


namespace GoldbachWideMixedRemainder

open Finset ArithmeticFunction Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem exp_primitive_phase_power {q : ℕ} (hq : q ≠ 0) (a : ℕ) (k : ℤ) :
    ((Complex.exp (2 * Real.pi * Complex.I / (q:ℂ))) ^ a) ^ k =
      linnikDiagonalPhase ((k:ℝ)*a/q) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  unfold linnikDiagonalPhase
  congr 1
  push_cast
  field_simp

/-- Ramanujan's sum at an arbitrary integer frequency, by Möbius inversion
over the orders of the roots of unity. -/
theorem linnikRamanujan_sum (q : ℕ) (hq : 0 < q) (k : ℤ) :
    (∑ a ∈ linnikReducedResidues q, linnikDiagonalPhase ((k:ℝ)*a/q)) =
      ∑ d ∈ q.divisors, if (d:ℤ) ∣ k then (d:ℂ) * (μ (q/d) : ℂ) else 0 := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let F : ArithmeticFunction ℂ := ⟨fun n => ∑ z ∈ primitiveRoots n ℂ, z^k, by simp⟩
  let G : ArithmeticFunction ℂ := ⟨fun n => if (n:ℤ) ∣ k then (n:ℂ) else 0, by simp⟩
  have hF : F * (ζ : ArithmeticFunction ℂ) = G := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    let : NeZero n := ⟨hn⟩
    let z := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
    have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
    rw [coe_mul_zeta_apply]
    change (∑ d ∈ n.divisors, ∑ x ∈ primitiveRoots d ℂ, x^k) =
      if (n:ℤ) ∣ k then (n:ℂ) else 0
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ a ∈ Finset.range n, (z^k)^a) =
        ∑ x ∈ nthRootsFinset n (1 : ℂ), x^k := by
      apply Finset.sum_bij (fun a _ => z^a)
      · intro a _
        apply (mem_nthRootsFinset hn' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨a,ha,he⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hn' _).mp hx)
        exact ⟨a,Finset.mem_range.mpr ha,he⟩
      · intro a _
        rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast]
    rw [← hall]
    split_ifs with hd
    · rw [(hz.zpow_eq_one_iff_dvd k).2 hd]
      simp
    · have hz1 : z^k ≠ 1 := fun h => hd ((hz.zpow_eq_one_iff_dvd k).1 h)
      have hp : (z^k)^n = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hz.pow_eq_one, one_zpow]
      have he := geom_sum_mul (z^k) n
      rw [hp, sub_self] at he
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hz1)
  have hinv : F = G * (μ : ArithmeticFunction ℂ) := by
    calc
      F = (F * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
        rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
      _ = _ := by rw [hF]
  have hs : (∑ a ∈ linnikReducedResidues q, linnikDiagonalPhase ((k:ℝ)*a/q)) = F q := by
    change _ = ∑ z ∈ primitiveRoots q ℂ, z^k
    let z := Complex.exp (2 * Real.pi * Complex.I / (q:ℂ))
    have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q hq.ne'
    unfold linnikReducedResidues
    apply Finset.sum_bij (fun a _ => z^a)
    · intro a ha
      exact (mem_primitiveRoots hq).mpr (hz.pow_of_coprime a (Finset.mem_filter.mp ha).2)
    · intro i hi j hj
      exact hz.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    · intro x hx
      obtain ⟨a,ha,hc,he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hq).mp hx)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hc⟩,he⟩
    · intro a _
      exact (exp_primitive_phase_power hq.ne' a k).symm
  rw [hs, hinv, ArithmeticFunction.mul_apply]
  change (∑ x ∈ q.divisorsAntidiagonal, G x.1*((μ x.2 :ℤ):ℂ)) = _
  rw [Nat.sum_divisorsAntidiagonal (fun d e => G d*((μ e :ℤ):ℂ))]
  apply sum_congr rfl
  intro d _
  change (if (d:ℤ) ∣ k then (d:ℂ) else 0) * (μ (q/d) : ℂ) = _
  split_ifs <;> simp_all

end GoldbachWideMixedRemainder


namespace GoldbachWideMixedRemainder
open Finset
open scoped ArithmeticFunction.Moebius

private noncomputable def linnikRamanujanAbs (q : ℕ) (k : ℤ) : ℝ :=
  ‖∑ a ∈ linnikReducedResidues q, linnikDiagonalPhase ((k:ℝ)*a/q)‖

private theorem linnikRamanujanAbs_neg {q : ℕ} (hq : 0 < q) (k : ℤ) :
    linnikRamanujanAbs q (-k) = linnikRamanujanAbs q k := by
  unfold linnikRamanujanAbs
  rw [linnikRamanujan_sum q hq (-k), linnikRamanujan_sum q hq k]
  simp only [Int.dvd_neg]

private theorem linnikRamanujanAbs_le {q : ℕ} (hq : 0 < q) (k : ℤ) :
    linnikRamanujanAbs q k ≤ ∑ d ∈ q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ k), (d:ℝ) := by
  unfold linnikRamanujanAbs
  rw [linnikRamanujan_sum q hq k,Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  by_cases h : (d:ℤ) ∣ k
  · simp only [h,ite_true,norm_mul,Complex.norm_natCast]
    apply mul_le_of_le_one_right (Nat.cast_nonneg _)
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q/d))
  · simp [h]


private theorem linnikReducedResidues_card (q : ℕ) : (linnikReducedResidues q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  unfold linnikReducedResidues
  ext a
  simp only [Finset.mem_filter, Nat.coprime_comm]

open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def crossRam (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ linnikReducedResidues q, linnikDiagonalPhase ((h:ℝ)*a/q)

private theorem crossRam_unit (q : ℕ) (hq : 0 < q) {b : ℕ} (hb : b.Coprime q) :
    crossRam q (b:ℤ) = (μ q : ℂ) := by
  unfold crossRam
  rw [linnikRamanujan_sum q hq]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d hd h1
    have hn : ¬ (d:ℤ) ∣ (b:ℤ) := by
      intro h
      have hg := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h) (Nat.dvd_of_mem_divisors hd)
      rw [hb] at hg
      exact h1 (Nat.eq_one_of_dvd_one hg)
    simp [hn]
  · simp [hq.ne']

private theorem crossPhase_add (x y : ℝ) :
    linnikDiagonalPhase (x+y)=linnikDiagonalPhase x*linnikDiagonalPhase y := by
  unfold linnikDiagonalPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem crossRam_unit_average (q : ℕ) (hq : 0<q) (h : ℤ) :
    (∑ b ∈ linnikReducedResidues q,crossRam q (h+(b:ℤ))) = (μ q:ℂ)*crossRam q h := by
  let U := linnikReducedResidues q
  let E := fun a b : ℕ => linnikDiagonalPhase ((b:ℝ)*a/q)
  let H := fun a : ℕ => linnikDiagonalPhase ((h:ℝ)*a/q)
  have he (a b : ℕ) : linnikDiagonalPhase (((h+(b:ℤ):ℤ):ℝ)*a/q)=H a*E a b := by
    dsimp [E,H]
    rw [← crossPhase_add]
    congr 1
    push_cast
    ring
  have hs (a : ℕ) (ha : a ∈ U) : (∑ b ∈ U,E a b)=(μ q:ℂ) := by
    have h := crossRam_unit q hq (Finset.mem_filter.mp ha).2
    change (∑ b ∈ U,linnikDiagonalPhase ((((a:ℤ):ℝ)*b/q)))=(μ q:ℂ) at h
    simpa only [E,Int.cast_natCast,mul_comm (a:ℝ)] using h
  change (∑ b ∈ U,∑ a ∈ U,linnikDiagonalPhase (((h+(b:ℤ):ℤ):ℝ)*a/q)) =
    (μ q:ℂ)*∑ a ∈ U,H a
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum,hs a ha,mul_comm]

private theorem crossRam_reduce (q : ℕ) (hq : 0<q) (h : ℤ) (k : ℕ) :
    crossRam q (h+(k:ℤ))=crossRam q (h+((k % q:ℕ):ℤ)) := by
  unfold crossRam
  rw [linnikRamanujan_sum q hq,linnikRamanujan_sum q hq]
  apply Finset.sum_congr rfl
  intro d hd
  have he : h+(k:ℤ)= (h+((k % q:ℕ):ℤ))+(q:ℤ)*((k/q:ℕ):ℤ) := by
    have hh : ((k % q:ℕ):ℤ)+(q:ℤ)*((k/q:ℕ):ℤ)=(k:ℤ) := by exact_mod_cast Nat.mod_add_div k q
    linarith only [hh]
  have hq' : (d:ℤ)∣(q:ℤ) := by exact_mod_cast Nat.dvd_of_mem_divisors hd
  simp only [he,dvd_add_left (dvd_mul_of_dvd_left hq' _)]

private theorem crossRam_norm_phi (q : ℕ) (h : ℤ) : ‖crossRam q h‖ ≤ q.totient := by
  unfold crossRam
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [linnikDiagonalPhase,Complex.norm_exp_ofReal_mul_I,Finset.sum_const,nsmul_eq_mul,
    mul_one,linnikReducedResidues_card]

private theorem crossShift_count (q d : ℕ) (h : ℤ) :
    ((Finset.range q).filter (fun k : ℕ => (d:ℤ)∣h+(k:ℤ))).card ≤ q/d+1 := by
  let S := (Finset.range q).filter (fun k : ℕ => (d:ℤ)∣h+(k:ℤ))
  let f := fun k : ℕ => k/d
  have hin : Set.MapsTo f S (Finset.range (q/d+1)) := by
    intro k hk
    have hle := (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hi : Set.InjOn f S := by
    intro i hi j hj he
    have hdiv := dvd_sub (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
    have hsub : (d:ℤ)∣(j:ℤ)-(i:ℤ) := by
      convert hdiv using 1
      ring
    have hr : i % d=j % d := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hsub)
    change i/d=j/d at he
    calc
      i = i % d+d*(i/d) := (Nat.mod_add_div ..).symm
      _ = j % d+d*(j/d) := by rw [he,hr]
      _ = _ := Nat.mod_add_div ..
  exact (Finset.card_le_card_of_injOn f hin hi).trans_eq (Finset.card_range _)

theorem crossRam_translated_l1 (q : ℕ) (hq : 0<q) (h : ℤ) :
    (∑ b ∈ linnikReducedResidues q,‖crossRam q (h+(b:ℤ))‖) ≤ 2*(q:ℝ)*q.divisors.card := by
  have hsup : linnikReducedResidues q ⊆ Finset.range q := Finset.filter_subset _ _
  have hcol (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ b ∈ Finset.range q, if (d:ℤ)∣h+(b:ℤ) then (d:ℝ) else 0) ≤ 2*q := by
    have hsum : (∑ b ∈ Finset.range q, if (d:ℤ)∣h+(b:ℤ) then (d:ℝ) else 0) =
        ((((Finset.range q).filter (fun b : ℕ => (d:ℤ)∣h+(b:ℤ))).card):ℝ)*d := by
      rw [← Finset.sum_filter]
      simp
    rw [hsum]
    have hcard : (((Finset.range q).filter (fun b : ℕ => (d:ℤ)∣h+(b:ℤ))).card:ℝ) ≤ ((q/d:ℕ):ℝ)+1 := by
      exact_mod_cast crossShift_count q d h
    have hdq := Nat.dvd_of_mem_divisors hd
    have he : ((q/d:ℕ):ℝ)*(d:ℝ)=(q:ℝ) := by exact_mod_cast Nat.div_mul_cancel hdq
    have hl : (d:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hdq
    linarith only [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg d : (0:ℝ) ≤ d),he,hl]
  calc
    _ ≤ ∑ b ∈ Finset.range q,‖crossRam q (h+(b:ℤ))‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsup (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ b ∈ Finset.range q,∑ d ∈ q.divisors,if (d:ℤ)∣h+(b:ℤ) then (d:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro b _
      have hh := linnikRamanujanAbs_le hq (h+(b:ℤ))
      rw [Finset.sum_filter] at hh
      exact hh
    _ ≤ _ := by
      rw [Finset.sum_comm]
      have hle := Finset.sum_le_sum hcol
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (q.divisors.card:ℝ)] using hle

open OAI.LargePrimeGaps Finset

private noncomputable def crossNonunits (m q : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => ¬ k.Coprime q),ArithmeticFunction.vonMangoldt k

private theorem crossNonunits_le {m q N : ℕ} (hm : m ≤ N) (hN : 1 ≤ N) (hq : 0 < q) :
    crossNonunits m q ≤ ((q:ℝ)+2*Real.sqrt N)*Real.log N := by
  let S := (Finset.Ioc 0 m).filter (fun k => ¬ k.Coprime q)
  let W : ℕ → ℝ := fun k => if k.Prime then Real.log (k:ℝ) else 0
  let T := S.filter Nat.Prime
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hS : S ⊆ Finset.Ioc 0 N := (Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_right hm)
  have hT : T ⊆ Finset.Ioc 0 q := by
    intro k hk
    obtain ⟨hkS,hkp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkm,hnc⟩ := Finset.mem_filter.mp hkS
    exact Finset.mem_Ioc.mpr ⟨hkp.pos,Nat.le_of_dvd hq (by
      by_contra hd; exact hnc (hkp.coprime_iff_not_dvd.mpr hd))⟩
  have h₁ : (∑ k ∈ S,W k) ≤ (q:ℝ)*Real.log N := by
    change (∑ k ∈ S,if k.Prime then Real.log (k:ℝ) else 0) ≤ _
    rw [← Finset.sum_filter]
    change (∑ k ∈ T,Real.log (k:ℝ)) ≤ _
    calc
      _ ≤ ∑ _k ∈ T, Real.log (N:ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hi := Finset.mem_Ioc.mp (hS (Finset.mem_filter.mp hk).1)
        exact Real.log_le_log (Nat.cast_pos.mpr hi.1) (by exact_mod_cast hi.2)
      _ ≤ (T.card:ℝ)*Real.log N := by simp
      _ ≤ _ := by
        have hc : T.card ≤ q := (Finset.card_le_card hT).trans_eq (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
  have hn (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k-W k := by
    by_cases hk : k.Prime <;> simp [W,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  have hrest : (∑ k ∈ S,(ArithmeticFunction.vonMangoldt k-W k)) ≤ 2*Real.sqrt N*Real.log N := by
    calc
      _ ≤ ∑ k ∈ Finset.Ioc 0 N,(ArithmeticFunction.vonMangoldt k-W k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => hn k)
      _ = Chebyshev.psi N-Chebyshev.theta N := by
        simp [Chebyshev.psi,Chebyshev.theta,W,Finset.sum_filter,Finset.sum_sub_distrib]
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)
  rw [Finset.sum_sub_distrib] at hrest
  change ∑ k ∈ S,ArithmeticFunction.vonMangoldt k ≤ _
  linarith only [h₁,hrest]

private theorem cross_nonunit_prefix_sum (m q : ℕ) (hq : 0<q) :
    (∑ b ∈ (Finset.range q).filter (fun b => ¬ b.Coprime q),
      residuePrefix ArithmeticFunction.vonMangoldt m q b)=crossNonunits m q := by
  let A := Finset.Ioc 0 m
  let S := A.filter (fun k => ¬ k.Coprime q)
  let U := (Finset.range q).filter (fun b => ¬ b.Coprime q)
  have hcop (k : ℕ) : (k % q).Coprime q ↔ k.Coprime q := by
    change (k % q).gcd q=1 ↔ k.gcd q=1
    rw [Nat.gcd_comm k q,Nat.gcd_rec q k]
  have hmap (k : ℕ) (hk : k ∈ S) : k % q ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
        fun h => (Finset.mem_filter.mp hk).2 ((hcop k).1 h)⟩
  have he (b : ℕ) (hb : b ∈ U) :
      A.filter (fun k => k % q=b)=S.filter (fun k => k % q=b) := by
    ext k
    simp only [S,Finset.mem_filter]
    constructor
    · rintro ⟨hk,he⟩
      refine ⟨⟨hk,fun hc => (Finset.mem_filter.mp hb).2 ?_⟩,he⟩
      rw [← he]
      exact (hcop k).2 hc
    · exact fun h => ⟨h.1.1,h.2⟩
  change (∑ b ∈ U,∑ k ∈ A.filter (fun k => k % q=b),ArithmeticFunction.vonMangoldt k) =
    ∑ k ∈ S,ArithmeticFunction.vonMangoldt k
  calc
    _ = ∑ b ∈ U,∑ k ∈ S.filter (fun k => k % q=b),ArithmeticFunction.vonMangoldt k :=
      Finset.sum_congr rfl (fun b hb => by rw [he b hb])
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap _

private theorem crossRam_prefix (m q : ℕ) (hq : 0<q) (h : ℤ) :
    (∑ k ∈ Finset.Ioc 0 m,(ArithmeticFunction.vonMangoldt k:ℂ)*crossRam q (h+(k:ℤ))) =
    ∑ b ∈ Finset.range q,(residuePrefix ArithmeticFunction.vonMangoldt m q b:ℂ)*crossRam q (h+(b:ℤ)) := by
  let A := Finset.Ioc 0 m
  have hmap (k : ℕ) (_ : k ∈ A) : k % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt _ hq)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro b _
  unfold residuePrefix residueSlice
  rw [Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hmod := (Finset.mem_filter.mp hk).2
  rw [crossRam_reduce q hq h k,hmod]

noncomputable def crossPrincipalCoeff (q : ℕ) : ℂ := (μ q:ℂ)/(q.totient:ℂ)

noncomputable def crossModeCoeff (q : ℕ) (h : ℤ) (k : ℕ) : ℂ :=
  crossPrincipalCoeff q*((ArithmeticFunction.vonMangoldt k:ℂ)*crossRam q (h+(k:ℤ)) -
    crossPrincipalCoeff q*crossRam q h)

private theorem crossPrincipalCoeff_bound (q : ℕ) : ‖crossPrincipalCoeff q‖ ≤ 1/(q.totient:ℝ) := by
  rw [crossPrincipalCoeff,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))

theorem crossModePrefix_bound {m q N : ℕ} (hm : m ≤ N) (hq : 0<q) (hN : 1 ≤ N) (h : ℤ) :
    ‖∑ k ∈ Finset.range (m+1), crossModeCoeff q h k‖ ≤
      2*(q.divisors.card:ℝ)^2*(endpointError (m:ℝ) q:ℝ) +
      ((q:ℝ)+2*Real.sqrt N)*Real.log N + 1 := by
  let U := linnikReducedResidues q
  let V := (Finset.range q).filter (fun b => ¬ b.Coprime q)
  let C := crossPrincipalCoeff q
  let K := fun b : ℕ => crossRam q (h+(b:ℤ))
  let P := fun b : ℕ => residuePrefix ArithmeticFunction.vonMangoldt m q b
  let E : ℝ := endpointError (m:ℝ) q
  let X := ∑ b ∈ U, (((P b - (m:ℝ)/q.totient):ℝ):ℂ)*K b
  let Y := ∑ b ∈ V, (P b:ℂ)*K b
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφC : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hC : ‖C‖ ≤ 1/(q.totient:ℝ) := crossPrincipalCoeff_bound q
  have hEp : 0 ≤ E := (endpointError _ _).coe_nonneg
  have hId : (∑ b ∈ Finset.range q,(P b:ℂ)*K b) - (m:ℂ)*C*crossRam q h=X+Y := by
    have hu : (∑ b ∈ U,(P b:ℂ)*K b)+(∑ b ∈ V,(P b:ℂ)*K b) =
        ∑ b ∈ Finset.range q,(P b:ℂ)*K b := Finset.sum_filter_add_sum_filter_not _ _ _
    have hX : X=(∑ b ∈ U,(P b:ℂ)*K b)-((m:ℂ)/(q.totient:ℂ))*(∑ b ∈ U,K b) := by
      unfold X
      simp only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,sub_mul,
        Finset.sum_sub_distrib,Finset.mul_sum]
    rw [← hu,hX,show (∑ b ∈ U,K b)=(μ q:ℂ)*crossRam q h from crossRam_unit_average q hq h]
    unfold Y C crossPrincipalCoeff
    ring
  have hX : ‖X‖ ≤ E*(2*(q:ℝ)*q.divisors.card) := by
    calc
      _ ≤ ∑ b ∈ U, ‖(((P b - (m:ℝ)/q.totient):ℝ):ℂ)*K b‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ U,E*‖K b‖ := by
        apply Finset.sum_le_sum
        intro b hb
        have hi := Finset.mem_filter.mp hb
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (endpointClassError_le m (Finset.mem_range.mp hi.1) hi.2)
          (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (crossRam_translated_l1 q hq h) hEp
  have hY : ‖Y‖ ≤ crossNonunits m q*(q.totient:ℝ) := by
    calc
      _ ≤ ∑ b ∈ V, ‖(P b:ℂ)*K b‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ V,P b*(q.totient:ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hPos : 0 ≤ P b := by
          unfold P residuePrefix residueSlice
          exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hPos]
        exact mul_le_mul_of_nonneg_left (crossRam_norm_phi q _) hPos
      _ = _ := by rw [← Finset.sum_mul,cross_nonunit_prefix_sum m q hq]
  have hf : Finset.range (m+1)=insert 0 (Finset.Ioc 0 m) := by ext k; simp <;> omega
  have hZ : (∑ k ∈ Finset.range (m+1),crossModeCoeff q h k)
      = C*(X+Y-C*crossRam q h) := by
    unfold crossModeCoeff
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [hf,Finset.sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,zero_add]
    rw [crossRam_prefix m q hq h,← hId]
    change C*((∑ b ∈ Finset.range q,(P b:ℂ)*K b)-((m+1:ℕ):ℂ)*(C*crossRam q h))=_
    push_cast; ring
  have ht : (q:ℝ) ≤ (q.divisors.card:ℝ)*(q.totient:ℝ) := by exact_mod_cast nat_le_card_divisors_mul_totient q
  have hφ1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hmu : ‖C‖ ≤ 1 := hC.trans ((div_le_one hφ).2 hφ1)
  have h₁ : ‖C‖*‖X‖ ≤ 2*(q.divisors.card:ℝ)^2*E := by
    have hh := mul_le_mul hC hX (norm_nonneg _) (by positivity)
    refine hh.trans ?_
    have he : 1/(q.totient:ℝ)*(E*(2*(q:ℝ)*q.divisors.card)) =
        ((q:ℝ)/q.totient)*(2*E*(q.divisors.card:ℝ)) := by ring
    rw [he]
    have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ hφ).2 ht)
      (show 0 ≤ 2*E*(q.divisors.card:ℝ) by positivity)
    linarith only [hu]
  have h₂ : ‖C‖*‖Y‖ ≤ ((q:ℝ)+2*Real.sqrt N)*Real.log N := by
    have hh := mul_le_mul hC hY (norm_nonneg _) (by positivity)
    have he : 1/(q.totient:ℝ)*(crossNonunits m q*(q.totient:ℝ))=crossNonunits m q :=
      by field_simp
    exact (hh.trans_eq he).trans (crossNonunits_le hm hN hq)
  have h₃ : ‖C‖*(‖C‖*‖crossRam q h‖) ≤ 1 := by
    have hh := mul_le_mul hC (crossRam_norm_phi q h) (norm_nonneg _) (by positivity)
    have he : (1:ℝ)/q.totient*q.totient=1 := div_mul_cancel₀ _ hφ.ne'
    have hv := mul_le_mul hmu (hh.trans_eq he) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    simpa only [one_mul] using hv
  rw [hZ,norm_mul]
  have hh : ‖X+Y-C*crossRam q h‖ ≤ ‖X‖+‖Y‖+‖C‖*‖crossRam q h‖ := by
    rw [← norm_mul]
    exact (norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg C),h₁,h₂,h₃]

end GoldbachWideMixedRemainder
open Finset MeasureTheory
namespace GoldbachWideMixedRemainder
noncomputable def crossSinc (r : ℝ) (k : ℤ) : ℝ :=
  2*r*Real.sinc (2*Real.pi*(k:ℝ)*r)
noncomputable def crossEnvelope (k : ℤ) : ℝ := 1/(1+(k.natAbs:ℝ))
noncomputable def crossKernel (N : ℕ) (r : ℝ) (k : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), crossSinc r (k+(j:ℤ))

private theorem crossEnvelope_nonneg (k : ℤ) : 0≤crossEnvelope k := by
  unfold crossEnvelope; positivity

theorem crossSinc_abs_le {r : ℝ} (hr : 0≤r) (hr' : r≤1/2) (k : ℤ) :
    |crossSinc r k|≤crossEnvelope k := by
  by_cases hk : k=0
  · subst k
    simp only [crossSinc,crossEnvelope,Int.cast_zero,mul_zero,zero_mul,Real.sinc_zero,mul_one,
      Int.natAbs_zero,Nat.cast_zero,add_zero,div_one,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hr)]
    linarith only [hr']
  by_cases hz : r=0
  · subst r
    simp only [crossSinc,mul_zero,zero_mul,abs_zero]
    exact crossEnvelope_nonneg k
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
  have hkr : 0 < |(k:ℝ)| := abs_pos.mpr hkR
  have hkc : (k.natAbs:ℝ)= |(k:ℝ)| := by
    calc
      _ = (((k.natAbs:ℤ)):ℝ) := by rw [Int.cast_natCast]
      _ = ((|k|:ℤ):ℝ) := by rw [Int.natCast_natAbs]
      _ = _ := Int.cast_abs
  have hks : 1≤(k.natAbs:ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hk)
  have hp : 2≤Real.pi := by linarith only [Real.pi_gt_d2]
  have hh := mul_le_mul_of_nonneg_right hp hkr.le
  have hd : 1+(k.natAbs:ℝ)≤ Real.pi * |(k:ℝ)| := by rw [← hkc] at hh ⊢; linarith only [hh,hks]
  have he : crossSinc r k = Real.sin (2*Real.pi*(k:ℝ)*r)/(Real.pi*(k:ℝ)) := by
    unfold crossSinc
    rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkR) hz)]
    field_simp [Real.pi_ne_zero,hkR,hz]
  rw [he,abs_div,abs_mul,abs_of_pos Real.pi_pos]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_nonneg Real.pi_pos.le hkr.le)).trans
    (one_div_le_one_div_of_le (by positivity) hd)

theorem crossKernel_delta (N : ℕ) (r : ℝ) (k : ℤ) :
    crossKernel N r (k+1) - crossKernel N r k =
      crossSinc r (k+(N:ℤ)+1)-crossSinc r k := by
  unfold crossKernel
  rw [Finset.sum_range_succ (fun j : ℕ => crossSinc r (k+1+(j:ℤ))) N,
    Finset.sum_range_succ' (fun j : ℕ => crossSinc r (k+(j:ℤ))) N]
  simp only [Nat.cast_succ,Nat.cast_zero,add_zero]
  simp_rw [show ∀ j : ℕ, k+((j:ℤ)+1)=k+1+(j:ℤ) by intro j; ring,
    show k+1+(N:ℤ)=k+(N:ℤ)+1 by ring]
  ring

theorem crossKernel_delta_bound (N : ℕ) {r : ℝ} (hr : 0≤r) (hr' : r≤1/2) (k : ℤ) :
    |crossKernel N r (k+1) - crossKernel N r k| ≤ crossEnvelope (k+(N:ℤ)+1)+crossEnvelope k := by
  rw [crossKernel_delta]
  exact (abs_sub _ _).trans (add_le_add (crossSinc_abs_le hr hr' _) (crossSinc_abs_le hr hr' _))

private theorem crossEnvelope_sum_set (s : Finset ℤ) {N : ℕ} (hN : s.card ≤ N) :
    (∑ k ∈ s, crossEnvelope k) ≤ 2*(harmonic (N+1):ℝ)+1 := by
  let P := (Finset.range (N+1)).image (fun n : ℕ => (n:ℤ))
  let M := (Finset.range (N+1)).image (fun n : ℕ => -(n:ℤ))
  let T := s.filter (fun k => k.natAbs≤N)
  let U := s.filter (fun k => ¬ k.natAbs≤N)
  have hTU : (∑ k ∈ T, crossEnvelope k)+(∑ k ∈ U,crossEnvelope k)=∑ k ∈ s,crossEnvelope k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hU : (∑ k ∈ U,crossEnvelope k)≤1 := by
    have ht : U.card≤N := (Finset.card_filter_le ..).trans hN
    have hnr : (U.card:ℝ)≤N := by exact_mod_cast ht
    calc
      _ ≤ ∑ _k ∈ U, 1/(1+(N:ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hlt : N<k.natAbs := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_left hlt.le 1)
      _ = (U.card:ℝ)/(1+(N:ℝ)) := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hnr])
  have hsub : T ⊆ P ∪ M := by
    intro k hk
    have hsmall := (Finset.mem_filter.mp hk).2
    have hi : k.natAbs∈Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    by_cases hs : 0≤k
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs,hi,by
        simpa only [Int.natCast_natAbs,abs_of_nonneg hs]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs,hi,by
        simpa only [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hs),neg_neg]⟩)
  have hP : (∑ k ∈ P,crossEnvelope k)=(harmonic (N+1):ℝ) := by
    unfold P
    rw [Finset.sum_image (by intro a ha b hb he; dsimp at he; exact_mod_cast he : Set.InjOn (fun n:ℕ => (n:ℤ)) _)]
    simp only [crossEnvelope,Int.natAbs_natCast,harmonic,Rat.cast_sum,Rat.cast_inv,
      Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one,one_div,add_comm]
  have hM : (∑ k ∈ M,crossEnvelope k)=(harmonic (N+1):ℝ) := by
    unfold M
    rw [Finset.sum_image (by intro a ha b hb he; exact_mod_cast neg_injective he : Set.InjOn (fun n:ℕ => -(n:ℤ)) _)]
    simp only [crossEnvelope,Int.natAbs_neg,Int.natAbs_natCast,harmonic,Rat.cast_sum,Rat.cast_inv,
      Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one,one_div,add_comm]
  have hlo := Finset.sum_le_sum_of_subset_of_nonneg (f:=crossEnvelope) hsub
    (fun k _ _ => crossEnvelope_nonneg k)
  have hhi := Finset.sum_union_inter (s₁:=P) (s₂:=M) (f:=crossEnvelope)
  have hi : 0 ≤ ∑ k ∈ P∩M,crossEnvelope k := Finset.sum_nonneg (fun k _ => crossEnvelope_nonneg k)
  linarith only [hTU,hU,hlo,hhi,hi,hP,hM]

theorem crossEnvelope_sum_range {N : ℕ} (f : ℕ → ℤ) (hinj : Function.Injective f) :
    (∑ j ∈ Finset.range N, crossEnvelope (f j)) ≤ 2*(harmonic (N+1):ℝ)+1 := by
  let s := (Finset.range N).image f
  have hs : s.card ≤ N := (Finset.card_image_le).trans_eq (Finset.card_range N)
  have h := crossEnvelope_sum_set s hs
  simpa only [s,Finset.sum_image (fun a _ b _ e => hinj e)] using h

theorem crossKernel_abs_bound (N : ℕ) {r : ℝ} (hr : 0≤r) (hr' : r≤1/2) (k : ℤ) :
    |crossKernel N r k| ≤ 2*(harmonic (N+2):ℝ)+1 := by
  unfold crossKernel
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), |crossSinc r (k+(j:ℤ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (N+1), crossEnvelope (k+(j:ℤ)) :=
      Finset.sum_le_sum (fun _ _ => crossSinc_abs_le hr hr' _)
    _ ≤ _ := crossEnvelope_sum_range _ (by intros a b e; exact_mod_cast add_right_injective k e)

private theorem crossAbel_identity (w : ℕ → ℂ) (F : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), w n*F n) =
      (∑ n ∈ Finset.range (N+1),w n)*F N -
      ∑ m ∈ Finset.range N,(∑ n ∈ Finset.range (m+1),w n)*(F (m+1)-F m) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k+1),ih,Finset.sum_range_succ _ (k+1),
      Finset.sum_range_succ (fun m : ℕ => (∑ n ∈ Finset.range (m+1),w n)*(F (m+1)-F m)) k]
    ring

/-- A progression-discrepancy bound uniform at each individual initial sum controls
    the sum over frequencies with the exact truncated major-arc kernel. -/
theorem crossUniformAbel {ι : Type*} (S : Finset ι) (w : ι → ℕ → ℂ) (r : ι → ℝ)
    (N : ℕ) (h : ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1/2)
    (hW : ∀ m ≤ N, (∑ i ∈ S, ‖∑ n ∈ Finset.range (m+1),w i n‖) ≤ B) :
    ‖∑ i ∈ S,∑ n ∈ Finset.range (N+1),w i n*(crossKernel N (r i) ((n:ℤ)+h):ℂ)‖ ≤
      B*((2*(harmonic (N+2):ℝ)+1)+2*(2*(harmonic (N+1):ℝ)+1)) := by
  let A := fun i m => ∑ n ∈ Finset.range (m+1),w i n
  let F := fun i (n : ℕ) => ((crossKernel N (r i) ((n:ℤ)+h):ℝ):ℂ)
  let C := 2*(harmonic (N+2):ℝ)+1
  let D := fun m : ℕ => crossEnvelope ((m:ℤ)+h+(N:ℤ)+1)+crossEnvelope ((m:ℤ)+h)
  have hD (m : ℕ) : 0 ≤ D m := add_nonneg (crossEnvelope_nonneg _) (crossEnvelope_nonneg _)
  have hC : 0 ≤ C := by
    have hh : (0:ℝ) ≤ (harmonic (N+2):ℝ) := by
      simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp [C]; positivity
  have hF (i : ι) (hi : i ∈ S) : ‖F i N‖ ≤ C := by
    simpa only [F,C,Complex.norm_real,Real.norm_eq_abs] using
      crossKernel_abs_bound N (hr i hi).1 (hr i hi).2 ((N:ℤ)+h)
  have hdF (i : ι) (hi : i ∈ S) (m : ℕ) : ‖F i (m+1)-F i m‖ ≤ D m := by
    dsimp only [F,D]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simpa only [Nat.cast_succ,show (m:ℤ)+1+h=(m:ℤ)+h+1 by ring,add_assoc] using
      crossKernel_delta_bound N (hr i hi).1 (hr i hi).2 ((m:ℤ)+h)
  have hend : ‖∑ i ∈ S,A i N*F i N‖ ≤ B*C := by
    calc
      _ ≤ ∑ i ∈ S,‖A i N*F i N‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S,‖A i N‖*C := Finset.sum_le_sum (fun i hi => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hF i hi) (norm_nonneg _))
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hW N le_rfl) hC
  have hmid (m : ℕ) (hm : m<N) : ‖∑ i ∈ S,A i m*(F i (m+1)-F i m)‖ ≤ B*D m := by
    calc
      _ ≤ ∑ i ∈ S,‖A i m*(F i (m+1)-F i m)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S,‖A i m‖*D m := Finset.sum_le_sum (fun i hi => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hdF i hi m) (norm_nonneg _))
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hW m hm.le) (hD m)
  have hvar : (∑ m ∈ Finset.range N,D m) ≤ 2*(2*(harmonic (N+1):ℝ)+1) := by
    have h₀ := crossEnvelope_sum_range (N:=N) (fun m : ℕ => (m:ℤ)+h+(N:ℤ)+1)
      (by intro a b e; dsimp at e; omega)
    have h₁ := crossEnvelope_sum_range (N:=N) (fun m : ℕ => (m:ℤ)+h)
      (by intro a b e; dsimp at e; omega)
    unfold D
    rw [Finset.sum_add_distrib]
    linarith only [h₀,h₁]
  have hv : ‖∑ m ∈ Finset.range N, ∑ i ∈ S,A i m*(F i (m+1)-F i m)‖ ≤
      B*(2*(2*(harmonic (N+1):ℝ)+1)) := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun m hm => hmid m (Finset.mem_range.mp hm))).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hvar hB
  change ‖∑ i ∈ S,∑ n ∈ Finset.range (N+1),w i n*F i n‖ ≤ _
  simp_rw [crossAbel_identity (w _) (F _) N]
  change ‖∑ i ∈ S,(A i N*F i N-∑ m ∈ Finset.range N,A i m*(F i (m+1)-F i m))‖ ≤ _
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s:=S) (t:=Finset.range N)]
  exact (norm_sub_le ..).trans ((add_le_add hend hv).trans_eq (by dsimp [C]; ring))

end GoldbachWideMixedRemainder
open Finset Filter
open scoped Topology
namespace GoldbachWideMixedRemainder
open OAI.LargePrimeGaps

private theorem crossMultiplicity_prime (k : ℕ) {p : ℕ} (hp : p.Prime) :
    divisorMultiplicity k p = k := by
  induction k with
  | zero => simp [divisorMultiplicity,ArithmeticFunction.one_apply,hp.ne_one]
  | succ k ih =>
    rw [divisorMultiplicity_succ, Nat.Prime.divisors hp]
    have h1 : divisorMultiplicity k 1 = 1 := ArithmeticFunction.isMultiplicative_zeta.pow.map_one
    simp [hp.ne_one.symm,h1,ih,add_comm]

private theorem crossMultiplicity_squarefree (k : ℕ) {q : ℕ} (hq : Squarefree q) :
    divisorMultiplicity k q = k^q.primeFactors.card := by
  let f : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
  have hm : f.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
  change f q = _
  rw [← hm.prod_primeFactors hq,← Finset.prod_const]
  exact Finset.prod_congr rfl (fun p hp => crossMultiplicity_prime k (Nat.prime_of_mem_primeFactors hp))

private theorem crossTau_fifth {q : ℕ} (hsq : Squarefree q) :
    q.divisors.card^5 = divisorMultiplicity 32 q := by
  rw [← divisorMultiplicity_two, crossMultiplicity_squarefree 2 hsq,
    crossMultiplicity_squarefree 32 hsq,← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem crossTauFifth_average (Q : ℕ) :
    (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.divisors.card:ℝ)^5/(q:ℝ))  ≤
      (harmonic Q:ℝ)^32 := by
  calc
    _ = ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (divisorMultiplicity 32 q:ℝ)/(q:ℝ) := by
      apply Finset.sum_congr rfl
      intro q hq
      have h : (q.divisors.card:ℝ)^5=(divisorMultiplicity 32 q:ℝ) := by
        exact_mod_cast crossTau_fifth (Finset.mem_filter.mp hq).2
      rw [h]
    _  ≤  ∑ q ∈ Finset.Icc 1 Q, (divisorMultiplicity 32 q:ℝ)/(q:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _  ≤  _ := sum_divisorMultiplicity_reciprocal_le 32 Q

private theorem crossResidue_count (m q c : ℕ) :
    ((Finset.Ioc 0 m).filter (fun k => k % q=c)).card  ≤  m/q+1 := by
  let S := (Finset.Ioc 0 m).filter (fun k => k % q=c)
  let f := fun k : ℕ => k/q
  have hin : Set.MapsTo f S (Finset.range (m/q+1)) := by
    intro k hk
    have hle : k ≤ m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hi : Set.InjOn f S := by
    intro i hi j hj he
    have hr : i % q=j % q := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    change i/q=j/q at he
    calc
      i = i % q+q*(i/q) := (Nat.mod_add_div ..).symm
      _ = j % q+q*(j/q) := by rw [he,hr]
      _ = _ := Nat.mod_add_div ..
  exact (Finset.card_le_card_of_injOn f hin hi).trans_eq (Finset.card_range _)

private theorem crossEndpoint_crude {N m q : ℕ} (hm : m ≤ N) (hq : 0<q) (hN : 1 ≤ N) :
    (endpointError (m:ℝ) q : ℝ)  ≤
      (((m:ℝ)+(q:ℝ))/(q:ℝ))*(1+Real.log (N:ℝ))*(q.divisors.card:ℝ) := by
  let E := (((m:ℝ)+(q:ℝ))/(q:ℝ))*(1+Real.log (N:ℝ))*(q.divisors.card:ℝ)
  have hqR : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hf : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hτ : (1:ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩⟩
  have hp : (q:ℝ) ≤ q.divisors.card*(q.totient:ℝ) := by exact_mod_cast nat_le_card_divisors_mul_totient q
  have he : (1:ℝ)/(q.totient:ℝ)  ≤  (q.divisors.card:ℝ)/(q:ℝ) := by
    apply (div_le_div_iff₀ hf hqR).2
    simpa only [one_mul] using hp
  have hE : 0 ≤ E := by dsimp [E]; positivity
  change (endpointError (m:ℝ) q:ℝ) ≤ E
  refine NNReal.coe_le_coe.mpr (show endpointError (m:ℝ) q ≤  ⟨E,hE⟩ from ?_)
  unfold endpointError
  apply Finset.sup_le
  intro c hc
  split
  next hcop =>
    change |residuePrefix ArithmeticFunction.vonMangoldt ⌊(m:ℝ)⌋₊ q c-(m:ℝ)/q.totient| ≤ E
    rw [Nat.floor_natCast]
    let S := (Finset.Ioc 0 m).filter (fun k => k % q=c)
    have hcnt : (S.card:ℝ)  ≤  (m:ℝ)/q+1 := by
      have h := Nat.cast_le (α:=ℝ) |>.2 (crossResidue_count m q c)
      have hd : ((m/q:ℕ):ℝ)  ≤  (m:ℝ)/(q:ℝ) :=
        (le_div_iff₀ hqR).2 (by exact_mod_cast Nat.div_mul_le_self m q)
      push_cast at h
      linarith only [h,hd]
    have ha : 0 ≤ residuePrefix ArithmeticFunction.vonMangoldt m q c := by
      change 0 ≤ ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
      exact Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hb : residuePrefix ArithmeticFunction.vonMangoldt m q c  ≤
        ((m:ℝ)/q+1)*Real.log (N:ℝ) := by
      change (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ _
      calc
        _  ≤  ∑ _k ∈ S,Real.log (N:ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hx := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
          exact ArithmeticFunction.vonMangoldt_le_log.trans <| Real.log_le_log
            (Nat.cast_pos.mpr hx.1) (by exact_mod_cast hx.2.trans hm)
        _  ≤  _ := by simpa only [Finset.sum_const,nsmul_eq_mul] using
          mul_le_mul_of_nonneg_right hcnt hlog
    have hiden : ((m:ℝ)+(q:ℝ))/q=(m:ℝ)/q+1 := by rw [add_div,div_self hqR.ne']
    have ht : (m:ℝ)/q.totient ≤ ((m:ℝ)/q+1)*(q.divisors.card:ℝ) := by
      have h := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      have hh : (m:ℝ)*(1/q.totient)=(m:ℝ)/q.totient := by ring
      rw [hh] at h
      calc
        _  ≤  (m:ℝ)*((q.divisors.card:ℝ)/q) := h
        _  ≤  _ := by
          have hid : (m:ℝ)*((q.divisors.card:ℝ)/q)=((m:ℝ)/q)*(q.divisors.card:ℝ) := by ring
          rw [hid]; linarith only [hτ]
    have hterm : ((m:ℝ)/q+1)*Real.log N  ≤  ((m:ℝ)/q+1)*Real.log N*(q.divisors.card:ℝ) := by
      exact le_mul_of_one_le_right (by positivity) hτ
    have hml : 0 ≤ (m:ℝ)/q.totient := by positivity
    dsimp [E]
    rw [hiden]
    apply abs_le.mpr
    constructor <;> nlinarith only [ha,hb,ht,hterm,hml,
      mul_nonneg (show 0 ≤ (m:ℝ)/q+1 by positivity) hlog,
      mul_nonneg (show 0 ≤ ((m:ℝ)/q+1)*(q.divisors.card:ℝ) by positivity) hlog,
      mul_nonneg (show 0 ≤ (m:ℝ)/q+1 by positivity) (Nat.cast_nonneg q.divisors.card : (0:ℝ) ≤ q.divisors.card)]
  next => exact bot_le

private theorem crossWeightedEndpoint_second {N m Q : ℕ} (hm : m ≤ N) (hN : 1 ≤ N) :
    (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,(q.divisors.card:ℝ)^4*(endpointError (m:ℝ) q:ℝ))  ≤
      ((m:ℝ)+(Q:ℝ))*(1+Real.log (N:ℝ))*(harmonic Q:ℝ)^32 := by
  let S := (Finset.Icc 1 Q).filter Squarefree
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _  ≤  ∑ q ∈ S, ((m:ℝ)+(Q:ℝ))*(1+Real.log N)*((q.divisors.card:ℝ)^5/(q:ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have he := crossEndpoint_crude hm hI.1 hN
      have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (q.divisors.card:ℝ)^4 by positivity)
      have hQ : (q:ℝ) ≤ Q := by exact_mod_cast hI.2
      calc
        _  ≤  (q.divisors.card:ℝ)^4*((((m:ℝ)+(q:ℝ))/(q:ℝ))*(1+Real.log N)*(q.divisors.card:ℝ)) := h
        _ = ((m:ℝ)+(q:ℝ))*(1+Real.log N)*((q.divisors.card:ℝ)^5/(q:ℝ)) := by ring
        _  ≤  _ := by gcongr
    _  ≤  _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (crossTauFifth_average Q) (by positivity)

private theorem crossWeightedEndpoint_split {m Q : ℕ} {K : ℝ} (hK : 0<K) :
    (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,(q.divisors.card:ℝ)^2*(endpointError (m:ℝ) q:ℝ))  ≤
      K*(∑ q ∈ Finset.Icc 1 Q,(endpointError (m:ℝ) q:ℝ)) +
      (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,(q.divisors.card:ℝ)^4*(endpointError (m:ℝ) q:ℝ))/K := by
  let S := (Finset.Icc 1 Q).filter Squarefree
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q => (endpointError (m:ℝ) q:ℝ))
    (Finset.filter_subset Squarefree (Finset.Icc 1 Q)) (fun q _ _ => (endpointError _ q).coe_nonneg)
  calc
    _  ≤  ∑ q ∈ S,(K*(endpointError (m:ℝ) q:ℝ)+(q.divisors.card:ℝ)^4*(endpointError (m:ℝ) q:ℝ)/K) := by
      apply Finset.sum_le_sum
      intro q hq
      let u : ℝ := (q.divisors.card:ℝ)^2
      let E : ℝ := endpointError (m:ℝ) q
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hE : 0 ≤ E := (endpointError _ _).coe_nonneg
      have hh : u ≤ K+u^2/K := by
        have hz : (u-K)*K  ≤  u^2 := by nlinarith only [sq_nonneg (u-K),mul_nonneg hu hK.le]
        have hsub := (le_div_iff₀ hK).2 hz
        linarith only [hsub]
      have h := mul_le_mul_of_nonneg_right hh hE
      change u*E ≤ K*E+(q.divisors.card:ℝ)^4*E/K
      rw [show (q.divisors.card:ℝ)^4=u^2 by dsimp [u]; ring]
      calc
        _  ≤  (K+u^2/K)*E := h
        _ = _ := by ring
    _  ≤  _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hK.le) le_rfl
private noncomputable def crossWeightedBV2 (m Q : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,(q.divisors.card:ℝ)^2*(endpointError (m:ℝ) q:ℝ)

/-- Uniformly at every initial sum m≤N, the sum over the relevant squarefree
    moduli of the divisor-weighted residue errors is negligible against
    N/(log N)^4. The mean-square divisor cost only uses reciprocal
    divisor multiplicities up to the 32nd convolution power. -/
theorem crossWeightedBV2_eventually :
    ∀ᶠ N : ℕ in atTop, ∀ m Q : ℕ, m ≤ N → (Q:ℝ) ≤ (N:ℝ)^(491/1000:ℝ) →
      crossWeightedBV2 m Q*(Real.log (N:ℝ))^5 ≤ (N:ℝ) := by
  obtain ⟨M,hM,hBV⟩ := roughFifthBVSubHalf (99/200) 54 (by norm_num) (by norm_num)
  obtain ⟨X,hX⟩ := eventually_atTop.mp hBV
  have hNat : Tendsto ((↑):ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hAbs := hNat.eventually (eventually_log_rpow_le_rpow 39 (by norm_num : (0:ℝ)<1/200))
  have hMin := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<199/200)).comp hNat
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [hMin.eventually_ge_atTop X,hAbs,hLog.eventually_ge_atTop (max 34359738368 (2*M*2^54)),
      eventually_ge_atTop (1:ℕ)] with N hNX hab hlog hN
  intro m Q hm hQ
  let n := (N:ℝ)
  let L := Real.log n
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hn : 0<n := zero_lt_one.trans_le hn1
  have hLg : (34359738368:ℝ) ≤ L := (le_max_left ..).trans hlog
  have hLM : 2*M*2^54 ≤ L := (le_max_right ..).trans hlog
  have hL1 : 1 ≤ L := by linarith only [hLg]
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hQ₀ : (Q:ℝ) ≤ n^(199/200:ℝ) := hQ.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hQn : (Q:ℝ) ≤ n := hQ₀.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num :
    (199/200:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hmn : (m:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
  by_cases hQ0 : Q=0
  · subst Q; simp [crossWeightedBV2]
  have hqp : (0:ℝ)<Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ0)
  have hH : (harmonic Q:ℝ) ≤ 2*L :=
    (harmonic_le_one_add_log Q).trans (by
      linarith only [Real.log_le_log hqp hQn,hL1])
  have hHp : 0 ≤ (harmonic Q:ℝ) := harmonic_real_nonneg Q
  let V : ℝ := ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,(q.divisors.card:ℝ)^4*(endpointError (m:ℝ) q:ℝ)
  let E : ℝ := ∑ q ∈ Finset.Icc 1 Q,(endpointError (m:ℝ) q:ℝ)
  have hV {Y : ℝ} (hmY : (m:ℝ) ≤ Y) (hQY : (Q:ℝ) ≤ Y) (hY : 0 ≤ Y) :
      V ≤ 17179869184*Y*L^33 := by
    have h := crossWeightedEndpoint_second (Q:=Q) hm hN
    change V ≤ ((m:ℝ)+(Q:ℝ))*(1+L)*(harmonic Q:ℝ)^32 at h
    calc
      _ ≤ ((m:ℝ)+(Q:ℝ))*(1+L)*(harmonic Q:ℝ)^32 := h
      _ ≤ (2*Y)*(2*L)*(2*L)^32 := by
        apply mul_le_mul _ (pow_le_pow_left₀ hHp hH 32) (by positivity) (by positivity)
        exact mul_le_mul (by linarith only [hmY,hQY]) (by linarith only [hL1]) (by positivity) (by positivity)
      _ = _ := by ring
  have hsmall : crossWeightedBV2 m Q ≤ V := by
    apply Finset.sum_le_sum
    intro q hq
    have ht : 1 ≤ (q.divisors.card:ℝ) := by
      have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd q,Nat.ne_zero_of_lt hpos⟩⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2≤4))
      (endpointError _ _).coe_nonneg
  change crossWeightedBV2 m Q*L^5 ≤ n
  by_cases hlarge : n^(199/200:ℝ) ≤ m
  · have hmp : 0<(m:ℝ) := (Real.rpow_pos_of_pos hn _).trans_le hlarge
    have hmLog : L ≤ 2*Real.log (m:ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn _) hlarge
      rw [Real.log_rpow hn] at h
      change 199/200*L ≤ _ at h
      linarith only [h,hL1]
    have hmL : 0<Real.log (m:ℝ) := by linarith only [hmLog,hL]
    have hcut : Q ≤ ⌊(m:ℝ)^(99/200:ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      calc
        (Q:ℝ) ≤ n^(491/1000:ℝ) := hQ
        _ ≤ n^((199/200:ℝ)*(99/200:ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n^(199/200:ℝ))^(99/200:ℝ) := Real.rpow_mul hn.le _ _
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hn.le _) hlarge (by norm_num)
    have hE : E ≤ M*(m:ℝ)*(Real.log (m:ℝ))^(-(54:ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hcut)
        (fun q _ _ => (endpointError (m:ℝ) q).coe_nonneg)).trans (hX m (hNX.trans hlarge))
    have hEc : E*L^54 ≤ (M*2^54)*n := by
      rw [Real.rpow_neg hmL.le,show (54:ℝ)=((54:ℕ):ℝ) by norm_num,Real.rpow_natCast,
        ← div_eq_mul_inv] at hE
      have hE₁ := (le_div_iff₀ (pow_pos hmL 54)).mp hE
      have hEp : 0 ≤ E := Finset.sum_nonneg (fun q _ => (endpointError _ _).coe_nonneg)
      have hE₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hmLog 54) hEp
      have hE₃ := mul_le_mul_of_nonneg_right hE₁ (show 0 ≤ (2:ℝ)^54 by positivity)
      have hE₄ := mul_le_mul_of_nonneg_left hmn (show 0 ≤ M*2^54 by positivity)
      nlinarith only [hE₂,hE₃,hE₄]
    have hsplit := crossWeightedEndpoint_split (m:=m) (Q:=Q) (pow_pos hL 48)
    change crossWeightedBV2 m Q ≤ L^48*E+V/L^48 at hsplit
    have h₁ : (L^48*E)*L^5 ≤ n/2 := by
      apply (mul_le_mul_iff_left₀ hL).mp
      calc
        _ = E*L^54 := by ring
        _ ≤ (M*2^54)*n := hEc
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hLM hn.le]
    have h₂ : (V/L^48)*L^5 ≤ n/2 := by
      apply (mul_le_mul_iff_left₀ (pow_pos hL 48)).mp
      have hp : (34359738368:ℝ) ≤ L^10 := hLg.trans (by simpa only [pow_one] using
        (pow_le_pow_right₀ hL1 (show 1 ≤ 10 by decide)))
      have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ n/2*L^38 by positivity)
      calc
        _ = V*L^5 := by field_simp
        _ ≤ (17179869184*n*L^33)*L^5 := mul_le_mul_of_nonneg_right (hV hmn hQn hn.le) (by positivity)
        _ ≤ _ := by nlinarith only [hh]
    have h := mul_le_mul_of_nonneg_right hsplit (show 0 ≤ L^5 by positivity)
    linarith only [h,h₁,h₂]
  · have hV' := hV (le_of_not_ge hlarge) hQ₀ (Real.rpow_nonneg hn.le _)
    have hLpow : L^39 ≤ n^(1/200:ℝ) := by
      change (Real.log n)^(39:ℝ) ≤ n^(1/200:ℝ) at hab
      simpa only [show (39:ℝ)=((39:ℕ):ℝ) by norm_num,Real.rpow_natCast,L] using hab
    have h17179869184 : (17179869184:ℝ) ≤ L := by linarith only [hLg]
    have hfin : n^(199/200:ℝ)*n^(1/200:ℝ)=n := by rw [← Real.rpow_add hn]; norm_num
    calc
      _ ≤ (17179869184*n^(199/200:ℝ)*L^33)*L^5 :=
        mul_le_mul_of_nonneg_right (hsmall.trans hV') (by positivity)
      _ = n^(199/200:ℝ)*(17179869184*L^38) := by ring
      _ ≤ n^(199/200:ℝ)*(L*L^38) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h17179869184 (by positivity)) (by positivity)
      _ = n^(199/200:ℝ)*L^39 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hLpow (Real.rpow_nonneg hn.le _)).trans_eq hfin

end GoldbachWideMixedRemainder
namespace GoldbachWideMixedRemainder
open OAI.LargePrimeGaps Finset Filter
open scoped Topology
/-- The signed mixed term with the principal pole is negligible uniformly
    in every Fourier mode and every available radius. -/

private noncomputable def crossPrimeWeight (k : ℕ) : ℝ :=
  if k.Prime then Real.log (k:ℝ) else 0

private noncomputable def widePrimeCoeff (q : ℕ) (h : ℤ) (k : ℕ) : ℂ :=
  crossPrincipalCoeff q*((crossPrimeWeight k:ℂ)*crossRam q (h+(k:ℤ)) -
    crossPrincipalCoeff q*crossRam q h)

private theorem crossPrimeWeight_le_vonMangoldt (k : ℕ) :
    crossPrimeWeight k ≤ ArithmeticFunction.vonMangoldt k := by
  by_cases hk : k.Prime <;> simp [crossPrimeWeight,hk,ArithmeticFunction.vonMangoldt_apply_prime]

private theorem widePrimeCoeff_sub_le (q : ℕ) (hq : 0<q) (h : ℤ) (k : ℕ) :
    ‖widePrimeCoeff q h k - crossModeCoeff q h k‖ ≤
      ArithmeticFunction.vonMangoldt k - crossPrimeWeight k := by
  let b := ArithmeticFunction.vonMangoldt k - crossPrimeWeight k
  have hb : 0≤b := sub_nonneg.mpr (crossPrimeWeight_le_vonMangoldt k)
  have hφ : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have h₁ : widePrimeCoeff q h k - crossModeCoeff q h k =
      crossPrincipalCoeff q*(-(b:ℂ))*crossRam q (h+(k:ℤ)) := by
    unfold widePrimeCoeff crossModeCoeff b
    push_cast
    ring
  rw [h₁,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  calc
    _ ≤ (1/(q.totient:ℝ))*b*(q.totient:ℝ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (crossPrincipalCoeff_bound q) hb)
        (crossRam_norm_phi q _) (norm_nonneg _) (by positivity)
    _ = b := by field_simp

private theorem widePrimePrefix_sub_le {m q N : ℕ} (hm : m≤N) (hq : 0<q) (hN : 1≤N) (h : ℤ) :
    ‖(∑ k ∈ Finset.range (m+1),widePrimeCoeff q h k) -
      ∑ k ∈ Finset.range (m+1),crossModeCoeff q h k‖ ≤ 2*Real.sqrt (N:ℝ)*Real.log (N:ℝ) := by
  have hnonneg (k : ℕ) : 0≤ArithmeticFunction.vonMangoldt k-crossPrimeWeight k :=
    sub_nonneg.mpr (crossPrimeWeight_le_vonMangoldt k)
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1),‖widePrimeCoeff q h k-crossModeCoeff q h k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (m+1),(ArithmeticFunction.vonMangoldt k-crossPrimeWeight k) :=
      Finset.sum_le_sum (fun k _ => widePrimeCoeff_sub_le q hq h k)
    _ ≤ ∑ k ∈ Finset.range (N+1),(ArithmeticFunction.vonMangoldt k-crossPrimeWeight k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm)) (fun k _ _ => hnonneg k)
    _ = Chebyshev.psi (N:ℝ)-Chebyshev.theta (N:ℝ) := by
      have hf : Finset.range (N+1)=insert 0 (Finset.Ioc 0 N) := by ext k; simp <;> omega
      rw [hf,Finset.sum_insert (by simp)]
      simp [Chebyshev.psi,Chebyshev.theta,crossPrimeWeight,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

private theorem widePrimePrefix_bound {m q N : ℕ} (hm : m≤N) (hq : 0<q) (hN : 1≤N) (h : ℤ) :
    ‖∑ k ∈ Finset.range (m+1),widePrimeCoeff q h k‖ ≤
      2*(q.divisors.card:ℝ)^2*(endpointError (m:ℝ) q:ℝ) + ((q:ℝ)+4*Real.sqrt N)*Real.log N+1 := by
  let A := ∑ k ∈ Finset.range (m+1),widePrimeCoeff q h k
  let B := ∑ k ∈ Finset.range (m+1),crossModeCoeff q h k
  have h := norm_add_le (A-B) B
  rw [sub_add_cancel] at h
  have hB := crossModePrefix_bound hm hq hN ‹ℤ›
  have hA := widePrimePrefix_sub_le hm hq hN ‹ℤ›
  change ‖B‖ ≤ _ at hB
  change ‖A-B‖ ≤ _ at hA
  change ‖A‖ ≤ _
  linarith only [h,hA,hB]


theorem crossMode_average_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, (Q:ℝ) ≤ (N:ℝ)^(491/1000:ℝ) →
      ∀ (h : ℤ) (r : ℕ → ℝ), (∀ q ∈ Finset.Icc 1 Q, 0 ≤ r q ∧ r q ≤ 1/2) →
      ‖∑ q ∈ Finset.Icc 1 Q,∑ k ∈ Finset.range (N+1),
        widePrimeCoeff q h k*(crossKernel N (r q) ((k:ℤ)+h):ℂ)‖ ≤ ε*(N:ℝ) := by
  have hNat : Tendsto ((↑):ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hAbs := hNat.eventually (eventually_log_rpow_le_rpow 7 (by norm_num : (0:ℝ)<9/1000))
  filter_upwards [crossWeightedBV2_eventually,hAbs,hLog.eventually_ge_atTop (max 10 (100/ε)),
      eventually_ge_atTop (2:ℕ)] with N hBV hab hlog hN
  intro Q hQ h r hr
  let n := (N:ℝ)
  let L := Real.log n
  let S := (Finset.Icc 1 Q).filter Squarefree
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast (by omega : 1 ≤ N)
  have hn : 0<n := zero_lt_one.trans_le hn1
  have hL10 : (10:ℝ) ≤ L := (le_max_left ..).trans hlog
  have hLe : 100/ε ≤ L := (le_max_right ..).trans hlog
  have hL1 : 1 ≤ L := by linarith only [hL10]
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hN' : 1 ≤ N := by omega
  have hQr : (Q:ℝ) ≤ n^(491/1000:ℝ) := hQ
  have hQrt : (Q:ℝ) ≤ Real.sqrt n := hQr.trans (by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hpow7 : L^7 ≤ n^(9/1000:ℝ) := by
    change (Real.log n)^(7:ℝ) ≤ n^(9/1000:ℝ) at hab
    simpa only [show (7:ℝ)=((7:ℕ):ℝ) by norm_num,Real.rpow_natCast,L] using hab
  have hx : (Q:ℝ)*Real.sqrt n ≤ n^(991/1000:ℝ) := by
    calc
      _ ≤ n^(491/1000:ℝ)*Real.sqrt n := mul_le_mul_of_nonneg_right hQr (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_add hn]; norm_num
  have hx₁ : 1 ≤ Real.sqrt n := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have htail : (Q:ℝ)*(((Q:ℝ)+4*Real.sqrt n)*L+1) ≤ n/L^5 := by
    apply (le_div_iff₀ (pow_pos hL 5)).2
    have hpre : ((Q:ℝ)+4*Real.sqrt n)*L+1 ≤ 6*(Real.sqrt n)*L := by
      have hh := mul_le_mul_of_nonneg_right hQrt hL.le
      have hh' := one_le_mul_of_one_le_of_one_le hx₁ hL1
      nlinarith only [hh,hh']
    have hfour : (6:ℝ) ≤ L := by linarith only [hL10]
    calc
      _ ≤ ((Q:ℝ)*(6*Real.sqrt n*L))*L^5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpre (Nat.cast_nonneg _)) (by positivity)
      _ = ((Q:ℝ)*Real.sqrt n)*(6*L^6) := by ring
      _ ≤ n^(991/1000:ℝ)*(L*L^6) :=
        mul_le_mul hx (mul_le_mul_of_nonneg_right hfour (by positivity)) (by positivity) (by positivity)
      _ = n^(991/1000:ℝ)*L^7 := by ring
      _ ≤ n^(991/1000:ℝ)*n^(9/1000:ℝ) := mul_le_mul_of_nonneg_left hpow7 (by positivity)
      _ = n := by rw [← Real.rpow_add hn]; norm_num
  have hcard : (S.card:ℝ) ≤ Q := by
    exact_mod_cast (Finset.card_filter_le ..).trans_eq (by simp : (Finset.Icc 1 Q).card=Q)
  have hprefix (m : ℕ) (hm : m ≤ N) :
      (∑ q ∈ S,‖∑ k ∈ Finset.range (m+1),widePrimeCoeff q h k‖) ≤ 3*n/L^5 := by
    have hev := hBV m Q hm hQ
    change crossWeightedBV2 m Q*L^5 ≤ n at hev
    have hbs := (le_div_iff₀ (pow_pos hL 5)).2 hev
    calc
      _ ≤ ∑ q ∈ S,(2*((q.divisors.card:ℝ)^2*(endpointError (m:ℝ) q:ℝ))+
          (((Q:ℝ)+4*Real.sqrt n)*L+1)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hh := widePrimePrefix_bound hm hi.1 hN' h
        have hqQ : (q:ℝ) ≤ Q := by exact_mod_cast hi.2
        change _ ≤ 2*(q.divisors.card:ℝ)^2*(endpointError (m:ℝ) q:ℝ) +
          ((q:ℝ)+4*Real.sqrt n)*L+1 at hh
        linarith only [hh,mul_le_mul_of_nonneg_right hqQ hL.le]
      _ = 2*crossWeightedBV2 m Q+(S.card:ℝ)*(((Q:ℝ)+4*Real.sqrt n)*L+1) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := by
        have hC := (mul_le_mul_of_nonneg_right hcard (show 0 ≤ ((Q:ℝ)+4*Real.sqrt n)*L+1 by positivity)).trans htail
        rw [show 3*n/L^5=3*(n/L^5) by ring]
        linarith only [hbs,hC]
  have hA := crossUniformAbel S (fun q k => widePrimeCoeff q h k) r N h
    (show 0 ≤ 3*n/L^5 by positivity)
    (fun q hq => hr q (Finset.mem_filter.mp hq).1) hprefix
  have hH (b : ℕ) (hb : N ≤ b) (hb' : b ≤ N+2) :
      (harmonic b:ℝ) ≤ 3*L := by
    have hy : (b:ℝ) ≤ 2*n := by
      have hd : (b:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast hb'
      have hh : (2:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hN
      change (b:ℝ) ≤ n+2 at hd
      linarith only [hd,hh]
    have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
    have hl := Real.log_le_log hp hy
    rw [Real.log_mul (by norm_num) hn.ne'] at hl
    change Real.log (b:ℝ) ≤ Real.log 2+L at hl
    exact (harmonic_le_one_add_log b).trans (by linarith only [hl,Real.log_two_lt_d9,hL10])
  have hfac : (2*(harmonic (N+2):ℝ)+1)+2*(2*(harmonic (N+1):ℝ)+1) ≤ 21*L := by
    linarith only [hH (N+2) (by omega) le_rfl,hH (N+1) (by omega) (by omega),hL1]
  have hreduce : (∑ q ∈ Finset.Icc 1 Q,∑ k ∈ Finset.range (N+1),
      widePrimeCoeff q h k*(crossKernel N (r q) ((k:ℤ)+h):ℂ)) =
      ∑ q ∈ S,∑ k ∈ Finset.range (N+1),widePrimeCoeff q h k*(crossKernel N (r q) ((k:ℤ)+h):ℂ) := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hs : Squarefree q
    · simp [hs]
    · simp [hs,widePrimeCoeff,crossPrincipalCoeff,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  rw [hreduce]
  refine hA.trans ((mul_le_mul_of_nonneg_left hfac (show 0 ≤ 3*n/L^5 by positivity)).trans ?_)
  have hL4 : L ≤ L^4 := by simpa only [pow_one] using pow_le_pow_right₀ hL1 (show 1 ≤ 4 by decide)
  have h₆₃ : (63:ℝ) ≤ ε*L^4 := by
    have hh := (div_le_iff₀ hε).mp hLe
    linarith only [hh,mul_le_mul_of_nonneg_left hL4 hε.le]
  calc
    3*n/L^5*(21*L) = (63*n)/L^4 := by field_simp; ring
    _ ≤ ε*n := (div_le_iff₀ (pow_pos hL 4)).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right h₆₃ hn.le])

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable def crossTone (h : ℤ) (t : ℝ) : ℂ := linnikDiagonalPhase ((h:ℝ)*t)
noncomputable def crossPlainKernel (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N+1),crossTone (k:ℤ) t
noncomputable def crossPrimes (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N+1),(crossPrimeWeight k:ℂ)*crossTone (k:ℤ) t

private theorem crossTone_addArg (h : ℤ) (t u : ℝ) :
    crossTone h (t+u)=crossTone h t*crossTone h u := by
  unfold crossTone; rw [mul_add,crossPhase_add]

private theorem crossTone_addFreq (h k : ℤ) (t : ℝ) :
    crossTone (h+k) t=crossTone h t*crossTone k t := by
  unfold crossTone; rw [Int.cast_add,add_mul,crossPhase_add]

private theorem crossTone_continuous (h : ℤ) : Continuous (crossTone h) := by
  unfold crossTone linnikDiagonalPhase
  fun_prop

private theorem crossTone_integral (k : ℤ) (r : ℝ) :
    (∫ β in -r..r,crossTone k β)=(crossSinc r k:ℂ) := by
  let w := 2*Real.pi*(k:ℝ)
  have he : crossTone k = fun β : ℝ => Complex.exp (((w*β:ℝ):ℂ)*Complex.I) := by
    funext β
    unfold crossTone linnikDiagonalPhase w
    congr 2
    push_cast; ring
  rw [he]
  change (∫ β in -r..r,Complex.exp (((w*β:ℝ):ℂ)*Complex.I))=
    ((2*r*Real.sinc (w*r):ℝ):ℂ)
  by_cases hw : w=0
  · simp [hw,two_mul]
  rw [intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) hw,mul_neg,integral_exp_mul_I_eq_sinc,
    Complex.real_smul]
  norm_cast
  field_simp

private theorem crossKernel_integral (N : ℕ) (k : ℤ) (r : ℝ) :
    (∫ β in -r..r, crossTone k β*crossPlainKernel N β)=(crossKernel N r k:ℂ) := by
  have hp (β : ℝ) : crossTone k β*crossPlainKernel N β=
      ∑ j ∈ Finset.range (N+1),crossTone (k+(j:ℤ)) β := by
    unfold crossPlainKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [crossTone_addFreq]
  simp_rw [hp]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (crossTone_continuous _).intervalIntegrable ..)]
  simp only [crossTone_integral,crossKernel,Complex.ofReal_sum]

private theorem crossMode_pointOne (N q : ℕ) (h : ℤ) (s β : ℝ) :
    crossTone h (s+β)*(crossPrincipalCoeff q*crossPlainKernel N β)*
      (crossPrimes N (s+β)-crossPrincipalCoeff q*crossPlainKernel N β) =
    ∑ k ∈ Finset.range (N+1),
      (crossPrincipalCoeff q*((crossPrimeWeight k:ℂ)*crossTone (h+(k:ℤ)) s-
        crossPrincipalCoeff q*crossTone h s))*(crossTone (h+(k:ℤ)) β*crossPlainKernel N β) := by
  let C := crossPrincipalCoeff q
  have hsum : crossPrimes N (s+β)-C*crossPlainKernel N β =
    ∑ k ∈ Finset.range (N+1),((crossPrimeWeight k:ℂ)*crossTone (k:ℤ) s-C)*crossTone (k:ℤ) β := by
    unfold crossPrimes crossPlainKernel
    simp_rw [crossTone_addArg]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  change _ * (crossPrimes N (s+β)-C*crossPlainKernel N β) = _
  rw [hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [crossTone_addArg,crossTone_addFreq,crossTone_addFreq]
  dsimp [C]
  ring

private theorem crossMode_pointAll (N q : ℕ) (h : ℤ) (β : ℝ) :
    (∑ a ∈ linnikReducedResidues q,
      crossTone h ((a:ℝ)/q+β)*(crossPrincipalCoeff q*crossPlainKernel N β)*
      (crossPrimes N ((a:ℝ)/q+β)-crossPrincipalCoeff q*crossPlainKernel N β)) =
    ∑ k ∈ Finset.range (N+1),widePrimeCoeff q h k*
      (crossTone (h+(k:ℤ)) β*crossPlainKernel N β) := by
  simp_rw [crossMode_pointOne]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have ht (v : ℤ) : (∑ a ∈ linnikReducedResidues q,crossTone v ((a:ℝ)/q))=crossRam q v := by
    unfold crossTone crossRam
    simp only [mul_div_assoc]
  rw [ht,ht]
  rfl

/-- The exact mixed Fourier coefficient on one major denominator, after
    summing its reduced numerators and integrating along symmetric arcs. -/
theorem crossMode_integral (N q : ℕ) (h : ℤ) (r : ℝ) :
    (∫ β in -r..r,∑ a ∈ linnikReducedResidues q,
      crossTone h ((a:ℝ)/q+β)*(crossPrincipalCoeff q*crossPlainKernel N β)*
      (crossPrimes N ((a:ℝ)/q+β)-crossPrincipalCoeff q*crossPlainKernel N β)) =
    ∑ k ∈ Finset.range (N+1),widePrimeCoeff q h k*(crossKernel N r ((k:ℤ)+h):ℂ) := by
  have hcont : Continuous (crossPlainKernel N) :=
    continuous_finsetSum _ (fun k _ => crossTone_continuous _)
  simp_rw [crossMode_pointAll]
  have hi (k : ℕ) : IntervalIntegrable (fun β : ℝ => widePrimeCoeff q h k *
      (crossTone (h+(k:ℤ)) β*crossPlainKernel N β)) volume (-r) r :=
    (continuous_const.mul ((crossTone_continuous (h+(k:ℤ))).mul hcont)).intervalIntegrable ..
  rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,crossKernel_integral,add_comm h (k:ℤ)]
/-- Uniform cancellation of every integer Fourier mode in the mixed term
    between the principal major-arc model and the prime-log error. -/
theorem majorMixedFourierMode_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, (Q:ℝ) ≤ (N:ℝ)^(491/1000:ℝ) →
      ∀ (h : ℤ) (r : ℕ → ℝ), (∀ q ∈ Finset.Icc 1 Q, 0 ≤ r q ∧ r q ≤ 1/2) →
      ‖∑ q ∈ Finset.Icc 1 Q,∫ β in -r q..r q,∑ a ∈ linnikReducedResidues q,
        crossTone h ((a:ℝ)/q+β)*(crossPrincipalCoeff q*crossPlainKernel N β)*
        (crossPrimes N ((a:ℝ)/q+β)-crossPrincipalCoeff q*crossPlainKernel N β)‖ ≤ ε*(N:ℝ) := by
  filter_upwards [crossMode_average_eventually hε] with N hN
  intro Q hQ h r hr
  simp_rw [crossMode_integral]
  exact hN Q hQ h r hr


end GoldbachWideMixedRemainder



namespace GoldbachWideMixedRemainder

open Finset Filter MeasureTheory
open scoped Topology BigOperators

private def wideLower (N : ℕ) : ℕ := Nat.log 2 (N+2)^2

private noncomputable def wideUpper (N : ℕ) : ℕ := ⌊(N:ℝ)^(1/5:ℝ)⌋₊

private noncomputable def wideRadius (N q : ℕ) : ℝ :=
  (wideLower N:ℝ)*(N:ℝ)^(1/6:ℝ)/((q:ℝ)*(N:ℝ))

private noncomputable def wideOriginalModel (N q a : ℕ) (t : ℝ) : ℂ :=
  ((∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q),
    linnikDiagonalPhase ((1:ℝ)*(b:ℝ)/(q:ℝ))) / (q.totient:ℂ)) *
    ∑ j ∈ Finset.range (N+1),linnikDiagonalPhase ((j:ℝ)*(t-(a:ℝ)/q))

private noncomputable def wideOriginalPrimes (N : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (N+1),
    ((if j.Prime then Real.log (j:ℝ) else (0:ℝ) : ℝ):ℂ)*linnikDiagonalPhase ((j:ℝ)*t)

private theorem wideOriginalPrimes_eq (N : ℕ) (t : ℝ) :
    wideOriginalPrimes N t = crossPrimes N t := by
  simp only [wideOriginalPrimes,crossPrimes,crossPrimeWeight,crossTone,Int.cast_natCast]

private theorem wideOriginalModel_eq (N q a : ℕ) (hq : 0<q) (β : ℝ) :
    wideOriginalModel N q a ((a:ℝ)/q+β) = crossPrincipalCoeff q*crossPlainKernel N β := by
  have hh := crossRam_unit q hq (b:=1) (by simp)
  simp only [crossRam,linnikReducedResidues,Nat.cast_one,Int.cast_one] at hh
  simp only [wideOriginalModel,add_sub_cancel_left,hh,crossPrincipalCoeff,
    crossPlainKernel,crossTone,Int.cast_natCast]

private theorem wideResidues_eq {q : ℕ} (hq : 1<q) :
    (Finset.range (q+1)).filter (fun a => a.Coprime q) = linnikReducedResidues q := by
  ext a
  simp only [linnikReducedResidues,mem_filter,mem_range]
  constructor
  · rintro ⟨ha,hc⟩
    have hn : a≠q := by
      intro h
      subst a
      have h1 : q=1 := by simpa [Nat.Coprime] using hc
      omega
    exact ⟨by omega,hc⟩
  · rintro ⟨ha,hc⟩
    exact ⟨ha.trans (Nat.lt_succ_self q),hc⟩

private theorem wideRadius_bounds {N q : ℕ} (hN : 4≤N) (hq : wideLower N<q) :
    0≤wideRadius N q ∧ wideRadius N q≤1/2 := by
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hq₀ : (0:ℝ)<q := by exact_mod_cast (Nat.zero_le (wideLower N) |>.trans_lt hq)
  have hroot : (N:ℝ)^(1/6:ℝ) ≤ Real.sqrt (N:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have hS : (2:ℝ)≤Real.sqrt (N:ℝ) := by
    apply (Real.le_sqrt (by norm_num) hN₀.le).2
    exact_mod_cast (show (2:ℕ)^2≤N by simpa using hN)
  have hS' : Real.sqrt (N:ℝ) ≤ (1/2:ℝ)*(N:ℝ) := by
    have hs := mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg (N:ℝ))
    nlinarith only [hs,Real.sq_sqrt hN₀.le]
  refine ⟨by unfold wideRadius; positivity,?_⟩
  unfold wideRadius
  apply (div_le_iff₀ (mul_pos hq₀ hN₀)).2
  have hq' : (wideLower N:ℝ)≤q := by exact_mod_cast hq.le
  have h := mul_le_mul hq' (hroot.trans hS')
    (Real.rpow_nonneg hN₀.le _) hq₀.le
  nlinarith only [h]

private theorem wideLower_pos (N : ℕ) : 0<wideLower N :=
  pow_pos (Nat.log_pos (by decide : 1<2) (by omega : 2≤N+2)) 2

private noncomputable def wideFrozenSum (N : ℕ) : ℂ :=
  ∑ q ∈ Finset.Ioc (wideLower N) (wideUpper N),
    ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
      ∫ t in (a:ℝ)/q-wideRadius N q..(a:ℝ)/q+wideRadius N q,
        (2:ℂ)*wideOriginalModel N q a t*
          (wideOriginalPrimes N t-wideOriginalModel N q a t)*
            linnikDiagonalPhase (-(N:ℝ)*t)

private noncomputable def wideNormalizedSum (N : ℕ) : ℂ :=
  ∑ q ∈ Finset.Ioc (wideLower N) (wideUpper N), ∫ β in -(wideRadius N q)..wideRadius N q,
    ∑ a ∈ linnikReducedResidues q,
      crossTone (-(N:ℤ)) ((a:ℝ)/q+β)*(crossPrincipalCoeff q*crossPlainKernel N β)*
        (crossPrimes N ((a:ℝ)/q+β)-crossPrincipalCoeff q*crossPlainKernel N β)

private theorem wideSingular_eq (N : ℕ) : wideFrozenSum N = 2*wideNormalizedSum N := by
  unfold wideFrozenSum wideNormalizedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hL : 1≤wideLower N := wideLower_pos N
  have hq₂ : 1<q := hL.trans_lt (mem_Ioc.mp hq).1
  have hq₀ : 0<q := zero_lt_one.trans hq₂
  rw [wideResidues_eq hq₂, ←intervalIntegral.integral_const_mul]
  simp_rw [Finset.mul_sum]
  have hInt (a : ℕ) (ha : a∈linnikReducedResidues q) : IntervalIntegrable
      (fun β : ℝ => (2:ℂ)*(crossTone (-(N:ℤ)) ((a:ℝ)/q+β)*
        (crossPrincipalCoeff q*crossPlainKernel N β)*
          (crossPrimes N ((a:ℝ)/q+β)-crossPrincipalCoeff q*crossPlainKernel N β)))
      volume (-(wideRadius N q)) (wideRadius N q) := by
    apply Continuous.intervalIntegrable
    unfold crossPlainKernel crossPrimes crossTone linnikDiagonalPhase
    fun_prop
  rw [intervalIntegral.integral_finsetSum hInt]
  apply Finset.sum_congr rfl
  intro a ha
  let c := (a:ℝ)/q
  let r := wideRadius N q
  let f := fun t : ℝ =>
    (2:ℂ)*wideOriginalModel N q a t*(wideOriginalPrimes N t-wideOriginalModel N q a t)*
      linnikDiagonalPhase (-(N:ℝ)*t)
  have hh : (∫ t in c-r..c+r,f t) = ∫ β in -r..r, f (c+β) := by
    symm
    simpa only [sub_eq_add_neg] using intervalIntegral.integral_comp_add_left (a:=-r) (b:=r) f c
  change (∫ t in c-r..c+r,f t) = _
  rw [hh]
  apply intervalIntegral.integral_congr
  intro β _
  dsimp [f,c]
  rw [wideOriginalModel_eq N q a hq₀,wideOriginalPrimes_eq]
  unfold crossTone
  push_cast
  ring

private theorem wideNormalizedSum_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖wideNormalizedSum N‖ ≤ ε*(N:ℝ) := by
  filter_upwards [majorMixedFourierMode_eventually hε,eventually_ge_atTop (4:ℕ)] with N hN hN₄
  let Q := wideUpper N
  let L := wideLower N
  let r := fun q => if L<q then wideRadius N q else 0
  let h := -(N:ℤ)
  have hQ : (Q:ℝ)≤(N:ℝ)^(491/1000:ℝ) := by
    have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hN₀ := zero_le_one.trans hN₁
    have hh : (Q:ℝ)≤(N:ℝ)^(1/5:ℝ) := Nat.floor_le (Real.rpow_nonneg hN₀ _)
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))
  have hr (q : ℕ) (hq : q∈Finset.Icc 1 Q) : 0≤r q ∧ r q≤1/2 := by
    unfold r
    split_ifs with hq
    · exact wideRadius_bounds hN₄ hq
    · norm_num
  have hh := hN Q hQ h r hr
  have hS : wideNormalizedSum N = ∑ q ∈ Finset.Icc 1 Q, ∫ β in -r q..r q,
      ∑ a ∈ linnikReducedResidues q,
        crossTone h ((a:ℝ)/q+β)*(crossPrincipalCoeff q*crossPlainKernel N β)*
          (crossPrimes N ((a:ℝ)/q+β)-crossPrincipalCoeff q*crossPlainKernel N β) := by
    let S := Finset.Icc 1 Q
    have hL : 1≤L := wideLower_pos N
    have hs : Finset.Ioc L Q = S.filter (L<·) := by
      ext q
      simp only [S,mem_filter,mem_Ioc,mem_Icc]
      omega
    unfold wideNormalizedSum
    change (∑ q ∈ Finset.Ioc L Q, _) = _
    rw [hs,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    unfold r
    split_ifs with hq
    · rfl
    · simp
  rw [hS]
  exact hh

theorem wideFrozenSum_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, |(wideFrozenSum N).re| ≤ ε*(N:ℝ) := by
  filter_upwards [wideNormalizedSum_eventually (half_pos hε)] with N hN
  rw [wideSingular_eq]
  calc
    _ ≤ ‖(2:ℂ)*wideNormalizedSum N‖ := Complex.abs_re_le_norm _
    _ = 2*‖wideNormalizedSum N‖ := by rw [norm_mul,show ‖(2:ℂ)‖=2 by rw [←Complex.ofReal_ofNat]; simp]
    _ ≤ 2*((ε/2)*(N:ℝ)) := mul_le_mul_of_nonneg_left hN (by norm_num)
    _ = _ := by ring

end GoldbachWideMixedRemainder



open scoped BigOperators Topology
open MeasureTheory Filter

theorem Conjectures.Cuts.Task0ac78d65246190a40ed2bdf5 :
    have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ);
    have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 5 : ℝ)⌋₊;
    have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑x4 : ℝ) / (↑x3 : ℝ);
    have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => (↑(x1 x4) : ℝ) * (↑x4 : ℝ) ^ (1 / 6 : ℝ) / ((↑x5 : ℝ) * (↑x4 : ℝ));
    have x5 : ℕ → (ℕ → ℕ → ℝ → ℂ) → ℂ := fun (x5 : ℕ) (x6 : ℕ → ℕ → ℝ → ℂ) => ∑ x7 ∈ Finset.Ioc (x1 x5) (x2 x5), ∑ x8 ∈ Finset.range (x7 + (1 : ℕ)) with x8.Coprime x7, ∫ (x9 : ℝ) in x3 x7 x8 - x4 x5 x7..x3 x7 x8 + x4 x5 x7, x6 x7 x8 x9;
    have x6 : ℝ → ℂ := fun (x6 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x6) : ℂ) * Complex.I);
    have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(if Nat.Prime x9 then Real.log (↑x9 : ℝ) else (0 : ℝ)) : ℂ) * x6 ((↑x9 : ℝ) * x8);
    have x8 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x8 x9 x10 : ℕ) (x11 : ℝ) => (∑ x12 ∈ Finset.range x9 with x12.Coprime x9, x6 ((1 : ℝ) * (↑x12 : ℝ) / (↑x9 : ℝ))) / (↑x9.totient : ℂ) * ∑ x12 ∈ Finset.range (x8 + (1 : ℕ)), x6 ((↑x12 : ℝ) * (x11 - x3 x9 x10));
    have x9 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x9 x10 x11 : ℕ) (x12 : ℝ) => x7 x9 x12 - x8 x9 x10 x11 x12;
    have x10 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x10 x11 x12 : ℕ) (x13 : ℝ) => (2 : ℂ) * x8 x10 x11 x12 x13 * x9 x10 x11 x12 x13 * x6 (-(↑x10 : ℝ) * x13);
    ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ x14 ≥ x13, Even x14 → |(x5 x14 (x10 x14)).re| ≤ x11 * (↑x14 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ε hε
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (GoldbachWideMixedRemainder.wideFrozenSum_eventually hε)
  exact ⟨K,fun N hN _ => hK N hN⟩
