import GoldbachBridge.BalancedDivisors
import GoldbachBridge.LocalDispersion
import GoldbachBridge.AllCofactors

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction
open scoped Classical

/-- A support restriction on the coefficient may be imposed on the
whole Gram matrix without paying for it in the coefficient norm. -/
theorem supported_block_gram {ι κ β : Type*} (blocks : Finset β)
    (cols : β → Finset κ) (rows : β → Finset ι) (P : β → κ → Prop)
    [∀ v, DecidablePred (P v)] (M : β → ι → κ → ℝ) (b : β → κ → ℝ)
    (hb : ∀ v ∈ blocks, ∀ k ∈ cols v, ¬P v k → b v k = 0) :
    (∑ v ∈ blocks, ∑ k ∈ cols v, b v k * ∑ r ∈ rows v, M v r k)^2 ≤
      (∑ v ∈ blocks, ∑ k ∈ cols v, (b v k)^2) *
        ∑ v ∈ blocks, ∑ w ∈ (rows v) ×ˢ (rows v),
          ∑ k ∈ cols v with P v k, M v w.1 k * M v w.2 k := by
  have hs (v : β) (hv : v ∈ blocks) :
      (∑ k ∈ cols v with P v k, b v k * ∑ r ∈ rows v, M v r k) =
        ∑ k ∈ cols v, b v k * ∑ r ∈ rows v, M v r k := by
    rw [sum_filter]
    exact sum_congr rfl fun k hk => by by_cases h : P v k <;> simp [h, hb v hv k hk]
  have hn (v : β) (hv : v ∈ blocks) :
      (∑ k ∈ cols v with P v k, (b v k)^2) = ∑ k ∈ cols v, (b v k)^2 := by
    rw [sum_filter]
    exact sum_congr rfl fun k hk => by by_cases h : P v k <;> simp [h, hb v hv k hk]
  have h := all_blocks_dispersion blocks (fun v => (cols v).filter (P v)) rows M b
  rwa [sum_congr rfl hs, sum_congr rfl hn] at h

/-- On a good prime, the cofactor and the two forms have exactly three
forbidden classes after any invertible affine change in the cofactor. -/
theorem three_sieve_classes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n r s c d : F) (hn : n ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) (hd : d ≠ 0) :
    (univ.filter (fun j : F =>
       (c+d*j) * (n-r*(c+d*j)) * (n-s*(c+d*j)) = 0)).card = 3 := by
  let root (a : F) := (a-c)/d
  have lin (j a : F) : c+d*j = a ↔ j = root a := by
    dsimp [root]
    rw [eq_div_iff hd]
    constructor <;> intro h <;> linear_combination h
  have refl (j v : F) (hv : v ≠ 0) : n-v*(c+d*j) = 0 ↔ j = root (n/v) := by
    rw [← lin, eq_div_iff hv, sub_eq_zero, mul_comm]
    exact eq_comm
  have inj : Function.Injective root := fun a b hab => by
    dsimp [root] at hab
    have h : a-c = b-c := (div_left_inj' hd).mp hab
    linear_combination h
  have h0r : root 0 ≠ root (n/r) := fun h => (div_ne_zero hn hr) (inj h).symm
  have h0s : root 0 ≠ root (n/s) := fun h => (div_ne_zero hn hs) (inj h).symm
  have hrs' : root (n/r) ≠ root (n/s) := by
    intro h
    have hns := (div_eq_div_iff hr hs).mp (inj h)
    exact hrs (mul_left_cancel₀ hn hns).symm
  have hset : univ.filter (fun j : F => (c+d*j) * (n-r*(c+d*j)) * (n-s*(c+d*j)) = 0) =
      {root 0, root (n/r), root (n/s)} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mul_eq_zero, lin, refl j r hr,
      refl j s hs, mem_insert, mem_singleton, or_assoc]
  rw [hset]
  simp [h0r, h0s, hrs']

/-- Equation (87) accepts any real cofactor weight, including an exact
roughness indicator multiplied by the original smoothing. -/
theorem weighted_centered_ramanujan {ι : Type*} (K : Finset ι) (w : ι → ℝ)
    (m n : ι → ℕ) (U V : ℕ) (hU : 1 < U) :
    (∑ k ∈ K, w k * ((divisorRamanujan (m k) U : ℝ) * divisorRamanujan (n k) V)) =
      ∑ a ∈ U.divisorsAntidiagonal, ∑ b ∈ V.divisorsAntidiagonal,
        (moebius a.2 : ℝ) * moebius b.2 *
        ((a.1 : ℝ)*b.1 * (∑ k ∈ K with a.1 ∣ m k ∧ b.1 ∣ n k, w k) - ∑ k ∈ K, w k) := by
  have one (k : ι) :
      (divisorRamanujan (m k) U : ℝ) * divisorRamanujan (n k) V =
        ∑ a ∈ U.divisorsAntidiagonal, ∑ b ∈ V.divisorsAntidiagonal,
          (moebius a.2 : ℝ) * moebius b.2 *
            ((if a.1 ∣ m k ∧ b.1 ∣ n k then (a.1 : ℝ)*b.1 else 0) - 1) := by
    exact_mod_cast centered_ramanujan_pair (m k) (n k) U V hU
  simp_rw [one, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- An alternating divisor sum of a function unchanged by adjoining
one eligible prime vanishes. This includes the conditional length correction. -/
theorem invisible_prime_cancellation {α : Type*} [DecidableEq α]
    (P : Finset α) (p : α) (hp : p ∉ P) (f : Finset α → ℝ)
    (hf : ∀ t ∈ P.powerset, f (insert p t) = f t) :
    ∑ t ∈ (insert p P).powerset, (-1 : ℝ)^t.card * f t = 0 := by
  rw [sum_powerset_insert hp, ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have hpt : p ∉ t := fun h => hp (mem_powerset.mp ht h)
  rw [card_insert_of_notMem hpt, pow_succ, hf t ht]
  ring

/-- Conditional recentering at a divisor of the cofactor. Scaled moduli
give the two ordinary residue tests once their common parts divide n. -/
theorem conditioned_divisor_tests (A B u v l t N₁ N₂ r s j : ℤ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : u*l = v*t) (hn : u*N₁ = v*N₂) :
    (u*A ∣ u*N₁ - r*(u*l)*j ∧ v*B ∣ u*N₁ - s*(u*l)*j) ↔
      A ∣ N₁-r*l*j ∧ B ∣ N₂-s*t*j := by
  have h₁ : u*N₁-r*(u*l)*j = u*(N₁-r*l*j) := by ring
  have h₂ : u*N₁-s*(u*l)*j = v*(N₂-s*t*j) := by rw [hd, hn]; ring
  rw [h₁, h₂, mul_dvd_mul_iff_left hu, mul_dvd_mul_iff_left hv]

/-- The quotient on a compatible progression gives a single reciprocal
residue modulo s*d*A. The two defining CRT congruences are retained. -/
theorem conditioned_reciprocal_residue {n r s d A B t v C : ℤ}
    (h₁ : s*d*t-n = B*v) (h₂ : A ∣ r*d*t-n) (hc : IsCoprime (s*A) d)
    (hC : s*A ∣ C-n*(s-r)) (hD : d ∣ C+r*n) :
    s*d*A ∣ r*B*v-C := by
  obtain ⟨j, hj⟩ := h₂
  obtain ⟨q, hq⟩ := hC
  obtain ⟨l, hl⟩ := hD
  have hx : s*A ∣ r*B*v-C := ⟨j-q, by linear_combination -r*h₁ + s*hj - hq⟩
  have hy : d ∣ r*B*v-C := ⟨r*s*t-l, by linear_combination -r*h₁ - hl⟩
  simpa only [mul_right_comm s d A] using hc.mul_dvd hx hy

/-- Exact phase modulo one for a signed numerator in the rescaled
cofactor progression. An inverse at the full modulus also reduces
to the inverse at the conductor of the additive character. -/
theorem conditioned_reciprocal_phase {n r s d A B t v C i : ℤ}
    (hs : s ≠ 0) (hd : d ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h₁ : s*d*t-n = B*v) (hr : s*d*A ∣ r*B*v-C) (hi : s*d*A ∣ r*B*i-1)
    (m k : ℤ) :
    ∃ j : ℤ, (m : ℚ)*(t-k)/(A*B) =
      m*(n/(s*d)-k)/(A*B) + m*C*i/(s*d*A) + j := by
  obtain ⟨q, hq⟩ := hr
  obtain ⟨l, hl⟩ := hi
  have hv : v-C*i = (s*d*A)*(i*q-v*l) := by linear_combination i*hq-v*hl
  refine ⟨m*(i*q-v*l), ?_⟩
  have h₁' : (s : ℚ)*d*t-n = B*v := by exact_mod_cast h₁
  have hv' : (v : ℚ)-C*i = (s*d*A : ℚ)*(i*q-v*l) := by exact_mod_cast hv
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  push_cast
  field_simp
  linear_combination (m : ℚ)*h₁' + m*B*hv'

/-- The original clipped sum on x has one signed boundary shell even
when its chosen prime factor occurs several times in x. -/
theorem raw_prime_shell {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hpx : p ∣ x) (D : ℕ) :
    clipMu (D+1) x = ∑ e ∈ (∏ q ∈ x.primeFactors.erase p, q).divisors,
      if e ≤ D ∧ D < p*e then moebius e else 0 := by
  have hm : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpx, hx⟩
  have hc : p.Coprime (∏ q ∈ x.primeFactors.erase p, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mpr
      (mem_erase.mp hq).1.symm
  have hf : x.primeFactors.filter (· < x+D+2) = x.primeFactors := by
    apply filter_eq_self.mpr
    intro q hq
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.dvd_of_mem_primeFactors hq)
    omega
  rw [← clipMu_core_below (K := D+1) (z := x+D+2) (by omega) hx]
  rw [smallCore, hf, ← Finset.mul_prod_erase _ (fun q : ℕ => q) hm]
  exact clipMu_prime_shell hp hc D

/-- The number of prime factors, counted with multiplicity, controls
the least prime used to form the boundary shell. -/
theorem raw_shell_pivot_power {x j : ℕ} (hx : x ≠ 0) (hj : j ≤ x.primeFactorsList.length) :
    x.minFac ^ j ≤ x := by
  by_contra! h
  exact (Nat.not_lt_of_ge hj) (rough_factor_length_lt (Nat.minFac_pos x) hx le_rfl h)

/-- The exponent gaps for the full-window and lower-window shells,
respectively, before the vanishing cutoff slack is absorbed. -/
theorem balanced_raw_shell_gaps :
    (15025/100000 : ℚ) + (338/1000)/23 < 1/2-3345/10000 ∧
    (15025/100000 : ℚ) + (338/1000)/18 < 1/2-3305/10000 := by norm_num

end GoldbachBridge.RoughReflection
