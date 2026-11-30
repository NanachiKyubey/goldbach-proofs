import Mathlib

open Finset

-- child 1 en: For arbitrary finite weights, regroup divisibility of the shifted product by the reduced residue classes where the reflected quadratic vanishes. Both the class and its reflection are units modulo the divisor.
-- child 1 zh: 对任意有限权重，把乘积偏移的整除计数重新按反射二次式的根分组；根所在的剩余类及其反射均与模数互素。
-- child 2 en: Outside a logarithmically small exceptional set, construct bounded lower sieve weights through the seventh root of X whose reduced-class model contributes at least twice the required rough-pair count.
-- child 2 zh: 除去具有任意对数节省的例外集，在 X 的七次方根以内构造有界下筛权，使既约剩余类模型的主项至少达到目标的两倍。
-- child 3 en: Outside a logarithmically small exceptional set, control the total absolute discrepancy of Goldbach primes over the quadratic root classes through the seventh root of X.
-- child 3 zh: 除去具有任意对数节省的例外集，控制七次方根以内各模数上哥德巴赫素数在二次式根类中的绝对偏差总和。

theorem Conjectures.Cuts.Cut08d454d7bc2b1b1d909e0b12
    (regroup : ∀ (n : ℕ) (B D : Finset ℕ), (∀ p ∈ B, p ≤ n) → (∀ d ∈ D, 0 < d) →
      ∀ w : ℕ → ℝ,
      let U := fun (n d : ℕ) => (Finset.range d).filter (fun a =>
          a.Coprime d ∧ (n+d-a).Coprime d)
      let V := fun (n d : ℕ) => (U n d).filter (fun a => d ∣ 2*a*(n+d-a)+1)
      (∑ d ∈ D, w d * ∑ a ∈ V n d, ((B.filter (fun (p : ℕ) => Nat.mod p d = a)).card : ℝ)) =
        ∑ p ∈ B, ∑ d ∈ D with d ∣ 2*p*(n-p)+1, w d)
    (sieve : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let P := fun (n : ℕ) => (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
      let U := fun (n d : ℕ) => (Finset.range d).filter (fun a =>
          a.Coprime d ∧ (n+d-a).Coprime d)
      let V := fun (n d : ℕ) => (U n d).filter (fun a => d ∣ 2*a*(n+d-a)+1)
      let D := (Finset.range (X+1)).filter (fun d => 0 < d ∧ d^7 ≤ X)
      let μ := fun (n d : ℕ) => ((P n).card : ℝ) / ((U n d).card : ℝ)
      ∃ E : Finset ℕ, (E.card:ℝ) * Real.log (X:ℝ)^A ≤ (X:ℝ)/6 ∧
        ∀ n ∈ Finset.Ioc (X/2) X, 6 ∣ n → n ∉ E → ∃ w : ℕ → ℝ,
          (∀ d ∈ D, |w d| ≤ 1) ∧
          (∀ m : ℕ, 0 < m → (∑ d ∈ D with d ∣ m, w d) ≤
            if (m.primeFactorsList.all (fun r => decide (X ≤ r^24))) = true then (1:ℝ) else 0) ∧
          2 * ((X:ℝ)/Real.log (X:ℝ)^6) ≤ ∑ d ∈ D, w d * ∑ _a ∈ V n d, μ n d)
    (distribution : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let P := fun (n : ℕ) => (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
      let U := fun (n d : ℕ) => (Finset.range d).filter (fun a =>
          a.Coprime d ∧ (n+d-a).Coprime d)
      let V := fun (n d : ℕ) => (U n d).filter (fun a => d ∣ 2*a*(n+d-a)+1)
      let D := (Finset.range (X+1)).filter (fun d => 0 < d ∧ d^7 ≤ X)
      let μ := fun (n d : ℕ) => ((P n).card : ℝ) / ((U n d).card : ℝ)
      let c := fun (n d a : ℕ) => (((P n).filter (fun (p : ℕ) => Nat.mod p d = a)).card : ℝ)
      ∃ E : Finset ℕ, (E.card:ℝ) * Real.log (X:ℝ)^A ≤ (X:ℝ)/6 ∧
        ∀ n ∈ Finset.Ioc (X/2) X, 6 ∣ n → n ∉ E →
          (∑ d ∈ D, ∑ a ∈ V n d, |c n d a - μ n d|) ≤ (X:ℝ)/Real.log (X:ℝ)^6) : (∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)};       have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => (2 : ℕ) * x7 * (x6 - x7) + (1 : ℕ);       have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) => {x8 ∈ x5 x7 | ((x6 x7 x8).primeFactorsList.all fun (x9 : ℕ) => Decidable.decide (x3 ≤ x9 ^ (24 : ℕ))) = Bool.true};       ↑{x8 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3 | (6 : ℕ) ∣ x8 ∧ ↑x3 / Real.log ↑x3 ^ (6 : ℕ) > ↑(x7 x8).card}.card * Real.log ↑x3 ^ x1 ≤ ↑x3 / (3 : ℝ)) := by
  classical
  intro A
  obtain ⟨N,hN⟩ := sieve A
  obtain ⟨K,hK⟩ := distribution A
  refine ⟨max 2 (max N K), fun X hX => ?_⟩
  have h2 : 2 ≤ X := (le_max_left ..).trans hX
  have hNK : max N K ≤ X := (le_max_right ..).trans hX
  have hlog : 0 ≤ Real.log (X:ℝ)^A := pow_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))) _
  let P := fun (n : ℕ) => (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
  let Q := fun (n p : ℕ) => 2*p*(n-p)+1
  let good := fun (m : ℕ) => m.primeFactorsList.all (fun r => decide (X ≤ r^24)) = true
  let R := fun n => (P n).filter (fun p => good (Q n p))
  let U := fun (n d : ℕ) => (Finset.range d).filter (fun a =>
      a.Coprime d ∧ (n+d-a).Coprime d)
  let V := fun (n d : ℕ) => (U n d).filter (fun a => d ∣ 2*a*(n+d-a)+1)
  let D := (Finset.range (X+1)).filter (fun d => 0 < d ∧ d^7 ≤ X)
  let μ := fun (n d : ℕ) => ((P n).card : ℝ) / ((U n d).card : ℝ)
  let c := fun (n d a : ℕ) => (((P n).filter (fun (p : ℕ) => Nat.mod p d = a)).card : ℝ)
  let I := Finset.Ioc (X/2) X
  let H := (X:ℝ) / Real.log (X:ℝ)^6
  let bad := I.filter (fun n => 6 ∣ n ∧ H > ((R n).card:ℝ))
  obtain ⟨E,hE,hmain⟩ := hN X ((le_max_left ..).trans hNK)
  obtain ⟨F,hF,herror⟩ := hK X ((le_max_right ..).trans hNK)
  have contained : bad ⊆ E ∪ F := by
    intro n hn
    obtain ⟨hnI,h6,hfew⟩ := mem_filter.mp hn
    by_contra hmem
    have he : n ∉ E := fun h => hmem (mem_union_left _ h)
    have hf : n ∉ F := fun h => hmem (mem_union_right _ h)
    obtain ⟨w,hw,hlower,hm⟩ := hmain n hnI h6 he
    have em := herror n hnI h6 hf
    change (∑ d ∈ D, ∑ a ∈ V n d, |c n d a - μ n d|) ≤ H at em
    change 2*H ≤ ∑ d ∈ D, w d * ∑ _a ∈ V n d, μ n d at hm
    have point (d : ℕ) (hd : d ∈ D) (a : ℕ) :
        w d * μ n d ≤ w d * c n d a + |c n d a - μ n d| := by
      have st := le_abs_self (w d * (μ n d - c n d a))
      rw [abs_mul, abs_sub_comm (μ n d) (c n d a)] at st
      have bd := mul_le_mul_of_nonneg_right (hw d hd) (abs_nonneg (c n d a - μ n d))
      linarith only [st,bd]
    have discrepancy : (∑ d ∈ D, w d * ∑ _a ∈ V n d, μ n d) ≤
        (∑ d ∈ D, w d * ∑ a ∈ V n d, c n d a) +
        (∑ d ∈ D, ∑ a ∈ V n d, |c n d a - μ n d|) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun d hd => sum_le_sum fun a _ => point d hd a
    have counting : (∑ d ∈ D, w d * ∑ a ∈ V n d, c n d a) =
        ∑ p ∈ P n, ∑ d ∈ D with d ∣ Q n p, w d :=
      regroup n (P n) D (fun p hp => by
        have h := mem_range.mp (mem_filter.mp hp).1
        omega) (fun d hd => (mem_filter.mp hd).2.1) w
    have lower_bound : (∑ p ∈ P n, ∑ d ∈ D with d ∣ Q n p, w d) ≤ ((R n).card:ℝ) := by
      calc
        _ ≤ ∑ p ∈ P n, if good (Q n p) then (1:ℝ) else 0 := sum_le_sum fun p _ =>
          hlower (Q n p) (by dsimp [Q]; omega)
        _ = _ := by simp [R, Finset.sum_boole]
    change (R n).card < H at hfew
    rw [counting] at discrepancy
    linarith
  change (bad.card:ℝ)*Real.log (X:ℝ)^A ≤ (X:ℝ)/3
  have hnat := (card_le_card contained).trans (card_union_le E F)
  have hcast : (bad.card:ℝ) ≤ (E.card:ℝ) + (F.card:ℝ) := by exact_mod_cast hnat
  have hb := mul_le_mul_of_nonneg_right hcast hlog
  linarith
