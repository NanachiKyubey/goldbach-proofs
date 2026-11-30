import Mathlib.Combinatorics.Additive.Energy
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

private lemma energy_cube (S : Finset ℕ) : S.addEnergy S ≤ S.card^3 := by
  rw [Finset.addEnergy_eq_card_filter]
  let F := ((S.product S).product (S.product S)).filter
    (fun z => z.1.1 + z.1.2 = z.2.1 + z.2.2)
  have bound : F.card ≤ ((S.product S).product S).card := by
    apply Finset.card_le_card_of_injOn (fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1,z.2.1))
    · intro z hz
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_product.mpr ⟨hm.1,(Finset.mem_product.mp hm.2).1⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hz ⟨⟨a',b'⟩,⟨c',d'⟩⟩ hw eq
      have h1 : a+b=c+d := (Finset.mem_filter.mp hz).2
      have h2 : a'+b'=c'+d' := (Finset.mem_filter.mp hw).2
      have ha : a=a' := congrArg (fun t : (ℕ×ℕ)×ℕ => t.1.1) eq
      have hb : b=b' := congrArg (fun t : (ℕ×ℕ)×ℕ => t.1.2) eq
      have hc : c=c' := congrArg Prod.snd eq
      have hd : d=d' := by omega
      simp [ha,hb,hc,hd]
  change F.card ≤ ((S ×ˢ S) ×ˢ S).card at bound
  rw [Finset.card_product,Finset.card_product] at bound
  change F.card ≤ S.card^3
  simpa only [pow_succ,pow_zero,one_mul] using bound



theorem Conjectures.Cuts.Task074121b4cafffec526f54771 : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         x2 ≤ (1000000 : ℝ) →           have x5 : ℝ := Real.log x2 ^ (2 : ℕ);           have x6 : Finset ℕ := {x6 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊ | Nat.Prime x6 ∧ Odd x6};           have x7 : ℝ := ↑x6.card ^ (2 : ℕ);           have x8 : Finset ℕ := {x8 ∈ x6 | x8.mod (3 : ℕ) = (1 : ℕ)};           ↑(x8.addEnergy x8) * x5 ≤ x1 * (x7 * x5 + x7 ^ (2 : ℕ))) := by
  refine ⟨7,by norm_num,?_⟩
  intro x hx hcap L S K T
  let k := (S.card:ℝ)
  let l := Real.log x
  have hl : 0 ≤ l := Real.log_nonneg (by linarith)
  have hmax : l ≤ 14 := by
    have bound := Real.log_le_log (by linarith : 0 < x) (show x ≤ (2:ℝ)^20 by norm_num; linarith)
    rw [Real.log_pow] at bound
    norm_num at bound
    dsimp [l]
    linarith [Real.log_two_lt_d9]
  have hsize : T.card ≤ S.card := Finset.card_filter_le _ _
  have hE : (T.addEnergy T : ℝ) ≤ k^3 := by
    dsimp only [k]
    exact_mod_cast (energy_cube T).trans (Nat.pow_le_pow_left hsize 3)
  change (T.addEnergy T:ℝ)*l^2 ≤ 7*(k^2*l^2+(k^2)^2)
  calc
    _ ≤ k^3*l^2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
    _ ≤ (l/2)*(k^2*l^2+(k^2)^2) := by
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg k) hl) (sq_nonneg (k-l))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
