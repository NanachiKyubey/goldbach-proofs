import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.RingNF

theorem Conjectures.Cuts.Cut8cb2df995391747f8b9ae16b
    (atThree :
      let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
      ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N → 3 ∣ N →
        let good (p m : ℕ) : Prop := p.Prime ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
          (m.Prime ∨ m.minFac.Prime ∧ (m / m.minFac).Prime ∧ N < m.minFac ^ 6)
        let K (r s : ℕ) : ℕ :=
          let h := (N - r - s) / 3
          ((Finset.range (h + 1)).filter fun k => good (3 * k + r) (3 * (h - k) + s)).card
        let D₃ : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 3 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        (99 / 25 : ℝ) * C₀ * D₃ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ((K 1 2 + K 2 1 : ℕ) : ℝ))
    (awayThree :
      let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
      ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N → ¬ 3 ∣ N →
        let good (p m : ℕ) : Prop := p.Prime ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
          (m.Prime ∨ m.minFac.Prime ∧ (m / m.minFac).Prime ∧ N < m.minFac ^ 6)
        let K (r s : ℕ) : ℕ :=
          let h := (N - r - s) / 3
          ((Finset.range (h + 1)).filter fun k => good (3 * k + r) (3 * (h - k) + s)).card
        let D₃ : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 3 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        let r := 3 - N % 3
        (99 / 50 : ℝ) * C₀ * D₃ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (K r r : ℝ)) :
    let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1; ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let S := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ (Nat.Prime (N-p) ∨ (N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac) ∧ N < (N-p).minFac^6)); let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (99/50 : ℝ)*C₀*D*(N : ℝ)/(Real.log (N : ℝ))^2 ≤ (S.card : ℝ) := by
  classical
  intro C₀
  have bridge (N : ℕ) (hN : 729 ≤ N) :
      let good (p m : ℕ) : Prop := p.Prime ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
        (m.Prime ∨ m.minFac.Prime ∧ (m / m.minFac).Prime ∧ N < m.minFac ^ 6)
      let S := (Finset.range (N + 1)).filter fun p => good p (N - p)
      let K (r s : ℕ) : ℕ :=
        let h := (N - r - s) / 3
        ((Finset.range (h + 1)).filter fun k => good (3 * k + r) (3 * (h - k) + s)).card
      let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let D₃ : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 3 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      (3 ∣ N → S.card = K 1 2 + K 2 1 ∧ D = 2 * D₃) ∧
      (¬ 3 ∣ N → S.card = K (3 - N % 3) (3 - N % 3) ∧ D = D₃) := by
    classical
    intro good S K D D₃
    have residues (p : ℕ) (hp : p ∈ S) : p % 3 ≠ 0 ∧ (N - p) % 3 ≠ 0 := by
      obtain ⟨hb, hg⟩ := Finset.mem_filter.mp hp
      have leN := Finset.mem_range.mp hb
      obtain ⟨pp, low, high, rough⟩ := hg
      have primeResidue (n : ℕ) (hn : 3 < n) (hnp : n.Prime) : n % 3 ≠ 0 := by
        intro hzero
        have := hnp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hzero)
        omega
      constructor
      · exact primeResidue p (by omega) pp
      · rcases rough with pm | ⟨_, _, big⟩
        · exact primeResidue _ (by omega) pm
        · intro hzero
          have small : (N - p).minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero hzero)
          have cap : (N - p).minFac ^ 6 ≤ 729 := Nat.pow_le_pow_left small 6
          omega
    let part (r : ℕ) := S.filter fun p => p % 3 = r
    have affine (r s : ℕ) (hr : r < 3) (hs : s < 3)
        (decomp : N = 3 * ((N - r - s) / 3) + r + s) : (part r).card = K r s := by
      let h := (N - r - s) / 3
      change N = 3 * h + r + s at decomp
      change (part r).card = ((Finset.range (h + 1)).filter fun k => good (3 * k + r) (3 * (h - k) + s)).card
      apply Finset.card_nbij' (fun p : ℕ => p / 3) (fun k : ℕ => 3 * k + r)
      · intro p hp
        obtain ⟨hS, hpr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hP, goodp⟩ := Finset.mem_filter.mp hS
        have ple := Finset.mem_range.mp hP
        have eqp : 3 * (p / 3) + r = p := by omega
        have kh : p / 3 ≤ h := by omega
        have eqm : 3 * (h - p / 3) + s = N - p := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le kh), by rw [eqp, eqm]; exact goodp⟩
      · intro k hk
        obtain ⟨hk, goodk⟩ := Finset.mem_filter.mp hk
        have kh := Finset.mem_range.mp hk
        have eqm : N - (3 * k + r) = 3 * (h - k) + s := by omega
        have ple : 3 * k + r < N + 1 := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ple, ?_⟩, ?_⟩
        · rw [eqm]; exact goodk
        · change (3 * k + r) % 3 = r
          omega
      · intro p hp
        have hpr := (Finset.mem_filter.mp hp).2
        change 3 * (p / 3) + r = p
        omega
      · intro k _
        change (3 * k + r) / 3 = k
        omega
    let E := N.primeFactors.filter fun p => 2 < p
    let F := N.primeFactors.filter fun p => 3 < p
    let weight (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)
    have hn0 : N ≠ 0 := by omega
    constructor
    · intro hd
      have hz := Nat.mod_eq_zero_of_dvd hd
      have eq₂ : (S.filter fun p => ¬p % 3 = 1) = part 2 := by
        apply Finset.filter_congr
        intro p hp
        have nz := (residues p hp).1
        omega
      have splitCount := Finset.card_filter_add_card_filter_not (s := S) (fun p => p % 3 = 1)
      change (part 1).card + (S.filter fun p => ¬p % 3 = 1).card = S.card at splitCount
      rw [eq₂, affine 1 2 (by decide) (by decide) (by omega), affine 2 1 (by decide) (by decide) (by omega)] at splitCount
      refine ⟨splitCount.symm, ?_⟩
      have has3 : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, hn0⟩
      have changeSet : E = insert 3 F := by
        ext p
        simp only [E, F, Finset.mem_insert, Finset.mem_filter]
        by_cases h : p = 3
        · subst p; simp [has3]
        · constructor
          · rintro ⟨hp, hgt⟩; exact Or.inr ⟨hp, by omega⟩
          · rintro (he | ⟨hp, hgt⟩)
            · exact (h he).elim
            · exact ⟨hp, by omega⟩
      have absent : 3 ∉ F := by simp [F]
      change (∏ p ∈ E, weight p) = 2 * ∏ p ∈ F, weight p
      rw [changeSet, Finset.prod_insert absent, show weight 3 = 2 by norm_num [weight]]
    · intro hd
      have hz : N % 3 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      let r := 3 - N % 3
      have hr : r < 3 := by dsimp [r]; omega
      have dec : N = 3 * ((N - r - r) / 3) + r + r := by
        dsimp [r]
        rcases (show N % 3 = 1 ∨ N % 3 = 2 by omega) with h | h <;> rw [h] <;> omega
      have only (p : ℕ) (hp : p ∈ S) : p % 3 = r := by
        obtain ⟨np,nm⟩ := residues p hp
        have ple := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        have add : p + (N - p) = N := by omega
        have md : (p % 3 + (N - p) % 3) % 3 = N % 3 := by rw [← Nat.add_mod, add]
        dsimp [r]
        rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hp1 | hp2 <;>
          rcases (show (N - p) % 3 = 1 ∨ (N - p) % 3 = 2 by omega) with hm1 | hm2 <;>
          omega
      have allR : part r = S := Finset.filter_true_of_mem only
      have hc := affine r r hr hr dec
      rw [allR] at hc
      refine ⟨hc, ?_⟩
      have no3 : 3 ∉ N.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
      have same : E = F := by
        apply Finset.filter_congr
        intro p hp
        have h : p ≠ 3 := fun he => no3 (he ▸ hp)
        omega
      change (∏ p ∈ E, weight p) = ∏ p ∈ F, weight p
      rw [same]
  obtain ⟨T₀, bound₀⟩ := atThree
  obtain ⟨T₁, bound₁⟩ := awayThree
  refine ⟨max 729 (max T₀ T₁), ?_⟩
  intro N hN evenN
  let good (p m : ℕ) : Prop := p.Prime ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
    (m.Prime ∨ m.minFac.Prime ∧ (m / m.minFac).Prime ∧ N < m.minFac ^ 6)
  let S := (Finset.range (N + 1)).filter fun p => good p (N - p)
  let K (r s : ℕ) : ℕ :=
    let h := (N - r - s) / 3
    ((Finset.range (h + 1)).filter fun k => good (3 * k + r) (3 * (h - k) + s)).card
  let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let D₃ : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 3 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have h729 : 729 ≤ N := (le_max_left _ _).trans hN
  have late : max T₀ T₁ ≤ N := (le_max_right _ _).trans hN
  have eqs : (3 ∣ N → S.card = K 1 2 + K 2 1 ∧ D = 2 * D₃) ∧
      (¬ 3 ∣ N → S.card = K (3 - N % 3) (3 - N % 3) ∧ D = D₃) := bridge N h729
  change (99 / 50 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (S.card : ℝ)
  by_cases hd : 3 ∣ N
  · obtain ⟨cnt, wt⟩ := eqs.1 hd
    have est : (99 / 25 : ℝ) * C₀ * D₃ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ((K 1 2 + K 2 1 : ℕ) : ℝ) :=
      bound₀ N ((le_max_left _ _).trans late) evenN hd
    rw [cnt, wt]
    calc
      _ = (99 / 25 : ℝ) * C₀ * D₃ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ _ := est
  · obtain ⟨cnt, wt⟩ := eqs.2 hd
    rw [cnt, wt]
    exact bound₁ N ((le_max_right _ _).trans late) evenN hd
