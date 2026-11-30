import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Cuts.Task94803a887fcaeb14c808d9f0 : (have x1 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x1 x2 x3 x4 : ℕ) => Even x4 ∧ x4 % x1 = (x2 + x3) % x1 ∧ ¬∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x4 ∧ x5 % x1 = x2 ∧ x6 % x1 = x3; ∀ (x2 x3 x4 : ℕ), (3 : ℕ) ≤ x2 → Odd x2 → x3 < x2 → x4 < x2 → x3.Coprime x2 → x4.Coprime x2 → ∃ (x11 : ℕ) (x12 : ℕ), x11 < (2 : ℕ) * x2 ∧ x12 < (2 : ℕ) * x2 ∧ x11.Coprime ((2 : ℕ) * x2) ∧ x12.Coprime ((2 : ℕ) * x2) ∧ ∀ (x13 : ℕ), x1 x2 x3 x4 x13 → x1 ((2 : ℕ) * x2) x11 x12 x13) := by
  intro miss q a b hq hodd ha hb hac hbc
  have liftClass (r : ℕ) (hr : r < q) (hc : r.Coprime q) :
      ∃ s : ℕ, s < 2*q ∧ s.Coprime (2*q) ∧ Odd s ∧ s ≡ r [MOD q] := by
    by_cases ho : Odd r
    · exact ⟨r,by omega,(Nat.coprime_two_right.mpr ho).mul_right hc,ho,Nat.ModEq.refl _⟩
    · have he : Even r := (Nat.not_odd_iff_even).mp ho
      have hs : Odd (r+q) := he.add_odd hodd
      refine ⟨r+q,by omega,(Nat.coprime_two_right.mpr hs).mul_right
        (Nat.coprime_add_self_left.mpr hc),hs,?_⟩
      simp [Nat.ModEq]
  obtain ⟨s,hst,hsc,hso,hs⟩ := liftClass a ha hac
  obtain ⟨t,htt,htc,hto,ht⟩ := liftClass b hb hbc
  refine ⟨s,t,hst,htt,hsc,htc,?_⟩
  intro n hn
  obtain ⟨hen,hmod,hmiss⟩ := hn
  have hpar : n ≡ s+t [MOD 2] := (Nat.even_iff.mp hen).trans (Nat.even_iff.mp (hso.add_odd hto)).symm
  have hnq : n ≡ s+t [MOD q] := (show n ≡ a+b [MOD q] from hmod).trans (hs.add ht).symm
  refine ⟨hen,(Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hodd)).mp ⟨hpar,hnq⟩,?_⟩
  rintro ⟨p,r,hp,hr,hsum,hpmod,hrmod⟩
  have descend (p s a : ℕ) (hsa : s ≡ a [MOD q]) (haq : a < q)
      (hps : p % (2*q) = s) : p % q = a := by
    have h2 : p ≡ s [MOD 2*q] := hps ▸ (Nat.mod_modEq p (2*q)).symm
    have h := (h2.of_dvd (dvd_mul_left q 2)).trans hsa
    exact Eq.trans h (Nat.mod_eq_of_lt haq)
  exact hmiss ⟨p,r,hp,hr,hsum,descend p s a hs ha hpmod,descend r t b ht hb hrmod⟩
