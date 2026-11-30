import Mathlib

private theorem fourFormsField : ∀ n a c : ℕ, Nat.mod n (6 : ℕ) = 4 → a.Prime → c.Prime → 3 < a → 3 < c →
      a.Coprime c → (a*c).Coprime ((n+2)*(n+4)) →
      ∀ ℓ : ℕ, ℓ.Prime → ∃ u v : ZMod ℓ,
          (a : ZMod ℓ)*u + (c : ZMod ℓ)*v = ((n+4 : ℕ) : ZMod ℓ) ∧
          u ≠ 0 ∧ v ≠ 0 ∧ (a : ZMod ℓ)*u ≠ 2 ∧ (c : ZMod ℓ)*v ≠ 2 := by
  classical
  intro n a c hn ha hc ha3 hc3 hac hgood ℓ hl
  let : Fact ℓ.Prime := ⟨hl⟩
  have noCommon {x y : ℕ} (h : x.Coprime y) (hx : ℓ ∣ x) (hy : ℓ ∣ y) : False := by
    have hz := Nat.dvd_gcd hx hy
    rw [h.gcd_eq_one] at hz
    exact hl.not_dvd_one hz
  let t : ZMod ℓ := ((n+4 : ℕ) : ZMod ℓ)
  have atFactor (hf : ℓ ∣ a ∨ ℓ ∣ c) : t ≠ 0 ∧ t ≠ 2 ∧ (2 : ZMod ℓ) ≠ 0 := by
    have hfac : ℓ ∣ a*c := hf.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    have ht : t ≠ 0 := fun z => noCommon hgood hfac
      (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp z) _)
    have ht₂ : ((n+2 : ℕ) : ZMod ℓ) ≠ 0 := fun z => noCommon hgood hfac
      (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp z) _)
    have hlarge : 3 < ℓ := by
      rcases hf with h | h
      · rcases (Nat.dvd_prime ha).mp h with e | e
        · exact (hl.ne_one e).elim
        · omega
      · rcases (Nat.dvd_prime hc).mp h with e | e
        · exact (hl.ne_one e).elim
        · omega
    refine ⟨ht,?_,?_⟩
    · intro eq
      apply ht₂
      dsimp only [t] at eq
      push_cast at eq ⊢
      linear_combination eq
    · intro eq
      have hz : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using eq)
      have := Nat.le_of_dvd (by decide : 0 < 2) hz
      omega
  by_cases haz : (a : ZMod ℓ) = 0
  · have hda := (ZMod.natCast_eq_zero_iff a ℓ).mp haz
    have hcz : (c : ZMod ℓ) ≠ 0 := fun z => noCommon hac hda ((ZMod.natCast_eq_zero_iff c ℓ).mp z)
    obtain ⟨ht,ht₂,h₂⟩ := atFactor (Or.inl hda)
    have he : (c : ZMod ℓ)*(t/c) = t := by field_simp
    exact ⟨1,t/c,by change (a : ZMod ℓ)*1+(c : ZMod ℓ)*(t/c)=t; rw [haz,zero_mul,zero_add,he],one_ne_zero,div_ne_zero ht hcz,by simpa [haz] using h₂.symm,
      by simpa only [he] using ht₂⟩
  by_cases hcz : (c : ZMod ℓ) = 0
  · have hdc := (ZMod.natCast_eq_zero_iff c ℓ).mp hcz
    obtain ⟨ht,ht₂,h₂⟩ := atFactor (Or.inr hdc)
    have he : (a : ZMod ℓ)*(t/a) = t := by field_simp
    exact ⟨t/a,1,by change (a : ZMod ℓ)*(t/a)+(c : ZMod ℓ)*1=t; rw [hcz,zero_mul,add_zero,he],div_ne_zero ht haz,one_ne_zero,
      by simpa only [he] using ht₂,by simpa [hcz] using h₂.symm⟩
  have avoid : ∃ x : ZMod ℓ, x ≠ 0 ∧ t-x ≠ 0 ∧ x ≠ 2 ∧ t-x ≠ 2 := by
    by_cases small : ℓ ≤ 3
    · have casesℓ : ℓ = 2 ∨ ℓ = 3 := by have := hl.two_le; omega
      have six : 6 ∣ n+2 := by
        refine ⟨n/6+1,?_⟩
        change n % 6 = 4 at hn
        have := Nat.mod_add_div n 6
        omega
      have div : ℓ ∣ n+2 := (show ℓ ∣ 6 by rcases casesℓ with rfl | rfl <;> decide).trans six
      have z := (ZMod.natCast_eq_zero_iff (n+2) ℓ).mpr div
      have eq : t = 2 := by dsimp [t]; push_cast at z ⊢; linear_combination z
      have h12 : (1 : ZMod ℓ) ≠ 2 := by
        intro h
        apply one_ne_zero (α := ZMod ℓ)
        linear_combination -h
      have sub : (2 : ZMod ℓ)-1=1 := by ring
      exact ⟨1,one_ne_zero,by simpa only [eq,sub] using (one_ne_zero : (1:ZMod ℓ) ≠ 0),
        h12,by simpa only [eq,sub] using h12⟩
    · let S : Finset (ZMod ℓ) := {0,2,t,t-2}
      have hsize : S.card ≤ 4 := by
        apply (Finset.card_insert_le _ _).trans
        apply Nat.succ_le_succ
        apply (Finset.card_insert_le _ _).trans
        apply Nat.succ_le_succ
        apply (Finset.card_insert_le _ _).trans
        simp
      obtain ⟨x,hx⟩ : ∃ x : ZMod ℓ, x ∉ S := by
        by_contra! hall
        have hsize' : (Finset.univ : Finset (ZMod ℓ)).card ≤ S.card :=
          Finset.card_le_card (fun x _ => hall x)
        rw [Finset.card_univ,ZMod.card] at hsize'
        have notFour : ℓ ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hl
        omega
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      exact ⟨x,hx.1,fun e => hx.2.2.1 (by linear_combination -e),hx.2.1,
        fun e => hx.2.2.2 (by linear_combination -e)⟩
  obtain ⟨x,hx,hy,hx',hy'⟩ := avoid
  have e₁ : (a : ZMod ℓ)*(x/a) = x := by field_simp
  have e₂ : (c : ZMod ℓ)*((t-x)/c) = t-x := by field_simp
  exact ⟨x/a,(t-x)/c,by rw [e₁,e₂]; change x+(t-x)=t; ring,
    div_ne_zero hx haz,div_ne_zero hy hcz,by simpa only [e₁] using hx',
    by simpa only [e₂] using hy'⟩

theorem Conjectures.Cuts.Task0ef4f0c09fdf1e8a40b8d9d1 : (∀ (x1 x2 x3 : ℕ), x1.mod (6 : ℕ) = (4 : ℕ) → Nat.Prime x2 → Nat.Prime x3 → (3 : ℕ) < x2 → (3 : ℕ) < x3 → x2.Coprime x3 → (x2 * x3).Coprime ((x1 + (2 : ℕ)) * (x1 + (4 : ℕ))) → ∀ (x11 : ℕ), Nat.Prime x11 → ∃ (x13 : ℕ) (x14 : ℕ), x2 * x13 + x3 * x14 ≡ x1 + (4 : ℕ) [MOD x11] ∧ ¬x11 ∣ x13 ∧ ¬x11 ∣ x14 ∧ ¬x2 * x13 ≡ (2 : ℕ) [MOD x11] ∧ ¬x3 * x14 ≡ (2 : ℕ) [MOD x11]) := by
  intro n a c hn ha hc ha3 hc3 hac hgood ℓ hl
  obtain ⟨u,v,he,hu,hv,hu',hv'⟩ := fourFormsField n a c hn ha hc ha3 hc3 hac hgood ℓ hl
  have : NeZero ℓ := ⟨hl.ne_zero⟩
  refine ⟨u.val,v.val,(ZMod.natCast_eq_natCast_iff _ _ ℓ).mp ?_,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using he
  · intro h; exact hu (by simpa using (ZMod.natCast_eq_zero_iff u.val ℓ).mpr h)
  · intro h; exact hv (by simpa using (ZMod.natCast_eq_zero_iff v.val ℓ).mpr h)
  · intro h; exact hu' (by simpa using (ZMod.natCast_eq_natCast_iff _ _ ℓ).mpr h)
  · intro h; exact hv' (by simpa using (ZMod.natCast_eq_natCast_iff _ _ ℓ).mpr h)
