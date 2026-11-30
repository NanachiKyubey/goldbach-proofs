import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileLoop
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundGroupProf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

private theorem GroupBinTrack.Valid.congr {s : GroupBinTrack} {fsi a j : ℕ}
    {w amt w' amt' : ℕ → ℕ} (h : s.Valid fsi a j w amt)
    (hw : ∀ k ∈ Finset.Ico a j, w k = w' k)
    (ha : ∀ k ∈ Finset.Ico a j, amt k = amt' k) : s.Valid fsi a j w' amt' := by
  obtain ⟨hm, ht⟩ := h
  refine ⟨hm.trans (Finset.sum_congr rfl ha), ?_⟩
  dsimp only at ht ⊢
  split <;> rename_i hb
  · rw [ite_eq_left hb] at ht
    obtain ⟨h0,h1,h2,h3,h4⟩ := ht
    have hstart := le_max_left a (19 * fsi + 1)
    refine ⟨h0,h1,h2,h3.trans (hw _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)), ?_⟩
    refine h4.trans (Finset.sum_congr rfl fun k hk => ?_)
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
    rw [hw k (Finset.mem_Ico.mpr ⟨by omega,by omega⟩),
      hw (k+1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]
  · simpa only [hb, ↓reduceIte] using ht

/-- Online Abel invariant for the zero-medium accumulator.  The evaluator
    determines each integer weight as its corresponding bin becomes available. -/
def ProfileZeroValid (s : GroupBinTrack) (fsi a j : ℕ) (mass : ℕ → ℝ) : Prop :=
  ∃ w amt : ℕ → ℕ, s.Valid fsi a j w amt ∧
    (∀ k ∈ Finset.Ico a j, k ≤ 19 * fsi → mass k ≤ (amt k : ℝ) / (S18N : ℝ)) ∧
    (∀ k ∈ Finset.Ico a j, 19 * fsi < k →
      mass k ≤ binPrimeMass fsi k * ((w k : ℝ) / (S18N : ℝ)) ∧
      binLogMass k * ((w k : ℝ) / (S18N : ℝ)) ≤ (amt k : ℝ) / (S18N : ℝ))

theorem profileZeroValid_empty (fsi a : ℕ) (mass : ℕ → ℝ) :
    ProfileZeroValid GroupBinTrack.empty fsi a a mass := by
  refine ⟨fun _ => 0, fun _ => 0, GroupBinTrack.empty_valid _ _ _ _, ?_, ?_⟩ <;> simp

theorem ProfileZeroValid.push {s : GroupBinTrack} {fsi a j wj aj : ℕ} {mass : ℕ → ℝ}
    (h : ProfileZeroValid s fsi a j mass) (haj : a ≤ j)
    (hl : j ≤ 19 * fsi → mass j ≤ (aj : ℝ) / (S18N : ℝ))
    (hh : 19 * fsi < j → mass j ≤ binPrimeMass fsi j * ((wj : ℝ) / (S18N : ℝ)) ∧
      binLogMass j * ((wj : ℝ) / (S18N : ℝ)) ≤ (aj : ℝ) / (S18N : ℝ)) :
    ProfileZeroValid (s.push fsi j wj aj) fsi a (j+1) mass := by
  obtain ⟨w,amt,hv,hlo,hhi⟩ := h
  let W (k : ℕ) := if k = j then wj else w k
  let A (k : ℕ) := if k = j then aj else amt k
  have hwa {k : ℕ} (hk : k ∈ Finset.Ico a j) : w k = W k ∧ amt k = A k := by
    have hne := (Finset.mem_Ico.mp hk).2.ne
    simp only [W, A, hne, ↓reduceIte, and_self]
  have hv' := hv.congr (fun k hk => (hwa hk).1) (fun k hk => (hwa hk).2)
  have hj' := GroupBinTrack.push_valid hv' haj
  have hW : W j = wj := ite_eq_left rfl
  have hA : A j = aj := ite_eq_left rfl
  rw [hA, hW] at hj'
  refine ⟨W, A, hj', ?_, ?_⟩
  · intro k hk hk19
    obtain ⟨hak,hkj⟩ := Finset.mem_Ico.mp hk
    by_cases he : k = j
    · subst k; simpa only [hA] using hl hk19
    · have hk' : k ∈ Finset.Ico a j := Finset.mem_Ico.mpr ⟨hak, by omega⟩
      rw [← (hwa hk').2]; exact hlo k hk' hk19
  · intro k hk hk19
    obtain ⟨hak,hkj⟩ := Finset.mem_Ico.mp hk
    by_cases he : k = j
    · subst k; simpa only [hA,hW] using hh hk19
    · have hk' : k ∈ Finset.Ico a j := Finset.mem_Ico.mpr ⟨hak, by omega⟩
      rw [← (hwa hk').2, ← (hwa hk').1]; exact hhi k hk' hk19

theorem ProfileZeroValid.total_sound {s : GroupBinTrack} {fsi a j : ℕ} {mass : ℕ → ℝ}
    (h : ProfileZeroValid s fsi a j mass) (hGRH : CitedPremises.UpstreamGRHPremise)
    (hf : 0 < fsi) (haj : a ≤ j) (hs : 16 * (j-1) ≤ (2*fsi)*2^64) :
    ∑ k ∈ Finset.Ico a j, mass k ≤ (s.total fsi : ℝ) / (S18N : ℝ) := by
  obtain ⟨w,amt,hv,hlo,hhi⟩ := h
  exact GroupBinTrack.total_sound hGRH hf hv haj hs mass hlo hhi

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
