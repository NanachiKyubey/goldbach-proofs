import Mathlib

private theorem addOneDigits (m : ℕ) : (m+1).bitIndices.length ≤ m.bitIndices.length+1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨q,hq | hq⟩ := Nat.even_or_odd' m
    · rw [hq]; simp
    · have smaller : q < m := by omega
      have step := ih q smaller
      rw [hq,show 2*q+1+1=2*(q+1) by omega]
      simp only [Nat.bitIndices_two_mul,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
      omega

private theorem addPowDigits (e m : ℕ) :
    (m+2^e).bitIndices.length ≤ m.bitIndices.length+1 := by
  induction e generalizing m with
  | zero => simpa using addOneDigits m
  | succ e ih =>
    obtain ⟨q,hq | hq⟩ := Nat.even_or_odd' m
    · rw [hq,show 2*q+2^(e+1)=2*(q+2^e) by ring]
      simpa using ih q
    · rw [hq,show 2*q+1+2^(e+1)=2*(q+2^e)+1 by ring]
      simpa using ih q

private theorem lengthBounds (L : List ℕ) :
    ((L.map (fun e => 2^e)).sum).bitIndices.length ≤ L.length ∧
    L.length ≤ (L.map (fun e => 2^e)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have hh := addPowDigits e ((L.map (fun e => 2^e)).sum)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.add_comm (2^e)]
    have hp : 0 < 2^e := by positivity
    omega

private theorem splitTerm (L : List ℕ)
    (h : L.length < (L.map (fun e => 2^e)).sum) :
    ∃ U : List ℕ, U.length=L.length+1 ∧
      (U.map (fun e => 2^e)).sum=(L.map (fun e => 2^e)).sum := by
  have hpos : ∃ e ∈ L, 0 < e := by
    by_contra! hz
    have allOne (V : List ℕ) (hV : ∀ e ∈ V, e ≤ 0) :
        (V.map (fun e => 2^e)).sum=V.length := by
      induction V with
      | nil => rfl
      | cons x V iv =>
        have hx : x = 0 := by have := hV x (by simp); omega
        have rest := iv (fun e he => hV e (List.mem_cons_of_mem _ he))
        simp [hx,rest,Nat.add_comm]
    exact (Nat.lt_irrefl _) (h.trans_le (allOne L hz).le)
  obtain ⟨e,he,hp⟩ := hpos
  obtain ⟨L₁,L₂,rfl⟩ := List.append_of_mem he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨L₁ ++ j :: j :: L₂,?_,?_⟩
  · simp; omega
  · simp [pow_succ]; omega

theorem Conjectures.Cuts.Task40c151268594e2beee2123b5 : (∀ (x1 x2 : ℕ), (∃ (x3 : Fin x2 → ℕ), x1 = ∑ x4 : Fin x2, (2 : ℕ) ^ x3 x4) ↔ x1.bitIndices.length ≤ x2 ∧ x2 ≤ x1) := by
  intro m k
  constructor
  · rintro ⟨a,rfl⟩
    simpa [List.map_ofFn,List.sum_ofFn,Function.comp_def] using lengthBounds (List.ofFn a)
  · rintro ⟨hk,hm⟩
    have ex : ∀ j ≥ m.bitIndices.length, j ≤ m →
        ∃ U : List ℕ, U.length=j ∧ (U.map (fun e => 2^e)).sum=m := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => exact fun _ => ⟨m.bitIndices,rfl,Nat.sum_map_two_pow_bitIndices m⟩
      | succ j hj ih =>
        intro hjm
        obtain ⟨U,hu,hs⟩ := ih (by omega)
        obtain ⟨V,hV,hsV⟩ := splitTerm U (by omega)
        exact ⟨V,by omega,hsV.trans hs⟩
    obtain ⟨U,hu,hs⟩ := ex k hk hm
    subst k
    refine ⟨U.get,?_⟩
    rw [← List.sum_ofFn]
    calc
      m = (List.map (fun e : ℕ => 2^e) U).sum := hs.symm
      _ = (List.map (fun e : ℕ => 2^e) (List.ofFn U.get)).sum := by rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn]; rfl
