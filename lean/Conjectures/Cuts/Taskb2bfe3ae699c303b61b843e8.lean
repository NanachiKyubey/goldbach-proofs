import Mathlib

open Classical in
theorem Conjectures.Cuts.Taskb2bfe3ae699c303b61b843e8 :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; ∀ (x3 : ℕ) (x4 : Finset ℕ) (x5 : ℕ) (x6 : Finset ℕ),   have x7 : Finset (Fin (x5 + (1 : ℕ)) → ℕ) := Fintype.piFinset fun (x7 : Fin (x5 + (1 : ℕ))) => x4;   (∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x9 ∈ x4, x2 x3 x4 x5 x9 x8) * (starRingEnd ℂ : ℂ → ℂ) (∑ x9 ∈ x6, x1 x9 x8)).re = (↑{x8 ∈ x7 | (∀ (x9 : Fin x5), x8 x9.castSucc ≠ x8 x9.succ) ∧ ∑ x9 : Fin (x5 + (1 : ℕ)), x8 x9 * x3 ^ (↑x9 : ℕ) ∈ x6}.card : ℝ)) := by
  change (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; ∀ (x4 : ℕ) (x6 : Finset ℕ) (x11 : ℕ) (x14 : Finset ℕ), have x15 : Finset (Fin (x11 + (1 : ℕ)) → ℕ) := Fintype.piFinset (fun (_ : Fin (x11 + (1 : ℕ))) => x6); (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ x14, x1 x13 x12)).re = (↑({f ∈ x15 | (∀ (j : Fin x11), f j.castSucc ≠ f j.succ) ∧ (∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) ∈ x14}.card) : ℝ))
  classical
  intro x1 x2 b A k E x15
  let Box : ∀ m : ℕ, Finset (Fin (m + 1) → ℕ) := fun m => Fintype.piFinset (fun (_ : Fin (m + 1)) => A)
  let Words : ∀ m : ℕ, Finset (Fin (m + 1) → ℕ) := fun m =>
    {f ∈ Box m | ∀ (j : Fin m), f j.castSucc ≠ f j.succ}
  let val : ∀ m : ℕ, (Fin (m + 1) → ℕ) → ℕ := fun m f => ∑ i : Fin (m + 1), f i * b ^ (↑i : ℕ)
  let eZ : ℤ → ℝ → ℂ := fun m t =>
    Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑m : ℂ) * (↑t : ℂ))
  have hx1_add : ∀ (u v : ℕ) (t : ℝ), x1 (u + v) t = x1 u t * x1 v t := by
    intro u v t
    dsimp only [x1]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hx1_mul_conj : ∀ (a m : ℕ) (t : ℝ),
      x1 a t * (starRingEnd ℂ) (x1 m t) = eZ ((a : ℤ) - (m : ℤ)) t := by
    intro a m t
    dsimp only [x1, eZ]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have heZ_cont : ∀ (m : ℤ), Continuous (eZ m) := by
    intro m
    dsimp only [eZ]
    fun_prop
  have hint_eZ : ∀ (m : ℤ), (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), eZ m t) = if m = 0 then 1 else 0 := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp [eZ]
    · let c : ℂ := (m : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I)
      have heq : ∀ t : ℝ, eZ m t = Complex.exp (c * (↑t : ℂ)) := by
        intro t
        dsimp only [eZ, c]
        congr 1
        ring
      have hc : c ≠ 0 := by
        dsimp only [c]
        exact mul_ne_zero (Int.cast_ne_zero.mpr hm)
          (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      simp_rw [heq]
      rw [integral_exp_mul_complex hc]
      simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]
  have hrec : ∀ (m : ℕ), ∀ d ∈ A, ∀ (t : ℝ),
      x2 b A m d t = ∑ f ∈ {f ∈ Words m | f (Fin.last m) = d}, x1 (val m f) t := by
    intro m
    induction m with
    | zero =>
      intro d hd t
      have hset : {f ∈ Words 0 | f (Fin.last 0) = d} = {fun (_ : Fin 1) => d} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hlast⟩
          funext i
          have hi : i = Fin.last 0 := by ext; omega
          rw [hi, hlast]
        · rintro rfl
          refine ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => hd), fun j => Fin.elim0 j⟩, rfl⟩
      rw [hset, Finset.sum_singleton]
      have hv0 : val 0 (fun (_ : Fin 1) => d) = d := by
        simp [val]
      rw [hv0]
      rfl
    | succ m ih =>
      intro d hd t
      change x1 (d * b ^ (m + 1)) t * (∑ d' ∈ A.filter (fun y => y ≠ d), x2 b A m d' t) =
        ∑ f ∈ {f ∈ Words (m + 1) | f (Fin.last (m + 1)) = d}, x1 (val (m + 1) f) t
      have hstep1 :
          (∑ d' ∈ A.filter (fun y => y ≠ d), x2 b A m d' t) =
          ∑ d' ∈ A.filter (fun y => y ≠ d), ∑ g ∈ {g ∈ Words m | g (Fin.last m) = d'}, x1 (val m g) t := by
        refine Finset.sum_congr rfl fun d' hd' => ?_
        exact ih d' (Finset.mem_filter.mp hd').1 t
      rw [hstep1, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      let S1 : Finset (Fin (m + 1) → ℕ) := {g ∈ Words m | g (Fin.last m) ≠ d}
      have hfib_eq : ∀ d' ∈ A.filter (fun y => y ≠ d),
          {g ∈ Words m | g (Fin.last m) = d'} = {g ∈ S1 | g (Fin.last m) = d'} := by
        intro d' hd'
        have hne : d' ≠ d := (Finset.mem_filter.mp hd').2
        ext g
        simp only [S1, Finset.mem_filter]
        constructor
        · rintro ⟨hg, hlast⟩
          exact ⟨⟨hg, hlast.symm ▸ hne⟩, hlast⟩
        · rintro ⟨⟨hg, _⟩, hlast⟩
          exact ⟨hg, hlast⟩
      have hstep2 :
          (∑ d' ∈ A.filter (fun y => y ≠ d), ∑ g ∈ {g ∈ Words m | g (Fin.last m) = d'},
            x1 (d * b ^ (m + 1)) t * x1 (val m g) t) =
          ∑ g ∈ S1, x1 (d * b ^ (m + 1)) t * x1 (val m g) t := by
        calc
          _ = ∑ d' ∈ A.filter (fun y => y ≠ d), ∑ g ∈ {g ∈ S1 | g (Fin.last m) = d'},
                x1 (d * b ^ (m + 1)) t * x1 (val m g) t := by
            refine Finset.sum_congr rfl fun d' hd' => ?_
            rw [hfib_eq d' hd']
          _ = ∑ g ∈ S1, x1 (d * b ^ (m + 1)) t * x1 (val m g) t := by
            refine Finset.sum_fiberwise_of_maps_to (fun g hg => ?_) _
            obtain ⟨hgw, hgne⟩ := Finset.mem_filter.mp hg
            have hgb : g ∈ Box m := (Finset.mem_filter.mp hgw).1
            exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hgb (Fin.last m), hgne⟩
      rw [hstep2]
      let snocNat : (Fin (m + 1) → ℕ) → ℕ → (Fin (m + 2) → ℕ) := @Fin.snoc (m + 1) (fun _ => ℕ)
      have hinj : Set.InjOn (fun (g : Fin (m + 1) → ℕ) => snocNat g d) (S1 : Set (Fin (m + 1) → ℕ)) := by
        intro g1 _ g2 _ heq
        funext i
        have hi := congr_fun heq i.castSucc
        simpa only [snocNat, Fin.snoc_castSucc] using hi
      have himg : {f ∈ Words (m + 1) | f (Fin.last (m + 1)) = d} =
          S1.image (fun (g : Fin (m + 1) → ℕ) => snocNat g d) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_image, S1]
        constructor
        · rintro ⟨hfw, hflast⟩
          obtain ⟨hfb, hfadj⟩ := Finset.mem_filter.mp hfw
          let g : Fin (m + 1) → ℕ := fun i => f i.castSucc
          refine ⟨g, ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hfb i.castSucc
          · intro j
            have hj := hfadj j.castSucc
            have hsc : j.castSucc.succ = j.succ.castSucc := by ext; simp
            rw [hsc] at hj
            exact hj
          · have hj := hfadj (Fin.last m)
            have hsl : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
            rw [hsl, hflast] at hj
            exact hj
          · funext i
            dsimp only [snocNat]
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [hflast]
            · simp [g]
        · rintro ⟨g, ⟨hgw, hgne⟩, rfl⟩
          obtain ⟨hgb, hgadj⟩ := Finset.mem_filter.mp hgw
          dsimp only [snocNat]
          refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
          · refine Fintype.mem_piFinset.mpr fun i => ?_
            refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.snoc_last]
              exact hd
            · rw [Fin.snoc_castSucc]
              exact Fintype.mem_piFinset.mp hgb j
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · have hsl : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
              rw [Fin.snoc_castSucc, hsl, Fin.snoc_last]
              exact hgne
            · have hsc : i.castSucc.succ = i.succ.castSucc := by ext; simp
              rw [Fin.snoc_castSucc, hsc, Fin.snoc_castSucc]
              exact hgadj i
      rw [himg, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hval_snoc : val (m + 1) (snocNat g d) = d * b ^ (m + 1) + val m g := by
        dsimp only [val, snocNat]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
        exact add_comm _ _
      rw [hval_snoc, hx1_add]
  have hsum_words : ∀ (t : ℝ),
      (∑ d ∈ A, x2 b A k d t) = ∑ f ∈ Words k, x1 (val k f) t := by
    intro t
    have hs1 : (∑ d ∈ A, x2 b A k d t) =
        ∑ d ∈ A, ∑ f ∈ {f ∈ Words k | f (Fin.last k) = d}, x1 (val k f) t :=
      Finset.sum_congr rfl fun d hd => hrec k d hd t
    rw [hs1]
    refine Finset.sum_fiberwise_of_maps_to (fun f hf => ?_) _
    exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 (Fin.last k)
  have hpoint : ∀ (t : ℝ),
      (∑ d ∈ A, x2 b A k d t) * (starRingEnd ℂ : ℂ → ℂ) (∑ n ∈ E, x1 n t) =
      ∑ f ∈ Words k, ∑ n ∈ E, eZ ((val k f : ℤ) - (n : ℤ)) t := by
    intro t
    rw [hsum_words t, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact hx1_mul_conj (val k f) n t
  have hint_eq :
      (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ),
        (∑ d ∈ A, x2 b A k d t) * (starRingEnd ℂ : ℂ → ℂ) (∑ n ∈ E, x1 n t)) =
      (↑({f ∈ Words k | val k f ∈ E}.card) : ℂ) := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum (fun f _ =>
      (continuous_finsetSum E (fun n _ => heZ_cont ((val k f : ℤ) - (n : ℤ)))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (heZ_cont _).intervalIntegrable _ _)]
    simp_rw [hint_eZ]
    have hsub_zero : ∀ (u v : ℕ), ((u : ℤ) - (v : ℤ) = 0) ↔ u = v := by
      intro u v
      omega
    simp_rw [hsub_zero]
    have hinner : ∀ f : Fin (k + 1) → ℕ,
        (∑ n ∈ E, (if val k f = n then (1 : ℂ) else 0)) = if val k f ∈ E then (1 : ℂ) else 0 := by
      intro f
      exact Finset.sum_ite_eq E (val k f) (fun _ => (1 : ℂ))
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hint_eq, Complex.natCast_re]
  congr 1
  have hfilt : {f ∈ Words k | val k f ∈ E} =
      {f ∈ x15 | (∀ (j : Fin k), f j.castSucc ≠ f j.succ) ∧ val k f ∈ E} := by
    ext f
    simp [Words, Box, x15, and_assoc]
  exact congrArg Finset.card hfilt
