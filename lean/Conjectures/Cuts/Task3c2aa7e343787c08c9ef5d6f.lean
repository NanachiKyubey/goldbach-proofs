import Mathlib

open Finset

lemma digit_low (b d s k i : ℕ) (hb : 0 < b) (hk : 1 ≤ k) (hd : d < b)
    (hs : s < b ^ (k - 1)) (hi : i < k - 1) :
    ((d * b ^ (k - 1) + s) / b ^ i) % b = (s / b ^ i) % b := by
  have hb1 : 0 < b ^ i := pow_pos hb i
  have hBt : b ^ (k - 1) = b ^ (k - 1 - i) * b ^ i := by
    rw [← pow_add]; congr 1; omega
  have hdvd : b ∣ b ^ (k - 1 - i) := by
    obtain ⟨j, hj⟩ : ∃ j, k - 1 - i = j + 1 := ⟨k - 1 - i - 1, by omega⟩
    rw [hj, pow_succ]; exact dvd_mul_left b (b ^ j)
  set t : ℕ := b ^ (k - 1 - i) with ht
  set q : ℕ := s / b ^ i with hq
  set r : ℕ := s % b ^ i with hr
  have hsdec : s = q * b ^ i + r := by
    rw [hq, hr]; exact (Nat.div_add_mod' s (b ^ i)).symm
  have hlt : r < b ^ i := by rw [hr]; exact Nat.mod_lt _ hb1
  rw [hBt, hsdec]
  have h1 : d * (t * b ^ i) + (q * b ^ i + r) = (d * t + q) * b ^ i + r := by ring
  have h3 : ((d * t + q) * b ^ i + r) / b ^ i = d * t + q := by
    rw [Nat.mul_comm (d * t + q) (b ^ i), Nat.mul_add_div hb1, Nat.div_eq_of_lt hlt, Nat.add_zero]
  rw [h1, h3]
  have hdb : (d * t) % b = 0 := by
    have : b ∣ d * t := Dvd.dvd.mul_left hdvd d
    exact Nat.mod_eq_zero_of_dvd this
  rw [Nat.add_mod, hdb, Nat.zero_add, Nat.mod_mod]

lemma digit_top (b d s k : ℕ) (hb : 0 < b) (hk : 1 ≤ k) (hd : d < b)
    (hs : s < b ^ (k - 1)) :
    ((d * b ^ (k - 1) + s) / b ^ (k - 1)) % b = d := by
  have hb1 : 0 < b ^ (k - 1) := pow_pos hb _
  rw [Nat.mul_comm d (b ^ (k - 1)), Nat.mul_add_div hb1, Nat.div_eq_of_lt hs, Nat.add_zero]
  exact Nat.mod_eq_of_lt hd

lemma mem_half (b d s k : ℕ) (D : Finset ℕ)
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hdD : d ∈ D) (hd2 : b ≤ 2 * d) (hdlt : d < b)
    (hs : s < b ^ (k - 1))
    (hD : ∀ i < k - 1, (s / b ^ i) % b ∈ D)
    (hadj : ∀ i, i + 1 < k - 1 → (s / b ^ i) % b ≠ (s / b ^ (i + 1)) % b)
    (htop : ∀ j, k - 1 = j + 1 → (s / b ^ j) % b ≠ d) :
    b ^ k / 2 ≤ d * b ^ (k - 1) + s ∧ d * b ^ (k - 1) + s < b ^ k ∧
      (∀ i < k, ((d * b ^ (k - 1) + s) / b ^ i) % b ∈ D) ∧
      (∀ i, i + 1 < k → ((d * b ^ (k - 1) + s) / b ^ i) % b ≠
        ((d * b ^ (k - 1) + s) / b ^ (i + 1)) % b) := by
  have hb0 : 0 < b := by omega
  set B : ℕ := b ^ (k - 1) with hB
  have hBpos : 0 < B := pow_pos hb0 _
  have hbB : b * B = b ^ k := by
    rw [hB, ← pow_succ']
    congr 1
    omega
  have hs1 : s + 1 ≤ B := by omega
  have hn_upper : d * B + s < b ^ k := by
    rw [← hbB]
    have h1 : d * B + s + 1 = d * B + (s + 1) := by ring
    have h2 : d * B + (s + 1) ≤ d * B + B := Nat.add_le_add_left hs1 _
    have h3 : d * B + B = (d + 1) * B := by ring
    have h4 : (d + 1) * B ≤ b * B := Nat.mul_le_mul_right _ (by omega)
    omega
  have hn_lower : b ^ k / 2 ≤ d * B + s := by
    rw [← hbB]
    have h1 : b * B ≤ 2 * (d * B) := by nlinarith [hBpos]
    have h2 : b * B / 2 ≤ d * B := by omega
    omega
  refine ⟨by rw [hB]; exact hn_lower, by rw [hB]; exact hn_upper, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i (k - 1) with hlt | hge
    · rw [hB, digit_low b d s k i hb0 hk hdlt hs hlt]
      exact hD i hlt
    · have hik : i = k - 1 := by omega
      subst hik
      rw [hB, digit_top b d s k hb0 hk hdlt hs]
      exact hdD
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) (k - 1) with hlt | hge
    · rw [hB, digit_low b d s k i hb0 hk hdlt hs (by omega),
        digit_low b d s k (i + 1) hb0 hk hdlt hs hlt]
      exact hadj i hlt
    · have hik : i + 1 = k - 1 := by omega
      have hik2 : i = k - 2 := by omega
      subst hik2
      rw [hik, digit_low b d s k (k - 2) hb0 hk hdlt hs (by omega),
        digit_top b d s k hb0 hk hdlt hs]
      exact htop (k - 2) (by omega)


lemma digit_mod (b s m i : ℕ) (hb : 0 < b) (hi : i < m) :
    (s / b ^ i) % b = ((s % b ^ m) / b ^ i) % b := by
  have hb1 : 0 < b ^ i := pow_pos hb i
  have hbm : 0 < b ^ m := pow_pos hb m
  set q : ℕ := s / b ^ m with hq
  set r : ℕ := s % b ^ m with hr
  have hs : s = q * b ^ m + r := by
    rw [hq, hr]; exact (Nat.div_add_mod' s (b ^ m)).symm
  have hrlt : r < b ^ m := by rw [hr]; exact Nat.mod_lt _ hbm
  have hBt : b ^ m = b ^ (m - i) * b ^ i := by
    rw [← pow_add]; congr 1; omega
  have hrdec : r = r / b ^ i * b ^ i + r % b ^ i := (Nat.div_add_mod' r (b ^ i)).symm
  have h3 : q * (b ^ (m - i) * b ^ i) + r
      = q * (b ^ (m - i) * b ^ i) + (r / b ^ i * b ^ i + r % b ^ i) := by
    conv_lhs => rw [hrdec]
  have hs2 : s = (q * b ^ (m - i) + r / b ^ i) * b ^ i + r % b ^ i := by
    calc s = q * b ^ m + r := hs
      _ = q * (b ^ (m - i) * b ^ i) + r := by rw [hBt]
      _ = q * (b ^ (m - i) * b ^ i) + (r / b ^ i * b ^ i + r % b ^ i) := h3
      _ = (q * b ^ (m - i) + r / b ^ i) * b ^ i + r % b ^ i := by ring
  have hL : (s / b ^ i) = q * b ^ (m - i) + r / b ^ i := by
    rw [hs2, Nat.mul_comm (q * b ^ (m - i) + r / b ^ i) (b ^ i), Nat.mul_add_div hb1,
      Nat.div_eq_of_lt (Nat.mod_lt _ hb1), Nat.add_zero]
  have hR : ((s % b ^ m) / b ^ i) = r / b ^ i := by rw [hr]
  rw [hL, hR]
  have hdb : (q * b ^ (m - i)) % b = 0 := by
    have hdvd : b ∣ b ^ (m - i) := by
      obtain ⟨j, hj⟩ : ∃ j, m - i = j + 1 := ⟨m - i - 1, by omega⟩
      rw [hj, pow_succ]; exact dvd_mul_left b (b ^ j)
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd q)
  rw [Nat.add_mod, hdb, Nat.zero_add, Nat.mod_mod]

lemma mem_full (b f s m : ℕ) (D : Finset ℕ)
    (hb : 2 ≤ b) (hfD : f ∈ D) (hflt : f < b)
    (hs : s < b ^ m)
    (hD : ∀ i < m, (s / b ^ i) % b ∈ D)
    (hadj : ∀ i, i + 1 < m → (s / b ^ i) % b ≠ (s / b ^ (i + 1)) % b)
    (htop : ∀ j, m = j + 1 → (s / b ^ j) % b ≠ f) :
    f * b ^ m + s < b ^ (m + 1) ∧
      (∀ i < m + 1, ((f * b ^ m + s) / b ^ i) % b ∈ D) ∧
      (∀ i, i + 1 < m + 1 → ((f * b ^ m + s) / b ^ i) % b ≠
        ((f * b ^ m + s) / b ^ (i + 1)) % b) ∧
      ((f * b ^ m + s) / b ^ m) % b = f := by
  have hb0 : 0 < b := by omega
  have hup : f * b ^ m + s < b ^ (m + 1) := by
    have hs1 : s + 1 ≤ b ^ m := by omega
    have h1 : f * b ^ m + s + 1 = f * b ^ m + (s + 1) := by ring
    have h2 : f * b ^ m + (s + 1) ≤ f * b ^ m + b ^ m := Nat.add_le_add_left hs1 _
    have h3 : f * b ^ m + b ^ m = (f + 1) * b ^ m := by ring
    have h4 : (f + 1) * b ^ m ≤ b * b ^ m := Nat.mul_le_mul_right _ (by omega)
    have h5 : b * b ^ m = b ^ (m + 1) := by rw [pow_succ']
    omega
  refine ⟨hup, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i m with hlt | hge
    · have h := digit_low b f s (m + 1) i hb0 (by omega) hflt hs (by omega)
      simp only [Nat.add_sub_cancel] at h
      rw [h]; exact hD i hlt
    · have him : i = m := by omega
      rw [him]
      have h := digit_top b f s (m + 1) hb0 (by omega) hflt hs
      simp only [Nat.add_sub_cancel] at h
      rw [h]; exact hfD
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) m with hlt | hge
    · have h1 := digit_low b f s (m + 1) i hb0 (by omega) hflt hs (by omega)
      have h2 := digit_low b f s (m + 1) (i + 1) hb0 (by omega) hflt hs (by omega)
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [h1, h2]; exact hadj i hlt
    · have him : i + 1 = m := by omega
      have him2 : i = m - 1 := by omega
      have h1 := digit_low b f s (m + 1) i hb0 (by omega) hflt hs (by omega)
      have h2 := digit_top b f s (m + 1) hb0 (by omega) hflt hs
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [him, h1, h2]
      rw [him2]
      exact htop (m - 1) (by omega)
  · have h := digit_top b f s (m + 1) hb0 (by omega) hflt hs
    simp only [Nat.add_sub_cancel] at h
    exact h

noncomputable def Wset (b : ℕ) (D : Finset ℕ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (b ^ m)).filter (fun s => (∀ i < m, (s / b ^ i) % b ∈ D) ∧
    ∀ i, i + 1 < m → (s / b ^ i) % b ≠ (s / b ^ (i + 1)) % b)

lemma mod_mem_Wset (b : ℕ) (D : Finset ℕ) (m : ℕ) (s : ℕ) (hb : 0 < b)
    (hs : s ∈ Wset b D (m + 1)) : s % b ^ m ∈ Wset b D m := by
  classical
  obtain ⟨hlt, hD, hadj⟩ := Finset.mem_filter.mp hs
  have hbm : 0 < b ^ m := pow_pos hb m
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hbm), ?_, ?_⟩
  · intro i hi
    rw [← digit_mod b s m i hb hi]
    exact hD i (by omega)
  · intro i hi
    rw [← digit_mod b s m i hb (by omega), ← digit_mod b s m (i + 1) hb (by omega)]
    exact hadj i (by omega)

lemma top_ne_of_mem (b : ℕ) (D : Finset ℕ) (m : ℕ) (s f : ℕ)
    (hb : 0 < b) (hm : 1 ≤ m) (hs : s ∈ Wset b D (m + 1))
    (htop : (s / b ^ m) % b = f) :
    ((s % b ^ m) / b ^ (m - 1)) % b ≠ f := by
  classical
  obtain ⟨hlt, hD, hadj⟩ := Finset.mem_filter.mp hs
  have h1 : ((s % b ^ m) / b ^ (m - 1)) % b = (s / b ^ (m - 1)) % b :=
    (digit_mod b s m (m - 1) hb (by omega)).symm
  rw [h1]
  have h2 := hadj (m - 1) (by omega)
  rw [show m - 1 + 1 = m from by omega] at h2
  rw [htop] at h2
  exact h2

lemma inj_on_mod (b : ℕ) (D : Finset ℕ) (m : ℕ) (f : ℕ) (hb : 2 ≤ b)
    {s1 s2 : ℕ} (h1 : s1 ∈ Wset b D (m + 1)) (h2 : s2 ∈ Wset b D (m + 1))
    (ht1 : (s1 / b ^ m) % b = f) (ht2 : (s2 / b ^ m) % b = f)
    (heq : s1 % b ^ m = s2 % b ^ m) : s1 = s2 := by
  classical
  have hb0 : 0 < b := by omega
  have hlt1 : s1 < b ^ (m + 1) := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
  have hlt2 : s2 < b ^ (m + 1) := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
  have hq1 : s1 / b ^ m < b := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 m)]
    rw [pow_succ'] at hlt1
    exact hlt1
  have hq2 : s2 / b ^ m < b := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 m)]
    rw [pow_succ'] at hlt2
    exact hlt2
  have e1 : s1 = f * b ^ m + s1 % b ^ m := by
    have hq : (s1 / b ^ m) % b = s1 / b ^ m := Nat.mod_eq_of_lt hq1
    calc s1 = s1 / b ^ m * b ^ m + s1 % b ^ m := (Nat.div_add_mod' s1 (b ^ m)).symm
      _ = ((s1 / b ^ m) % b) * b ^ m + s1 % b ^ m := by rw [hq]
      _ = f * b ^ m + s1 % b ^ m := by rw [ht1]
  have e2 : s2 = f * b ^ m + s2 % b ^ m := by
    have hq : (s2 / b ^ m) % b = s2 / b ^ m := Nat.mod_eq_of_lt hq2
    calc s2 = s2 / b ^ m * b ^ m + s2 % b ^ m := (Nat.div_add_mod' s2 (b ^ m)).symm
      _ = ((s2 / b ^ m) % b) * b ^ m + s2 % b ^ m := by rw [hq]
      _ = f * b ^ m + s2 % b ^ m := by rw [ht2]
  rw [e1, e2, heq]

lemma add_mem_top (b : ℕ) (D : Finset ℕ) (m : ℕ) (f : ℕ)
    (hb : 2 ≤ b) (hfD : f ∈ D) (hflt : f < b) (hm : 1 ≤ m)
    {s : ℕ} (hs : s ∈ Wset b D m) (htop : (s / b ^ (m - 1)) % b ≠ f) :
    f * b ^ m + s ∈ (Wset b D (m + 1)).filter (fun t => (t / b ^ m) % b = f) := by
  classical
  obtain ⟨hlt, hD, hadj⟩ := Finset.mem_filter.mp hs
  have htop' : ∀ j, m = j + 1 → (s / b ^ j) % b ≠ f := by
    intro j hj
    have : j = m - 1 := by omega
    rw [this]
    exact htop
  obtain ⟨hup, hdig, hadj2, htopf⟩ := mem_full b f s m D hb hfD hflt (Finset.mem_range.mp hlt) hD hadj htop'
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hup, hdig, hadj2⟩, htopf⟩

lemma card_top (b : ℕ) (D : Finset ℕ) (m : ℕ) (f : ℕ)
    (hb : 2 ≤ b) (hfD : f ∈ D) (hflt : f < b) (hm : 1 ≤ m) :
    ((Wset b D (m + 1)).filter (fun s => (s / b ^ m) % b = f)).card
      = ((Wset b D m).filter (fun s => (s / b ^ (m - 1)) % b ≠ f)).card := by
  classical
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun s => s % b ^ m) ?_ ?_
    · intro s hs
      obtain ⟨hWs, htop⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr
        ⟨mod_mem_Wset b D m s (by omega) hWs,
          top_ne_of_mem b D m s f (by omega) hm hWs htop⟩
    · intro s1 hs1 s2 hs2 heq
      obtain ⟨hWs1, ht1⟩ := Finset.mem_filter.mp hs1
      obtain ⟨hWs2, ht2⟩ := Finset.mem_filter.mp hs2
      exact inj_on_mod b D m f hb hWs1 hWs2 ht1 ht2 heq
  · refine Finset.card_le_card_of_injOn (fun s => f * b ^ m + s) ?_ ?_
    · intro s hs
      obtain ⟨hWs, htop⟩ := Finset.mem_filter.mp hs
      exact add_mem_top b D m f hb hfD hflt hm hWs htop
    · intro s1 _ s2 _ heq
      exact Nat.add_left_cancel heq

lemma mem_Wset {b m : ℕ} {D : Finset ℕ} {s : ℕ} :
    s ∈ Wset b D m ↔ s < b ^ m ∧ (∀ i < m, (s / b ^ i) % b ∈ D) ∧
      ∀ i, i + 1 < m → (s / b ^ i) % b ≠ (s / b ^ (i + 1)) % b := by
  classical
  simp only [Wset, Finset.mem_filter, Finset.mem_range, and_assoc]

noncomputable def Bset (b : ℕ) (D : Finset ℕ) (m : ℕ) (e : ℕ) : Finset ℕ := by
  classical
  exact (Wset b D m).filter (fun s => (s / b ^ (m - 1)) % b ≠ e)

lemma Bset_one (b : ℕ) (D : Finset ℕ) (hsub : D ⊆ Finset.range b) (e : ℕ) :
    Bset b D 1 e = D.erase e := by
  classical
  ext s
  simp only [Bset, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hW, hne⟩
    obtain ⟨hlt, hD, -⟩ := mem_Wset.mp hW
    have hlt' : s < b := by simpa using hlt
    have h0 : s / b ^ 0 % b ∈ D := hD 0 (by omega)
    have hs : s / b ^ 0 % b = s := by simp [Nat.mod_eq_of_lt hlt']
    rw [hs] at h0
    have hne' : s ≠ e := by
      intro h; exact hne (by rw [hs, h])
    exact ⟨hne', h0⟩
  · rintro ⟨hne, hsD⟩
    have hlt : s < b := Finset.mem_range.mp (hsub hsD)
    refine ⟨mem_Wset.mpr ⟨by simpa using hlt, ?_, by intro i hi; omega⟩, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [Nat.mod_eq_of_lt hlt] using hsD
    · have hs : s / b ^ 0 % b = s := by simp [Nat.mod_eq_of_lt hlt]
      rw [hs]; exact hne

lemma card_Bset (b : ℕ) (D : Finset ℕ) (hb : 2 ≤ b) (hsub : D ⊆ Finset.range b) :
    ∀ m : ℕ, 1 ≤ m → ∀ e ∈ D, (Bset b D m e).card = (D.card - 1) ^ m := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ n ih =>
    intro _ e he
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [Bset_one b D hsub e, Finset.card_erase_of_mem he]
      norm_num
    · have hpart : Bset b D (n + 1) e
          = (D.erase e).biUnion
              (fun f => (Wset b D (n + 1)).filter (fun s => (s / b ^ n) % b = f)) := by
        classical
        ext s
        simp only [Bset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase]
        constructor
        · rintro ⟨hW, hne⟩
          obtain ⟨hlt, hD, -⟩ := mem_Wset.mp hW
          exact ⟨s / b ^ n % b, ⟨hne, hD n (by omega)⟩, hW, rfl⟩
        · rintro ⟨f, hfmem, hW, htop⟩
          have hfe : f ≠ e := hfmem.1
          refine ⟨hW, ?_⟩
          rw [show n + 1 - 1 = n from by omega, htop]
          exact hfe
      have hdisj : ∀ f ∈ D.erase e, ∀ g ∈ D.erase e, f ≠ g →
          Disjoint ((Wset b D (n + 1)).filter (fun s => (s / b ^ n) % b = f))
            ((Wset b D (n + 1)).filter (fun s => (s / b ^ n) % b = g)) := by
        intro f _ g _ hfg
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        exact hfg (by rw [← (Finset.mem_filter.mp hs1).2, ← (Finset.mem_filter.mp hs2).2])
      rw [hpart, Finset.card_biUnion hdisj]
      have hterm : ∀ f ∈ D.erase e,
          ((Wset b D (n + 1)).filter (fun s => (s / b ^ n) % b = f)).card = (D.card - 1) ^ n := by
        intro f hf
        have hfD : f ∈ D := (Finset.mem_erase.mp hf).2
        have hflt : f < b := Finset.mem_range.mp (hsub hfD)
        rw [card_top b D n f hb hfD hflt hn]
        exact ih hn f hfD
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem he,
        smul_eq_mul, pow_succ, Nat.mul_comm]

noncomputable def Hset (b : ℕ) (D : Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (b ^ k / 2) (b ^ k)).filter (fun n =>
    (∀ i < k, (n / b ^ i) % b ∈ D) ∧ ∀ i, i + 1 < k → (n / b ^ i) % b ≠ (n / b ^ (i + 1)) % b)

lemma Wset_one (b : ℕ) (D : Finset ℕ) (hsub : D ⊆ Finset.range b) :
    Wset b D 1 = D := by
  classical
  ext s
  rw [mem_Wset]
  constructor
  · rintro ⟨hlt, hD, -⟩
    have hlt' : s < b := by simpa using hlt
    have h0 : s / b ^ 0 % b ∈ D := hD 0 (by omega)
    simpa [Nat.mod_eq_of_lt hlt'] using h0
  · intro hs
    have hlt : s < b := Finset.mem_range.mp (hsub hs)
    refine ⟨by simpa using hlt, ?_, by intro i hi; omega⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [Nat.mod_eq_of_lt hlt] using hs

lemma card_Wset (b : ℕ) (D : Finset ℕ) (hb : 2 ≤ b) (hsub : D ⊆ Finset.range b) :
    ∀ k : ℕ, 1 ≤ k → (Wset b D k).card = D.card * (D.card - 1) ^ (k - 1) := by
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with h1 | h2
  · -- k = 1
    subst h1
    rw [Wset_one b D hsub]
    norm_num
  · -- k ≥ 2
    have hpart : Wset b D k
        = D.biUnion (fun f => (Wset b D k).filter (fun s => (s / b ^ (k - 1)) % b = f)) := by
      classical
      ext s
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro hW
        obtain ⟨hlt, hD, -⟩ := mem_Wset.mp hW
        exact ⟨s / b ^ (k - 1) % b, hD (k - 1) (by omega), hW, rfl⟩
      · rintro ⟨f, -, hW, -⟩
        exact hW
    have hdisj : ∀ f ∈ D, ∀ g ∈ D, f ≠ g →
        Disjoint ((Wset b D k).filter (fun s => (s / b ^ (k - 1)) % b = f))
          ((Wset b D k).filter (fun s => (s / b ^ (k - 1)) % b = g)) := by
      intro f _ g _ hfg
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      exact hfg (by rw [← (Finset.mem_filter.mp hs1).2, ← (Finset.mem_filter.mp hs2).2])
    rw [hpart, Finset.card_biUnion hdisj]
    have hterm : ∀ f ∈ D,
        ((Wset b D k).filter (fun s => (s / b ^ (k - 1)) % b = f)).card = (D.card - 1) ^ (k - 1) := by
      intro f hf
      have hflt : f < b := Finset.mem_range.mp (hsub hf)
      have h := card_top b D (k - 1) f hb hf hflt (by omega)
      rw [show k - 1 + 1 = k from by omega] at h
      rw [h]
      exact card_Bset b D hb hsub (k - 1) (by omega) f hf
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]


lemma Wset_eq (b : ℕ) (D : Finset ℕ) (m : ℕ) :
    Wset b D m = (Finset.range (b ^ m)).filter (fun s =>
      (∀ i < m, (s / b ^ i) % b ∈ D) ∧
        ∀ i < m, i + 1 < m → (s / b ^ i) % b ≠ (s / b ^ (i + 1)) % b) := by
  classical
  ext s
  simp only [Wset, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, hD, hadj⟩
    exact ⟨h, hD, fun i _ hi1 => hadj i hi1⟩
  · rintro ⟨h, hD, hadj⟩
    exact ⟨h, hD, fun i hi1 => hadj i (by omega) hi1⟩

lemma Hset_eq (b : ℕ) (D : Finset ℕ) (m : ℕ) :
    Hset b D m = (Finset.Ico (b ^ m / 2) (b ^ m)).filter (fun s =>
      (∀ i < m, (s / b ^ i) % b ∈ D) ∧
        ∀ i < m, i + 1 < m → (s / b ^ i) % b ≠ (s / b ^ (i + 1)) % b) := by
  classical
  ext s
  simp only [Hset, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨h, hD, hadj⟩
    exact ⟨h, hD, fun i _ hi1 => hadj i hi1⟩
  · rintro ⟨h, hD, hadj⟩
    exact ⟨h, hD, fun i hi1 => hadj i (by omega) hi1⟩

theorem counting (b : ℕ) (D : Finset ℕ) (hb : 2 ≤ b) (hsub : D ⊆ Finset.range b)
    (hc2 : 2 ≤ D.card) (hd : ∃ d ∈ D, b ≤ 2 * d) :
    ∀ k : ℕ, (1 : ℝ) + (Wset b D k).card ≤ (2 * (D.card : ℝ)) * (1 + (Hset b D k).card) := by
  classical
  obtain ⟨ds, hdsD, hds2⟩ := hd
  have hdslt : ds < b := Finset.mem_range.mp (hsub hdsD)
  have hD2 : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hc2
  intro k
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have hW0 : (Wset b D 0).card = 1 := by
      rw [Wset]
      simp
    have hH0 : (Hset b D 0).card = 1 := by
      rw [Hset]
      simp
    rw [hW0, hH0]
    nlinarith [hD2]
  · rcases Nat.eq_or_lt_of_le hkpos with hk1 | hk2
    · subst hk1
      have hW1 : (Wset b D 1).card = D.card := by rw [Wset_one b D hsub]
      have hpos : (0 : ℝ) ≤ (Hset b D 1).card := by positivity
      have hD1 : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ D.card)
      rw [hW1]
      push_cast
      nlinarith [hD2, hpos]
    · -- k ≥ 2
      have hinj : (Bset b D (k - 1) ds).card ≤ (Hset b D k).card := by
        refine Finset.card_le_card_of_injOn (fun s => ds * b ^ (k - 1) + s) ?_ ?_
        · intro s hs
          obtain ⟨hWs, htop⟩ := Finset.mem_filter.mp hs
          have hsd := mem_Wset.mp hWs
          obtain ⟨hlt, hD, hadj⟩ := hsd
          have htop' : ∀ j, k - 1 = j + 1 → (s / b ^ j) % b ≠ ds := by
            intro j hj
            have hj' : j = (k - 1) - 1 := by omega
            rw [hj']
            exact htop
          obtain ⟨hlo, hup, hdig, hadj'⟩ :=
            mem_half b ds s k D hb (by omega) hdsD hds2 hdslt hlt hD hadj htop'
          rw [Hset]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨hlo, hup⟩, hdig, hadj'⟩
        · intro s1 _ s2 _ heq
          exact Nat.add_left_cancel heq
      have hB : (Bset b D (k - 1) ds).card = (D.card - 1) ^ (k - 1) :=
        card_Bset b D hb hsub (k - 1) (by omega) ds hdsD
      have hWk : (Wset b D k).card = D.card * (D.card - 1) ^ (k - 1) :=
        card_Wset b D hb hsub k (by omega)
      have hcastB : ((Bset b D (k - 1) ds).card : ℝ) ≤ ((Hset b D k).card : ℝ) := by
        exact_mod_cast hinj
      rw [hB] at hcastB
      have hcc : ((D.card - 1 : ℕ) : ℝ) = (D.card : ℝ) - 1 := by
        have h1 : 1 ≤ D.card := by omega
        push_cast [h1]
        ring
      have hcastB' : (((D.card : ℝ) - 1) ^ (k - 1)) ≤ ((Hset b D k).card : ℝ) := by
        have h2 : (((D.card - 1 : ℕ) : ℝ)) = (D.card : ℝ) - 1 := hcc
        calc (((D.card : ℝ) - 1) ^ (k - 1)) = (((D.card - 1 : ℕ) : ℝ) ^ (k - 1)) := by rw [h2]
          _ = ((↑((D.card - 1) ^ (k - 1))) : ℝ) := by rw [Nat.cast_pow]
          _ ≤ ((Hset b D k).card : ℝ) := hcastB
      have hbase : (0 : ℝ) ≤ (D.card : ℝ) - 1 := by linarith
      have hpow : (0 : ℝ) ≤ ((D.card : ℝ) - 1) ^ (k - 1) := pow_nonneg hbase _
      rw [hWk]
      push_cast
      rw [hcc]
      nlinarith [hD2, hcastB', hpow]

theorem Conjectures.Cuts.Task3c2aa7e343787c08c9ef5d6f : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 ≤ (2 : ℕ) * x7) → ∀ (x8 : ℕ), (1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card ≤ (2 : ℝ) * ↑x3.card * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card)) := by
  classical
  intro x1 hx1 x3 hx3 hc2 hc3 hd x8
  rw [← Wset_eq, ← Hset_eq]
  exact counting x1 x3 hx1 hx3 hc2 hd x8
