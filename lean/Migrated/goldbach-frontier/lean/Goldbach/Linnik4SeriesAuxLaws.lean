import Goldbach.Linnik4SeriesAuxBasic
import Goldbach.LinnikSeriesAuxOrbit

/-!
# 4T · parity-pattern counts as iterated sums, and the limit laws (plan §2.7, items 4, 5)

* `TS L ks g x`: the iterated sum over one exponent per kind of `ks`, `j < L k`, of
  `g (x + Σ dZ k j)`; `patCount N m v` is `TS (lenK ℓ) (kinds m) (v ∘ toNat) N`
  (`patCount_eq`): even exponents `ν = 2 (j + 1)`, odd ones `ν = 2 j + 1`.
* The class of the target mod 3 is constant along a pattern (`TS_mod3`).
* Divisibility of the target by `d` is counted by `cntG` (`TS_ind`).
* The hybrid estimate: with a period `o` of `4` mod `d`, the actual law and the limit law
  differ by at most `k o / L` (`pG_hybrid`, after `LkG.prob_orbit`).
* The largest atom: at most `1 / ord₄ + 1 / L ≤ K̄(o_d) / o_d + 1 / L` (`pG_atom`, `inv_ord4_le`).
-/

namespace Goldbach.Lk4T

open Finset Goldbach.Linnik Goldbach.Linnik4

noncomputable section

/-! ### Kinds of exponents -/

/-- Number of exponents of kind `k` in `[1, l]`: `⌊l/2⌋` even, `⌈l/2⌉` odd ones. -/
def lenK (l k : ℕ) : ℕ := if k % 2 = 0 then l / 2 else (l + 1) / 2

/-- The signed power contributed to the target by the `j`-th exponent of kind `k`. -/
def dZ (k j : ℕ) : ℤ :=
  if k = 0 then -(4 ^ (j + 1)) else if k = 1 then -(2 * 4 ^ j) else
  if k = 2 then 4 ^ (j + 1) else 2 * 4 ^ j

/-- Its class mod 3. -/
def cl (k : ℕ) : ℤ := if k = 0 then -1 else if k = 1 then -2 else if k = 2 then 1 else 2

/-- Total class shift of a list of kinds. -/
def sh : List ℕ → ℤ
  | [] => 0
  | k :: ks => cl k + sh ks

/-- The kinds of a monomial: `a` even subtracted, `b` odd subtracted, `c` even added, `d` odd added. -/
def kinds (m : Mono) : List ℕ :=
  List.replicate m.a 0 ++ List.replicate m.b 1 ++ List.replicate m.c 2 ++ List.replicate m.d 3

lemma kinds_length (m : Mono) : (kinds m).length = m.deg := by
  simp [kinds, Mono.deg]; omega

lemma posN_cast {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (posN d k j : ZMod d) = -((dZ k j : ℤ) : ZMod d) := by
  unfold posN dZ
  split_ifs
  · rw [ZMod.natCast_mod]; push_cast; ring
  · rw [ZMod.natCast_mod]; push_cast; ring
  · rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hd).le, ZMod.natCast_self, ZMod.natCast_mod]
    push_cast; ring
  · rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hd).le, ZMod.natCast_self, ZMod.natCast_mod]
    push_cast; ring

lemma dZ_abs {l k j : ℕ} (hj : j < lenK l k) : |dZ k j| ≤ 2 ^ l := by
  have h4 : ∀ n : ℕ, (4 : ℤ) ^ n = 2 ^ (2 * n) := fun n => by rw [pow_mul]; norm_num
  have hle : ∀ e : ℕ, e ≤ l → (2 : ℤ) ^ e ≤ 2 ^ l := fun e he =>
    pow_le_pow_right₀ (by norm_num) he
  unfold lenK at hj
  unfold dZ
  split_ifs with h0 h1 h2 <;> subst_vars
  · rw [abs_neg, abs_of_pos (by positivity), h4]; exact hle _ (by simp at hj; omega)
  · rw [abs_neg, abs_of_pos (by positivity), h4, ← pow_succ']
    exact hle _ (by simp at hj; omega)
  · rw [abs_of_pos (by positivity), h4]; exact hle _ (by simp at hj; omega)
  · rw [abs_of_pos (by positivity), h4, ← pow_succ']
    exact hle _ (by split_ifs at hj <;> omega)

lemma dZ_mod3 (k j : ℕ) : dZ k j % 3 = cl k % 3 := by
  have h4 : ∀ n : ℕ, (4 : ℤ) ^ n ≡ 1 [ZMOD 3] := fun n => by
    simpa using (show (4 : ℤ) ≡ 1 [ZMOD 3] by decide).pow n
  unfold dZ cl
  split_ifs
  · exact (h4 (j + 1)).neg
  · exact ((h4 j).mul_left 2).neg
  · exact h4 (j + 1)
  · exact (h4 j).mul_left 2

lemma dZ_cast_period {d o : ℕ} (h4 : (4 : ZMod d) ^ o = 1) (k j : ℕ) :
    ((dZ k (j + o) : ℤ) : ZMod d) = ((dZ k j : ℤ) : ZMod d) := by
  unfold dZ
  split_ifs <;> push_cast <;>
    simp only [show j + o + 1 = (j + 1) + o by ring, pow_add, h4, mul_one]

lemma posN_period {d o : ℕ} (hd : 0 < d) (h4 : (4 : ZMod d) ^ o = 1) (k j : ℕ) :
    (posN d k (j + o) : ZMod d) = posN d k j := by
  rw [posN_cast hd, posN_cast hd, dZ_cast_period h4]

/-! ### Iterated sums over patterns -/

/-- `Σ_{j_i < L k_i} g (x + Σ_i dZ k_i j_i)`. -/
def TS (L : ℕ → ℕ) : List ℕ → (ℤ → ℝ) → ℤ → ℝ
  | [], g, x => g x
  | k :: ks, g, x => ∑ j ∈ range (L k), TS L ks g (x + dZ k j)

lemma TS_append (L : ℕ → ℕ) (ks₂ : List ℕ) (g : ℤ → ℝ) :
    ∀ (ks₁ : List ℕ) (x : ℤ), TS L (ks₁ ++ ks₂) g x = TS L ks₁ (TS L ks₂ g) x
  | [], x => rfl
  | k :: ks₁, x => by
    simp only [List.cons_append, TS]
    exact sum_congr rfl fun j _ => TS_append L ks₂ g ks₁ _

lemma TS_add (L : ℕ → ℕ) (g₁ g₂ : ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun y => g₁ y + g₂ y) x = TS L ks g₁ x + TS L ks g₂ x
  | [], x => rfl
  | k :: ks, x => by
    simp only [TS]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => TS_add L g₁ g₂ ks _

lemma TS_smul (L : ℕ → ℕ) (c : ℝ) (g : ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun y => c * g y) x = c * TS L ks g x
  | [], x => rfl
  | k :: ks, x => by
    simp only [TS]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => TS_smul L c g ks _

lemma TS_sum {ι : Type*} (L : ℕ → ℕ) (s : Finset ι) (G : ι → ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun y => ∑ i ∈ s, G i y) x = ∑ i ∈ s, TS L ks (G i) x
  | [], x => rfl
  | k :: ks, x => by
    simp only [TS]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => TS_sum L s G ks _

lemma TS_const (L : ℕ → ℕ) (c : ℝ) :
    ∀ (ks : List ℕ) (x : ℤ), TS L ks (fun _ => c) x = c * ((ks.map L).prod : ℕ)
  | [], x => by simp [TS]
  | k :: ks, x => by
    simp only [TS, List.map_cons, List.prod_cons]
    rw [sum_congr rfl fun j _ => TS_const L c ks _, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring

/-- Comparison on the window of all reachable targets. -/
lemma TS_mono (L : ℕ → ℕ) {D : ℤ} (hδ : ∀ k j, j < L k → |dZ k j| ≤ D) :
    ∀ (ks : List ℕ) (g₁ g₂ : ℤ → ℝ) (x : ℤ),
      (∀ y, |y - x| ≤ ks.length * D → g₁ y ≤ g₂ y) → TS L ks g₁ x ≤ TS L ks g₂ x
  | [], g₁, g₂, x, h => h x (by simp)
  | k :: ks, g₁, g₂, x, h => by
    simp only [TS]
    refine sum_le_sum fun j hj => TS_mono L hδ ks g₁ g₂ _ fun y hy => h y ?_
    have h1 := hδ k j (mem_range.mp hj)
    have h2 : |y - x| ≤ |y - (x + dZ k j)| + |dZ k j| := by
      calc |y - x| = |(y - (x + dZ k j)) + dZ k j| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    simp only [List.length_cons]
    push_cast
    linarith

lemma TS_congr (L : ℕ → ℕ) {D : ℤ} (hδ : ∀ k j, j < L k → |dZ k j| ≤ D) (ks : List ℕ)
    (g₁ g₂ : ℤ → ℝ) (x : ℤ) (h : ∀ y, |y - x| ≤ ks.length * D → g₁ y = g₂ y) :
    TS L ks g₁ x = TS L ks g₂ x :=
  le_antisymm (TS_mono L hδ ks g₁ g₂ x fun y hy => (h y hy).le)
    (TS_mono L hδ ks g₂ g₁ x fun y hy => (h y hy).ge)

/-- A factor depending only on the class mod 3 of the target is constant along the pattern. -/
lemma TS_mod3 (L : ℕ → ℕ) (φ : ℤ → ℝ) (g : ℤ → ℝ) :
    ∀ (ks : List ℕ) (x : ℤ),
      TS L ks (fun y => φ (y % 3) * g y) x = φ ((x + sh ks) % 3) * TS L ks g x
  | [], x => by simp [TS, sh]
  | k :: ks, x => by
    simp only [TS, sh]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [TS_mod3 L φ g ks]
    congr 2
    have := dZ_mod3 k j
    omega

/-- Divisibility of the target by `d` is counted by `cntG`. -/
lemma TS_ind {d : ℕ} (hd : 0 < d) (L : ℕ → ℕ) :
    ∀ (ks : List ℕ) (x : ℤ),
      TS L ks (fun y => if ((y : ZMod d) = 0) then 1 else 0) x = (cntG L d ks (x : ZMod d) : ℝ)
  | [], x => by simp only [TS, cntG]; split_ifs <;> simp
  | k :: ks, x => by
    simp only [TS, cntG]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [TS_ind hd L ks]
    congr 2
    rw [posN_cast hd]
    push_cast
    ring

/-! ### Pattern counts as iterated sums -/

lemma powS_cons {n : ℕ} {s : Finset ℕ} (a : s) (t : Fin n → s) :
    powS (Fin.cons a t : Fin (n + 1) → s) = 2 ^ (a : ℕ) + powS t := by
  simp [powS, Fin.sum_univ_succ]

lemma sum_fin_cons {s : Finset ℕ} (n : ℕ) (H : (Fin (n + 1) → s) → ℝ) :
    ∑ t : Fin (n + 1) → s, H t = ∑ a : s, ∑ t : Fin n → s, H (Fin.cons a t) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => s)
    (fun p => H (Fin.cons p.1 p.2)) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]

lemma evens_sum (l : ℕ) (G : ℕ → ℝ) :
    ∑ ν ∈ evens l, G ν = ∑ j ∈ range (l / 2), G (2 * (j + 1)) := by
  symm
  refine sum_nbij' (fun j => 2 * (j + 1)) (fun ν => ν / 2 - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [evens, mem_filter, mem_Icc, Nat.even_iff]; omega
  · intro ν hν
    simp only [evens, mem_filter, mem_Icc, Nat.even_iff] at hν
    simp only [mem_range]; omega
  · intro j _; omega
  · intro ν hν
    simp only [evens, mem_filter, mem_Icc, Nat.even_iff] at hν
    omega
  · intro j _; rfl

lemma odds_sum (l : ℕ) (G : ℕ → ℝ) :
    ∑ ν ∈ odds l, G ν = ∑ j ∈ range ((l + 1) / 2), G (2 * j + 1) := by
  symm
  refine sum_nbij' (fun j => 2 * j + 1) (fun ν => ν / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [odds, mem_filter, mem_Icc, Nat.odd_iff]; omega
  · intro ν hν
    simp only [odds, mem_filter, mem_Icc, Nat.odd_iff] at hν
    simp only [mem_range]; omega
  · intro j _; omega
  · intro ν hν
    simp only [odds, mem_filter, mem_Icc, Nat.odd_iff] at hν
    omega
  · intro j _; rfl

lemma TS_rep (L : ℕ → ℕ) (k : ℕ) (s : Finset ℕ) (σ : ℤ)
    (hs : ∀ G : ℤ → ℝ, ∑ ν ∈ s, G (σ * 2 ^ ν) = ∑ j ∈ range (L k), G (dZ k j)) (F : ℤ → ℝ) :
    ∀ (n : ℕ) (x : ℤ), ∑ t : Fin n → s, F (x + σ * (powS t : ℕ)) =
      TS L (List.replicate n k) F x
  | 0, x => by simp [powS, TS]
  | n + 1, x => by
    rw [sum_fin_cons]
    simp only [powS_cons]
    have e : ∀ a : s, ∑ t : Fin n → s, F (x + σ * ((2 ^ (a : ℕ) + powS t : ℕ) : ℤ)) =
        TS L (List.replicate n k) F (x + σ * 2 ^ (a : ℕ)) := by
      intro a
      rw [← TS_rep L k s σ hs F n]
      refine sum_congr rfl fun t _ => ?_
      congr 1; push_cast; ring
    rw [sum_congr rfl fun a _ => e a]
    rw [Finset.sum_coe_sort s (fun ν => TS L (List.replicate n k) F (x + σ * 2 ^ ν)),
      hs (fun y => TS L (List.replicate n k) F (x + y))]
    rfl

lemma hs_even (l : ℕ) (k : ℕ) (hk : k = 0 ∨ k = 2) (σ : ℤ) (hσ : σ = if k = 0 then -1 else 1)
    (G : ℤ → ℝ) :
    ∑ ν ∈ evens l, G (σ * 2 ^ ν) = ∑ j ∈ range (lenK l k), G (dZ k j) := by
  rw [evens_sum]
  have hl : lenK l k = l / 2 := by unfold lenK; rcases hk with rfl | rfl <;> simp
  rw [hl]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have e : (2 : ℤ) ^ (2 * (j + 1)) = 4 ^ (j + 1) := by rw [pow_mul]; norm_num
  rcases hk with rfl | rfl <;> simp [hσ, dZ, e]

lemma hs_odd (l : ℕ) (k : ℕ) (hk : k = 1 ∨ k = 3) (σ : ℤ) (hσ : σ = if k = 1 then -1 else 1)
    (G : ℤ → ℝ) :
    ∑ ν ∈ odds l, G (σ * 2 ^ ν) = ∑ j ∈ range (lenK l k), G (dZ k j) := by
  rw [odds_sum]
  have hl : lenK l k = (l + 1) / 2 := by unfold lenK; rcases hk with rfl | rfl <;> simp
  rw [hl]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have e : (2 : ℤ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
  rcases hk with rfl | rfl <;> simp [hσ, dZ, e]

/-- `patCount` as an iterated sum over the kinds of the monomial. -/
theorem patCount_eq (N : ℕ) (m : Mono) (v : ℕ → ℝ) :
    patCount N m v = TS (lenK (ell N)) (kinds m) (fun y => v y.toNat) N := by
  set L := lenK (ell N)
  set F : ℤ → ℝ := fun y => v y.toNat
  have e3 : ∀ y : ℤ, ∑ t : Fin m.d → odds (ell N), F (y + 1 * (powS t : ℕ)) =
      TS L (List.replicate m.d 3) F y :=
    TS_rep L 3 _ 1 (hs_odd _ 3 (by simp) 1 (by simp)) F m.d
  have e2 : ∀ y : ℤ, ∑ t : Fin m.c → evens (ell N),
      TS L (List.replicate m.d 3) F (y + 1 * (powS t : ℕ)) =
      TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F) y :=
    TS_rep L 2 _ 1 (hs_even _ 2 (by simp) 1 (by simp)) _ m.c
  have e1 : ∀ y : ℤ, ∑ t : Fin m.b → odds (ell N),
      TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F) (y + (-1) * (powS t : ℕ)) =
      TS L (List.replicate m.b 1) (TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F)) y :=
    TS_rep L 1 _ (-1) (hs_odd _ 1 (by simp) (-1) (by simp)) _ m.b
  have e0 : ∀ y : ℤ, ∑ t : Fin m.a → evens (ell N),
      TS L (List.replicate m.b 1) (TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F))
        (y + (-1) * (powS t : ℕ)) =
      TS L (List.replicate m.a 0) (TS L (List.replicate m.b 1)
        (TS L (List.replicate m.c 2) (TS L (List.replicate m.d 3) F))) y :=
    TS_rep L 0 _ (-1) (hs_even _ 0 (by simp) (-1) (by simp)) _ m.a
  unfold kinds
  rw [TS_append, TS_append, TS_append, ← e0]
  unfold patCount
  refine sum_congr rfl fun pe _ => ?_
  rw [← e1]
  refine sum_congr rfl fun po _ => ?_
  rw [← e2]
  refine sum_congr rfl fun qe _ => ?_
  rw [← e3]
  refine sum_congr rfl fun qo _ => ?_
  simp only [F]
  congr 1
  omega

/-! ### The normalized counts: hybrid estimate and the largest atom -/

/-- The law of the target residue for exponents `j < L k`. -/
def pG (L : ℕ → ℕ) (d : ℕ) (ks : List ℕ) (c : ZMod d) : ℝ :=
  (cntG L d ks c : ℝ) / ((ks.map L).prod : ℕ)

lemma pG_cons {L : ℕ → ℕ} {d k : ℕ} (hk : 0 < L k) (ks : List ℕ) (c : ZMod d) :
    pG L d (k :: ks) c = (1 / (L k : ℝ)) * ∑ j ∈ range (L k), pG L d ks (c - posN d k j) := by
  unfold pG
  simp only [cntG, List.map_cons, List.prod_cons, Nat.cast_sum, Nat.cast_mul]
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [div_mul_div_comm, one_mul]

lemma pG_nonneg (L : ℕ → ℕ) (d : ℕ) (ks : List ℕ) (c : ZMod d) : 0 ≤ pG L d ks c := by
  unfold pG; positivity

lemma pG_le_one {L : ℕ → ℕ} {d : ℕ} {ks : List ℕ} (hL : ∀ k ∈ ks, 0 < L k) (c : ZMod d) :
    pG L d ks c ≤ 1 := by
  unfold pG
  have hp : 0 < (ks.map L).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hL k hk
  rw [div_le_one (by exact_mod_cast hp)]
  exact_mod_cast cntG_le L d ks c

theorem pG_hybrid {d o Lm : ℕ} (L : ℕ → ℕ) (ho : 0 < o) (hLm : 0 < Lm)
    (hper : ∀ k j, (posN d k (j + o) : ZMod d) = posN d k j) :
    ∀ (ks : List ℕ) (c : ZMod d), (∀ k ∈ ks, Lm ≤ L k) →
      |pG L d ks c - pG (fun _ => o) d ks c| ≤ ks.length * o / Lm
  | [], c, _ => by simp [pG, cntG]
  | k :: ks, c, hL => by
    have hLk : 0 < L k := lt_of_lt_of_le hLm (hL k List.mem_cons_self)
    have hLks : ∀ k' ∈ ks, Lm ≤ L k' := fun k' hk' => hL k' (List.mem_cons_of_mem _ hk')
    rw [pG_cons hLk, pG_cons (L := fun _ => o) ho]
    set g : ℕ → ℝ := fun a => pG (fun _ => o) d ks (c - posN d k a) with hg
    have hgper : ∀ a, g (a + o) = g a := fun a => by simp only [hg, hper]
    have hlR : (0 : ℝ) < L k := by exact_mod_cast hLk
    have hLmR : (0 : ℝ) < Lm := by exact_mod_cast hLm
    have hLmk : (Lm : ℝ) ≤ L k := by exact_mod_cast hL k List.mem_cons_self
    have key : (1 / (L k : ℝ)) * ∑ a ∈ range (L k), pG L d ks (c - posN d k a) -
        (1 / (o : ℝ)) * ∑ b ∈ range o, g b =
        (1 / (L k : ℝ)) * ∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a) +
        ((1 / (L k : ℝ)) * ∑ a ∈ range (L k), g a - (1 / (o : ℝ)) * ∑ b ∈ range o, g b) := by
      rw [sum_sub_distrib]; ring
    rw [key]
    have hfirst : |(1 / (L k : ℝ)) * ∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a)| ≤
        ks.length * o / Lm := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L k)]
      calc (1 / (L k : ℝ)) * |∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a)|
          ≤ (1 / (L k : ℝ)) * ∑ a ∈ range (L k), |pG L d ks (c - posN d k a) - g a| := by
            gcongr; exact abs_sum_le_sum_abs _ _
        _ ≤ (1 / (L k : ℝ)) * ∑ _a ∈ range (L k), ((ks.length : ℝ) * o / Lm) := by
            gcongr with a ha
            exact pG_hybrid L ho hLm hper ks _ hLks
        _ = ks.length * o / Lm := by
            rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    have hsecond := LkG.periodic_avg g ho hLk hgper (fun a => pG_nonneg _ _ _ _)
      (fun a => pG_le_one (fun _ _ => ho) _)
    have hsecond' : (o : ℝ) / L k ≤ o / Lm := by
      apply div_le_div_of_nonneg_left (by positivity) hLmR hLmk
    calc _ ≤ |(1 / (L k : ℝ)) * ∑ a ∈ range (L k), (pG L d ks (c - posN d k a) - g a)| +
          |(1 / (L k : ℝ)) * ∑ a ∈ range (L k), g a - (1 / (o : ℝ)) * ∑ b ∈ range o, g b| :=
          abs_add_le _ _
      _ ≤ ks.length * o / Lm + o / Lm := add_le_add hfirst (hsecond.trans hsecond')
      _ = (k :: ks).length * o / Lm := by simp only [List.length_cons]; push_cast; ring

/-- Equal positions of one kind have exponents congruent modulo the order of `4`. -/
lemma posN_inj_mod {d : ℕ} (hd : Odd d) (k : ℕ) {j j' : ℕ}
    (h : (posN d k j : ZMod d) = posN d k j') : j % orderOf (4 : ZMod d) = j' % orderOf (4 : ZMod d) := by
  have hd0 : 0 < d := hd.pos
  have h2 : IsOfFinOrder (2 : ZMod d) := LkG.isOfFinOrder_two hd
  have h4 : IsOfFinOrder (4 : ZMod d) := by
    have := h2.pow (n := 2); norm_num at this; exact this
  have hu2 : IsUnit (2 : ZMod d) := h2.isUnit
  rw [posN_cast hd0, posN_cast hd0, neg_inj] at h
  have key : (4 : ZMod d) ^ j = 4 ^ j' ∨ (4 : ZMod d) ^ (j + 1) = 4 ^ (j' + 1) := by
    unfold dZ at h
    split_ifs at h <;> push_cast at h
    · exact Or.inr (neg_inj.mp h)
    · left; exact (hu2.mul_right_inj).mp (neg_inj.mp h)
    · exact Or.inr h
    · left; exact (hu2.mul_right_inj).mp h
  rcases key with e | e
  · exact h4.pow_eq_pow_iff_modEq.mp e
  · exact Nat.ModEq.add_right_cancel' 1 (h4.pow_eq_pow_iff_modEq.mp e)

lemma card_posN_le {d : ℕ} (hd : Odd d) (k L : ℕ) (c : ZMod d) :
    ((range L).filter (fun j => (posN d k j : ZMod d) = c)).card ≤
      L / orderOf (4 : ZMod d) + 1 := by
  set o4 := orderOf (4 : ZMod d)
  set A := (range L).filter (fun j => (posN d k j : ZMod d) = c) with hA
  rcases A.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  · have ha₀' := mem_filter.mp ha₀
    calc A.card ≤ (range (L / o4 + 1)).card := by
          apply card_le_card_of_injOn (fun a => a / o4)
          · intro a ha
            have ha' := mem_filter.mp (mem_coe.mp ha)
            have hal : a < L := mem_range.mp ha'.1
            rw [mem_coe, mem_range]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hal.le)
          · intro a ha b hb hab
            have ha' := mem_filter.mp (mem_coe.mp ha)
            have hb' := mem_filter.mp (mem_coe.mp hb)
            have hma := posN_inj_mod hd k (ha'.2.trans ha₀'.2.symm)
            have hmb := posN_inj_mod hd k (hb'.2.trans ha₀'.2.symm)
            have hab' : a / o4 = b / o4 := hab
            rw [← Nat.div_add_mod a o4, ← Nat.div_add_mod b o4, hab', hma, hmb]
      _ = L / o4 + 1 := card_range _

theorem pG_atom {d : ℕ} (hd : Odd d) (L : ℕ → ℕ) {Lm : ℕ} (hLm : 0 < Lm) :
    ∀ (ks : List ℕ) (k : ℕ) (c : ZMod d), (∀ k' ∈ k :: ks, Lm ≤ L k') →
      pG L d (k :: ks) c ≤ 1 / (orderOf (4 : ZMod d) : ℝ) + 1 / Lm
  | [], k, c, hL => by
    have hLk : 0 < L k := lt_of_lt_of_le hLm (hL k List.mem_cons_self)
    rw [pG_cons hLk]
    have hsum : ∑ j ∈ range (L k), pG L d [] (c - posN d k j) =
        ((range (L k)).filter (fun j => (posN d k j : ZMod d) = c)).card := by
      simp only [pG, cntG, List.map_nil, List.prod_nil, Nat.cast_one, div_one]
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : (posN d k j : ZMod d) = c
      · simp [h]
      · rw [if_neg (by intro h'; exact h (sub_eq_zero.mp h').symm), if_neg h]; simp
    rw [hsum]
    have hcard := card_posN_le hd k (L k) c
    have ho4 : 0 < orderOf (4 : ZMod d) := by
      have h2 := LkG.isOfFinOrder_two hd
      have := h2.pow (n := 2); norm_num at this; exact this.orderOf_pos
    have hlR : (0 : ℝ) < L k := by exact_mod_cast hLk
    have hoR : (0 : ℝ) < orderOf (4 : ZMod d) := by exact_mod_cast ho4
    have h1 : (((range (L k)).filter (fun j => (posN d k j : ZMod d) = c)).card : ℝ) ≤
        (L k : ℝ) / orderOf (4 : ZMod d) + 1 := by
      calc _ ≤ ((L k / orderOf (4 : ZMod d) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = ((L k / orderOf (4 : ZMod d) : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ _ := by gcongr; exact Nat.cast_div_le
    have hLmk : (Lm : ℝ) ≤ L k := by exact_mod_cast hL k List.mem_cons_self
    have hLmR : (0 : ℝ) < Lm := by exact_mod_cast hLm
    calc 1 / (L k : ℝ) * _ ≤ 1 / (L k : ℝ) * ((L k : ℝ) / orderOf (4 : ZMod d) + 1) := by gcongr
      _ = 1 / orderOf (4 : ZMod d) + 1 / L k := by field_simp
      _ ≤ _ := by gcongr
  | k' :: ks, k, c, hL => by
    have hLk : 0 < L k := lt_of_lt_of_le hLm (hL k List.mem_cons_self)
    rw [pG_cons hLk]
    have hlR : (0 : ℝ) < L k := by exact_mod_cast hLk
    calc 1 / (L k : ℝ) * ∑ j ∈ range (L k), pG L d (k' :: ks) (c - posN d k j)
        ≤ 1 / (L k : ℝ) * ∑ _j ∈ range (L k),
            (1 / (orderOf (4 : ZMod d) : ℝ) + 1 / Lm) := by
          gcongr with j _
          exact pG_atom hd L hLm ks k' _ fun x hx => hL x (List.mem_cons_of_mem _ hx)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-! ### The order of `4` against `K̄(o_d) / o_d` -/

/-- `K̄(o) = 3/2` for odd `o`, `2` for even `o`. -/
def Kbar (o : ℕ) : ℝ := if o % 2 = 1 then 3 / 2 else 2

lemma ord_eq_orderOf (d : ℕ) : ord d = orderOf (2 : ZMod d) := by
  unfold ord
  split_ifs with h
  · subst h
    exact (orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)).symm
  · rfl

lemma inv_ord4_le {d : ℕ} (hd : Odd d) :
    1 / (orderOf (4 : ZMod d) : ℝ) ≤ Kbar (ord d) / ord d := by
  have h2 := LkG.isOfFinOrder_two hd
  have ho := h2.orderOf_pos
  rw [ord_eq_orderOf]
  have e4 : (4 : ZMod d) = 2 ^ 2 := by norm_num
  rw [e4, orderOf_pow' _ two_ne_zero]
  set o := orderOf (2 : ZMod d)
  have hoR : (0 : ℝ) < o := by exact_mod_cast ho
  unfold Kbar
  rcases Nat.even_or_odd o with he | hodd
  · have hg : Nat.gcd o 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp he)
    have hm : o % 2 ≠ 1 := by rw [Nat.even_iff] at he; omega
    rw [hg, if_neg hm, Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num)]
    push_cast
    rw [div_div_eq_mul_div, le_div_iff₀ hoR]
    field_simp
    rfl
  · have hg : Nat.gcd o 2 = 1 := by
      rw [Nat.gcd_comm]; exact (Nat.coprime_two_left.mpr hodd)
    have hm : o % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hg, Nat.div_one, if_pos hm]
    gcongr
    norm_num

end

end Goldbach.Lk4T
