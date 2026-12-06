import Goldbach.Linnik4Defs

/-!
# 4T · basic objects of the main-term certificate

The four kinds of exponents of a parity pattern and the residue counts of their sums.

* kind `0`: an even exponent `ν = 2 (j + 1)` subtracted from the target, `2^ν = 4^(j+1)`;
* kind `1`: an odd exponent `ν = 2 j + 1` subtracted, `2^ν = 2 · 4^j`;
* kinds `2`, `3`: the same powers added to the target.

`posN d k j` is the residue mod `d` of the contribution of one exponent to `s = P - Q`
(subtracted minus added powers), so that `d ∣ N + Q - P` iff `N ≡ s (mod d)`.
`cntG L d ks c` counts the index tuples `j_i < L k_i` with `c - Σ posN = 0` in `ZMod d`;
with `L = fun _ => o` (a period of `4` mod `d`) it is the limit law `lawZ`.
-/

namespace Goldbach.Lk4T

open Finset

/-- Residue mod `d` of the contribution of the `j`-th exponent of kind `k` to `s = P - Q`. -/
def posN (d k j : ℕ) : ℕ :=
  if k = 0 then 4 ^ (j + 1) % d else if k = 1 then 2 * 4 ^ j % d else
  if k = 2 then (d - 4 ^ (j + 1) % d) % d else (d - 2 * 4 ^ j % d) % d

/-- Number of index tuples `j_i < L k_i` with `c = Σ_i posN d k_i j_i` in `ZMod d`. -/
def cntG (L : ℕ → ℕ) (d : ℕ) : List ℕ → ZMod d → ℕ
  | [], c => if c = 0 then 1 else 0
  | k :: ks, c => ∑ j ∈ range (L k), cntG L d ks (c - (posN d k j : ZMod d))

/-- The limit law: all exponents run over one period `o`. -/
def lawZ (d o : ℕ) (ks : List ℕ) (c : ZMod d) : ℕ := cntG (fun _ => o) d ks c

lemma posN_lt {d : ℕ} (hd : 0 < d) (k j : ℕ) : posN d k j < d := by
  unfold posN
  split_ifs <;> exact Nat.mod_lt _ hd

lemma cntG_le (L : ℕ → ℕ) (d : ℕ) : ∀ (ks : List ℕ) (c : ZMod d),
    cntG L d ks c ≤ (ks.map L).prod
  | [], c => by
    simp only [cntG, List.map_nil, List.prod_nil]
    split_ifs <;> omega
  | k :: ks, c => by
    simp only [cntG, List.map_cons, List.prod_cons]
    calc ∑ j ∈ range (L k), cntG L d ks (c - (posN d k j : ZMod d))
        ≤ ∑ _j ∈ range (L k), (ks.map L).prod := sum_le_sum fun j _ => cntG_le L d ks _
      _ = L k * (ks.map L).prod := by rw [sum_const, card_range, smul_eq_mul]

lemma lawZ_le (d o : ℕ) (ks : List ℕ) (c : ZMod d) : lawZ d o ks c ≤ o ^ ks.length := by
  have h := cntG_le (fun _ => o) d ks c
  simpa [lawZ, List.map_const', List.prod_replicate] using h

end Goldbach.Lk4T
