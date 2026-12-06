import Goldbach.DoubleSieve2BoxFive
import Goldbach.DoubleSieve2BoxTwo

/-!
# Double sieve 2, module B2: window variance of prime boxes, two and five factors

The frozen interfaces `ds2_box_window5` and `ds2_box_window2` (`Goldbach/DoubleSieve2Defs.lean`)
from the input `ds_twisted_prefix` (module T):

* `ds2_box_window5_of : ds_twisted_prefix → ds2_box_window5`
  (constant `7168 · CK K`, exponent of `L`: `30`);
* `ds2_box_window2_of : ds_twisted_prefix → ds2_box_window2`
  (constant `112 · CK K`, exponent of `L`: `24`);
* `ds2_box_window5_closed`, `ds2_box_window2_closed`: the same with module T discharged by
  `ds_twisted_prefix_of`.

`K` is the constant of Lemma T and `CK K = 21233664·(1100(9K+5))^10 + 10948608·21^10 + 1276`
(`DSBox.CK`). Proof: Steps 1–5 as formalized in DS module B (imported, unchanged),
with the roughness `x^{11/84}` (only `2 ≤ sr2Z X ds2Theta` is used), a general number of
intervals `2 ≤ len ≤ 5` in the one-box bound (`DoubleSieve2BoxRange`), the five-fold cut
(`DoubleSieve2BoxFive`) and its two-fold twin (`DoubleSieve2BoxTwo`, `DoubleSieve2BoxInterface`).
-/

namespace Goldbach.DS2Box

theorem two_le_sr2Z {X : ℕ} (hX : 3 ≤ X) : 2 ≤ sr2Z X ds2Theta := by
  unfold sr2Z
  have hx : (1 : ℝ) < x X := by
    unfold x
    exact_mod_cast (by omega : 1 < X)
  have h1 : (1 : ℝ) < x X ^ ds2Theta := Real.one_lt_rpow hx (by norm_num [ds2Theta])
  have h2 : 1 < ⌈x X ^ ds2Theta⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

end Goldbach.DS2Box

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

/-- **Module B2, five primes**: `ds2_box_window5` from the interface of module T. -/
theorem ds2_box_window5_of (hTwist : ds_twisted_prefix) : ds2_box_window5 := by
  intro hGRH
  obtain ⟨K, hK, hTw⟩ := hTwist hGRH
  have hT : DSBox.TwistBound K := hTw
  refine ⟨7168 * DSBox.CK K, 30, mul_pos (by norm_num) (DSBox.CK_pos K), ?_⟩
  intro X d h _ χ lo hi hX hd hh1 hhX hbox hχ
  have hZ : (2 : ℝ) ≤ sr2Z X ds2Theta := by exact_mod_cast DS2Box.two_le_sr2Z hX
  have hcore := DS2Box.box_window_core5 hK hT hZ χ lo hi hX hd hh1 hhX hbox hχ
  unfold DSBox.Var at hcore
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hcore
    rw [if_pos h1]
    have hlo : ∀ i, 0 < lo i ∧ lo i ≤ hi i :=
      fun i => ⟨by linarith [hχ h1 i], (hbox i).2.1⟩
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos h1, DSBox.sum_dsBoxCount_eq, DSBox.Wbox_of_one h1, DSBox.Wbox_of_one h1,
      DSBox.dsBoxCont_eq hlo, DSBox.dsBoxCont_eq hlo]
    congr 2
    push_cast
    ring
  · rw [if_neg h1] at hcore
    rw [if_neg h1]
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_neg h1, sub_zero, DSBox.sum_dsBoxCount_eq, DSBox.Wbox_of_ne h1, DSBox.Wbox_of_ne h1]

/-- **Module B2, two primes**: `ds2_box_window2` from the interface of module T. -/
theorem ds2_box_window2_of (hTwist : ds_twisted_prefix) : ds2_box_window2 := by
  intro hGRH
  obtain ⟨K, hK, hTw⟩ := hTwist hGRH
  have hT : DSBox.TwistBound K := hTw
  refine ⟨112 * DSBox.CK K, 24, mul_pos (by norm_num) (DSBox.CK_pos K), ?_⟩
  intro X d h _ χ lo hi hX hd hh1 hhX hbox hχ
  have hZ : (2 : ℝ) ≤ sr2Z X ds2Theta := by exact_mod_cast DS2Box.two_le_sr2Z hX
  have hcore := DS2Box.box_window_core2 hK hT hZ χ lo hi hX hd hh1 hhX hbox hχ
  unfold DSBox.Var at hcore
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hcore
    rw [if_pos h1]
    have hlo : ∀ i, 0 < lo i ∧ lo i ≤ hi i :=
      fun i => ⟨by linarith [hχ h1 i], (hbox i).2.1⟩
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos h1, DS2Box.sum_ds2BoxCount2_eq, DSBox.Wbox_of_one h1, DSBox.Wbox_of_one h1,
      DS2Box.ds2BoxCont2_eq hlo, DS2Box.ds2BoxCont2_eq hlo]
    congr 2
    push_cast
    ring
  · rw [if_neg h1] at hcore
    rw [if_neg h1]
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_neg h1, sub_zero, DS2Box.sum_ds2BoxCount2_eq, DSBox.Wbox_of_ne h1,
      DSBox.Wbox_of_ne h1]

/-- `ds2_box_window5` with module T discharged (`ds_twisted_prefix_of`). -/
theorem ds2_box_window5_closed : ds2_box_window5 :=
  ds2_box_window5_of ds_twisted_prefix_of

/-- `ds2_box_window2` with module T discharged (`ds_twisted_prefix_of`). -/
theorem ds2_box_window2_closed : ds2_box_window2 :=
  ds2_box_window2_of ds_twisted_prefix_of

end Goldbach
