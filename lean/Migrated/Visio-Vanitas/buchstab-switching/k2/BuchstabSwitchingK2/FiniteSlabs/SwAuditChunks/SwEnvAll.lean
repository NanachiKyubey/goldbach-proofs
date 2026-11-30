import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_09
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_10
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_11
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_12
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_13
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_14
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_15
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_16
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_17
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_18
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSpec_0
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSpec_1
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSpec_2
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSpec_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTabOfChunk (k : Nat) : EnvTab :=
  match k with
  | 1 => chunk01.envTab
  | 2 => chunk02.envTab
  | 3 => chunk03.envTab
  | 4 => chunk04.envTab
  | 5 => chunk05.envTab
  | 6 => chunk06.envTab
  | 7 => chunk07.envTab
  | 8 => chunk08.envTab
  | 9 => chunk09.envTab
  | 10 => chunk10.envTab
  | 11 => chunk11.envTab
  | 12 => chunk12.envTab
  | 13 => chunk13.envTab
  | 14 => chunk14.envTab
  | 15 => chunk15.envTab
  | 16 => chunk16.envTab
  | 17 => chunk17.envTab
  | _ => chunk18.envTab

def envTreeOfChunk (k : Nat) : MapTree (EnvWin × Nat) :=
  match k with
  | 1 => envTree_01
  | 2 => envTree_02
  | 3 => envTree_03
  | 4 => envTree_04
  | 5 => envTree_05
  | 6 => envTree_06
  | 7 => envTree_07
  | 8 => envTree_08
  | 9 => envTree_09
  | 10 => envTree_10
  | 11 => envTree_11
  | 12 => envTree_12
  | 13 => envTree_13
  | 14 => envTree_14
  | 15 => envTree_15
  | 16 => envTree_16
  | 17 => envTree_17
  | _ => envTree_18

theorem envTreeOfChunk_ok (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    (envTreeOfChunk k).allAt (fun idx p =>
      match (envTabOfChunk k).get idx with
      | some e => checkEnvFast4 p.2 p.1 e
      | none => false) 0 1 = true := by
  match k with
  | 1 => exact envTree_01_ok | 2 => exact envTree_02_ok | 3 => exact envTree_03_ok
  | 4 => exact envTree_04_ok | 5 => exact envTree_05_ok | 6 => exact envTree_06_ok
  | 7 => exact envTree_07_ok | 8 => exact envTree_08_ok | 9 => exact envTree_09_ok
  | 10 => exact envTree_10_ok | 11 => exact envTree_11_ok | 12 => exact envTree_12_ok
  | 13 => exact envTree_13_ok | 14 => exact envTree_14_ok | 15 => exact envTree_15_ok
  | 16 => exact envTree_16_ok | 17 => exact envTree_17_ok | 18 => exact envTree_18_ok
  | 0 => contradiction
  | _ + 19 => exfalso; lia

theorem envTreeOfChunk_get_ok (k idx : Nat) (w : EnvWin) (ci : Nat)
    (hk : 1 ≤ k ∧ k ≤ 18)
    (hget : (envTreeOfChunk k).get idx = some (w, ci)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧ checkEnvFast4 ci w e = true := by
  have h := MapTree.get_of_allAt_root (envTreeOfChunk_ok k hk.1 hk.2) hget
  cases he : (envTabOfChunk k).get idx with
  | none => simp [he] at h
  | some e => simp [he] at h; exact ⟨e, rfl, h⟩

def envSpecLookupAux : List (Nat × Nat × EnvWin × Nat × Nat) → Nat → Nat → Option (EnvWin × Nat × Nat)
  | [], _, _ => none
  | (k', i', w, ci, m) :: rest, k, i =>
    if k' == k && i' == i then some (w, ci, m) else envSpecLookupAux rest k i

private theorem envSpec3 (k idx ci : Nat) (w : EnvWin)
    (h : (match (envTabOfChunk k).get idx with | some e => checkEnvFast3 ci w e | none => false) = true) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  cases he : (envTabOfChunk k).get idx with
  | none => rw [he] at h; exact False.elim (Bool.false_ne_true h)
  | some e => rw [he] at h; exact ⟨e, rfl, Or.inr (Or.inl h)⟩

private theorem envSpec22 (k idx ci : Nat) (w : EnvWin)
    (h : (match (envTabOfChunk k).get idx with | some e => checkEnvFast22 ci w e | none => false) = true) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  cases he : (envTabOfChunk k).get idx with
  | none => rw [he] at h; exact False.elim (Bool.false_ne_true h)
  | some e => rw [he] at h; exact ⟨e, rfl, Or.inr (Or.inr h)⟩

private theorem envSpecCons {k' i' ci' m' k i ci m : Nat} {w' w : EnvWin}
    {rest : List (Nat × Nat × EnvWin × Nat × Nat)}
    (hhead : ∃ e, (envTabOfChunk k').get i' = some e ∧
      (checkEnvFast4 ci' w' e = true ∨ checkEnvFast3 ci' w' e = true ∨ checkEnvFast22 ci' w' e = true))
    (hrest : envSpecLookupAux rest k i = some (w, ci, m) →
      ∃ e, (envTabOfChunk k).get i = some e ∧
        (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true))
    (hget : envSpecLookupAux ((k', i', w', ci', m') :: rest) k i = some (w, ci, m)) :
    ∃ e, (envTabOfChunk k).get i = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envSpecLookupAux at hget
  split at hget
  · rename_i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    injection hget with h1; injection h1 with hw h2; injection h2 with hci _
    subst hw; subst hci; rw [← heq.1, ← heq.2]; exact hhead
  · exact hrest hget

def envSpecEntries_0 : List (Nat × Nat × EnvWin × Nat × Nat) := [
  (1, 107, (⟨177, 4⟩, ⟨2195, 128⟩, ⟨565, 32⟩, ⟨65, 128⟩, ⟨4, 5⟩), 12, 3),
  (1, 117, (⟨355, 8⟩, ⟨2203, 128⟩, ⟨567, 32⟩, ⟨65, 128⟩, ⟨4, 5⟩), 12, 3),
  (1, 213, (⟨46, 1⟩, ⟨1081, 64⟩, ⟨137, 8⟩, ⟨15, 64⟩, ⟨4, 5⟩), 12, 3),
  (1, 277, (⟨95, 2⟩, ⟨67, 4⟩, ⟨43, 2⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12, 3),
  (1, 280, (⟨95, 2⟩, ⟨67, 4⟩, ⟨1285, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12, 3),
  (1, 283, (⟨95, 2⟩, ⟨67, 4⟩, ⟨1209, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12, 3),
  (1, 285, (⟨95, 2⟩, ⟨67, 4⟩, ⟨571, 32⟩, ⟨1, 100⟩, ⟨35, 64⟩), 12, 3),
  (1, 288, (⟨95, 2⟩, ⟨67, 4⟩, ⟨2205, 128⟩, ⟨1, 100⟩, ⟨61, 256⟩), 12, 3),
  (1, 1173, (⟨471, 8⟩, ⟨5617, 240⟩, ⟨593, 24⟩, ⟨4, 5⟩, ⟨4, 5⟩), 9, 22),
  (1, 1303, (⟨1893, 32⟩, ⟨8841, 320⟩, ⟨1061, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩), 6, 22),
  (2, 795, (⟨7609, 128⟩, ⟨165, 8⟩, ⟨16819, 768⟩, ⟨1, 40⟩, ⟨979, 1536⟩), 9, 22),
  (2, 1126, (⟨15239, 256⟩, ⟨83, 4⟩, ⟨12103, 512⟩, ⟨1, 40⟩, ⟨4, 5⟩), 9, 22),
  (2, 1163, (⟨15241, 256⟩, ⟨83, 4⟩, ⟨33803, 1536⟩, ⟨1, 40⟩, ⟨1931, 3072⟩), 9, 22),
  (2, 1248, (⟨15247, 256⟩, ⟨83, 4⟩, ⟨13839, 512⟩, ⟨1, 40⟩, ⟨4, 5⟩), 9, 22),
  (3, 1749, (⟨987, 16⟩, ⟨43, 2⟩, ⟨1175, 48⟩, ⟨1, 40⟩, ⟨4, 5⟩), 9, 3),
  (3, 2036, (⟨1991, 32⟩, ⟨9291, 320⟩, ⟨1115, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩), 12, 22),
  (4, 1362, (⟨261, 4⟩, ⟨91, 4⟩, ⟨193, 8⟩, ⟨1, 40⟩, ⟨1, 40⟩), 9, 22),
  (6, 73, (⟨1249, 16⟩, ⟨1133, 32⟩, ⟨705, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9, 22),
  (6, 383, (⟨79, 1⟩, ⟨24843, 800⟩, ⟨14043, 400⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9, 22),
  (6, 762, (⟨5081, 64⟩, ⟨18497, 640⟩, ⟨9817, 320⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9, 22),
  (7, 838, (⟨83, 1⟩, ⟨227, 8⟩, ⟨1209, 40⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12, 22),
  (7, 1402, (⟨2719, 32⟩, ⟨9923, 320⟩, ⟨5263, 160⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9, 22),
  (9, 341, (⟨1459, 16⟩, ⟨57429, 1600⟩, ⟨32429, 800⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9, 22),
  (10, 233, (⟨1585, 16⟩, ⟨67, 2⟩, ⟨12399, 320⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9, 22),
  (11, 320, (⟨881, 8⟩, ⟨149, 4⟩, ⟨538581, 12500⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9, 22),
  (12, 356, (⟨539, 4⟩, ⟨45, 1⟩, ⟨30469, 500⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 22),
  (13, 583, (⟨166, 1⟩, ⟨59313, 1000⟩, ⟨7922, 125⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6, 22),
  (16, 371, (⟨502, 1⟩, ⟨392361, 2000⟩, ⟨229361, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 373, (⟨502, 1⟩, ⟨362201, 2000⟩, ⟨199201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 379, (⟨510, 1⟩, ⟨398551, 2000⟩, ⟨233051, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 382, (⟨510, 1⟩, ⟨331, 2⟩, ⟨344501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 387, (⟨518, 1⟩, ⟨404971, 2000⟩, ⟨236971, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 399, (⟨526, 1⟩, ⟨355501, 2000⟩, ⟨185001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 402, (⟨534, 1⟩, ⟨347, 2⟩, ⟨417311, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 404, (⟨534, 1⟩, ⟨347, 2⟩, ⟨385201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 413, (⟨542, 1⟩, ⟨391001, 2000⟩, ⟨215001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3)
]

private theorem envSpecEntries_0_sound (k idx : Nat) (w : EnvWin) (ci mode : Nat)
    (hget : envSpecLookupAux envSpecEntries_0 k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envSpecEntries_0 at hget
  refine envSpecCons (envSpec3 1 107 12 (⟨177, 4⟩, ⟨2195, 128⟩, ⟨565, 32⟩, ⟨65, 128⟩, ⟨4, 5⟩) envSpec_01_107_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 1 117 12 (⟨355, 8⟩, ⟨2203, 128⟩, ⟨567, 32⟩, ⟨65, 128⟩, ⟨4, 5⟩) envSpec_01_117_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 1 213 12 (⟨46, 1⟩, ⟨1081, 64⟩, ⟨137, 8⟩, ⟨15, 64⟩, ⟨4, 5⟩) envSpec_01_213_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 1 277 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨43, 2⟩, ⟨1, 100⟩, ⟨4, 5⟩) envSpec_01_277_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 1 280 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨1285, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩) envSpec_01_280_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 1 283 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨1209, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩) envSpec_01_283_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 1 285 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨571, 32⟩, ⟨1, 100⟩, ⟨35, 64⟩) envSpec_01_285_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 1 288 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨2205, 128⟩, ⟨1, 100⟩, ⟨61, 256⟩) envSpec_01_288_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 1 1173 9 (⟨471, 8⟩, ⟨5617, 240⟩, ⟨593, 24⟩, ⟨4, 5⟩, ⟨4, 5⟩) envSpec_01_1173_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 1 1303 6 (⟨1893, 32⟩, ⟨8841, 320⟩, ⟨1061, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩) envSpec_01_1303_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 2 795 9 (⟨7609, 128⟩, ⟨165, 8⟩, ⟨16819, 768⟩, ⟨1, 40⟩, ⟨979, 1536⟩) envSpec_02_795_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 2 1126 9 (⟨15239, 256⟩, ⟨83, 4⟩, ⟨12103, 512⟩, ⟨1, 40⟩, ⟨4, 5⟩) envSpec_02_1126_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 2 1163 9 (⟨15241, 256⟩, ⟨83, 4⟩, ⟨33803, 1536⟩, ⟨1, 40⟩, ⟨1931, 3072⟩) envSpec_02_1163_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 2 1248 9 (⟨15247, 256⟩, ⟨83, 4⟩, ⟨13839, 512⟩, ⟨1, 40⟩, ⟨4, 5⟩) envSpec_02_1248_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 3 1749 9 (⟨987, 16⟩, ⟨43, 2⟩, ⟨1175, 48⟩, ⟨1, 40⟩, ⟨4, 5⟩) envSpec_03_1749_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 3 2036 12 (⟨1991, 32⟩, ⟨9291, 320⟩, ⟨1115, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩) envSpec_03_2036_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 4 1362 9 (⟨261, 4⟩, ⟨91, 4⟩, ⟨193, 8⟩, ⟨1, 40⟩, ⟨1, 40⟩) envSpec_04_1362_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 6 73 9 (⟨1249, 16⟩, ⟨1133, 32⟩, ⟨705, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_06_73_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 6 383 9 (⟨79, 1⟩, ⟨24843, 800⟩, ⟨14043, 400⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_06_383_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 6 762 9 (⟨5081, 64⟩, ⟨18497, 640⟩, ⟨9817, 320⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_06_762_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 7 838 12 (⟨83, 1⟩, ⟨227, 8⟩, ⟨1209, 40⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_07_838_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 7 1402 9 (⟨2719, 32⟩, ⟨9923, 320⟩, ⟨5263, 160⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_07_1402_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 9 341 9 (⟨1459, 16⟩, ⟨57429, 1600⟩, ⟨32429, 800⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_09_341_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 10 233 9 (⟨1585, 16⟩, ⟨67, 2⟩, ⟨12399, 320⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_10_233_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 11 320 9 (⟨881, 8⟩, ⟨149, 4⟩, ⟨538581, 12500⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_11_320_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 12 356 3 (⟨539, 4⟩, ⟨45, 1⟩, ⟨30469, 500⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_12_356_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 13 583 6 (⟨166, 1⟩, ⟨59313, 1000⟩, ⟨7922, 125⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_13_583_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 371 3 (⟨502, 1⟩, ⟨392361, 2000⟩, ⟨229361, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_371_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 373 3 (⟨502, 1⟩, ⟨362201, 2000⟩, ⟨199201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_373_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 379 3 (⟨510, 1⟩, ⟨398551, 2000⟩, ⟨233051, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_379_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 382 3 (⟨510, 1⟩, ⟨331, 2⟩, ⟨344501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_382_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 387 3 (⟨518, 1⟩, ⟨404971, 2000⟩, ⟨236971, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_387_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 399 3 (⟨526, 1⟩, ⟨355501, 2000⟩, ⟨185001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_399_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 402 3 (⟨534, 1⟩, ⟨347, 2⟩, ⟨417311, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_402_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 404 3 (⟨534, 1⟩, ⟨347, 2⟩, ⟨385201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_404_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 413 3 (⟨542, 1⟩, ⟨391001, 2000⟩, ⟨215001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_413_ok) (fun hget => ?_) hget
  simp [envSpecLookupAux] at hget

def envSpecEntries_1 : List (Nat × Nat × EnvWin × Nat × Nat) := [
  (16, 419, (⟨550, 1⟩, ⟨429691, 2000⟩, ⟨251191, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 421, (⟨550, 1⟩, ⟨396801, 2000⟩, ⟨218301, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 446, (⟨580, 1⟩, ⟨188, 1⟩, ⟨392001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 460, (⟨600, 1⟩, ⟨389, 2⟩, ⟨433101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 462, (⟨600, 1⟩, ⟨389, 2⟩, ⟨405501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 463, (⟨600, 1⟩, ⟨405501, 2000⟩, ⟨211001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 470, (⟨610, 1⟩, ⟨198, 1⟩, ⟨412001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 483, (⟨630, 1⟩, ⟨492201, 2000⟩, ⟨287701, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 486, (⟨630, 1⟩, ⟨409, 2⟩, ⟨425501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 487, (⟨630, 1⟩, ⟨425501, 2000⟩, ⟨221001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 507, (⟨660, 1⟩, ⟨515651, 2000⟩, ⟨301151, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 508, (⟨660, 1⟩, ⟨429, 2⟩, ⟨476001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 515, (⟨670, 1⟩, ⟨523571, 2000⟩, ⟨306071, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 540, (⟨700, 1⟩, ⟨455, 2⟩, ⟨504801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 542, (⟨700, 1⟩, ⟨455, 2⟩, ⟨472501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 546, (⟨710, 1⟩, ⟨231, 1⟩, ⟨554441, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 551, (⟨710, 1⟩, ⟨479001, 2000⟩, ⟨248001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 555, (⟨720, 1⟩, ⟨562361, 2000⟩, ⟨328361, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 573, (⟨740, 1⟩, ⟨533601, 2000⟩, ⟨293101, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 575, (⟨740, 1⟩, ⟨499501, 2000⟩, ⟨259001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 22),
  (16, 594, (⟨770, 1⟩, ⟨501, 2⟩, ⟨601381, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 596, (⟨770, 1⟩, ⟨501, 2⟩, ⟨555101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 603, (⟨780, 1⟩, ⟨609031, 2000⟩, ⟨355031, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 604, (⟨780, 1⟩, ⟨254, 1⟩, ⟨562101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 629, (⟨810, 1⟩, ⟨583501, 2000⟩, ⟨319501, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 636, (⟨820, 1⟩, ⟨267, 1⟩, ⟨590901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 645, (⟨830, 1⟩, ⟨597901, 2000⟩, ⟨327401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 660, (⟨850, 1⟩, ⟨277, 1⟩, ⟨612301, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 662, (⟨850, 1⟩, ⟨277, 1⟩, ⟨573001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 665, (⟨860, 1⟩, ⟨778501, 2000⟩, ⟨498001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 690, (⟨890, 1⟩, ⟨290, 1⟩, ⟨694761, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 694, (⟨890, 1⟩, ⟨290, 1⟩, ⟨600001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (16, 715, (⟨922, 1⟩, ⟨719981, 2000⟩, ⟨419981, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 2, (⟨938, 1⟩, ⟨304, 1⟩, ⟨733361, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 12, (⟨954, 1⟩, ⟨309, 1⟩, ⟨688801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 21, (⟨970, 1⟩, ⟨700601, 2000⟩, ⟨386601, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3)
]

private theorem envSpecEntries_1_sound (k idx : Nat) (w : EnvWin) (ci mode : Nat)
    (hget : envSpecLookupAux envSpecEntries_1 k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envSpecEntries_1 at hget
  refine envSpecCons (envSpec3 16 419 3 (⟨550, 1⟩, ⟨429691, 2000⟩, ⟨251191, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_419_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 421 3 (⟨550, 1⟩, ⟨396801, 2000⟩, ⟨218301, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_421_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 446 3 (⟨580, 1⟩, ⟨188, 1⟩, ⟨392001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_446_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 460 3 (⟨600, 1⟩, ⟨389, 2⟩, ⟨433101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_460_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 462 3 (⟨600, 1⟩, ⟨389, 2⟩, ⟨405501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_462_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 463 3 (⟨600, 1⟩, ⟨405501, 2000⟩, ⟨211001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_463_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 470 3 (⟨610, 1⟩, ⟨198, 1⟩, ⟨412001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_470_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 483 3 (⟨630, 1⟩, ⟨492201, 2000⟩, ⟨287701, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_483_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 486 3 (⟨630, 1⟩, ⟨409, 2⟩, ⟨425501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_486_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 487 3 (⟨630, 1⟩, ⟨425501, 2000⟩, ⟨221001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_487_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 507 3 (⟨660, 1⟩, ⟨515651, 2000⟩, ⟨301151, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_507_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 508 3 (⟨660, 1⟩, ⟨429, 2⟩, ⟨476001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_508_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 515 3 (⟨670, 1⟩, ⟨523571, 2000⟩, ⟨306071, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_515_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 540 3 (⟨700, 1⟩, ⟨455, 2⟩, ⟨504801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_540_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 542 3 (⟨700, 1⟩, ⟨455, 2⟩, ⟨472501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_542_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 546 3 (⟨710, 1⟩, ⟨231, 1⟩, ⟨554441, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_546_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 551 3 (⟨710, 1⟩, ⟨479001, 2000⟩, ⟨248001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_551_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 555 3 (⟨720, 1⟩, ⟨562361, 2000⟩, ⟨328361, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_555_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 573 3 (⟨740, 1⟩, ⟨533601, 2000⟩, ⟨293101, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_573_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 16 575 3 (⟨740, 1⟩, ⟨499501, 2000⟩, ⟨259001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_575_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 594 3 (⟨770, 1⟩, ⟨501, 2⟩, ⟨601381, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_594_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 596 3 (⟨770, 1⟩, ⟨501, 2⟩, ⟨555101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_596_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 603 3 (⟨780, 1⟩, ⟨609031, 2000⟩, ⟨355031, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_603_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 604 3 (⟨780, 1⟩, ⟨254, 1⟩, ⟨562101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_604_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 629 3 (⟨810, 1⟩, ⟨583501, 2000⟩, ⟨319501, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_629_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 636 3 (⟨820, 1⟩, ⟨267, 1⟩, ⟨590901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_636_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 645 3 (⟨830, 1⟩, ⟨597901, 2000⟩, ⟨327401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_645_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 660 3 (⟨850, 1⟩, ⟨277, 1⟩, ⟨612301, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_660_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 662 3 (⟨850, 1⟩, ⟨277, 1⟩, ⟨573001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_662_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 665 3 (⟨860, 1⟩, ⟨778501, 2000⟩, ⟨498001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_665_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 690 3 (⟨890, 1⟩, ⟨290, 1⟩, ⟨694761, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_690_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 694 3 (⟨890, 1⟩, ⟨290, 1⟩, ⟨600001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_694_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 16 715 3 (⟨922, 1⟩, ⟨719981, 2000⟩, ⟨419981, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_16_715_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 2 3 (⟨938, 1⟩, ⟨304, 1⟩, ⟨733361, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_2_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 12 3 (⟨954, 1⟩, ⟨309, 1⟩, ⟨688801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_12_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 21 3 (⟨970, 1⟩, ⟨700601, 2000⟩, ⟨386601, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_21_ok) (fun hget => ?_) hget
  simp [envSpecLookupAux] at hget

def envSpecEntries_2 : List (Nat × Nat × EnvWin × Nat × Nat) := [
  (17, 26, (⟨986, 1⟩, ⟨320, 1⟩, ⟨770421, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 29, (⟨986, 1⟩, ⟨711401, 2000⟩, ⟨391401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 46, (⟨1018, 1⟩, ⟨330, 1⟩, ⟨688001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 58, (⟨1050, 1⟩, ⟨341, 1⟩, ⟨820321, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 61, (⟨1050, 1⟩, ⟨757401, 2000⟩, ⟨416401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 71, (⟨1066, 1⟩, ⟨720001, 2000⟩, ⟨374001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 93, (⟨1114, 1⟩, ⟨803401, 2000⟩, ⟨441401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 94, (⟨1114, 1⟩, ⟨362, 1⟩, ⟨752001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 100, (⟨1138, 1⟩, ⟨367, 1⟩, ⟨823201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 102, (⟨1138, 1⟩, ⟨367, 1⟩, ⟨771001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 118, (⟨1186, 1⟩, ⟨383, 1⟩, ⟨803001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 124, (⟨1210, 1⟩, ⟨391, 1⟩, ⟨874601, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 140, (⟨1258, 1⟩, ⟨407, 1⟩, ⟨908801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 143, (⟨1258, 1⟩, ⟨851001, 2000⟩, ⟨444001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 146, (⟨1282, 1⟩, ⟨415, 1⟩, ⟨1002701, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 149, (⟨1282, 1⟩, ⟨926001, 2000⟩, ⟨511001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 151, (⟨1282, 1⟩, ⟨867001, 2000⟩, ⟨452001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 163, (⟨1330, 1⟩, ⟨1040301, 2000⟩, ⟨610301, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 173, (⟨1354, 1⟩, ⟨978201, 2000⟩, ⟨540201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 178, (⟨1378, 1⟩, ⟨446, 1⟩, ⟨1077821, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 183, (⟨1378, 1⟩, ⟨932001, 2000⟩, ⟨486001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 195, (⟨1426, 1⟩, ⟨1114881, 2000⟩, ⟨652881, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 203, (⟨1450, 1⟩, ⟨1133641, 2000⟩, ⟨663641, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 223, (⟨1498, 1⟩, ⟨1012001, 2000⟩, ⟨526001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 227, (⟨1522, 1⟩, ⟨1189461, 2000⟩, ⟨695461, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 235, (⟨1558, 1⟩, ⟨1219761, 2000⟩, ⟨717761, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 237, (⟨1558, 1⟩, ⟨1127201, 2000⟩, ⟨625201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 239, (⟨1558, 1⟩, ⟨1056001, 2000⟩, ⟨554001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 263, (⟨1666, 1⟩, ⟨1129001, 2000⟩, ⟨592001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 268, (⟨1702, 1⟩, ⟨549, 1⟩, ⟨1231001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 270, (⟨1702, 1⟩, ⟨549, 1⟩, ⟨1153001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (17, 279, (⟨1738, 1⟩, ⟨1177001, 2000⟩, ⟨616001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 10, (⟨1810, 1⟩, ⟨585, 1⟩, ⟨1415901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 15, (⟨1810, 1⟩, ⟨1225001, 2000⟩, ⟨640001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 21, (⟨1846, 1⟩, ⟨1333801, 2000⟩, ⟨736801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 38, (⟨1918, 1⟩, ⟨621, 1⟩, ⟨1297001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3)
]

private theorem envSpecEntries_2_sound (k idx : Nat) (w : EnvWin) (ci mode : Nat)
    (hget : envSpecLookupAux envSpecEntries_2 k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envSpecEntries_2 at hget
  refine envSpecCons (envSpec3 17 26 3 (⟨986, 1⟩, ⟨320, 1⟩, ⟨770421, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_26_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 29 3 (⟨986, 1⟩, ⟨711401, 2000⟩, ⟨391401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_29_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 46 3 (⟨1018, 1⟩, ⟨330, 1⟩, ⟨688001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_46_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 58 3 (⟨1050, 1⟩, ⟨341, 1⟩, ⟨820321, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_58_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 61 3 (⟨1050, 1⟩, ⟨757401, 2000⟩, ⟨416401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_61_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 71 3 (⟨1066, 1⟩, ⟨720001, 2000⟩, ⟨374001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_71_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 93 3 (⟨1114, 1⟩, ⟨803401, 2000⟩, ⟨441401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_93_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 94 3 (⟨1114, 1⟩, ⟨362, 1⟩, ⟨752001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_94_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 100 3 (⟨1138, 1⟩, ⟨367, 1⟩, ⟨823201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_100_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 102 3 (⟨1138, 1⟩, ⟨367, 1⟩, ⟨771001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_102_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 118 3 (⟨1186, 1⟩, ⟨383, 1⟩, ⟨803001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_118_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 124 3 (⟨1210, 1⟩, ⟨391, 1⟩, ⟨874601, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_124_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 140 3 (⟨1258, 1⟩, ⟨407, 1⟩, ⟨908801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_140_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 143 3 (⟨1258, 1⟩, ⟨851001, 2000⟩, ⟨444001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_143_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 146 3 (⟨1282, 1⟩, ⟨415, 1⟩, ⟨1002701, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_146_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 149 3 (⟨1282, 1⟩, ⟨926001, 2000⟩, ⟨511001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_149_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 151 3 (⟨1282, 1⟩, ⟨867001, 2000⟩, ⟨452001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_151_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 163 3 (⟨1330, 1⟩, ⟨1040301, 2000⟩, ⟨610301, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_163_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 173 3 (⟨1354, 1⟩, ⟨978201, 2000⟩, ⟨540201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_173_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 178 3 (⟨1378, 1⟩, ⟨446, 1⟩, ⟨1077821, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_178_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 183 3 (⟨1378, 1⟩, ⟨932001, 2000⟩, ⟨486001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_183_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 195 3 (⟨1426, 1⟩, ⟨1114881, 2000⟩, ⟨652881, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_195_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 203 3 (⟨1450, 1⟩, ⟨1133641, 2000⟩, ⟨663641, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_203_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 223 3 (⟨1498, 1⟩, ⟨1012001, 2000⟩, ⟨526001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_223_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 227 3 (⟨1522, 1⟩, ⟨1189461, 2000⟩, ⟨695461, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_227_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 235 3 (⟨1558, 1⟩, ⟨1219761, 2000⟩, ⟨717761, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_235_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 237 3 (⟨1558, 1⟩, ⟨1127201, 2000⟩, ⟨625201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_237_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 239 3 (⟨1558, 1⟩, ⟨1056001, 2000⟩, ⟨554001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_239_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 263 3 (⟨1666, 1⟩, ⟨1129001, 2000⟩, ⟨592001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_263_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 268 3 (⟨1702, 1⟩, ⟨549, 1⟩, ⟨1231001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_268_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 270 3 (⟨1702, 1⟩, ⟨549, 1⟩, ⟨1153001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_270_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 17 279 3 (⟨1738, 1⟩, ⟨1177001, 2000⟩, ⟨616001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_17_279_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 10 3 (⟨1810, 1⟩, ⟨585, 1⟩, ⟨1415901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_10_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 15 3 (⟨1810, 1⟩, ⟨1225001, 2000⟩, ⟨640001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_15_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 21 3 (⟨1846, 1⟩, ⟨1333801, 2000⟩, ⟨736801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_21_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 38 3 (⟨1918, 1⟩, ⟨621, 1⟩, ⟨1297001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_38_ok) (fun hget => ?_) hget
  simp [envSpecLookupAux] at hget

def envSpecEntries_3 : List (Nat × Nat × EnvWin × Nat × Nat) := [
  (18, 58, (⟨2026, 1⟩, ⟨656, 1⟩, ⟨1583901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 66, (⟨2062, 1⟩, ⟨668, 1⟩, ⟨1612041, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 71, (⟨2062, 1⟩, ⟨1394001, 2000⟩, ⟨726001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 83, (⟨2134, 1⟩, ⟨1667861, 2000⟩, ⟨975861, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 84, (⟨2134, 1⟩, ⟨692, 1⟩, ⟨1540201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 22),
  (18, 87, (⟨2134, 1⟩, ⟨1442001, 2000⟩, ⟨750001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 94, (⟨2188, 1⟩, ⟨704, 1⟩, ⟨1484001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 95, (⟨2188, 1⟩, ⟨1484001, 2000⟩, ⟨780001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 98, (⟨2242, 1⟩, ⟨722, 1⟩, ⟨1755521, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 101, (⟨2242, 1⟩, ⟨1622401, 2000⟩, ⟨900401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 109, (⟨2296, 1⟩, ⟨1661801, 2000⟩, ⟨922801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 111, (⟨2296, 1⟩, ⟨1557001, 2000⟩, ⟨818001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 125, (⟨2404, 1⟩, ⟨1739001, 2000⟩, ⟨964001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 132, (⟨2458, 1⟩, ⟨793, 1⟩, ⟨1777601, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 157, (⟨2620, 1⟩, ⟨1894001, 2000⟩, ⟨1048001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 162, (⟨2674, 1⟩, ⟨864, 1⟩, ⟨2091981, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 167, (⟨2674, 1⟩, ⟨1810001, 2000⟩, ⟨946001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 170, (⟨2728, 1⟩, ⟨882, 1⟩, ⟨2133961, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 172, (⟨2728, 1⟩, ⟨882, 1⟩, ⟨1971201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 173, (⟨2728, 1⟩, ⟨1971201, 2000⟩, ⟨1089201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 191, (⟨2836, 1⟩, ⟨1918001, 2000⟩, ⟨1000001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 220, (⟨3136, 1⟩, ⟨1010, 1⟩, ⟨2269401, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 221, (⟨3136, 1⟩, ⟨2269401, 2000⟩, ⟨1259401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 223, (⟨3136, 1⟩, ⟨2126001, 2000⟩, ⟨1116001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 229, (⟨3211, 1⟩, ⟨2323601, 2000⟩, ⟨1289601, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 230, (⟨3211, 1⟩, ⟨1034, 1⟩, ⟨2177001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 231, (⟨3211, 1⟩, ⟨2177001, 2000⟩, ⟨1143001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 236, (⟨3286, 1⟩, ⟨1059, 1⟩, ⟨2377201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 237, (⟨3286, 1⟩, ⟨2377201, 2000⟩, ⟨1318201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 246, (⟨3361, 1⟩, ⟨1084, 1⟩, ⟨2277001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 254, (⟨3436, 1⟩, ⟨1109, 1⟩, ⟨2327001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 260, (⟨3511, 1⟩, ⟨1133, 1⟩, ⟨2538801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 261, (⟨3511, 1⟩, ⟨2538801, 2000⟩, ⟨1405801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 268, (⟨3586, 1⟩, ⟨1158, 1⟩, ⟨2592201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 279, (⟨3635, 1⟩, ⟨2452001, 2000⟩, ⟨1269001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3),
  (18, 287, (⟨3685, 1⟩, ⟨2486001, 2000⟩, ⟨1287001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3, 3)
]

private theorem envSpecEntries_3_sound (k idx : Nat) (w : EnvWin) (ci mode : Nat)
    (hget : envSpecLookupAux envSpecEntries_3 k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envSpecEntries_3 at hget
  refine envSpecCons (envSpec3 18 58 3 (⟨2026, 1⟩, ⟨656, 1⟩, ⟨1583901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_58_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 66 3 (⟨2062, 1⟩, ⟨668, 1⟩, ⟨1612041, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_66_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 71 3 (⟨2062, 1⟩, ⟨1394001, 2000⟩, ⟨726001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_71_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 83 3 (⟨2134, 1⟩, ⟨1667861, 2000⟩, ⟨975861, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_83_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec22 18 84 3 (⟨2134, 1⟩, ⟨692, 1⟩, ⟨1540201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_84_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 87 3 (⟨2134, 1⟩, ⟨1442001, 2000⟩, ⟨750001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_87_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 94 3 (⟨2188, 1⟩, ⟨704, 1⟩, ⟨1484001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_94_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 95 3 (⟨2188, 1⟩, ⟨1484001, 2000⟩, ⟨780001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_95_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 98 3 (⟨2242, 1⟩, ⟨722, 1⟩, ⟨1755521, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_98_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 101 3 (⟨2242, 1⟩, ⟨1622401, 2000⟩, ⟨900401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_101_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 109 3 (⟨2296, 1⟩, ⟨1661801, 2000⟩, ⟨922801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_109_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 111 3 (⟨2296, 1⟩, ⟨1557001, 2000⟩, ⟨818001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_111_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 125 3 (⟨2404, 1⟩, ⟨1739001, 2000⟩, ⟨964001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_125_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 132 3 (⟨2458, 1⟩, ⟨793, 1⟩, ⟨1777601, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_132_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 157 3 (⟨2620, 1⟩, ⟨1894001, 2000⟩, ⟨1048001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_157_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 162 3 (⟨2674, 1⟩, ⟨864, 1⟩, ⟨2091981, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_162_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 167 3 (⟨2674, 1⟩, ⟨1810001, 2000⟩, ⟨946001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_167_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 170 3 (⟨2728, 1⟩, ⟨882, 1⟩, ⟨2133961, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_170_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 172 3 (⟨2728, 1⟩, ⟨882, 1⟩, ⟨1971201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_172_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 173 3 (⟨2728, 1⟩, ⟨1971201, 2000⟩, ⟨1089201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_173_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 191 3 (⟨2836, 1⟩, ⟨1918001, 2000⟩, ⟨1000001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_191_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 220 3 (⟨3136, 1⟩, ⟨1010, 1⟩, ⟨2269401, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_220_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 221 3 (⟨3136, 1⟩, ⟨2269401, 2000⟩, ⟨1259401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_221_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 223 3 (⟨3136, 1⟩, ⟨2126001, 2000⟩, ⟨1116001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_223_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 229 3 (⟨3211, 1⟩, ⟨2323601, 2000⟩, ⟨1289601, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_229_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 230 3 (⟨3211, 1⟩, ⟨1034, 1⟩, ⟨2177001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_230_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 231 3 (⟨3211, 1⟩, ⟨2177001, 2000⟩, ⟨1143001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_231_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 236 3 (⟨3286, 1⟩, ⟨1059, 1⟩, ⟨2377201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_236_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 237 3 (⟨3286, 1⟩, ⟨2377201, 2000⟩, ⟨1318201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_237_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 246 3 (⟨3361, 1⟩, ⟨1084, 1⟩, ⟨2277001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_246_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 254 3 (⟨3436, 1⟩, ⟨1109, 1⟩, ⟨2327001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_254_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 260 3 (⟨3511, 1⟩, ⟨1133, 1⟩, ⟨2538801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_260_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 261 3 (⟨3511, 1⟩, ⟨2538801, 2000⟩, ⟨1405801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_261_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 268 3 (⟨3586, 1⟩, ⟨1158, 1⟩, ⟨2592201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_268_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 279 3 (⟨3635, 1⟩, ⟨2452001, 2000⟩, ⟨1269001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_279_ok) (fun hget => ?_) hget
  refine envSpecCons (envSpec3 18 287 3 (⟨3685, 1⟩, ⟨2486001, 2000⟩, ⟨1287001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) envSpec_18_287_ok) (fun hget => ?_) hget
  simp [envSpecLookupAux] at hget

def envSpecLookup (k idx : Nat) : Option (EnvWin × Nat × Nat) :=
  match envSpecLookupAux envSpecEntries_0 k idx with
  | some v => some v
  | none =>
    match envSpecLookupAux envSpecEntries_1 k idx with
    | some v => some v
    | none =>
      match envSpecLookupAux envSpecEntries_2 k idx with
      | some v => some v
      | none => envSpecLookupAux envSpecEntries_3 k idx

theorem envSpecLookup_sound (k idx : Nat) (w : EnvWin) (ci mode : Nat)
    (hget : envSpecLookup k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envSpecLookup at hget
  cases h0 : envSpecLookupAux envSpecEntries_0 k idx with
  | some v => rw [h0] at hget; injection hget with hv; rw [hv] at h0; exact envSpecEntries_0_sound k idx w ci mode h0
  | none =>
    rw [h0] at hget
    cases h1 : envSpecLookupAux envSpecEntries_1 k idx with
    | some v => rw [h1] at hget; injection hget with hv; rw [hv] at h1; exact envSpecEntries_1_sound k idx w ci mode h1
    | none =>
      rw [h1] at hget
      cases h2 : envSpecLookupAux envSpecEntries_2 k idx with
      | some v => rw [h2] at hget; injection hget with hv; rw [hv] at h2; exact envSpecEntries_2_sound k idx w ci mode h2
      | none =>
        rw [h2] at hget
        exact envSpecEntries_3_sound k idx w ci mode hget

def envLookupAll (k idx : Nat) : Option (EnvWin × Nat × Nat) :=
  match (envTreeOfChunk k).get idx with
  | some (w, ci) => some (w, ci, 4)
  | none => envSpecLookup k idx

theorem envLookupAll_sound (k idx : Nat) (w : EnvWin) (ci mode : Nat)
    (hk : 1 ≤ k ∧ k ≤ 18)
    (hget : envLookupAll k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envLookupAll at hget
  cases ht : (envTreeOfChunk k).get idx with
  | some p =>
    rw [ht] at hget
    obtain ⟨e, he, hok⟩ := envTreeOfChunk_get_ok k idx p.1 p.2 hk ht
    have hp : p = (w, ci) := by cases p; injection hget with h1; injection h1 with h2 h3; injection h3 with h4 _; rw [h2, h4]
    rw [hp] at hok
    exact ⟨e, he, Or.inl hok⟩
  | none =>
    rw [ht] at hget
    exact envSpecLookup_sound k idx w ci mode hget

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
