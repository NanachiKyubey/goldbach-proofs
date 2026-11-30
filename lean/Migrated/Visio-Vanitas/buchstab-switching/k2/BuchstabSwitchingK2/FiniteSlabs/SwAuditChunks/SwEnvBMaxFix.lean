import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envBMaxEntries : List (Nat × Nat × EnvWin × Nat) := [
  (5, 1740, (⟨309, 4⟩, ⟨35, 1⟩, ⟨349, 8⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (6, 225, (⟨1257, 16⟩, ⟨1139, 32⟩, ⟨709, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (7, 712, (⟨1321, 16⟩, ⟨1197, 32⟩, ⟨745, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (7, 975, (⟨671, 8⟩, ⟨38, 1⟩, ⟨379, 8⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (7, 1418, (⟨1363, 16⟩, ⟨1235, 32⟩, ⟨769, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (7, 1430, (⟨341, 4⟩, ⟨309, 8⟩, ⟨385, 8⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (8, 311, (⟨5537, 64⟩, ⟨5017, 128⟩, ⟨3121, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (8, 339, (⟨5539, 64⟩, ⟨5019, 128⟩, ⟨3123, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (8, 1128, (⟨1405, 16⟩, ⟨1273, 32⟩, ⟨793, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (8, 1140, (⟨2811, 32⟩, ⟨2547, 64⟩, ⟨1587, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (8, 1141, (⟨2811, 32⟩, ⟨2547, 64⟩, ⟨1587, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (8, 1449, (⟨1427, 16⟩, ⟨1293, 32⟩, ⟨805, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (8, 1461, (⟨357, 4⟩, ⟨647, 16⟩, ⟨403, 8⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (8, 1462, (⟨357, 4⟩, ⟨647, 16⟩, ⟨403, 8⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (9, 183, (⟨1449, 16⟩, ⟨1313, 32⟩, ⟨817, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (9, 486, (⟨1469, 16⟩, ⟨1331, 32⟩, ⟨829, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (9, 492, (⟨2939, 32⟩, ⟨2663, 64⟩, ⟨1659, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (9, 694, (⟨1491, 16⟩, ⟨1351, 32⟩, ⟨847, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (9, 700, (⟨373, 4⟩, ⟨169, 4⟩, ⟨53, 1⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 19, (⟨767, 8⟩, ⟨695, 16⟩, ⟨109, 2⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 84, (⟨389, 4⟩, ⟨705, 16⟩, ⟨221, 4⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 167, (⟨197, 2⟩, ⟨357, 8⟩, ⟨56, 1⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 292, (⟨1597, 16⟩, ⟨1447, 32⟩, ⟨907, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 298, (⟨799, 8⟩, ⟨181, 4⟩, ⟨227, 4⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 428, (⟨405, 4⟩, ⟨367, 8⟩, ⟨115, 2⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 547, (⟨205, 2⟩, ⟨743, 16⟩, ⟨233, 4⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 549, (⟨205, 2⟩, ⟨32047, 800⟩, ⟨18197, 400⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (10, 553, (⟨1641, 16⟩, ⟨1487, 32⟩, ⟨933, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 555, (⟨1641, 16⟩, ⟨64117, 1600⟩, ⟨36417, 800⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (10, 639, (⟨831, 8⟩, ⟨753, 16⟩, ⟨59, 1⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (10, 641, (⟨831, 8⟩, ⟨32493, 800⟩, ⟨18443, 400⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (11, 91, (⟨213, 2⟩, ⟨96501, 2000⟩, ⟨60501, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (11, 93, (⟨213, 2⟩, ⟨4163523, 100000⟩, ⟨2363523, 50000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (11, 96, (⟨1705, 16⟩, ⟨36, 1⟩, ⟨193127, 4000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (11, 97, (⟨1705, 16⟩, ⟨193127, 4000⟩, ⟨121127, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (11, 273, (⟨437, 4⟩, ⟨99001, 2000⟩, ⟨31063, 500⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (11, 275, (⟨437, 4⟩, ⟨4268273, 100000⟩, ⟨2424523, 50000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (11, 514, (⟨927, 8⟩, ⟨313, 8⟩, ⟨105001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (11, 515, (⟨927, 8⟩, ⟨105001, 2000⟩, ⟨16469, 250⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (11, 517, (⟨927, 8⟩, ⟨4527773, 100000⟩, ⟨2571523, 50000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (11, 519, (⟨927, 8⟩, ⟨418001, 10000⟩, ⟨27797, 625⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12),
  (12, 324, (⟨537, 4⟩, ⟨179, 4⟩, ⟨7586, 125⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 325, (⟨537, 4⟩, ⟨7586, 125⟩, ⟨38313, 500⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 396, (⟨1085, 8⟩, ⟨181, 4⟩, ⟨61313, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 397, (⟨1085, 8⟩, ⟨61313, 1000⟩, ⟨9672, 125⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 398, (⟨1085, 8⟩, ⟨181, 4⟩, ⟨2631949, 50000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (12, 399, (⟨1085, 8⟩, ⟨2631949, 50000⟩, ⟨1500699, 25000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (12, 400, (⟨1085, 8⟩, ⟨181, 4⟩, ⟨242313, 5000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (12, 401, (⟨1085, 8⟩, ⟨242313, 5000⟩, ⟨32297, 625⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (12, 456, (⟨1095, 8⟩, ⟨365, 8⟩, ⟨123751, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 457, (⟨1095, 8⟩, ⟨123751, 2000⟩, ⟨39063, 500⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 528, (⟨553, 4⟩, ⟨369, 8⟩, ⟨125001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 529, (⟨553, 4⟩, ⟨125001, 2000⟩, ⟨19719, 250⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (12, 530, (⟨553, 4⟩, ⟨369, 8⟩, ⟨5365773, 100000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (12, 531, (⟨553, 4⟩, ⟨5365773, 100000⟩, ⟨3059523, 50000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6),
  (12, 532, (⟨553, 4⟩, ⟨369, 8⟩, ⟨494001, 10000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (12, 533, (⟨553, 4⟩, ⟨494001, 10000⟩, ⟨32922, 625⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9),
  (13, 0, (⟨279, 2⟩, ⟨93, 2⟩, ⟨63063, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3),
  (13, 1, (⟨279, 2⟩, ⟨63063, 1000⟩, ⟨39813, 500⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3)
]

def checkEnvBMaxEntry (p : Nat × Nat × EnvWin × Nat) : Bool :=
  match (envTabOfChunk p.1).get p.2.1 with
  | some e => checkEnvFast4 p.2.2.2 p.2.2.1 e
  | none => false

private theorem envBMaxEntries_ok : envBMaxEntries.all checkEnvBMaxEntry = true := by decide +kernel

def envBMaxLookupAux : List (Nat × Nat × EnvWin × Nat) → Nat → Nat → Option (EnvWin × Nat)
  | [], _, _ => none
  | (k', i', w, ci) :: rest, k, i =>
    if k' == k && i' == i then some (w, ci) else envBMaxLookupAux rest k i

private theorem envBMaxLookupAux_sound : ∀ (xs : List (Nat × Nat × EnvWin × Nat)) (k idx : Nat) (w : EnvWin) (ci : Nat),
    xs.all checkEnvBMaxEntry = true → envBMaxLookupAux xs k idx = some (w, ci) →
    ∃ e, (envTabOfChunk k).get idx = some e ∧ checkEnvFast4 ci w e = true
  | [], _, _, _, _, _, hget => nomatch hget
  | (k', i', w', ci') :: rest, k, idx, w, ci, hall, hget => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold envBMaxLookupAux at hget
    split at hget
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      injection hget with h1; injection h1 with hw hci
      subst hw; subst hci; rw [← heq.1, ← heq.2]
      have h := hall.1
      unfold checkEnvBMaxEntry at h
      cases he : (envTabOfChunk k').get i' with
      | none => rw [he] at h; exact False.elim (Bool.false_ne_true h)
      | some e => rw [he] at h; exact ⟨e, rfl, h⟩
    · exact envBMaxLookupAux_sound rest k idx w ci hall.2 hget

def envLookupBMax (k idx : Nat) : Option (EnvWin × Nat × Nat) :=
  match envBMaxLookupAux envBMaxEntries k idx with
  | some (w, ci) => some (w, ci, 4)
  | none => envLookupAll k idx

theorem envLookupBMax_sound (k idx : Nat) (w : EnvWin) (ci mode : Nat)
    (hk : 1 ≤ k ∧ k ≤ 18)
    (hget : envLookupBMax k idx = some (w, ci, mode)) :
    ∃ e, (envTabOfChunk k).get idx = some e ∧
      (checkEnvFast4 ci w e = true ∨ checkEnvFast3 ci w e = true ∨ checkEnvFast22 ci w e = true) := by
  unfold envLookupBMax at hget
  cases hb : envBMaxLookupAux envBMaxEntries k idx with
  | some p =>
    rw [hb] at hget
    obtain ⟨e, he, hok⟩ := envBMaxLookupAux_sound envBMaxEntries k idx p.1 p.2 envBMaxEntries_ok hb
    have hp : p = (w, ci) := by cases p; injection hget with h1; injection h1 with h2 h3; injection h3 with h4 _; rw [h2, h4]
    rw [hp] at hok
    exact ⟨e, he, Or.inl hok⟩
  | none =>
    rw [hb] at hget
    exact envLookupAll_sound k idx w ci mode hk hget

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
