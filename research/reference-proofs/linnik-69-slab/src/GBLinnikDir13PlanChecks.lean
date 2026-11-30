import GBLinnikDir13GroupTable

open GBLinnikDir13Pure GBLinnikPolygon.Batch
namespace GBLinnikDir13

def betaAt : ℕ→ℕ
  | 0 => 60297884785751697106557771375797499784318
  | 1 => 4042161329732700402207985746777
  | _ => 40098339386291042594081

def lambdaAt : ℕ→ℕ
  | 0 => 11309751313816
  | 1 => 6194659850758
  | _ => 3852757057448

def rowCheck (i : Fin 104) : Bool :=
  (List.finRange (certifiedAt i).layers.size).all fun j =>
    (groupPackets[i.val]!).any (fun p => decide (groupCovers betaAt lambdaAt i j.val p))

def rowBlock (n s : ℕ) : Bool :=
  (List.range' n s).all fun i => rowCheck (Fin.ofNat 104 i)

theorem rowBlock_at {n s : ℕ} (h : rowBlock n s=true) (i : Fin 104)
    (hl : n ≤ i.val) (hu : i.val<n+s) : rowCheck i=true := by
  unfold rowBlock at h
  have h' := List.all_eq_true.mp h i.val (List.mem_range'_1.mpr ⟨hl,hu⟩)
  have hi : Fin.ofNat 104 i.val=i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  simpa only [hi] using h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : rowBlock 0 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : rowBlock 8 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : rowBlock 16 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : rowBlock 24 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : rowBlock 32 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : rowBlock 40 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p6 : rowBlock 48 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p7 : rowBlock 56 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p8 : rowBlock 64 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p9 : rowBlock 72 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p10 : rowBlock 80 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p11 : rowBlock 88 8=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p12 : rowBlock 96 8=true := by decide +kernel

theorem row_checked (i : Fin 104) : rowCheck i=true := by
  have hi := i.isLt
  by_cases h0 : i.val<8
  · exact rowBlock_at p0 i (by omega) h0
  by_cases h1 : i.val<16
  · exact rowBlock_at p1 i (by omega) h1
  by_cases h2 : i.val<24
  · exact rowBlock_at p2 i (by omega) h2
  by_cases h3 : i.val<32
  · exact rowBlock_at p3 i (by omega) h3
  by_cases h4 : i.val<40
  · exact rowBlock_at p4 i (by omega) h4
  by_cases h5 : i.val<48
  · exact rowBlock_at p5 i (by omega) h5
  by_cases h6 : i.val<56
  · exact rowBlock_at p6 i (by omega) h6
  by_cases h7 : i.val<64
  · exact rowBlock_at p7 i (by omega) h7
  by_cases h8 : i.val<72
  · exact rowBlock_at p8 i (by omega) h8
  by_cases h9 : i.val<80
  · exact rowBlock_at p9 i (by omega) h9
  by_cases h10 : i.val<88
  · exact rowBlock_at p10 i (by omega) h10
  by_cases h11 : i.val<96
  · exact rowBlock_at p11 i (by omega) h11

  exact rowBlock_at p12 i (by omega) hi

theorem group_at (i : Fin 104) (j : Fin (certifiedAt i).layers.size) :
    ∃ p ∈ groupPackets[i.val]!, groupCovers betaAt lambdaAt i j.val p := by
  have h := row_checked i
  unfold rowCheck at h
  obtain ⟨p,hp,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp h j (List.mem_finRange _))
  exact ⟨p,hp,of_decide_eq_true hd⟩

#print axioms group_at
end GBLinnikDir13
