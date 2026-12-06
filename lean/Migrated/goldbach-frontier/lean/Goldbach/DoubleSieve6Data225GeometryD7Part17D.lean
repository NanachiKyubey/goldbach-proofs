import Goldbach.DoubleSieve6Data225GeometryD7Part17DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part17DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk084 : List (ChamberPacket 6) := [geometryD7Chunk084Packet]

theorem geometryD7Chunk084_checked : geometryD7Chunk084.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk084_misc
    geometryD7Chunk084_vertices_all geometryD7Chunk084_planes_all geometryD7Chunk084_pairs_all geometryD7Chunk084_rows_all, rfl⟩

end Goldbach.DS6.Finite
