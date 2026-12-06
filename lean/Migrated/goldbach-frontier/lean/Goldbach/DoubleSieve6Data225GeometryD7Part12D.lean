import Goldbach.DoubleSieve6Data225GeometryD7Part12DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part12DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk059 : List (ChamberPacket 6) := [geometryD7Chunk059Packet]

theorem geometryD7Chunk059_checked : geometryD7Chunk059.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk059_misc
    geometryD7Chunk059_vertices_all geometryD7Chunk059_planes_all geometryD7Chunk059_pairs_all geometryD7Chunk059_rows_all, rfl⟩

end Goldbach.DS6.Finite
