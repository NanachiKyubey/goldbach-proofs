import Goldbach.DoubleSieve6Data225GeometryD7Part38DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part38DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk189 : List (ChamberPacket 6) := [geometryD7Chunk189Packet]

theorem geometryD7Chunk189_checked : geometryD7Chunk189.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk189_misc
    geometryD7Chunk189_vertices_all geometryD7Chunk189_planes_all geometryD7Chunk189_pairs_all geometryD7Chunk189_rows_all, rfl⟩

end Goldbach.DS6.Finite
