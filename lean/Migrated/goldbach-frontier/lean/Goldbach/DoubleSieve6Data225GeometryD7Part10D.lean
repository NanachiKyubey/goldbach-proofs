import Goldbach.DoubleSieve6Data225GeometryD7Part10DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part10DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk049 : List (ChamberPacket 6) := [geometryD7Chunk049Packet]

theorem geometryD7Chunk049_checked : geometryD7Chunk049.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk049_misc
    geometryD7Chunk049_vertices_all geometryD7Chunk049_planes_all geometryD7Chunk049_pairs_all geometryD7Chunk049_rows_all, rfl⟩

end Goldbach.DS6.Finite
