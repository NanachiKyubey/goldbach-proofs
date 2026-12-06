import Goldbach.DoubleSieve6Data225GeometryD7Part09DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part09DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk044 : List (ChamberPacket 6) := [geometryD7Chunk044Packet]

theorem geometryD7Chunk044_checked : geometryD7Chunk044.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk044_misc
    geometryD7Chunk044_vertices_all geometryD7Chunk044_planes_all geometryD7Chunk044_pairs_all geometryD7Chunk044_rows_all, rfl⟩

end Goldbach.DS6.Finite
