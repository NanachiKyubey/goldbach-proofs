import Goldbach.DoubleSieve6Data225GeometryD7Part15DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part15DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk074 : List (ChamberPacket 6) := [geometryD7Chunk074Packet]

theorem geometryD7Chunk074_checked : geometryD7Chunk074.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk074_misc
    geometryD7Chunk074_vertices_all geometryD7Chunk074_planes_all geometryD7Chunk074_pairs_all geometryD7Chunk074_rows_all, rfl⟩

end Goldbach.DS6.Finite
