import Goldbach.DoubleSieve6Data225GeometryD6Part33Cuts
import Goldbach.DoubleSieve6Data225GeometryD6Part33Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk161 : List (ChamberPacket 5) := [geometryD6Chunk161Packet]

theorem geometryD6Chunk161_checked : geometryD6Chunk161.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk161_misc
    geometryD6Chunk161_vertices_all geometryD6Chunk161_planes_all geometryD6Chunk161_pairs_all geometryD6Chunk161_rows_all, rfl⟩

end Goldbach.DS6.Finite
