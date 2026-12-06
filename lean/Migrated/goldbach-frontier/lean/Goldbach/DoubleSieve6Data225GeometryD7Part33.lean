import Goldbach.DoubleSieve6Data225GeometryD7Part33Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part33Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk161 : List (ChamberPacket 6) := [geometryD7Chunk161Packet]

theorem geometryD7Chunk161_checked : geometryD7Chunk161.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk161_misc
    geometryD7Chunk161_vertices_all geometryD7Chunk161_planes_all geometryD7Chunk161_pairs_all geometryD7Chunk161_rows_all, rfl⟩

end Goldbach.DS6.Finite
