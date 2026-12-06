import Goldbach.DoubleSieve6Data225GeometryD7Part09Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part09Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk041 : List (ChamberPacket 6) := [geometryD7Chunk041Packet]

theorem geometryD7Chunk041_checked : geometryD7Chunk041.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk041_misc
    geometryD7Chunk041_vertices_all geometryD7Chunk041_planes_all geometryD7Chunk041_pairs_all geometryD7Chunk041_rows_all, rfl⟩

end Goldbach.DS6.Finite
