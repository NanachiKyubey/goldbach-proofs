import Goldbach.DoubleSieve6Data225GeometryD6Part53Cuts
import Goldbach.DoubleSieve6Data225GeometryD6Part53Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk261 : List (ChamberPacket 5) := [geometryD6Chunk261Packet]

theorem geometryD6Chunk261_checked : geometryD6Chunk261.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk261_misc
    geometryD6Chunk261_vertices_all geometryD6Chunk261_planes_all geometryD6Chunk261_pairs_all geometryD6Chunk261_rows_all, rfl⟩

end Goldbach.DS6.Finite
