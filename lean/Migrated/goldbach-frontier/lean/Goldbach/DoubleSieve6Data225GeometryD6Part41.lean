import Goldbach.DoubleSieve6Data225GeometryD6Part41Cuts
import Goldbach.DoubleSieve6Data225GeometryD6Part41Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk201 : List (ChamberPacket 5) := [geometryD6Chunk201Packet]

theorem geometryD6Chunk201_checked : geometryD6Chunk201.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk201_misc
    geometryD6Chunk201_vertices_all geometryD6Chunk201_planes_all geometryD6Chunk201_pairs_all geometryD6Chunk201_rows_all, rfl⟩

end Goldbach.DS6.Finite
