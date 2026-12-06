import Goldbach.DoubleSieve6Data225GeometryD7Part38Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part38Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk186 : List (ChamberPacket 6) := [geometryD7Chunk186Packet]

theorem geometryD7Chunk186_checked : geometryD7Chunk186.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk186_misc
    geometryD7Chunk186_vertices_all geometryD7Chunk186_planes_all geometryD7Chunk186_pairs_all geometryD7Chunk186_rows_all, rfl⟩

end Goldbach.DS6.Finite
