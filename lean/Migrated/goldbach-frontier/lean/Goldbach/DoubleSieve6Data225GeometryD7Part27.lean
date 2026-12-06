import Goldbach.DoubleSieve6Data225GeometryD7Part27Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part27Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk131 : List (ChamberPacket 6) := [geometryD7Chunk131Packet]

theorem geometryD7Chunk131_checked : geometryD7Chunk131.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk131_misc
    geometryD7Chunk131_vertices_all geometryD7Chunk131_planes_all geometryD7Chunk131_pairs_all geometryD7Chunk131_rows_all, rfl⟩

end Goldbach.DS6.Finite
