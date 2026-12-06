import Goldbach.DoubleSieve6Data225GeometryD7Part10Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part10Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk046 : List (ChamberPacket 6) := [geometryD7Chunk046Packet]

theorem geometryD7Chunk046_checked : geometryD7Chunk046.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk046_misc
    geometryD7Chunk046_vertices_all geometryD7Chunk046_planes_all geometryD7Chunk046_pairs_all geometryD7Chunk046_rows_all, rfl⟩

end Goldbach.DS6.Finite
