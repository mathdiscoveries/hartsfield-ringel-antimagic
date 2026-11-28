/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.PathCountsCore
import HartsfieldAntimagic.PathCount10B

/-!
# `P_10` Antimagic Count — Chunk C (Endpoint Pairs 19..27 of 36)

Pure-kernel reduction (`rfl`, zero `native_decide`, zero `sorry`) of `pathPair 10 a b`
summed over the third 9 ordered endpoint pairs `(3,7)..(3,9), (4,5)..(4,9), (5,6)`.
-/

@[expose] public section

namespace HartsfieldAntimagic

def path10ChunkC : List (ℕ × ℕ) :=
  [(3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6)]

theorem path10ChunkC_sum :
    (path10ChunkC.map fun p => pathPair 10 p.1 p.2).sum = 874 := rfl

end HartsfieldAntimagic
