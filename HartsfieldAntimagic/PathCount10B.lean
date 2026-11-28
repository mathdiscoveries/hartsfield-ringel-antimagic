/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.PathCountsCore
import HartsfieldAntimagic.PathCount10A

/-!
# `P_10` Antimagic Count — Chunk B (Endpoint Pairs 10..18 of 36)

Pure-kernel reduction (`rfl`, zero `native_decide`, zero `sorry`) of `pathPair 10 a b`
summed over the second 9 ordered endpoint pairs `(2,4)..(2,9), (3,4)..(3,6)`.
-/

@[expose] public section

namespace HartsfieldAntimagic

def path10ChunkB : List (ℕ × ℕ) :=
  [(2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 4), (3, 5), (3, 6)]

theorem path10ChunkB_sum :
    (path10ChunkB.map fun p => pathPair 10 p.1 p.2).sum = 1816 := rfl

end HartsfieldAntimagic
