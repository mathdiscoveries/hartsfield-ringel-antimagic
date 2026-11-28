/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.PathCountsCore
import HartsfieldAntimagic.PathCount10C

/-!
# `P_10` Antimagic Count — Chunk D (Endpoint Pairs 28..36 of 36)

Pure-kernel reduction (`rfl`, zero `native_decide`, zero `sorry`) of `pathPair 10 a b`
summed over the final 9 ordered endpoint pairs `(5,7)..(5,9), (6,7)..(6,9), (7,8), (7,9), (8,9)`.
-/

@[expose] public section

namespace HartsfieldAntimagic

def path10ChunkD : List (ℕ × ℕ) :=
  [(5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]

theorem path10ChunkD_sum :
    (path10ChunkD.map fun p => pathPair 10 p.1 p.2).sum = 449 := rfl

end HartsfieldAntimagic
