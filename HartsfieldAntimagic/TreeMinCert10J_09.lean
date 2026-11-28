/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.TreeCatalogData
public import HartsfieldAntimagic.TreeMinEval
public import HartsfieldAntimagic.TreeMinCert10J_07
public import HartsfieldAntimagic.TreeMinCert10J_08

public section

namespace HartsfieldAntimagic

set_option maxRecDepth 4096

def wit_10_85 : WNode := .br [(1, wit_10_85_r1), (2, wit_10_85_r2), (3, wit_10_85_r3), (4, wit_10_85_r4), (5, wit_10_85_r5), (6, wit_10_85_r6), (7, wit_10_85_r7), (8, wit_10_85_r8), (9, wit_10_85_r9)]
theorem bound_10_85 : Nat.ble 10893 (evalPlan plan_10_85 9 wit_10_85) = true := by
  dsimp only [wit_10_85]
  rw [evalPlan_br_none _ _ _ rfl rfl rfl]
  simp only [sumRootBranches, br_10_85_r1, br_10_85_r2, br_10_85_r3, br_10_85_r4, br_10_85_r5, br_10_85_r6, br_10_85_r7, br_10_85_r8, br_10_85_r9]
  rfl

end HartsfieldAntimagic
