/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.BSAShellLifting
public import HartsfieldAntimagic.MaxLeanSummary
public import HartsfieldAntimagic.NullstellensatzObstructions
public import HartsfieldAntimagic.RegularDeletion
public import HartsfieldAntimagic.TreeCensus

import Mathlib.Tactic.FinCases

/-!
# Closed Instantiation Witnesses for `HartsfieldAntimagic`

Closed concrete instantiations of the universally quantified theorems in
`HartsfieldAntimagic`, verifying non-vacuity inside the Lean 4 kernel without
modifying any proof module.
-/

@[expose] public section

namespace HartsfieldAntimagic.Witnesses

private lemma hloop1 : ∀ (i : Fin 5) (b : Bool),
    graftedHoleJumpParent 1 i ≠ Sum.inr (i, b) := fun i b h => by
  have hlt := graftedHoleJumpDepth_lt 1 i b
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

private lemma hnorev1 : ∀ p₁ p₂ : Fin 5 × Bool,
    ¬(graftedHoleJumpParent 1 p₁.1 = Sum.inr p₂ ∧
      graftedHoleJumpParent 1 p₂.1 = Sum.inr p₁) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ⟨h1, h2⟩
  have hlt1 := graftedHoleJumpDepth_lt 1 i₁ b₁
  have hlt2 := graftedHoleJumpDepth_lt 1 i₂ b₂
  rw [h1] at hlt1
  rw [h2] at hlt2
  omega

private lemma hg1 : IsEvenChildrenGrafting (holeJumpStar 1) (graftedHoleJumpTree 1) 5
    (graftedHoleJumpParent 1) (Equiv.refl _) :=
  graftedGraph_isEvenChildrenGrafting (holeJumpStar 1) (graftedHoleJumpParent 1)
    (Equiv.refl _) hloop1 hnorev1

/-- Closed instantiation of `regular_zero_shift_deletion` on `K_3`. -/
theorem regular_zero_shift_deletion_nonvacuous :
    antimagicCount (⊤ : SimpleGraph (Fin 3)) =
      ∑ e : (⊤ : SimpleGraph (Fin 3)).edgeSet,
        antimagicCount ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e.1}) :=
  regular_zero_shift_deletion (⊤ : SimpleGraph (Fin 3))
    (completeGraph_isRegularOfDegree 3)
    (by rw [completeGraph_edgeFinset_card 3]; decide)

/-- Closed instantiation of `prop_census_extremal_trees` on `P_4`. -/
theorem prop_census_extremal_trees_nonvacuous :
    antimagicCount (pathGraph 4) ≤ antimagicCount (pathGraph 4) :=
  (prop_census_extremal_trees (pathGraph 4) (pathGraph_isTree 3)
    (by simp) (by simp)).1.1

/-- Closed instantiation of `bsa_modular_shell_lifting` on `T_1`. -/
theorem bsa_modular_shell_lifting_nonvacuous :
    ∃ f : EdgeLabeling (graftedHoleJumpTree 1),
      IsModAntimagicLabeling (graftedHoleJumpTree 1) f :=
  ⟨_, bsa_modular_shell_lifting hg1 (holeJumpStar_isBSALabeling 1 (by decide))⟩

/-- Closed instantiation of `holeJumpStar_isBSALabeling` at `k = 1`. -/
theorem holeJumpStar_isBSALabeling_nonvacuous :
    IsBSALabeling (holeJumpStar 1) (3 * 1 + 2) (holeJumpBSALabeling 1) :=
  holeJumpStar_isBSALabeling 1 (by decide)

/-- Closed instantiation of `graftedHoleJump_odd_and_even_antimagic` at `k = 1`. -/
theorem graftedHoleJump_odd_and_even_antimagic_nonvacuous :
    IsAntimagic (graftedHoleJumpTree 1) :=
  (graftedHoleJump_odd_and_even_antimagic 1 (by decide)).2.2.1

/-- Closed instantiation of `graftedHoleJump_both_invariants` at `k = 1`. -/
theorem graftedHoleJump_both_invariants_nonvacuous :
    ∃ v, (graftedHoleJumpTree 1).degree v = 3 :=
  (graftedHoleJump_both_invariants 1 (by decide)).1.2.1

/-- Closed instantiation of `graftedHoleJump_both_outside_all_classes` at `k = 1`. -/
theorem graftedHoleJump_both_outside_all_classes_nonvacuous :
    ¬ClassAtMostOneDeg2 (graftedHoleJumpTree 1) :=
  (graftedHoleJump_both_outside_all_classes 1 (by decide)).1.1

/-- Closed instantiation of `bsa_grafted_isAntimagic` on `T_1`. -/
theorem bsa_grafted_isAntimagic_nonvacuous :
    IsAntimagic (graftedHoleJumpTree 1) :=
  bsa_grafted_isAntimagic hg1 (holeJumpStar_isBSACore 1 (by decide))

/-- Closed instantiation of `even_order_zero_mod_leaf_extension` on `T_1`. -/
theorem even_order_zero_mod_leaf_extension_nonvacuous :
    ∃ (v0 : HoleJumpVert 1 ⊕ (Fin 5 × Bool)),
      ∀ [Fintype (leafExtendGraph (graftedHoleJumpTree 1) v0).edgeSet],
        IsAntimagic (leafExtendGraph (graftedHoleJumpTree 1) v0) := by
  have hTree : (graftedHoleJumpTree 1).IsTree :=
    hg1.isTree_of_depth (holeJumpStar_isTree 1) (graftedHoleJumpDepth 1)
      (graftedHoleJumpDepth_lt 1)
  have hm2 : 2 ≤ (graftedHoleJumpTree 1).edgeFinset.card := by
    rw [hg1.card_edgeFinset, holeJumpStar_edgeFinset_card]
    omega
  obtain ⟨v0, _, hext⟩ := even_order_zero_mod_leaf_extension (graftedHoleJumpTree 1)
    hTree.connected hm2
    (bsa_modular_shell_lifting hg1 (holeJumpStar_isBSALabeling 1 (by decide)))
  exact ⟨v0, hext⟩

/-- Closed instantiation of `path_isBSACore` at `t = 1`. -/
theorem path_isBSACore_nonvacuous :
    IsBSACore (pathGraph (2 * 1 + 1)) 1 :=
  path_isBSACore 1 (by decide)

/-- Closed instantiation of `subdivStar_isBSACore` at `s = 1`. -/
theorem subdivStar_isBSACore_nonvacuous :
    IsBSACore (subdivStar 1) (2 * 1 + 1) :=
  subdivStar_isBSACore 1 (by decide)

/-- Closed instantiation of `holeJump_sum_leg0` at `k = 1`, `v = 0`. -/
theorem holeJump_sum_leg0_nonvacuous :
    signedVertexSum (holeJumpStar 1) (holeJumpBSALabeling 1) (Sum.inl ⟨0, by decide⟩) =
      ((3 * 1 + 1 : ℕ) : ℤ) := by
  simpa using holeJump_sum_leg0 1 (by decide) ⟨0, by decide⟩

/-- Closed instantiation of `graftedHoleJump_zero_mod_and_ext_antimagic` at `k = 1`. -/
theorem graftedHoleJump_zero_mod_and_ext_antimagic_nonvacuous :
    (graftedHoleJumpExtTree 1).IsTree :=
  (graftedHoleJump_zero_mod_and_ext_antimagic 1 (by decide)).2.1

/-- Closed instantiation of `regular_edgeTransitive_deletion` on `K_3`. -/
theorem regular_edgeTransitive_deletion_nonvacuous :
    antimagicCount (⊤ : SimpleGraph (Fin 3)) =
      (⊤ : SimpleGraph (Fin 3)).edgeFinset.card *
        antimagicCount ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}) :=
  regular_edgeTransitive_deletion (⊤ : SimpleGraph (Fin 3))
    (completeGraph_isRegularOfDegree 3)
    (completeGraph_isEdgeTransitive 3)
    ⟨s((0 : Fin 3), 1), by simp⟩

/-- Closed instantiation of `antimagicCount_cycleGraph` at `n = 3`. -/
theorem antimagicCount_cycleGraph_nonvacuous :
    antimagicCount (cycleGraph 3) = 3 * antimagicCount (pathGraph 3) :=
  antimagicCount_cycleGraph 3 (by decide)

/-- Closed instantiation of `antimagicCount_completeGraph` at `n = 3`. -/
theorem antimagicCount_completeGraph_nonvacuous :
    antimagicCount (⊤ : SimpleGraph (Fin 3)) =
      Nat.choose 3 2 *
        antimagicCount ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}) :=
  antimagicCount_completeGraph 3 ⟨s((0 : Fin 3), 1), by simp⟩

/-- Closed instantiation of `antimagicCount_starGraph` at `m = 2`. -/
theorem antimagicCount_starGraph_nonvacuous :
    antimagicCount (starGraph 2) = Nat.factorial 2 :=
  antimagicCount_starGraph 2 (by decide)

/-- Closed instantiation of `hefetzDegreeGap_le_zero_iff` at `(n, m) = (2, 2)`. -/
theorem hefetzDegreeGap_le_zero_iff_nonvacuous :
    hefetzDegreeGap 2 2 ≤ 0 ↔ 2 ≤ 2 :=
  hefetzDegreeGap_le_zero_iff (n := 2) (m := 2) (by decide)

/-- Closed instantiation of `no_box_monomial_of_degreeGap_pos` at `(n, m) = (3, 2)`. -/
theorem no_box_monomial_of_degreeGap_pos_nonvacuous :
    0 < hefetzDegreeGap 3 2 ∧
      Finsupp.degree (0 : Fin 2 →₀ ℕ) ≠ Nat.choose 2 2 + Nat.choose 3 2 :=
  ⟨by unfold hefetzDegreeGap; decide,
    no_box_monomial_of_degreeGap_pos (n := 3) (m := 2)
      (by unfold hefetzDegreeGap; decide)
      (0 : Fin 2 →₀ ℕ)
      (by intro i; simp)⟩

/-- Closed instantiation of `hefetzDegreeGap_isTree` on `P_3`. -/
theorem hefetzDegreeGap_isTree_nonvacuous :
    hefetzDegreeGap 3 (pathGraph 3).edgeFinset.card = (3 : ℤ) - 1 ∧
      0 < hefetzDegreeGap 3 (pathGraph 3).edgeFinset.card :=
  hefetzDegreeGap_isTree (n := 3) (by decide) (pathGraph 3) (pathGraph_isTree 2)

/-- Closed instantiation of `hefetzBoxCoeff_eq_zero_of_signReversingAut` on `C_4`. -/
theorem hefetzBoxCoeff_eq_zero_of_signReversingAut_nonvacuous :
    hefetzBoxCoeff 4 (vertexDiffPoly (cycleGraph 4) (cycleEdgeEquiv 4 (by decide))) = 0 := by
  let φ : cycleGraph 4 ≃g cycleGraph 4 :=
    { toEquiv := Equiv.swap (1 : Fin 4) 3
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  have hsignV : (Equiv.Perm.sign φ.toEquiv : ℤ) = -1 := by
    change (Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 3) : ℤ) = -1
    rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
    rfl
  let e0 := cycleEdgeEquiv 4 (by decide)
  have hαE : e0.trans ((Iso.edgeEquiv φ).trans e0.symm) = (Fin.revPerm : Equiv.Perm (Fin 4)) := by
    ext j
    have heq : e0 ((e0.trans ((Iso.edgeEquiv φ).trans e0.symm)) j) = e0 (Fin.revPerm j) := by
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      apply Subtype.ext
      fin_cases j <;> decide
    exact congrArg Fin.val (e0.injective heq)
  refine hefetzBoxCoeff_eq_zero_of_signReversingAut (cycleGraph 4) e0 φ ?_
  rw [hsignV, hαE, sign_fin_revPerm]
  decide

/-- Closed instantiation of `evenCycle_hefetzBoxCoeff_eq_zero` at `k = 2`. -/
theorem evenCycle_hefetzBoxCoeff_eq_zero_nonvacuous :
    hefetzBoxCoeff (2 * 2)
      (vertexDiffPoly (cycleGraph (2 * 2)) (cycleEdgeEquiv (2 * 2) (by decide))) = 0 :=
  evenCycle_hefetzBoxCoeff_eq_zero 2 (by decide) (cycleEdgeEquiv (2 * 2) (by decide))

end HartsfieldAntimagic.Witnesses
