/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.BSAShellLifting
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Structural Invariants, Zero-Modulus Identification, and Prior-Class Exclusion for `{T_k}` and `{T_k'}`

Pure-kernel Lean 4 formalization of the three previously written-only claims on the infinite
families `T_k` (order `6k + 15`) and `T_k'` (order `6k + 16`) for all `k ≥ 1`:

- **Proposition `prop:zero` (`graftedHoleJump_zero_mod_unique`, `graftedHoleJumpExtTree_isAntimagic`):**
  For every `k ≥ 1`, `x_{3k}` is the unique vertex of `T_k` whose lifted vertex sum is divisible
  by `6k + 15`, and `T_k' = leafExtendGraph T_k x_{3k}` is an antimagic tree of order `6k + 16`.
- **Proposition `prop:outside` (`graftedHoleJump_invariants_all`, `graftedHoleJumpTree_invariants`, `graftedHoleJumpExtTree_invariants`):**
  For every `k ≥ 1`, the Comparator-selected theorem `graftedHoleJump_invariants_all` proves
  the aggregate structural invariants for both `T_k` and `T_k'`: degree bounds (`≤ 3`, max
  degree `3`), degree multiplicities (`6k + 1` / `6k` vertices of degree `2`, `6` / `7` of
  degree `3`, `8` / `9` leaves), adjacent degree-`2` pair, adjacent degree-`3` pair,
  even-degree induced forest with at least `3` connected components, branch vertex `c = x_0`
  of degree `3` with no leaf neighbor, no simple path containing all degree-`3` vertices,
  and exact diameter `6k + 5`. The pointwise vertex-degree formulas
  (`graftedHoleJumpTree_degree` and `graftedHoleJumpExtTree_degree`) are proved separately in
  this module and axiom-checked in `Verify.lean`, outside the 31-theorem Comparator selection.
- **Corollary `cor:outside` (`graftedHoleJumpTree_outside_all_classes`,
  `graftedHoleJumpExtTree_outside_all_classes`):**
  For every `k ≥ 1`, neither `T_k` nor `T_k'` satisfies the hypotheses of any of the ten
  published antimagic tree classes listed in Table `tab:classes`.
-/

@[expose] public section

open Finset

namespace HartsfieldAntimagic

/-! ## Section 1: Proposition `prop:zero` — Unique Zero-Modulus Vertex `x_{3k}` and `T_k'` -/

section ZeroModIdentification

/-- Vertex type of the odd-order 2-level grafted tree `T_k` (`6k + 15` vertices). -/
abbrev GraftedHoleJumpVert (k : ℕ) := HoleJumpVert k ⊕ (Fin 5 × Bool)

/-- The canonical even-children grafting structure witnessing `graftedHoleJumpTree k` (`T_k`). -/
theorem graftedHoleJump_isEvenChildrenGrafting (k : ℕ) :
    IsEvenChildrenGrafting (holeJumpStar k) (graftedHoleJumpTree k) 5
      (graftedHoleJumpParent k) (Equiv.refl _) := by
  refine graftedGraph_isEvenChildrenGrafting (holeJumpStar k) (graftedHoleJumpParent k)
    (Equiv.refl _) (fun i b h => ?_) (fun p₁ p₂ => ?_)
  · have hlt := graftedHoleJumpDepth_lt k i b
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  · rcases p₁ with ⟨i₁, b₁⟩
    rcases p₂ with ⟨i₂, b₂⟩
    rintro ⟨h1, h2⟩
    simp only [Equiv.refl_apply] at h1 h2
    have hlt1 := graftedHoleJumpDepth_lt k i₁ b₁
    have hlt2 := graftedHoleJumpDepth_lt k i₂ b₂
    rw [h1] at hlt1
    rw [h2] at hlt2
    omega

/-- `T_k` is a tree for every `k : ℕ`. -/
theorem graftedHoleJumpTree_isTree (k : ℕ) [Fintype (graftedHoleJumpTree k).edgeSet] :
    (graftedHoleJumpTree k).IsTree :=
  (graftedHoleJump_isEvenChildrenGrafting k).isTree_of_depth (holeJumpStar_isTree k)
    (graftedHoleJumpDepth k) (graftedHoleJumpDepth_lt k)

/-- `T_k` has exactly `6k + 15` vertices. -/
theorem graftedHoleJumpVert_card (k : ℕ) :
    Fintype.card (GraftedHoleJumpVert k) = 6 * k + 15 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]

/-- `T_k` has exactly `6k + 14` edges. -/
theorem graftedHoleJumpTree_edgeFinset_card (k : ℕ) [Fintype (graftedHoleJumpTree k).edgeSet] :
    (graftedHoleJumpTree k).edgeFinset.card = 6 * k + 14 := by
  rw [(graftedHoleJump_isEvenChildrenGrafting k).card_edgeFinset, holeJumpStar_edgeFinset_card]
  omega

/-- The explicit lifted labeling `φ_k` of `T_k` obtained from `ψ_k` on `S(6k, 2, 2)`. -/
noncomputable def graftedHoleJumpLiftLabeling (k : ℕ) :
    EdgeLabeling (graftedHoleJumpTree k) :=
  let hpar_inr : ∀ {i : Fin 5} {q : Fin 5 × Bool},
      graftedHoleJumpParent k i = Sum.inr q → i.1 ≠ 0 ∧ q.1.1 = 0 := fun {i} {q} heq =>
    if h0 : i.1 = 0 then
      have e0 : graftedHoleJumpParent k i =
          Sum.inl (Sum.inl ⟨6 * k, Nat.lt_succ_self (6 * k)⟩) := ite_eq_left h0
      False.elim (Sum.inl_ne_inr (e0.symm.trans heq))
    else
      have s0 : graftedHoleJumpParent k i =
          (if i.1 = 1 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, false)
           else if i.1 = 2 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, true)
           else if i.1 = 3 then Sum.inl (Sum.inr (⟨0, Nat.zero_lt_succ 1⟩, true))
           else Sum.inl (Sum.inr (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, true))) :=
        ite_eq_right h0
      if h1 : i.1 = 1 then
        have e1 : graftedHoleJumpParent k i =
            Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, false) := s0.trans (ite_eq_left h1)
        ⟨h0, (congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj (e1.symm.trans heq)))).symm⟩
      else
        have s1 : graftedHoleJumpParent k i =
            (if i.1 = 2 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, true)
             else if i.1 = 3 then Sum.inl (Sum.inr (⟨0, Nat.zero_lt_succ 1⟩, true))
             else Sum.inl (Sum.inr (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, true))) :=
          s0.trans (ite_eq_right h1)
        if h2 : i.1 = 2 then
          have e2 : graftedHoleJumpParent k i =
              Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, true) := s1.trans (ite_eq_left h2)
          ⟨h0, (congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj (e2.symm.trans heq)))).symm⟩
        else
          have s2 : graftedHoleJumpParent k i =
              (if i.1 = 3 then Sum.inl (Sum.inr (⟨0, Nat.zero_lt_succ 1⟩, true))
               else Sum.inl (Sum.inr (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, true))) :=
            s1.trans (ite_eq_right h2)
          if h3 : i.1 = 3 then
            have e3 : graftedHoleJumpParent k i =
                Sum.inl (Sum.inr (⟨0, Nat.zero_lt_succ 1⟩, true)) := s2.trans (ite_eq_left h3)
            False.elim (Sum.inl_ne_inr (e3.symm.trans heq))
          else
            have e4 : graftedHoleJumpParent k i =
                Sum.inl (Sum.inr (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, true)) :=
              s2.trans (ite_eq_right h3)
            False.elim (Sum.inl_ne_inr (e4.symm.trans heq))
  bsaShellLiftLabeling (q := 3 * k + 2)
    ({ loopless_graft := fun _ _ h => (hpar_inr h).1 (hpar_inr h).2
       no_reverse_edge := fun _ _ h => (hpar_inr h.2).1 (hpar_inr h.1).2
       adj_iff := fun _ _ => Iff.rfl } :
      IsEvenChildrenGrafting (holeJumpStar k) (graftedHoleJumpTree k) 5
        (graftedHoleJumpParent k) (Equiv.refl _))
    (holeJumpBSALabeling k)

/-- The midpoint vertex `x_{3k}` along the long leg of `S(6k, 2, 2)` inside `T_k`. -/
def graftedHoleJumpZeroVertex (k : ℕ) : GraftedHoleJumpVert k :=
  Sum.inl (Sum.inl ⟨3 * k,
    Nat.lt_succ_of_le (Nat.mul_le_mul_right k
      (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 3)))))⟩)

/-- The explicit even-order tree `T_k'` of order `6k + 16`: `T_k` with one pendant leaf
attached at `x_{3k}`. -/
abbrev graftedHoleJumpExtTree (k : ℕ) : SimpleGraph (Option (GraftedHoleJumpVert k)) :=
  leafExtendGraph (graftedHoleJumpTree k) (graftedHoleJumpZeroVertex k)

/-- Core vertex sums of the BSA shell-lifting labeling agree modulo `2q + 2r + 1` with the
signed vertex sums of the core BSA labeling `ψ`. -/
theorem bsaShellLiftLabeling_vertexSum_inl_zmod {V1 V2 : Type*}
    [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2]
    {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {T : SimpleGraph (V1 ⊕ V2)} [Fintype T.edgeSet]
    {q r : ℕ} {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    {ψ : SignedEdgeLabeling T1} (hψ : IsBSALabeling T1 q ψ) (v : V1) :
    ((vertexSum T (bsaShellLiftLabeling (q := q) hg ψ) (Sum.inl v) : ℕ) :
        ZMod (2 * q + 2 * r + 1)) =
      (signedVertexSum T1 ψ v : ZMod (2 * q + 2 * r + 1)) := by
  set φ := bsaShellLiftLabeling (q := q) hg ψ
  set M : ℕ := 2 * q + 2 * r + 1
  have hψ_bounds : ∀ e1 : T1.edgeSet, -(q : ℤ) ≤ ψ e1 ∧ ψ e1 ≤ (q : ℤ) ∧ ψ e1 ≠ 0 :=
    fun e1 => mem_signedShell.mp (hψ.edge_bij.1 (Set.mem_univ e1))
  have hsib_mod : ∀ i : Fin r,
      ((φ (hg.edgeEquiv (Sum.inr (i, false))) + φ (hg.edgeEquiv (Sum.inr (i, true))) : ℕ) :
        ZMod M) = 0 := by
    intro i
    dsimp only [φ]
    rw [bsaShellLiftLabeling_apply_edgeEquiv, bsaShellLiftLabeling_apply_edgeEquiv]
    dsimp only
    have hi := i.2
    have hsum : q + (i.1 + 1) + (2 * q + 2 * r + 1 - q - (i.1 + 1)) = M := by omega
    rw [hsum, ZMod.natCast_self]
  have hcore_mod : ∀ e1 : T1.edgeSet,
      ((φ (hg.edgeEquiv (Sum.inl e1)) : ℕ) : ZMod M) = (ψ e1 : ZMod M) := by
    intro e1
    dsimp only [φ]
    rw [bsaShellLiftLabeling_apply_edgeEquiv]
    dsimp only
    have hb := hψ_bounds e1
    split_ifs with hpos
    · have hcast : ((ψ e1).toNat : ℤ) = ψ e1 := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, hcast]
    · have hcast : (((2 * q + 2 * r + 1 : ℕ) : ℤ) + ψ e1).toNat = ((M : ℤ) + ψ e1).toNat := rfl
      rw [hcast]
      have hcast2 : (((M : ℤ) + ψ e1).toNat : ℤ) = (M : ℤ) + ψ e1 :=
        Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, hcast2, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add]
  have hsplit : vertexSum T φ (Sum.inl v) =
      (∑ e1 : T1.edgeSet, if v ∈ (e1 : Sym2 V1) then φ (hg.edgeEquiv (Sum.inl e1)) else 0) +
      (∑ i : Fin r, ∑ b : Bool,
        if Sum.inl v = parent i then φ (hg.edgeEquiv (Sum.inr (i, b))) else 0) := by
    unfold vertexSum
    rw [Fintype.sum_equiv hg.edgeEquiv.symm _ (fun x =>
      if Sum.inl v ∈ ((hg.edgeEquiv x : T.edgeSet) : Sym2 (V1 ⊕ V2)) then
        φ (hg.edgeEquiv x) else 0) (fun e => by simp)]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun e1 _ => ?_
      have hmem : Sum.inl v ∈ ((hg.edgeEquiv (Sum.inl e1) : T.edgeSet) : Sym2 (V1 ⊕ V2)) ↔
          v ∈ (e1 : Sym2 V1) := by
        rcases e1 with ⟨e1, he1⟩
        induction e1 using Sym2.ind with
        | _ a b => simp [IsEvenChildrenGrafting.edgeEquiv]
      simp [hmem]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
      have hmem : Sum.inl v ∈ ((hg.edgeEquiv (Sum.inr (i, b)) : T.edgeSet) : Sym2 (V1 ⊕ V2)) ↔
          Sum.inl v = parent i := by
        simp [IsEvenChildrenGrafting.edgeEquiv]
      simp [hmem]
  rw [hsplit, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hzero : (∑ i : Fin r, ((∑ b : Bool,
      if Sum.inl v = parent i then φ (hg.edgeEquiv (Sum.inr (i, b))) else 0 : ℕ) : ZMod M)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Fintype.sum_bool]
    split_ifs
    · rw [add_comm]
      exact hsib_mod i
    · simp
  rw [hzero, add_zero]
  unfold signedVertexSum
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun e1 _ => ?_
  split_ifs
  · exact hcore_mod e1
  · simp

/-- Proposition `prop:zero` (Part 1): For every `k ≥ 1`, `x_{3k}` is the UNIQUE vertex of `T_k`
at which the vertex sum of the lifted labeling of `ψ_k` is divisible by `6k + 15`. -/
theorem graftedHoleJump_zero_mod_unique (k : ℕ) (hk : 1 ≤ k)
    [Fintype (graftedHoleJumpTree k).edgeSet] (v : GraftedHoleJumpVert k) :
    (6 * k + 15) ∣ vertexSum (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k) v ↔
      v = graftedHoleJumpZeroVertex k := by
  have hg := graftedHoleJump_isEvenChildrenGrafting k
  have hψ := holeJumpStar_isBSALabeling k hk
  have hmod : IsModAntimagicLabeling (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k) :=
    bsa_modular_shell_lifting hg hψ
  have hcard : (graftedHoleJumpTree k).edgeFinset.card + 1 = 6 * k + 15 := by
    rw [graftedHoleJumpTree_edgeFinset_card k]
  have hzero_x3k :
      ((vertexSum (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k)
          (graftedHoleJumpZeroVertex k) : ℕ) : ZMod (6 * k + 15)) = 0 := by
    have h1 := bsaShellLiftLabeling_vertexSum_inl_zmod hg hψ (Sum.inl ⟨3 * k, by omega⟩)
    have hM : 2 * (3 * k + 2) + 2 * 5 + 1 = 6 * k + 15 := by omega
    have hleg := holeJump_sum_leg0 k hk ⟨3 * k, by omega⟩
    have h0 : signedVertexSum (holeJumpStar k) (holeJumpBSALabeling k)
        (Sum.inl ⟨3 * k, by omega⟩) = 0 := by
      rw [hleg]
      simp [show 3 * k ≠ 0 by omega, show ¬(3 * k < 2 * k) by omega]
    rw [h0, Int.cast_zero] at h1
    have hdvd0 : (2 * (3 * k + 2) + 2 * 5 + 1) ∣
        vertexSum (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k)
          (graftedHoleJumpZeroVertex k) := (ZMod.natCast_eq_zero_iff _ _).mp h1
    rw [hM] at hdvd0
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd0
  constructor
  · intro hdvd
    have hv0 : ((vertexSum (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k) v : ℕ) :
        ZMod (6 * k + 15)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hinj := hmod.2.1
    rw [hcard] at hinj
    exact hinj (hv0.trans hzero_x3k.symm)
  · rintro rfl
    exact (ZMod.natCast_eq_zero_iff _ _).mp hzero_x3k

/-- Proposition `prop:zero` (Part 2): For every `k ≥ 1`, `T_k'` (`T_k` with one pendant leaf
attached specifically at `x_{3k}`) is an antimagic tree with `6k + 16` vertices. -/
theorem graftedHoleJumpExtTree_isAntimagic (k : ℕ) (hk : 1 ≤ k)
    [Fintype (graftedHoleJumpTree k).edgeSet]
    [Fintype (graftedHoleJumpExtTree k).edgeSet] :
    (graftedHoleJumpExtTree k).IsTree ∧
      Fintype.card (Option (GraftedHoleJumpVert k)) = 6 * k + 16 ∧
      IsAntimagic (graftedHoleJumpExtTree k) := by
  have hg := graftedHoleJump_isEvenChildrenGrafting k
  have hTree : (graftedHoleJumpTree k).IsTree := graftedHoleJumpTree_isTree k
  have hmod : IsModAntimagicLabeling (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k) :=
    bsa_modular_shell_lifting hg (holeJumpStar_isBSALabeling k hk)
  have hcard : (graftedHoleJumpTree k).edgeFinset.card = 6 * k + 14 :=
    graftedHoleJumpTree_edgeFinset_card k
  obtain ⟨v0, hv0, hext⟩ :=
    even_order_zero_mod_leaf_extension (graftedHoleJumpTree k) hTree.connected (by omega) hmod
  have hv0_eq : v0 = graftedHoleJumpZeroVertex k := by
    rw [hcard] at hv0
    exact (graftedHoleJump_zero_mod_unique k hk v0).mp ((ZMod.natCast_eq_zero_iff _ _).mp hv0)
  subst hv0_eq
  refine ⟨leafExtendGraph_isTree (graftedHoleJumpTree k) _ hTree, ?_, hext⟩
  rw [Fintype.card_option, graftedHoleJumpVert_card k]

end ZeroModIdentification

/-! ## Section 2: Computable Adjacency, Exact Neighbor Sets, and Degrees of `T_k` and `T_k'` -/

section DegreesAndCounts

instance instDecidableRelLeafExtendGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v0 : V) : DecidableRel (leafExtendGraph G v0).Adj :=
  fun x y =>
    Option.casesOn x
      (Option.casesOn y (isFalse id) (fun v => inferInstanceAs (Decidable (v = v0))))
      (fun u => Option.casesOn y
        (inferInstanceAs (Decidable (u = v0)))
        (fun v => inferInstanceAs (Decidable (G.Adj u v))))

instance instDecidableRelGraftedHoleJumpTree (k : ℕ) :
    DecidableRel (graftedHoleJumpTree k).Adj :=
  fun x y =>
    letI : Decidable (∃ u v : HoleJumpVert k, x = Sum.inl u ∧ y = Sum.inl v ∧
        (holeJumpStar k).Adj u v) :=
      Sum.casesOn x
        (fun u => Sum.casesOn y
          (fun v => decidable_of_iff ((holeJumpStar k).Adj u v)
            ⟨fun h => ⟨u, v, rfl, rfl, h⟩,
             fun h => Exists.elim h fun _ h => Exists.elim h fun _ h =>
               Sum.inl.inj h.1 ▸ Sum.inl.inj h.2.1 ▸ h.2.2⟩)
          (fun _ => isFalse (fun h => Exists.elim h fun _ h => Exists.elim h fun _ h =>
            Eq.mp (congrArg (fun s => Sum.casesOn (motive := fun _ => Prop) s (fun _ => False) (fun _ => True)) h.2.1) True.intro)))
        (fun _ => isFalse (fun h => Exists.elim h fun _ h => Exists.elim h fun _ h =>
          Eq.mp (congrArg (fun s => Sum.casesOn (motive := fun _ => Prop) s (fun _ => False) (fun _ => True)) h.1) True.intro))
    inferInstanceAs (Decidable (_ ∨ _))

/-- General neighbor finset of `leafExtendGraph G v0` at `none`. -/
theorem leafExtendGraph_neighborFinset_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v0 : V) :
    (leafExtendGraph G v0).neighborFinset none = {some v0} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases x with
  | none => simp [leafExtendGraph]
  | some v => simp [leafExtendGraph]

/-- General neighbor finset of `leafExtendGraph G v0` at `some v`. -/
theorem leafExtendGraph_neighborFinset_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v0 v : V) :
    (leafExtendGraph G v0).neighborFinset (some v) =
      if v = v0 then insert none ((G.neighborFinset v).image some)
      else (G.neighborFinset v).image some := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  split_ifs with hv
  · subst hv
    cases x with
    | none => simp [leafExtendGraph]
    | some w => simp [leafExtendGraph, SimpleGraph.mem_neighborFinset]
  · cases x with
    | none => simp [leafExtendGraph, hv]
    | some w => simp [leafExtendGraph, SimpleGraph.mem_neighborFinset]

/-- General degree formula for `leafExtendGraph G v0` at `none`. -/
theorem leafExtendGraph_degree_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v0 : V) :
    (leafExtendGraph G v0).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, leafExtendGraph_neighborFinset_none,
    Finset.card_singleton]

/-- General degree formula for `leafExtendGraph G v0` at `some v`. -/
theorem leafExtendGraph_degree_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v0 v : V) :
    (leafExtendGraph G v0).degree (some v) = G.degree v + if v = v0 then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, leafExtendGraph_neighborFinset_some]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective V),
      SimpleGraph.card_neighborFinset_eq_degree]
  · rw [Finset.card_image_of_injective _ (Option.some_injective V),
      SimpleGraph.card_neighborFinset_eq_degree, add_zero]

/-- Helper simplifying adjacency in `graftedHoleJumpTree k`. -/
theorem graftedHoleJumpTree_adj_iff (k : ℕ) (x y : GraftedHoleJumpVert k) :
    (graftedHoleJumpTree k).Adj x y ↔
      (∃ u v : HoleJumpVert k, x = Sum.inl u ∧ y = Sum.inl v ∧ (holeJumpStar k).Adj u v) ∨
      (∃ p : Fin 5 × Bool,
        (x = graftedHoleJumpParent k p.1 ∧ y = Sum.inr p) ∨
        (y = graftedHoleJumpParent k p.1 ∧ x = Sum.inr p)) := Iff.rfl

/-- Exact neighbor finsets of every vertex in `T_k` (`k ≥ 1`). -/
theorem graftedHoleJumpTree_neighborFinset_leg0_zero (k : ℕ) (hk : 1 ≤ k) :
    (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inl ⟨0, by omega⟩)) =
      {Sum.inl (Sum.inl ⟨1, by omega⟩),
       Sum.inl (Sum.inr (⟨0, by omega⟩, false)),
       Sum.inl (Sum.inr (⟨1, by omega⟩, false))} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, graftedHoleJumpTree_adj_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨u, v, hu, rfl, huv⟩ | ⟨⟨i, b⟩, ⟨hp, rfl⟩ | ⟨_, hx⟩⟩)
    · cases Sum.inl.inj hu
      cases v with
      | inl j =>
        dsimp only [holeJumpStar] at huv
        rcases huv with h | h
        · left; congr 2; exact Fin.ext (by simpa using h.symm)
        · omega
      | inr q =>
        rcases q with ⟨⟨b, hb⟩, f⟩
        cases f
        · interval_cases b
          · right; left; rfl
          · right; right; rfl
        · exact False.elim huv
    · fin_cases i <;> simp [graftedHoleJumpParent] at hp; omega
    · cases hx
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨_, _, rfl, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨_, _, rfl, rfl, rfl⟩
    · exact Or.inl ⟨_, _, rfl, rfl, rfl⟩

theorem graftedHoleJumpTree_neighborFinset_leg0_mid (k : ℕ) (i : Fin (6 * k + 1))
    (hi0 : 0 < i.1) (hi6 : i.1 < 6 * k) :
    (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inl i)) =
      {Sum.inl (Sum.inl ⟨i.1 - 1, by omega⟩), Sum.inl (Sum.inl ⟨i.1 + 1, by omega⟩)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, graftedHoleJumpTree_adj_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨u, v, hu, rfl, huv⟩ | ⟨⟨j, b⟩, ⟨hp, rfl⟩ | ⟨_, hx⟩⟩)
    · cases Sum.inl.inj hu
      cases v with
      | inl m =>
        dsimp only [holeJumpStar] at huv
        rcases huv with h | h
        · right; congr 2; exact Fin.ext (by simpa using h.symm)
        · left; congr 2; exact Fin.ext (by dsimp; omega)
      | inr q =>
        rcases q with ⟨_, f⟩
        cases f
        · dsimp [holeJumpStar] at huv; omega
        · exact False.elim huv
    · fin_cases j <;> simp [graftedHoleJumpParent, Fin.ext_iff] at hp; omega
    · cases hx
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, _, rfl, rfl, Or.inr (by dsimp; omega)⟩
    · exact Or.inl ⟨_, _, rfl, rfl, Or.inl rfl⟩

theorem graftedHoleJumpTree_neighborFinset_leg0_tip (k : ℕ) (hk : 1 ≤ k) :
    (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inl ⟨6 * k, by omega⟩)) =
      {Sum.inl (Sum.inl ⟨6 * k - 1, by omega⟩),
       Sum.inr (⟨0, by omega⟩, false),
       Sum.inr (⟨0, by omega⟩, true)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, graftedHoleJumpTree_adj_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨u, v, hu, rfl, huv⟩ | ⟨⟨j, b⟩, ⟨hp, rfl⟩ | ⟨_, hx⟩⟩)
    · cases Sum.inl.inj hu
      cases v with
      | inl m =>
        have hm := m.2
        dsimp only [holeJumpStar] at huv
        rcases huv with h | h
        · omega
        · left; congr 2; exact Fin.ext (by dsimp; omega)
      | inr q =>
        rcases q with ⟨_, f⟩
        cases f
        · dsimp [holeJumpStar] at huv; omega
        · exact False.elim huv
    · fin_cases j
      · cases b
        · right; left; rfl
        · right; right; rfl
      · simp [graftedHoleJumpParent] at hp
      · simp [graftedHoleJumpParent] at hp
      · simp [graftedHoleJumpParent] at hp
      · simp [graftedHoleJumpParent] at hp
    · cases hx
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨_, _, rfl, rfl, Or.inr (by dsimp; omega)⟩
    · exact Or.inr ⟨(⟨0, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨(⟨0, by omega⟩, true), Or.inl ⟨rfl, rfl⟩⟩

theorem graftedHoleJumpTree_neighborFinset_short_mid (k : ℕ) (b : Fin 2) :
    (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inr (b, false))) =
      {Sum.inl (Sum.inl ⟨0, by omega⟩), Sum.inl (Sum.inr (b, true))} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, graftedHoleJumpTree_adj_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨u, v, hu, rfl, huv⟩ | ⟨⟨j, f⟩, ⟨hp, rfl⟩ | ⟨_, hx⟩⟩)
    · cases Sum.inl.inj hu
      cases v with
      | inl m => left; congr 2; exact Fin.ext huv
      | inr q =>
        rcases q with ⟨b₂, f₂⟩
        cases f₂
        · exact False.elim huv
        · right; cases huv; rfl
    · fin_cases j <;> simp [graftedHoleJumpParent] at hp
    · cases hx
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, _, rfl, rfl, rfl⟩
    · exact Or.inl ⟨_, _, rfl, rfl, rfl⟩

theorem graftedHoleJumpTree_neighborFinset_short_tip (k : ℕ) (b : Fin 2) :
    (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inr (b, true))) =
      {Sum.inl (Sum.inr (b, false)),
       Sum.inr (⟨3 + b.1, by omega⟩, false),
       Sum.inr (⟨3 + b.1, by omega⟩, true)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, graftedHoleJumpTree_adj_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨u, v, hu, rfl, huv⟩ | ⟨⟨j, f⟩, ⟨hp, rfl⟩ | ⟨_, hx⟩⟩)
    · cases Sum.inl.inj hu
      cases v with
      | inl _ => exact False.elim huv
      | inr q =>
        rcases q with ⟨b₂, f₂⟩
        cases f₂
        · left; cases huv; rfl
        · exact False.elim huv
    · fin_cases b <;> fin_cases j <;> simp [graftedHoleJumpParent] at hp
      · cases f
        · right; left; rfl
        · right; right; rfl
      · cases f
        · right; left; rfl
        · right; right; rfl
    · cases hx
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨_, _, rfl, rfl, rfl⟩
    · fin_cases b
      · exact Or.inr ⟨(⟨3, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨(⟨4, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩
    · fin_cases b
      · exact Or.inr ⟨(⟨3, by omega⟩, true), Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨(⟨4, by omega⟩, true), Or.inl ⟨rfl, rfl⟩⟩

theorem graftedHoleJumpTree_neighborFinset_graft0 (k : ℕ) (f : Bool) :
    (graftedHoleJumpTree k).neighborFinset (Sum.inr (⟨0, by omega⟩, f)) =
      {Sum.inl (Sum.inl ⟨6 * k, by omega⟩),
       Sum.inr (if f then (⟨2, by omega⟩ : Fin 5) else ⟨1, by omega⟩, false),
       Sum.inr (if f then (⟨2, by omega⟩ : Fin 5) else ⟨1, by omega⟩, true)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, graftedHoleJumpTree_adj_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨_, _, hx, _, _⟩ | ⟨⟨j, b⟩, ⟨hp, rfl⟩ | ⟨rfl, hx⟩⟩)
    · cases hx
    · cases f <;> fin_cases j <;> simp [graftedHoleJumpParent] at hp
      · cases b
        · right; left; rfl
        · right; right; rfl
      · cases b
        · right; left; rfl
        · right; right; rfl
    · have hpair := Sum.inr.inj hx
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      left; rfl
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨(⟨0, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
    · cases f
      · exact Or.inr ⟨(⟨1, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨(⟨2, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩
    · cases f
      · exact Or.inr ⟨(⟨1, by omega⟩, true), Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨(⟨2, by omega⟩, true), Or.inl ⟨rfl, rfl⟩⟩

theorem graftedHoleJumpTree_neighborFinset_leaf (k : ℕ) (i : Fin 5) (hi : i.1 ≠ 0) (f : Bool) :
    (graftedHoleJumpTree k).neighborFinset (Sum.inr (i, f)) = {graftedHoleJumpParent k i} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, graftedHoleJumpTree_adj_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨_, _, hx, _, _⟩ | ⟨⟨j, b⟩, ⟨hp, rfl⟩ | ⟨rfl, hx⟩⟩)
    · cases hx
    · fin_cases i
      · exact False.elim (hi rfl)
      · fin_cases j <;> simp [graftedHoleJumpParent] at hp
      · fin_cases j <;> simp [graftedHoleJumpParent] at hp
      · fin_cases j <;> simp [graftedHoleJumpParent] at hp
      · fin_cases j <;> simp [graftedHoleJumpParent] at hp
    · have hpair := Sum.inr.inj hx
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rfl
  · rintro rfl
    exact Or.inr ⟨(i, f), Or.inr ⟨rfl, rfl⟩⟩

/-- Exact degree formula for every vertex of `T_k` (`k ≥ 1`). -/
theorem graftedHoleJumpTree_degree (k : ℕ) (hk : 1 ≤ k) (v : GraftedHoleJumpVert k) :
    (graftedHoleJumpTree k).degree v =
      match v with
      | Sum.inl (Sum.inl i) => if i.1 = 0 ∨ i.1 = 6 * k then 3 else 2
      | Sum.inl (Sum.inr (_, false)) => 2
      | Sum.inl (Sum.inr (_, true)) => 3
      | Sum.inr (i, _) => if i.1 = 0 then 3 else 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases v with (i | ⟨b, f⟩) | ⟨i, f⟩
  · by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, graftedHoleJumpTree_neighborFinset_leg0_zero k hk]
      have h1 : (Sum.inl (Sum.inl ⟨1, by omega⟩) : GraftedHoleJumpVert k) ∉
          ({Sum.inl (Sum.inr (⟨0, by omega⟩, false)),
            Sum.inl (Sum.inr (⟨1, by omega⟩, false))} : Finset (GraftedHoleJumpVert k)) := by simp
      have h2 : (Sum.inl (Sum.inr (⟨0, by omega⟩, false)) : GraftedHoleJumpVert k) ≠
          Sum.inl (Sum.inr (⟨1, by omega⟩, false)) := by simp
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
      simp
    · by_cases hi6 : i.1 = 6 * k
      · have hi : i = ⟨6 * k, by omega⟩ := Fin.ext hi6
        rw [hi, graftedHoleJumpTree_neighborFinset_leg0_tip k hk]
        have h1 : (Sum.inl (Sum.inl ⟨6 * k - 1, by omega⟩) : GraftedHoleJumpVert k) ∉
            ({Sum.inr (⟨0, by omega⟩, false),
              Sum.inr (⟨0, by omega⟩, true)} : Finset (GraftedHoleJumpVert k)) := by simp
        have h2 : (Sum.inr (⟨0, by omega⟩, false) : GraftedHoleJumpVert k) ≠
            Sum.inr (⟨0, by omega⟩, true) := by simp
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
        simp
      · have hi_lt : i.1 < 6 * k := by have := i.2; omega
        rw [graftedHoleJumpTree_neighborFinset_leg0_mid k i (by omega) hi_lt]
        have hne : (Sum.inl (Sum.inl ⟨i.1 - 1, by omega⟩) : GraftedHoleJumpVert k) ≠
            Sum.inl (Sum.inl ⟨i.1 + 1, by omega⟩) := by
          intro h
          have hv := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
          dsimp at hv; omega
        rw [Finset.card_pair hne]
        simp [hi0, hi6]
  · cases f
    · rw [graftedHoleJumpTree_neighborFinset_short_mid k b, Finset.card_pair (by simp)]
    · rw [graftedHoleJumpTree_neighborFinset_short_tip k b]
      have h1 : (Sum.inl (Sum.inr (b, false)) : GraftedHoleJumpVert k) ∉
          ({Sum.inr (⟨3 + b.1, by omega⟩, false), Sum.inr (⟨3 + b.1, by omega⟩, true)} :
            Finset (GraftedHoleJumpVert k)) := by simp
      have h2 : (Sum.inr (⟨3 + b.1, by omega⟩, false) : GraftedHoleJumpVert k) ≠
          Sum.inr (⟨3 + b.1, by omega⟩, true) := by simp
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  · by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, graftedHoleJumpTree_neighborFinset_graft0 k f]
      have h1 : (Sum.inl (Sum.inl ⟨6 * k, by omega⟩) : GraftedHoleJumpVert k) ∉
          ({Sum.inr (if f then (⟨2, by omega⟩ : Fin 5) else ⟨1, by omega⟩, false),
            Sum.inr (if f then (⟨2, by omega⟩ : Fin 5) else ⟨1, by omega⟩, true)} :
              Finset (GraftedHoleJumpVert k)) := by simp
      have h2 : (Sum.inr (if f then (⟨2, by omega⟩ : Fin 5) else ⟨1, by omega⟩, false) :
            GraftedHoleJumpVert k) ≠
          Sum.inr (if f then (⟨2, by omega⟩ : Fin 5) else ⟨1, by omega⟩, true) := by simp
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
      simp
    · rw [graftedHoleJumpTree_neighborFinset_leaf k i hi0 f, Finset.card_singleton]
      simp [hi0]

/-- Exact degree formula for every vertex of `T_k'` (`k ≥ 1`). -/
instance instDecidableRelGraftedHoleJumpExtTree (k : ℕ) :
    DecidableRel (graftedHoleJumpExtTree k).Adj :=
  instDecidableRelLeafExtendGraph (graftedHoleJumpTree k) (graftedHoleJumpZeroVertex k)

theorem graftedHoleJumpExtTree_degree_none (k : ℕ) :
    (graftedHoleJumpExtTree k).degree none = 1 :=
  leafExtendGraph_degree_none _ _

theorem graftedHoleJumpExtTree_degree_some (k : ℕ) (w : GraftedHoleJumpVert k) :
    (graftedHoleJumpExtTree k).degree (some w) =
      (graftedHoleJumpTree k).degree w + if w = graftedHoleJumpZeroVertex k then 1 else 0 :=
  leafExtendGraph_degree_some _ _ w

theorem graftedHoleJumpExtTree_degree (k : ℕ) (_hk : 1 ≤ k)
    (v : Option (GraftedHoleJumpVert k)) :
    (graftedHoleJumpExtTree k).degree v =
      match v with
      | none => 1
      | some w =>
          (graftedHoleJumpTree k).degree w +
            if w = graftedHoleJumpZeroVertex k then 1 else 0 := by
  cases v with
  | none => exact leafExtendGraph_degree_none _ _
  | some w => exact leafExtendGraph_degree_some _ _ w

/-- Helper: counting elements of a sum type satisfying a predicate. -/
theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun a : α => p (Sum.inl a)).card +
      (Finset.univ.filter fun b : β => p (Sum.inr b)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]

/-- Helper: counting elements of `Option α` satisfying a predicate. -/
theorem card_filter_option {α : Type*} [Fintype α] [DecidableEq α]
    (p : Option α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p none then 1 else 0) + (Finset.univ.filter fun a : α => p (some a)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option]

/-- Exact degree multiplicities and maximum degree of `T_k` for all `k ≥ 1`:
max degree `3`, `6k + 1` vertices of degree `2`, `6` of degree `3`, `8` leaves. -/
theorem graftedHoleJumpTree_degree_counts (k : ℕ) (hk : 1 ≤ k) :
    (∀ v, (graftedHoleJumpTree k).degree v ≤ 3) ∧
    (∃ v, (graftedHoleJumpTree k).degree v = 3) ∧
    (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 2).card = 6 * k + 1 ∧
    (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 3).card = 6 ∧
    (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 1).card = 8 := by
  have hdeg := graftedHoleJumpTree_degree k hk
  -- First compute counts along Fin (6*k + 1)
  have hleg2 : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
      ¬(i.1 = 0 ∨ i.1 = 6 * k)).card = 6 * k - 1 := by
    have hsub : (Finset.univ.filter fun i : Fin (6 * k + 1) => i.1 = 0 ∨ i.1 = 6 * k) =
        {⟨0, by omega⟩, ⟨6 * k, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
    have hne : (⟨0, by omega⟩ : Fin (6 * k + 1)) ≠ ⟨6 * k, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin (6 * k + 1) => i.1 = 0 ∨ i.1 = 6 * k)
    rw [hsub, Finset.card_pair hne, Finset.card_fin] at hcomp
    omega
  have hleg3 : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
      i.1 = 0 ∨ i.1 = 6 * k).card = 2 := by
    have hsub : (Finset.univ.filter fun i : Fin (6 * k + 1) => i.1 = 0 ∨ i.1 = 6 * k) =
        {⟨0, by omega⟩, ⟨6 * k, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
    have hne : (⟨0, by omega⟩ : Fin (6 * k + 1)) ≠ ⟨6 * k, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [hsub, Finset.card_pair hne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases v with (i | ⟨b, f⟩) | ⟨i, f⟩
    · rw [hdeg]; dsimp only; split_ifs <;> omega
    · cases f
      · rw [hdeg]; dsimp only; omega
      · rw [hdeg]
    · rw [hdeg]; dsimp only; split_ifs <;> omega
  · refine ⟨Sum.inl (Sum.inl ⟨0, by omega⟩), ?_⟩
    rw [hdeg]; simp
  · -- degree 2 count
    rw [card_filter_sum, card_filter_sum]
    have hA : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
        (graftedHoleJumpTree k).degree (Sum.inl (Sum.inl i)) = 2).card = 6 * k - 1 := by
      convert hleg2 using 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdeg]; dsimp only
      split_ifs with h
      · exact iff_of_false (by omega) (by tauto)
      · exact iff_of_true rfl h
    have hB : (Finset.univ.filter fun p : Fin 2 × Bool =>
        (graftedHoleJumpTree k).degree (Sum.inl (Sum.inr p)) = 2).card = 2 := by
      have heq : (Finset.univ.filter fun p : Fin 2 × Bool =>
          (graftedHoleJumpTree k).degree (Sum.inl (Sum.inr p)) = 2) =
          Finset.univ.filter fun p : Fin 2 × Bool => p.2 = false := by
        ext ⟨b, f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases f <;> (rw [hdeg]; simp)
      rw [heq]; decide
    have hC : (Finset.univ.filter fun p : Fin 5 × Bool =>
        (graftedHoleJumpTree k).degree (Sum.inr p) = 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨i, f⟩ _; rw [hdeg]; dsimp only; split_ifs <;> omega
    rw [hA, hB, hC]; omega
  · -- degree 3 count
    rw [card_filter_sum, card_filter_sum]
    have hA : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
        (graftedHoleJumpTree k).degree (Sum.inl (Sum.inl i)) = 3).card = 2 := by
      convert hleg3 using 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdeg]; dsimp only
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by omega) h
    have hB : (Finset.univ.filter fun p : Fin 2 × Bool =>
        (graftedHoleJumpTree k).degree (Sum.inl (Sum.inr p)) = 3).card = 2 := by
      have heq : (Finset.univ.filter fun p : Fin 2 × Bool =>
          (graftedHoleJumpTree k).degree (Sum.inl (Sum.inr p)) = 3) =
          Finset.univ.filter fun p : Fin 2 × Bool => p.2 = true := by
        ext ⟨b, f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases f <;> (rw [hdeg]; simp)
      rw [heq]; decide
    have hC : (Finset.univ.filter fun p : Fin 5 × Bool =>
        (graftedHoleJumpTree k).degree (Sum.inr p) = 3).card = 2 := by
      have heq : (Finset.univ.filter fun p : Fin 5 × Bool =>
          (graftedHoleJumpTree k).degree (Sum.inr p) = 3) =
          Finset.univ.filter fun p : Fin 5 × Bool => p.1.1 = 0 := by
        ext ⟨i, f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hdeg]; dsimp only; split_ifs with h <;> simp [h]
      rw [heq]; decide
    rw [hA, hB, hC]
  · -- degree 1 (leaves) count
    rw [card_filter_sum, card_filter_sum]
    have hA : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
        (graftedHoleJumpTree k).degree (Sum.inl (Sum.inl i)) = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; rw [hdeg]; dsimp only; split_ifs <;> omega
    have hB : (Finset.univ.filter fun p : Fin 2 × Bool =>
        (graftedHoleJumpTree k).degree (Sum.inl (Sum.inr p)) = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨b, f⟩ _; cases f <;> (rw [hdeg]; dsimp only; omega)
    have hC : (Finset.univ.filter fun p : Fin 5 × Bool =>
        (graftedHoleJumpTree k).degree (Sum.inr p) = 1).card = 8 := by
      have heq : (Finset.univ.filter fun p : Fin 5 × Bool =>
          (graftedHoleJumpTree k).degree (Sum.inr p) = 1) =
          Finset.univ.filter fun p : Fin 5 × Bool => p.1.1 ≠ 0 := by
        ext ⟨i, f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hdeg]; dsimp only; split_ifs with h <;> simp [h]
      rw [heq]; decide
    rw [hA, hB, hC]

/-- Exact degree multiplicities and maximum degree of `T_k'` for all `k ≥ 1`:
max degree `3`, `6k` vertices of degree `2`, `7` of degree `3`, `9` leaves. -/
theorem graftedHoleJumpExtTree_degree_counts (k : ℕ) (hk : 1 ≤ k) :
    (∀ v, (graftedHoleJumpExtTree k).degree v ≤ 3) ∧
    (∃ v, (graftedHoleJumpExtTree k).degree v = 3) ∧
    (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 2).card = 6 * k ∧
    (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 3).card = 7 ∧
    (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 1).card = 9 := by
  have hbase := graftedHoleJumpTree_degree_counts k hk
  have hdeg := graftedHoleJumpTree_degree k hk
  have hz_deg : (graftedHoleJumpTree k).degree (graftedHoleJumpZeroVertex k) = 2 := by
    rw [graftedHoleJumpZeroVertex, hdeg]
    simp [show 3 * k ≠ 0 by omega, show 3 * k ≠ 6 * k by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    cases v with
    | none => rw [graftedHoleJumpExtTree_degree_none]; omega
    | some w =>
      rw [graftedHoleJumpExtTree_degree_some]
      split_ifs with hw
      · subst hw; omega
      · have := hbase.1 w; omega
  · refine ⟨some (Sum.inl (Sum.inl ⟨0, by omega⟩)), ?_⟩
    rw [graftedHoleJumpExtTree_degree_some]
    have hne : (Sum.inl (Sum.inl ⟨0, by omega⟩) : GraftedHoleJumpVert k) ≠
        graftedHoleJumpZeroVertex k := by
      intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); dsimp at this; omega
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), hdeg]; simp
  · -- degree 2 count in T_k'
    rw [card_filter_option]
    have hnone : (graftedHoleJumpExtTree k).degree none ≠ 2 := by
      rw [graftedHoleJumpExtTree_degree_none]; omega
    simp only [hnone, ↓reduceIte, zero_add]
    have hfilt : (Finset.univ.filter fun w : GraftedHoleJumpVert k =>
        (graftedHoleJumpExtTree k).degree (some w) = 2) =
        (Finset.univ.filter fun w : GraftedHoleJumpVert k =>
          (graftedHoleJumpTree k).degree w = 2).erase (graftedHoleJumpZeroVertex k) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        graftedHoleJumpExtTree_degree_some]
      by_cases hw : w = graftedHoleJumpZeroVertex k
      · subst hw; simp [hz_deg]
      · simp [hw]
    have hz_mem : graftedHoleJumpZeroVertex k ∈
        (Finset.univ.filter fun w : GraftedHoleJumpVert k =>
          (graftedHoleJumpTree k).degree w = 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_deg⟩
    rw [hfilt, Finset.card_erase_of_mem hz_mem, hbase.2.2.1]
    omega
  · -- degree 3 count in T_k'
    rw [card_filter_option]
    have hnone : (graftedHoleJumpExtTree k).degree none ≠ 3 := by
      rw [graftedHoleJumpExtTree_degree_none]; omega
    simp only [hnone, ↓reduceIte, zero_add]
    have hfilt : (Finset.univ.filter fun w : GraftedHoleJumpVert k =>
        (graftedHoleJumpExtTree k).degree (some w) = 3) =
        insert (graftedHoleJumpZeroVertex k)
          (Finset.univ.filter fun w : GraftedHoleJumpVert k =>
            (graftedHoleJumpTree k).degree w = 3) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        graftedHoleJumpExtTree_degree_some]
      by_cases hw : w = graftedHoleJumpZeroVertex k
      · subst hw; simp [hz_deg]
      · simp [hw]
    have hnotmem : graftedHoleJumpZeroVertex k ∉
        Finset.univ.filter (fun w : GraftedHoleJumpVert k =>
          (graftedHoleJumpTree k).degree w = 3) := by
      simp [hz_deg]
    rw [hfilt, Finset.card_insert_of_notMem hnotmem, hbase.2.2.2.1]
  · -- degree 1 (leaves) count in T_k'
    rw [card_filter_option]
    have hnone : (graftedHoleJumpExtTree k).degree none = 1 :=
      graftedHoleJumpExtTree_degree_none k
    simp only [hnone, ↓reduceIte]
    have hfilt : (Finset.univ.filter fun w : GraftedHoleJumpVert k =>
        (graftedHoleJumpExtTree k).degree (some w) = 1) =
        Finset.univ.filter fun w : GraftedHoleJumpVert k =>
          (graftedHoleJumpTree k).degree w = 1 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        graftedHoleJumpExtTree_degree_some]
      by_cases hw : w = graftedHoleJumpZeroVertex k
      · subst hw; simp [hz_deg]
      · simp [hw]
    rw [hfilt, hbase.2.2.2.2]

end DegreesAndCounts

/-! ## Section 3: Remaining Structural Invariants of Proposition `prop:outside` -/

section StructuralInvariants

/-- General helper: every induced subgraph of an acyclic graph is acyclic (a forest). -/
theorem isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic := by
  intro v c hc
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  have hinj : Function.Injective f := Subtype.val_injective
  have hc' : (c.map f).IsCycle := hc.map hinj
  exact hG (c.map f) hc'

/-- General helper: an isolated vertex in a graph is only reachable from itself. -/
theorem eq_of_reachable_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hiso : ∀ w : V, ¬G.Adj u w) (hr : G.Reachable u v) : u = v := by
  rcases hr with ⟨w⟩
  cases w with
  | nil => rfl
  | cons hadj _ => exact False.elim (hiso _ hadj)

/-- General helper for 3-branch cut-vertex path obstruction:
if `l` is an adjacent vertex chain with `l[a] ≠ c`, `l[b] ≠ c`, `a < b`, and `branch l[a] ≠ branch l[b]`,
where every edge connects vertices of the same branch or touches `c`, then `c` occurs strictly
between `a` and `b`. -/
theorem exists_cut_between_of_chain {V B : Type*} {G : SimpleGraph V}
    (c : V) (branch : V → B)
    (hcut : ∀ x y : V, G.Adj x y → branch x = branch y ∨ x = c ∨ y = c)
    (l : List V) (hchain : l.IsChain G.Adj)
    (a b : ℕ) (hab : a < b) (hb : b < l.length)
    (ha_ne : l[a]'(by omega) ≠ c) (hb_ne : l[b]'hb ≠ c)
    (hbr : branch (l[a]'(by omega)) ≠ branch (l[b]'hb)) :
    ∃ j : ℕ, a < j ∧ j < b ∧ ∃ hj : j < l.length, l[j]'hj = c := by
  induction hd : b - a using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    have hadj : G.Adj (l[a]'(by omega)) (l[a + 1]'(by omega)) :=
      List.isChain_iff_getElem.mp hchain a (by omega)
    rcases hcut _ _ hadj with hsame | hca | hcb
    · have ha1_lt : a + 1 < b := by
        by_contra hge
        have heq : a + 1 = b := by omega
        subst heq
        exact hbr hsame
      by_cases ha1c : l[a + 1]'(by omega) = c
      · exact ⟨a + 1, by omega, ha1_lt, by omega, ha1c⟩
      · rcases ih (b - (a + 1)) (by omega) (a + 1) b ha1_lt hb ha1c hb_ne
            (by rw [← hsame]; exact hbr) rfl with ⟨j, hj1, hj2, hjl, hjc⟩
        exact ⟨j, by omega, hj2, hjl, hjc⟩
    · exact False.elim (ha_ne hca)
    · have ha1_lt : a + 1 < b := by
        by_contra hge
        have heq : a + 1 = b := by omega
        subst heq
        exact hb_ne hcb
      exact ⟨a + 1, by omega, ha1_lt, by omega, hcb⟩

/-- General 3-branch obstruction: if `v0, v1, v2` lie in three pairwise distinct branches
separated by cut vertex `c` (and none equals `c`), then no simple path contains all three. -/
theorem no_path_containing_three_branches {V B : Type*} {G : SimpleGraph V}
    (c v0 v1 v2 : V) (branch : V → B)
    (hcut : ∀ x y : V, G.Adj x y → branch x = branch y ∨ x = c ∨ y = c)
    (hv0 : v0 ≠ c) (hv1 : v1 ≠ c) (hv2 : v2 ≠ c)
    (hb01 : branch v0 ≠ branch v1) (hb02 : branch v0 ≠ branch v2) (hb12 : branch v1 ≠ branch v2)
    {u w : V} (p : G.Walk u w) (hp : p.IsPath)
    (hm0 : v0 ∈ p.support) (hm1 : v1 ∈ p.support) (hm2 : v2 ∈ p.support) : False := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hchain : p.support.IsChain G.Adj := p.isChain_adj_support
  obtain ⟨i0, hi0, heq0⟩ := List.getElem_of_mem hm0
  obtain ⟨i1, hi1, heq1⟩ := List.getElem_of_mem hm1
  obtain ⟨i2, hi2, heq2⟩ := List.getElem_of_mem hm2
  -- Helper: given three ordered indices x < y < z whose vertices are in pairwise distinct branches
  -- and distinct from c, derive a contradiction from nodup via two distinct occurrences of c.
  have hordered : ∀ (x y z : ℕ) (hx : x < p.support.length) (hy : y < p.support.length)
      (hz : z < p.support.length),
      x < y → y < z →
      p.support[x]'hx ≠ c → p.support[y]'hy ≠ c → p.support[z]'hz ≠ c →
      branch (p.support[x]'hx) ≠ branch (p.support[y]'hy) →
      branch (p.support[y]'hy) ≠ branch (p.support[z]'hz) → False := by
    intro x y z hx hy hz hxy hyz hxc hyc hzc hbr1 hbr2
    obtain ⟨j1, hj1a, hj1b, hj1l, hj1c⟩ :=
      exists_cut_between_of_chain c branch hcut p.support hchain x y hxy hy hxc hyc hbr1
    obtain ⟨j2, hj2a, hj2b, hj2l, hj2c⟩ :=
      exists_cut_between_of_chain c branch hcut p.support hchain y z hyz hz hyc hzc hbr2
    have hjeq := List.nodup_iff_injective_getElem.mp hnodup
      (a₁ := ⟨j1, hj1l⟩) (a₂ := ⟨j2, hj2l⟩) (hj1c.trans hj2c.symm)
    have hval := congrArg Fin.val hjeq
    dsimp at hval
    omega
  have hne01 : i0 ≠ i1 := fun h => hb01 (by rw [← heq0, ← heq1]; congr 1; simp [h])
  have hne02 : i0 ≠ i2 := fun h => hb02 (by rw [← heq0, ← heq2]; congr 1; simp [h])
  have hne12 : i1 ≠ i2 := fun h => hb12 (by rw [← heq1, ← heq2]; congr 1; simp [h])
  rcases lt_or_gt_of_ne hne01 with h01 | h10
  · rcases lt_or_gt_of_ne hne12 with h12 | h21
    · exact hordered i0 i1 i2 hi0 hi1 hi2 h01 h12 (by rwa [heq0]) (by rwa [heq1]) (by rwa [heq2])
        (by rwa [heq0, heq1]) (by rwa [heq1, heq2])
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · exact hordered i0 i2 i1 hi0 hi2 hi1 h02 h21 (by rwa [heq0]) (by rwa [heq2]) (by rwa [heq1])
          (by rwa [heq0, heq2]) (by rw [heq2, heq1]; exact hb12.symm)
      · exact hordered i2 i0 i1 hi2 hi0 hi1 h20 h01 (by rwa [heq2]) (by rwa [heq0]) (by rwa [heq1])
          (by rw [heq2, heq0]; exact hb02.symm) (by rwa [heq0, heq1])
  · rcases lt_or_gt_of_ne hne02 with h02 | h20
    · exact hordered i1 i0 i2 hi1 hi0 hi2 h10 h02 (by rwa [heq1]) (by rwa [heq0]) (by rwa [heq2])
        (by rw [heq1, heq0]; exact hb01.symm) (by rwa [heq0, heq2])
    · rcases lt_or_gt_of_ne hne12 with h12 | h21
      · exact hordered i1 i2 i0 hi1 hi2 hi0 h12 h20 (by rwa [heq1]) (by rwa [heq2]) (by rwa [heq0])
          (by rwa [heq1, heq2]) (by rw [heq2, heq0]; exact hb02.symm)
      · exact hordered i2 i1 i0 hi2 hi1 hi0 h21 h10 (by rwa [heq2]) (by rwa [heq1]) (by rwa [heq0])
          (by rw [heq2, heq1]; exact hb12.symm) (by rw [heq1, heq0]; exact hb01.symm)

/-- 3-branch classification of vertices of `T_k` relative to the cut vertex `c = x_0`. -/
def graftedHoleJumpBranch (k : ℕ) : GraftedHoleJumpVert k → Fin 3
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr (⟨0, _⟩, _)) => 1
  | Sum.inl (Sum.inr (⟨1, _⟩, _)) => 2
  | Sum.inr (⟨0, _⟩, _) => 0
  | Sum.inr (⟨1, _⟩, _) => 0
  | Sum.inr (⟨2, _⟩, _) => 0
  | Sum.inr (⟨3, _⟩, _) => 1
  | Sum.inr (⟨4, _⟩, _) => 2

theorem graftedHoleJumpBranch_cut (k : ℕ) (x y : GraftedHoleJumpVert k)
    (hadj : (graftedHoleJumpTree k).Adj x y) :
    graftedHoleJumpBranch k x = graftedHoleJumpBranch k y ∨
      x = Sum.inl (Sum.inl ⟨0, by omega⟩) ∨ y = Sum.inl (Sum.inl ⟨0, by omega⟩) := by
  rcases hadj with ⟨u, v, rfl, rfl, huv⟩ | ⟨⟨j, b⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · cases u with
    | inl i =>
      cases v with
      | inl m => left; rfl
      | inr q =>
        rcases q with ⟨_, f⟩
        cases f
        · right; left; congr 2; exact Fin.ext huv
        · exact False.elim huv
    | inr p =>
      rcases p with ⟨b₁, f₁⟩
      cases v with
      | inl m =>
        cases f₁
        · right; right; congr 2; exact Fin.ext huv
        · exact False.elim huv
      | inr q =>
        rcases q with ⟨b₂, f₂⟩
        cases f₁ <;> cases f₂
        · exact False.elim huv
        · subst huv; fin_cases b₁ <;> left <;> rfl
        · subst huv; fin_cases b₁ <;> left <;> rfl
        · exact False.elim huv
  · fin_cases j <;> cases b <;> left <;> rfl
  · fin_cases j <;> cases b <;> left <;> rfl

/-- 1-Lipschitz integer coordinate on `T_k` certifying the diameter lower bound `6k + 5`. -/
def graftedHoleJumpCoord (k : ℕ) : GraftedHoleJumpVert k → ℤ
  | Sum.inl (Sum.inl i) => (i.1 : ℤ)
  | Sum.inl (Sum.inr (_, false)) => -1
  | Sum.inl (Sum.inr (_, true)) => -2
  | Sum.inr (⟨0, _⟩, _) => (6 * k + 1 : ℤ)
  | Sum.inr (⟨1, _⟩, _) => (6 * k + 2 : ℤ)
  | Sum.inr (⟨2, _⟩, _) => (6 * k + 2 : ℤ)
  | Sum.inr (⟨3, _⟩, _) => -3
  | Sum.inr (⟨4, _⟩, _) => -3

theorem graftedHoleJumpCoord_lipschitz (k : ℕ) (x y : GraftedHoleJumpVert k)
    (hadj : (graftedHoleJumpTree k).Adj x y) :
    Int.natAbs (graftedHoleJumpCoord k x - graftedHoleJumpCoord k y) ≤ 1 := by
  rcases hadj with ⟨u, v, rfl, rfl, huv⟩ | ⟨⟨j, b⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · cases u with
    | inl i =>
      cases v with
      | inl m => dsimp [graftedHoleJumpCoord]; rcases huv with h | h <;> omega
      | inr q =>
        rcases q with ⟨_, f⟩
        cases f
        · dsimp [holeJumpStar] at huv; dsimp [graftedHoleJumpCoord]; omega
        · exact False.elim huv
    | inr p =>
      rcases p with ⟨b₁, f₁⟩
      cases v with
      | inl m =>
        cases f₁
        · dsimp [holeJumpStar] at huv; dsimp [graftedHoleJumpCoord]; omega
        · exact False.elim huv
      | inr q =>
        rcases q with ⟨b₂, f₂⟩
        cases f₁ <;> cases f₂ <;> simp [holeJumpStar] at huv <;>
          dsimp [graftedHoleJumpCoord] <;> omega
  · fin_cases j <;> cases b <;> dsimp [graftedHoleJumpParent, graftedHoleJumpCoord] <;> omega
  · fin_cases j <;> cases b <;> dsimp [graftedHoleJumpParent, graftedHoleJumpCoord] <;> omega

/-- General 1-Lipschitz walk length lower bound. -/
theorem natAbs_sub_le_walk_length {V : Type*} {G : SimpleGraph V} (φ : V → ℤ)
    (hlip : ∀ x y : V, G.Adj x y → Int.natAbs (φ x - φ y) ≤ 1)
    {u v : V} (w : G.Walk u v) : Int.natAbs (φ u - φ v) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have h1 := hlip a b hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- General 1-Lipschitz `edist` lower bound. -/
theorem natAbs_sub_le_edist {V : Type*} {G : SimpleGraph V} (φ : V → ℤ)
    (hlip : ∀ x y : V, G.Adj x y → Int.natAbs (φ x - φ y) ≤ 1)
    (u v : V) : (Int.natAbs (φ u - φ v) : ℕ∞) ≤ G.edist u v := by
  rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
  rintro _ ⟨w, rfl⟩
  exact Nat.cast_le.mpr (natAbs_sub_le_walk_length φ hlip w)

/-- Distance along the long leg of `T_k`: `edist (x_i) (x_j) ≤ |i - j|`. -/
theorem graftedHoleJumpTree_edist_leg0 (k : ℕ) (i j : Fin (6 * k + 1)) :
    (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) ≤
      (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ∞) := by
  -- Prove for a ≤ b by induction on b - a, then use symmetry
  have hle : ∀ (a b : Fin (6 * k + 1)), a.1 ≤ b.1 →
      (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) ≤
        ((b.1 - a.1 : ℕ) : ℕ∞) := by
    intro a b hab
    induction hd : b.1 - a.1 generalizing a b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq; simp
    | succ d ih =>
      let b' : Fin (6 * k + 1) := ⟨b.1 - 1, by omega⟩
      have hadj : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inl b')) (Sum.inl (Sum.inl b)) :=
        Or.inl ⟨_, _, rfl, rfl, Or.inl (by dsimp [b']; omega)⟩
      have h1 : (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b')) ≤
          (d : ℕ∞) := by
        have := ih a b' (by dsimp [b']; omega) (by dsimp [b']; omega)
        simpa [b', show b.1 - 1 - a.1 = d by omega] using this
      have h2 : (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl b')) (Sum.inl (Sum.inl b)) ≤ 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      calc (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b))
          ≤ (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b')) +
            (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl b')) (Sum.inl (Sum.inl b)) :=
            SimpleGraph.edist_triangle
        _ ≤ (d : ℕ∞) + 1 := add_le_add h1 h2
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  by_cases h : i.1 ≤ j.1
  · have habs : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = j.1 - i.1 := by omega
    rw [habs]; exact hle i j h
  · have habs : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = i.1 - j.1 := by omega
    rw [habs, SimpleGraph.edist_comm]; exact hle j i (by omega)

/-- Upper bound `edist u v ≤ 6k + 5` for every pair of vertices `u, v` of `T_k` (`k ≥ 1`). -/
theorem graftedHoleJumpTree_edist_le (k : ℕ) (hk : 1 ≤ k) (u v : GraftedHoleJumpVert k) :
    (graftedHoleJumpTree k).edist u v ≤ ((6 * k + 5 : ℕ) : ℕ∞) := by
  let c : GraftedHoleJumpVert k := Sum.inl (Sum.inl ⟨0, by omega⟩)
  let mid : GraftedHoleJumpVert k := Sum.inl (Sum.inl ⟨3 * k, by omega⟩)
  let w0 : GraftedHoleJumpVert k := Sum.inl (Sum.inl ⟨6 * k, by omega⟩)
  -- Left side predicate (c-side including x_{3k})
  let isLeft : GraftedHoleJumpVert k → Prop
    | Sum.inl (Sum.inl i) => i.1 ≤ 3 * k
    | Sum.inl (Sum.inr _) => True
    | Sum.inr (⟨3, _⟩, _) => True
    | Sum.inr (⟨4, _⟩, _) => True
    | Sum.inr _ => False
  -- Helper edge distances
  have hadj_edist : ∀ x y, (graftedHoleJumpTree k).Adj x y →
      (graftedHoleJumpTree k).edist x y ≤ 1 := fun x y h =>
    le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr h)
  -- Distance to c for Left vertices: ≤ 3k
  have hleft_c : ∀ x, isLeft x → (graftedHoleJumpTree k).edist x c ≤ ((3 * k : ℕ) : ℕ∞) := by
    intro x hx
    rcases x with (i | ⟨b, f⟩) | ⟨i, f⟩
    · have hi : i.1 ≤ 3 * k := hx
      calc (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl i)) c
          ≤ (Int.natAbs ((i.1 : ℤ) - 0) : ℕ∞) := graftedHoleJumpTree_edist_leg0 k i ⟨0, by omega⟩
        _ ≤ ((3 * k : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    · cases f
      · have h1 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, false))) c :=
          Or.inl ⟨_, _, rfl, rfl, rfl⟩
        exact (hadj_edist _ _ h1).trans (by exact_mod_cast (by omega : 1 ≤ 3 * k))
      · have h1 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, true)))
            (Sum.inl (Sum.inr (b, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
        have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, false))) c :=
          Or.inl ⟨_, _, rfl, rfl, rfl⟩
        calc (graftedHoleJumpTree k).edist _ c
            ≤ (graftedHoleJumpTree k).edist _ (Sum.inl (Sum.inr (b, false))) +
              (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (b, false))) c := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add (hadj_edist _ _ h1) (hadj_edist _ _ h2)
          _ ≤ ((3 * k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + 1 ≤ 3 * k)
    · fin_cases i
      · exact False.elim hx
      · exact False.elim hx
      · exact False.elim hx
      · have h1 : (graftedHoleJumpTree k).Adj (Sum.inr (⟨3, by omega⟩, f))
            (Sum.inl (Sum.inr (⟨0, by omega⟩, true))) :=
          Or.inr ⟨(⟨3, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))
            (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
        have h3 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) c :=
          Or.inl ⟨_, _, rfl, rfl, rfl⟩
        calc (graftedHoleJumpTree k).edist _ c
            ≤ (graftedHoleJumpTree k).edist _ (Sum.inl (Sum.inr (⟨0, by omega⟩, true))) +
              ((graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))
                (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) +
               (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) c) :=
              SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ 1 + (1 + 1) := add_le_add (hadj_edist _ _ h1)
              (add_le_add (hadj_edist _ _ h2) (hadj_edist _ _ h3))
          _ ≤ ((3 * k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + (1 + 1) ≤ 3 * k)
      · have h1 : (graftedHoleJumpTree k).Adj (Sum.inr (⟨4, by omega⟩, f))
            (Sum.inl (Sum.inr (⟨1, by omega⟩, true))) :=
          Or.inr ⟨(⟨4, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))
            (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
        have h3 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) c :=
          Or.inl ⟨_, _, rfl, rfl, rfl⟩
        calc (graftedHoleJumpTree k).edist _ c
            ≤ (graftedHoleJumpTree k).edist _ (Sum.inl (Sum.inr (⟨1, by omega⟩, true))) +
              ((graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))
                (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) +
               (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) c) :=
              SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ 1 + (1 + 1) := add_le_add (hadj_edist _ _ h1)
              (add_le_add (hadj_edist _ _ h2) (hadj_edist _ _ h3))
          _ ≤ ((3 * k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + (1 + 1) ≤ 3 * k)
  -- Distance to mid = x_{3k} for Left vertices: ≤ 3k + 3
  have hcm : (graftedHoleJumpTree k).edist c mid ≤ ((3 * k : ℕ) : ℕ∞) := by
    calc (graftedHoleJumpTree k).edist c mid
        ≤ (Int.natAbs ((0 : ℤ) - (3 * k : ℤ)) : ℕ∞) :=
          graftedHoleJumpTree_edist_leg0 k ⟨0, by omega⟩ ⟨3 * k, by omega⟩
      _ = ((3 * k : ℕ) : ℕ∞) := by congr 1; omega
  have hwm : (graftedHoleJumpTree k).edist w0 mid ≤ ((3 * k : ℕ) : ℕ∞) := by
    calc (graftedHoleJumpTree k).edist w0 mid
        ≤ (Int.natAbs ((6 * k : ℤ) - (3 * k : ℤ)) : ℕ∞) :=
          graftedHoleJumpTree_edist_leg0 k ⟨6 * k, by omega⟩ ⟨3 * k, by omega⟩
      _ = ((3 * k : ℕ) : ℕ∞) := by congr 1; omega
  have hleft_mid : ∀ x, isLeft x → (graftedHoleJumpTree k).edist x mid ≤ ((3 * k + 3 : ℕ) : ℕ∞) := by
    intro x hx
    rcases x with (i | ⟨b, f⟩) | ⟨i, f⟩
    · have hi : i.1 ≤ 3 * k := hx
      calc (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl i)) mid
          ≤ (Int.natAbs ((i.1 : ℤ) - (3 * k : ℤ)) : ℕ∞) :=
            graftedHoleJumpTree_edist_leg0 k i ⟨3 * k, by omega⟩
        _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    · have hxc : (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (b, f))) c ≤ 2 := by
        cases f
        · have h1 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, false))) c :=
            Or.inl ⟨_, _, rfl, rfl, rfl⟩
          exact (hadj_edist _ _ h1).trans (by norm_num)
        · have h1 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, true)))
              (Sum.inl (Sum.inr (b, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
          have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, false))) c :=
            Or.inl ⟨_, _, rfl, rfl, rfl⟩
          exact (SimpleGraph.edist_triangle (v := Sum.inl (Sum.inr (b, false)))).trans
            (add_le_add (hadj_edist _ _ h1) (hadj_edist _ _ h2))
      calc (graftedHoleJumpTree k).edist _ mid
          ≤ (graftedHoleJumpTree k).edist _ c + (graftedHoleJumpTree k).edist c mid :=
            SimpleGraph.edist_triangle
        _ ≤ 2 + ((3 * k : ℕ) : ℕ∞) := add_le_add hxc hcm
        _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 + 3 * k ≤ 3 * k + 3)
    · have hxc : (graftedHoleJumpTree k).edist (Sum.inr (i, f)) c ≤ 3 := by
        fin_cases i
        · exact False.elim hx
        · exact False.elim hx
        · exact False.elim hx
        · have h1 : (graftedHoleJumpTree k).Adj (Sum.inr (⟨3, by omega⟩, f))
              (Sum.inl (Sum.inr (⟨0, by omega⟩, true))) :=
            Or.inr ⟨(⟨3, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
          have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))
              (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
          have h3 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) c :=
            Or.inl ⟨_, _, rfl, rfl, rfl⟩
          calc (graftedHoleJumpTree k).edist _ c
              ≤ (graftedHoleJumpTree k).edist _ (Sum.inl (Sum.inr (⟨0, by omega⟩, true))) +
                ((graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))
                  (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) +
                 (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) c) :=
                SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
            _ ≤ 1 + (1 + 1) := add_le_add (hadj_edist _ _ h1)
                (add_le_add (hadj_edist _ _ h2) (hadj_edist _ _ h3))
            _ = 3 := by norm_num
        · have h1 : (graftedHoleJumpTree k).Adj (Sum.inr (⟨4, by omega⟩, f))
              (Sum.inl (Sum.inr (⟨1, by omega⟩, true))) :=
            Or.inr ⟨(⟨4, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
          have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))
              (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
          have h3 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) c :=
            Or.inl ⟨_, _, rfl, rfl, rfl⟩
          calc (graftedHoleJumpTree k).edist _ c
              ≤ (graftedHoleJumpTree k).edist _ (Sum.inl (Sum.inr (⟨1, by omega⟩, true))) +
                ((graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))
                  (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) +
                 (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) c) :=
                SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
            _ ≤ 1 + (1 + 1) := add_le_add (hadj_edist _ _ h1)
                (add_le_add (hadj_edist _ _ h2) (hadj_edist _ _ h3))
            _ = 3 := by norm_num
      calc (graftedHoleJumpTree k).edist _ mid
          ≤ (graftedHoleJumpTree k).edist _ c + (graftedHoleJumpTree k).edist c mid :=
            SimpleGraph.edist_triangle
        _ ≤ 3 + ((3 * k : ℕ) : ℕ∞) := add_le_add hxc hcm
        _ = ((3 * k + 3 : ℕ) : ℕ∞) := by push_cast; ring
  -- Distance to w0 for Right (¬isLeft) vertices: ≤ 3k
  have hright_w0 : ∀ x, ¬isLeft x → (graftedHoleJumpTree k).edist x w0 ≤ ((3 * k : ℕ) : ℕ∞) := by
    intro x hx
    rcases x with (i | ⟨b, f⟩) | ⟨i, f⟩
    · have hi : 3 * k < i.1 := Nat.lt_of_not_le hx
      have hi2 := i.2
      calc (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl i)) w0
          ≤ (Int.natAbs ((i.1 : ℤ) - (6 * k : ℤ)) : ℕ∞) :=
            graftedHoleJumpTree_edist_leg0 k i ⟨6 * k, by omega⟩
        _ ≤ ((3 * k : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    · exact False.elim (hx trivial)
    · fin_cases i
      · exact (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩)).trans
          (by exact_mod_cast (by omega : 1 ≤ 3 * k))
      · calc (graftedHoleJumpTree k).edist _ w0
            ≤ (graftedHoleJumpTree k).edist _ (Sum.inr (⟨0, by omega⟩, false)) +
              (graftedHoleJumpTree k).edist (Sum.inr (⟨0, by omega⟩, false)) w0 :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add (hadj_edist _ _ (Or.inr ⟨(⟨1, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩))
              (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, false), Or.inr ⟨rfl, rfl⟩⟩))
          _ ≤ ((3 * k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + 1 ≤ 3 * k)
      · calc (graftedHoleJumpTree k).edist _ w0
            ≤ (graftedHoleJumpTree k).edist _ (Sum.inr (⟨0, by omega⟩, true)) +
              (graftedHoleJumpTree k).edist (Sum.inr (⟨0, by omega⟩, true)) w0 :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add (hadj_edist _ _ (Or.inr ⟨(⟨2, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩))
              (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, true), Or.inr ⟨rfl, rfl⟩⟩))
          _ ≤ ((3 * k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + 1 ≤ 3 * k)
      · exact False.elim (hx trivial)
      · exact False.elim (hx trivial)
  -- Distance to mid for Right vertices: ≤ 3k + 2
  have hright_mid : ∀ x, ¬isLeft x → (graftedHoleJumpTree k).edist x mid ≤ ((3 * k + 2 : ℕ) : ℕ∞) := by
    intro x hx
    rcases x with (i | ⟨b, f⟩) | ⟨i, f⟩
    · have hi : 3 * k < i.1 := Nat.lt_of_not_le hx
      have hi2 := i.2
      calc (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl i)) mid
          ≤ (Int.natAbs ((i.1 : ℤ) - (3 * k : ℤ)) : ℕ∞) :=
            graftedHoleJumpTree_edist_leg0 k i ⟨3 * k, by omega⟩
        _ ≤ ((3 * k + 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    · exact False.elim (hx trivial)
    · have hxw : (graftedHoleJumpTree k).edist (Sum.inr (i, f)) w0 ≤ 2 := by
        fin_cases i
        · exact (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩)).trans (by norm_num)
        · calc (graftedHoleJumpTree k).edist _ w0
              ≤ (graftedHoleJumpTree k).edist _ (Sum.inr (⟨0, by omega⟩, false)) +
                (graftedHoleJumpTree k).edist (Sum.inr (⟨0, by omega⟩, false)) w0 :=
                SimpleGraph.edist_triangle
            _ ≤ 1 + 1 := add_le_add (hadj_edist _ _ (Or.inr ⟨(⟨1, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩))
                (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, false), Or.inr ⟨rfl, rfl⟩⟩))
            _ = 2 := by norm_num
        · calc (graftedHoleJumpTree k).edist _ w0
              ≤ (graftedHoleJumpTree k).edist _ (Sum.inr (⟨0, by omega⟩, true)) +
                (graftedHoleJumpTree k).edist (Sum.inr (⟨0, by omega⟩, true)) w0 :=
                SimpleGraph.edist_triangle
            _ ≤ 1 + 1 := add_le_add (hadj_edist _ _ (Or.inr ⟨(⟨2, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩))
                (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, true), Or.inr ⟨rfl, rfl⟩⟩))
            _ = 2 := by norm_num
        · exact False.elim (hx trivial)
        · exact False.elim (hx trivial)
      calc (graftedHoleJumpTree k).edist _ mid
          ≤ (graftedHoleJumpTree k).edist _ w0 + (graftedHoleJumpTree k).edist w0 mid :=
            SimpleGraph.edist_triangle
        _ ≤ 2 + ((3 * k : ℕ) : ℕ∞) := add_le_add hxw hwm
        _ = ((3 * k + 2 : ℕ) : ℕ∞) := by push_cast; ring
  -- Combine all four quadrants!
  by_cases hu : isLeft u <;> by_cases hv : isLeft v
  · calc (graftedHoleJumpTree k).edist u v
        ≤ (graftedHoleJumpTree k).edist u c + (graftedHoleJumpTree k).edist c v :=
          SimpleGraph.edist_triangle
      _ = (graftedHoleJumpTree k).edist u c + (graftedHoleJumpTree k).edist v c := by
          rw [SimpleGraph.edist_comm (u := c)]
      _ ≤ ((3 * k : ℕ) : ℕ∞) + ((3 * k : ℕ) : ℕ∞) := add_le_add (hleft_c u hu) (hleft_c v hv)
      _ ≤ ((6 * k + 5 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 3 * k + 3 * k ≤ 6 * k + 5)
  · calc (graftedHoleJumpTree k).edist u v
        ≤ (graftedHoleJumpTree k).edist u mid + (graftedHoleJumpTree k).edist mid v :=
          SimpleGraph.edist_triangle
      _ = (graftedHoleJumpTree k).edist u mid + (graftedHoleJumpTree k).edist v mid := by
          rw [SimpleGraph.edist_comm (u := mid)]
      _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) + ((3 * k + 2 : ℕ) : ℕ∞) :=
          add_le_add (hleft_mid u hu) (hright_mid v hv)
      _ = ((6 * k + 5 : ℕ) : ℕ∞) := by push_cast; ring
  · calc (graftedHoleJumpTree k).edist u v
        ≤ (graftedHoleJumpTree k).edist u mid + (graftedHoleJumpTree k).edist mid v :=
          SimpleGraph.edist_triangle
      _ = (graftedHoleJumpTree k).edist u mid + (graftedHoleJumpTree k).edist v mid := by
          rw [SimpleGraph.edist_comm (u := mid)]
      _ ≤ ((3 * k + 2 : ℕ) : ℕ∞) + ((3 * k + 3 : ℕ) : ℕ∞) :=
          add_le_add (hright_mid u hu) (hleft_mid v hv)
      _ = ((6 * k + 5 : ℕ) : ℕ∞) := by push_cast; ring
  · calc (graftedHoleJumpTree k).edist u v
        ≤ (graftedHoleJumpTree k).edist u w0 + (graftedHoleJumpTree k).edist w0 v :=
          SimpleGraph.edist_triangle
      _ = (graftedHoleJumpTree k).edist u w0 + (graftedHoleJumpTree k).edist v w0 := by
          rw [SimpleGraph.edist_comm (u := w0)]
      _ ≤ ((3 * k : ℕ) : ℕ∞) + ((3 * k : ℕ) : ℕ∞) := add_le_add (hright_w0 u hu) (hright_w0 v hv)
      _ ≤ ((6 * k + 5 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 3 * k + 3 * k ≤ 6 * k + 5)

/-- Exact extended diameter and diameter of `T_k`: `6k + 5` for every `k ≥ 1`. -/
theorem graftedHoleJumpTree_diam (k : ℕ) (hk : 1 ≤ k) :
    (graftedHoleJumpTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
    (graftedHoleJumpTree k).diam = 6 * k + 5 := by
  have hle : (graftedHoleJumpTree k).ediam ≤ ((6 * k + 5 : ℕ) : ℕ∞) :=
    SimpleGraph.ediam_le_of_edist_le (graftedHoleJumpTree_edist_le k hk)
  have hge : ((6 * k + 5 : ℕ) : ℕ∞) ≤ (graftedHoleJumpTree k).ediam := by
    let u : GraftedHoleJumpVert k := Sum.inr (⟨3, by omega⟩, false)
    let v : GraftedHoleJumpVert k := Sum.inr (⟨1, by omega⟩, false)
    have hdist := natAbs_sub_le_edist (graftedHoleJumpCoord k)
      (graftedHoleJumpCoord_lipschitz k) u v
    have hval : Int.natAbs (graftedHoleJumpCoord k u - graftedHoleJumpCoord k v) = 6 * k + 5 := by
      dsimp [u, v, graftedHoleJumpCoord]; omega
    rw [hval] at hdist
    exact hdist.trans SimpleGraph.edist_le_ediam
  have hediam : (graftedHoleJumpTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) := le_antisymm hle hge
  refine ⟨hediam, ?_⟩
  rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]

/-- Exact extended diameter and diameter of `T_k'`: `6k + 5` for every `k ≥ 1`. -/
theorem graftedHoleJumpExtTree_diam (k : ℕ) (hk : 1 ≤ k) :
    (graftedHoleJumpExtTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
    (graftedHoleJumpExtTree k).diam = 6 * k + 5 := by
  let mid : GraftedHoleJumpVert k := graftedHoleJumpZeroVertex k
  -- Distance in T_k' between two `some` vertices is ≤ their distance in T_k
  have hsome_le : ∀ x y : GraftedHoleJumpVert k,
      (graftedHoleJumpExtTree k).edist (some x) (some y) ≤ (graftedHoleJumpTree k).edist x y := by
    intro x y
    rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf, le_sInf_iff]
    rintro _ ⟨w, rfl⟩
    exact sInf_le ⟨w.map ⟨some, fun h => h⟩, by simp⟩
  -- Every vertex of T_k has distance ≤ 3k + 3 to x_{3k} in T_k
  have hmid_le : ∀ x : GraftedHoleJumpVert k,
      (graftedHoleJumpTree k).edist x mid ≤ ((3 * k + 3 : ℕ) : ℕ∞) := by
    intro x
    let c : GraftedHoleJumpVert k := Sum.inl (Sum.inl ⟨0, by omega⟩)
    let w0 : GraftedHoleJumpVert k := Sum.inl (Sum.inl ⟨6 * k, by omega⟩)
    have hadj_edist : ∀ a b, (graftedHoleJumpTree k).Adj a b →
        (graftedHoleJumpTree k).edist a b ≤ 1 := fun a b h =>
      le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr h)
    have hcm : (graftedHoleJumpTree k).edist c mid ≤ ((3 * k : ℕ) : ℕ∞) := by
      calc (graftedHoleJumpTree k).edist c mid
          ≤ (Int.natAbs ((0 : ℤ) - (3 * k : ℤ)) : ℕ∞) :=
            graftedHoleJumpTree_edist_leg0 k ⟨0, by omega⟩ ⟨3 * k, by omega⟩
        _ = ((3 * k : ℕ) : ℕ∞) := by congr 1; omega
    have hwm : (graftedHoleJumpTree k).edist w0 mid ≤ ((3 * k : ℕ) : ℕ∞) := by
      calc (graftedHoleJumpTree k).edist w0 mid
          ≤ (Int.natAbs ((6 * k : ℤ) - (3 * k : ℤ)) : ℕ∞) :=
            graftedHoleJumpTree_edist_leg0 k ⟨6 * k, by omega⟩ ⟨3 * k, by omega⟩
        _ = ((3 * k : ℕ) : ℕ∞) := by congr 1; omega
    rcases x with (i | ⟨b, f⟩) | ⟨i, f⟩
    · have hi := i.2
      calc (graftedHoleJumpTree k).edist (Sum.inl (Sum.inl i)) mid
          ≤ (Int.natAbs ((i.1 : ℤ) - (3 * k : ℤ)) : ℕ∞) :=
            graftedHoleJumpTree_edist_leg0 k i ⟨3 * k, by omega⟩
        _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    · have hxc : (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (b, f))) c ≤ 2 := by
        cases f
        · have h1 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, false))) c :=
            Or.inl ⟨_, _, rfl, rfl, rfl⟩
          exact (hadj_edist _ _ h1).trans (by norm_num)
        · have h1 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, true)))
              (Sum.inl (Sum.inr (b, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
          have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (b, false))) c :=
            Or.inl ⟨_, _, rfl, rfl, rfl⟩
          exact (SimpleGraph.edist_triangle (v := Sum.inl (Sum.inr (b, false)))).trans
            (add_le_add (hadj_edist _ _ h1) (hadj_edist _ _ h2))
      calc (graftedHoleJumpTree k).edist _ mid
          ≤ (graftedHoleJumpTree k).edist _ c + (graftedHoleJumpTree k).edist c mid :=
            SimpleGraph.edist_triangle
        _ ≤ 2 + ((3 * k : ℕ) : ℕ∞) := add_le_add hxc hcm
        _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 + 3 * k ≤ 3 * k + 3)
    · fin_cases i
      · calc (graftedHoleJumpTree k).edist _ mid
            ≤ (graftedHoleJumpTree k).edist _ w0 + (graftedHoleJumpTree k).edist w0 mid :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + ((3 * k : ℕ) : ℕ∞) := add_le_add
              (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩)) hwm
          _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + 3 * k ≤ 3 * k + 3)
      · calc (graftedHoleJumpTree k).edist _ mid
            ≤ (graftedHoleJumpTree k).edist _ w0 + (graftedHoleJumpTree k).edist w0 mid :=
              SimpleGraph.edist_triangle
          _ ≤ 2 + ((3 * k : ℕ) : ℕ∞) := add_le_add
              ((SimpleGraph.edist_triangle (v := Sum.inr (⟨0, by omega⟩, false))).trans
                (add_le_add (hadj_edist _ _ (Or.inr ⟨(⟨1, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩))
                  (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, false), Or.inr ⟨rfl, rfl⟩⟩)))) hwm
          _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 + 3 * k ≤ 3 * k + 3)
      · calc (graftedHoleJumpTree k).edist _ mid
            ≤ (graftedHoleJumpTree k).edist _ w0 + (graftedHoleJumpTree k).edist w0 mid :=
              SimpleGraph.edist_triangle
          _ ≤ 2 + ((3 * k : ℕ) : ℕ∞) := add_le_add
              ((SimpleGraph.edist_triangle (v := Sum.inr (⟨0, by omega⟩, true))).trans
                (add_le_add (hadj_edist _ _ (Or.inr ⟨(⟨2, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩))
                  (hadj_edist _ _ (Or.inr ⟨(⟨0, by omega⟩, true), Or.inr ⟨rfl, rfl⟩⟩)))) hwm
          _ ≤ ((3 * k + 3 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 + 3 * k ≤ 3 * k + 3)
      · have h1 : (graftedHoleJumpTree k).Adj (Sum.inr (⟨3, by omega⟩, f))
            (Sum.inl (Sum.inr (⟨0, by omega⟩, true))) :=
          Or.inr ⟨(⟨3, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))
            (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
        have h3 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) c :=
          Or.inl ⟨_, _, rfl, rfl, rfl⟩
        have hxc : (graftedHoleJumpTree k).edist (Sum.inr (⟨3, by omega⟩, f)) c ≤ 3 :=
          calc (graftedHoleJumpTree k).edist _ c
              ≤ (graftedHoleJumpTree k).edist _ (Sum.inl (Sum.inr (⟨0, by omega⟩, true))) +
                ((graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))
                  (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) +
                 (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨0, by omega⟩, false))) c) :=
                SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
            _ ≤ 1 + (1 + 1) := add_le_add (hadj_edist _ _ h1)
                (add_le_add (hadj_edist _ _ h2) (hadj_edist _ _ h3))
            _ = 3 := by norm_num
        calc (graftedHoleJumpTree k).edist _ mid
            ≤ (graftedHoleJumpTree k).edist _ c + (graftedHoleJumpTree k).edist c mid :=
              SimpleGraph.edist_triangle
          _ ≤ 3 + ((3 * k : ℕ) : ℕ∞) := add_le_add hxc hcm
          _ = ((3 * k + 3 : ℕ) : ℕ∞) := by push_cast; ring
      · have h1 : (graftedHoleJumpTree k).Adj (Sum.inr (⟨4, by omega⟩, f))
            (Sum.inl (Sum.inr (⟨1, by omega⟩, true))) :=
          Or.inr ⟨(⟨4, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        have h2 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))
            (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) := Or.inl ⟨_, _, rfl, rfl, rfl⟩
        have h3 : (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) c :=
          Or.inl ⟨_, _, rfl, rfl, rfl⟩
        have hxc : (graftedHoleJumpTree k).edist (Sum.inr (⟨4, by omega⟩, f)) c ≤ 3 :=
          calc (graftedHoleJumpTree k).edist _ c
              ≤ (graftedHoleJumpTree k).edist _ (Sum.inl (Sum.inr (⟨1, by omega⟩, true))) +
                ((graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))
                  (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) +
                 (graftedHoleJumpTree k).edist (Sum.inl (Sum.inr (⟨1, by omega⟩, false))) c) :=
                SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
            _ ≤ 1 + (1 + 1) := add_le_add (hadj_edist _ _ h1)
                (add_le_add (hadj_edist _ _ h2) (hadj_edist _ _ h3))
            _ = 3 := by norm_num
        calc (graftedHoleJumpTree k).edist _ mid
            ≤ (graftedHoleJumpTree k).edist _ c + (graftedHoleJumpTree k).edist c mid :=
              SimpleGraph.edist_triangle
          _ ≤ 3 + ((3 * k : ℕ) : ℕ∞) := add_le_add hxc hcm
          _ = ((3 * k + 3 : ℕ) : ℕ∞) := by push_cast; ring
  have hle : (graftedHoleJumpExtTree k).ediam ≤ ((6 * k + 5 : ℕ) : ℕ∞) := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
    have hnone_mid : (graftedHoleJumpExtTree k).edist none (some mid) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr rfl
    cases u with
    | none =>
      cases v with
      | none => simp
      | some y =>
        calc (graftedHoleJumpExtTree k).edist none (some y)
            ≤ (graftedHoleJumpExtTree k).edist none (some mid) +
              (graftedHoleJumpExtTree k).edist (some mid) (some y) := SimpleGraph.edist_triangle
          _ ≤ 1 + (graftedHoleJumpTree k).edist mid y := by
              rw [hnone_mid]; exact add_le_add le_rfl (hsome_le mid y)
          _ = 1 + (graftedHoleJumpTree k).edist y mid := by rw [SimpleGraph.edist_comm]
          _ ≤ 1 + ((3 * k + 3 : ℕ) : ℕ∞) := add_le_add le_rfl (hmid_le y)
          _ ≤ ((6 * k + 5 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + (3 * k + 3) ≤ 6 * k + 5)
    | some x =>
      cases v with
      | none =>
        rw [SimpleGraph.edist_comm]
        calc (graftedHoleJumpExtTree k).edist none (some x)
            ≤ (graftedHoleJumpExtTree k).edist none (some mid) +
              (graftedHoleJumpExtTree k).edist (some mid) (some x) := SimpleGraph.edist_triangle
          _ ≤ 1 + (graftedHoleJumpTree k).edist mid x := by
              rw [hnone_mid]; exact add_le_add le_rfl (hsome_le mid x)
          _ = 1 + (graftedHoleJumpTree k).edist x mid := by rw [SimpleGraph.edist_comm]
          _ ≤ 1 + ((3 * k + 3 : ℕ) : ℕ∞) := add_le_add le_rfl (hmid_le x)
          _ ≤ ((6 * k + 5 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + (3 * k + 3) ≤ 6 * k + 5)
      | some y =>
        exact (hsome_le x y).trans (graftedHoleJumpTree_edist_le k hk x y)
  -- Lower bound via extended 1-Lipschitz coordinate sending `none ↦ 3k + 1`
  have hge : ((6 * k + 5 : ℕ) : ℕ∞) ≤ (graftedHoleJumpExtTree k).ediam := by
    let φ : Option (GraftedHoleJumpVert k) → ℤ
      | none => (3 * k + 1 : ℤ)
      | some w => graftedHoleJumpCoord k w
    have hlip : ∀ x y, (graftedHoleJumpExtTree k).Adj x y → Int.natAbs (φ x - φ y) ≤ 1 := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim hxy
        | some w =>
          cases hxy
          dsimp [φ, graftedHoleJumpZeroVertex, graftedHoleJumpCoord]; omega
      | some w =>
        cases y with
        | none =>
          cases hxy
          dsimp [φ, graftedHoleJumpZeroVertex, graftedHoleJumpCoord]; omega
        | some z => exact graftedHoleJumpCoord_lipschitz k w z hxy
    let u : Option (GraftedHoleJumpVert k) := some (Sum.inr (⟨3, by omega⟩, false))
    let v : Option (GraftedHoleJumpVert k) := some (Sum.inr (⟨1, by omega⟩, false))
    have hdist := natAbs_sub_le_edist φ hlip u v
    have hval : Int.natAbs (φ u - φ v) = 6 * k + 5 := by
      dsimp [u, v, φ, graftedHoleJumpCoord]; omega
    rw [hval] at hdist
    exact hdist.trans SimpleGraph.edist_le_ediam
  have hediam : (graftedHoleJumpExtTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) := le_antisymm hle hge
  refine ⟨hediam, ?_⟩
  rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]

/-- Proposition `prop:outside` for `T_k`: all structural invariants hold for every `k ≥ 1`. -/
theorem graftedHoleJumpTree_invariants (k : ℕ) (hk : 1 ≤ k) :
    -- (1) Maximum degree 3 and exact degree counts
    (∀ v, (graftedHoleJumpTree k).degree v ≤ 3) ∧
    (∃ v, (graftedHoleJumpTree k).degree v = 3) ∧
    (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 2).card = 6 * k + 1 ∧
    (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 3).card = 6 ∧
    (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 1).card = 8 ∧
    -- (2) Two adjacent vertices of degree 2
    (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
      (graftedHoleJumpTree k).degree u = 2 ∧ (graftedHoleJumpTree k).degree v = 2) ∧
    -- (3) Two adjacent vertices of degree 3
    (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
      (graftedHoleJumpTree k).degree u = 3 ∧ (graftedHoleJumpTree k).degree v = 3) ∧
    -- (4) Even-degree vertices induce a forest with at least 3 components
    (((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).IsAcyclic ∧
      ∃ c1 c2 c3 :
        ((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).ConnectedComponent,
        c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
    -- (5) Branch vertex c = x_0 has degree 3 and no leaf neighbor
    ((graftedHoleJumpTree k).degree (Sum.inl (Sum.inl ⟨0, by omega⟩)) = 3 ∧
      ∀ w, (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inl ⟨0, by omega⟩)) w →
        (graftedHoleJumpTree k).degree w ≠ 1) ∧
    -- (6) No simple path contains all vertices of degree 3
    (¬∃ (u v : GraftedHoleJumpVert k) (p : (graftedHoleJumpTree k).Walk u v),
      p.IsPath ∧ ∀ w, (graftedHoleJumpTree k).degree w = 3 → w ∈ p.support) ∧
    -- (7) Exact diameter 6k + 5
    ((graftedHoleJumpTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
      (graftedHoleJumpTree k).diam = 6 * k + 5) := by
  have hcnt := graftedHoleJumpTree_degree_counts k hk
  have hdeg := graftedHoleJumpTree_degree k hk
  refine ⟨hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2, ?_, ?_, ?_, ?_, ?_,
    graftedHoleJumpTree_diam k hk⟩
  · -- Adjacent degree-2 vertices: x_1 and x_2
    refine ⟨Sum.inl (Sum.inl ⟨1, by omega⟩), Sum.inl (Sum.inl ⟨2, by omega⟩),
      Or.inl ⟨_, _, rfl, rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rw [hdeg]; simp [show 1 ≠ 6 * k by omega]
    · rw [hdeg]; simp [show 2 ≠ 6 * k by omega]
  · -- Adjacent degree-3 vertices: w_0 = x_{6k} and a = inr (0, false)
    refine ⟨Sum.inl (Sum.inl ⟨6 * k, by omega⟩), Sum.inr (⟨0, by omega⟩, false),
      Or.inr ⟨(⟨0, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · rw [hdeg]; simp
    · rw [hdeg]; simp
  · -- Even-degree vertices induce a forest with ≥ 3 components (x_1, u_1, u_2)
    have hTree := graftedHoleJumpTree_isTree k
    refine ⟨isAcyclic_induce hTree.isAcyclic _, ?_⟩
    set H := (graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}
    let v1 : {v | Even ((graftedHoleJumpTree k).degree v)} :=
      ⟨Sum.inl (Sum.inl ⟨1, by omega⟩), by
        show Even ((graftedHoleJumpTree k).degree _)
        rw [hdeg]; simp [show 1 ≠ 6 * k by omega]⟩
    let v2 : {v | Even ((graftedHoleJumpTree k).degree v)} :=
      ⟨Sum.inl (Sum.inr (⟨0, by omega⟩, false)), by
        show Even ((graftedHoleJumpTree k).degree _)
        rw [hdeg]; simp⟩
    let v3 : {v | Even ((graftedHoleJumpTree k).degree v)} :=
      ⟨Sum.inl (Sum.inr (⟨1, by omega⟩, false)), by
        show Even ((graftedHoleJumpTree k).degree _)
        rw [hdeg]; simp⟩
    have hiso_u : ∀ (b : Fin 2) (w : {v | Even ((graftedHoleJumpTree k).degree v)}),
        ¬H.Adj ⟨Sum.inl (Sum.inr (b, false)), by
          show Even ((graftedHoleJumpTree k).degree _)
          rw [hdeg]; simp⟩ w := by
      intro b ⟨w, hw⟩ hadj
      have hmem : w ∈ (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inr (b, false))) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [graftedHoleJumpTree_neighborFinset_short_mid k b] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [Set.mem_ofPred_eq] at hw
      rcases hmem with rfl | rfl
      · rw [hdeg] at hw; dsimp only at hw; simp only [true_or, ↓reduceIte] at hw; rcases hw with ⟨r, hr⟩; omega
      · rw [hdeg] at hw; dsimp only at hw; rcases hw with ⟨r, hr⟩; omega
    refine ⟨H.connectedComponentMk v1, H.connectedComponentMk v2, H.connectedComponentMk v3,
      ?_, ?_, ?_⟩
    · intro h
      have hr : H.Reachable v2 v1 := (SimpleGraph.ConnectedComponent.eq.mp h).symm
      have heq := eq_of_reachable_isolated (hiso_u ⟨0, by omega⟩) hr
      have hval := congrArg Subtype.val heq
      cases hval
    · intro h
      have hr : H.Reachable v3 v1 := (SimpleGraph.ConnectedComponent.eq.mp h).symm
      have heq := eq_of_reachable_isolated (hiso_u ⟨1, by omega⟩) hr
      have hval := congrArg Subtype.val heq
      cases hval
    · intro h
      have hr : H.Reachable v2 v3 := SimpleGraph.ConnectedComponent.eq.mp h
      have heq := eq_of_reachable_isolated (hiso_u ⟨0, by omega⟩) hr
      have hval := congrArg Subtype.val heq
      simp [v3] at hval
  · -- c = x_0 has degree 3 and no leaf neighbor
    refine ⟨by rw [hdeg]; simp, fun w hadj => ?_⟩
    have hmem : w ∈ (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inl ⟨0, by omega⟩)) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    rw [graftedHoleJumpTree_neighborFinset_leg0_zero k hk] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [hdeg]; simp [show 1 ≠ 6 * k by omega]
    · rw [hdeg]; dsimp only; omega
    · rw [hdeg]; dsimp only; omega
  · -- No simple path contains all degree-3 vertices (use w_0, w_1, w_2)
    rintro ⟨u, v, p, hp, hall⟩
    let c : GraftedHoleJumpVert k := Sum.inl (Sum.inl ⟨0, by omega⟩)
    let w0 : GraftedHoleJumpVert k := Sum.inl (Sum.inl ⟨6 * k, by omega⟩)
    let w1 : GraftedHoleJumpVert k := Sum.inl (Sum.inr (⟨0, by omega⟩, true))
    let w2 : GraftedHoleJumpVert k := Sum.inl (Sum.inr (⟨1, by omega⟩, true))
    exact no_path_containing_three_branches c w0 w1 w2 (graftedHoleJumpBranch k)
      (graftedHoleJumpBranch_cut k)
      (by intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); dsimp at this; omega)
      (by simp [w1, c]) (by simp [w2, c])
      (by dsimp [w0, w1, graftedHoleJumpBranch]; decide)
      (by dsimp [w0, w2, graftedHoleJumpBranch]; decide)
      (by dsimp [w1, w2, graftedHoleJumpBranch]; decide) p hp
      (hall w0 (by rw [hdeg]; simp [w0]))
      (hall w1 (by rw [hdeg]))
      (hall w2 (by rw [hdeg]))

/-- Proposition `prop:outside` for `T_k'`: all structural invariants hold for every `k ≥ 1`. -/
theorem graftedHoleJumpExtTree_invariants (k : ℕ) (hk : 1 ≤ k) :
    -- (1) Maximum degree 3 and exact degree counts
    (∀ v, (graftedHoleJumpExtTree k).degree v ≤ 3) ∧
    (∃ v, (graftedHoleJumpExtTree k).degree v = 3) ∧
    (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 2).card = 6 * k ∧
    (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 3).card = 7 ∧
    (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 1).card = 9 ∧
    -- (2) Two adjacent vertices of degree 2
    (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
      (graftedHoleJumpExtTree k).degree u = 2 ∧ (graftedHoleJumpExtTree k).degree v = 2) ∧
    -- (3) Two adjacent vertices of degree 3
    (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
      (graftedHoleJumpExtTree k).degree u = 3 ∧ (graftedHoleJumpExtTree k).degree v = 3) ∧
    -- (4) Even-degree vertices induce a forest with at least 3 components
    (((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).IsAcyclic ∧
      ∃ c1 c2 c3 :
        ((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).ConnectedComponent,
        c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
    -- (5) Branch vertex c = x_0 has degree 3 and no leaf neighbor
    ((graftedHoleJumpExtTree k).degree (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) = 3 ∧
      ∀ w, (graftedHoleJumpExtTree k).Adj (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) w →
        (graftedHoleJumpExtTree k).degree w ≠ 1) ∧
    -- (6) No simple path contains all vertices of degree 3
    (¬∃ (u v : Option (GraftedHoleJumpVert k)) (p : (graftedHoleJumpExtTree k).Walk u v),
      p.IsPath ∧ ∀ w, (graftedHoleJumpExtTree k).degree w = 3 → w ∈ p.support) ∧
    -- (7) Exact diameter 6k + 5
    ((graftedHoleJumpExtTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
      (graftedHoleJumpExtTree k).diam = 6 * k + 5) := by
  have hcnt := graftedHoleJumpExtTree_degree_counts k hk
  have hdeg := graftedHoleJumpTree_degree k hk
  have hed := graftedHoleJumpExtTree_degree_some k
  have hne_z : ∀ (j : ℕ) (hj : j < 6 * k + 1), j ≠ 3 * k →
      (Sum.inl (Sum.inl ⟨j, hj⟩) : GraftedHoleJumpVert k) ≠ graftedHoleJumpZeroVertex k := by
    intro j hj hne h
    have hv := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
    dsimp at hv; omega
  refine ⟨hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2, ?_, ?_, ?_, ?_, ?_,
    graftedHoleJumpExtTree_diam k hk⟩
  · -- Adjacent degree-2 vertices: some x_1 and some x_2 (valid even for k = 1 since 3k ≥ 3)
    refine ⟨some (Sum.inl (Sum.inl ⟨1, by omega⟩)), some (Sum.inl (Sum.inl ⟨2, by omega⟩)),
      Or.inl ⟨_, _, rfl, rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rw [hed, hdeg]; simp [hne_z 1 (by omega) (by omega), show 1 ≠ 6 * k by omega]
    · rw [hed, hdeg]; simp [hne_z 2 (by omega) (by omega), show 2 ≠ 6 * k by omega]
  · -- Adjacent degree-3 vertices: some w_0 and some a
    refine ⟨some (Sum.inl (Sum.inl ⟨6 * k, by omega⟩)), some (Sum.inr (⟨0, by omega⟩, false)),
      Or.inr ⟨(⟨0, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · rw [hed, hdeg]; simp [hne_z (6 * k) (by omega) (by omega)]
    · rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]
  · -- Even-degree vertices induce a forest with ≥ 3 components (some x_1, some u_1, some u_2)
    have hTree : (graftedHoleJumpExtTree k).IsTree :=
      leafExtendGraph_isTree _ _ (graftedHoleJumpTree_isTree k)
    refine ⟨isAcyclic_induce hTree.isAcyclic _, ?_⟩
    set H := (graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}
    have hv1_ev : Even ((graftedHoleJumpExtTree k).degree (some (Sum.inl (Sum.inl ⟨1, by omega⟩)))) := by
      rw [hed, hdeg]; simp [hne_z 1 (by omega) (by omega), show 1 ≠ 6 * k by omega]
    have hv2_ev : Even ((graftedHoleJumpExtTree k).degree (some (Sum.inl (Sum.inr (⟨0, by omega⟩, false))))) := by
      rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]
    have hv3_ev : Even ((graftedHoleJumpExtTree k).degree (some (Sum.inl (Sum.inr (⟨1, by omega⟩, false))))) := by
      rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]
    let v1 : {v | Even ((graftedHoleJumpExtTree k).degree v)} := ⟨_, hv1_ev⟩
    let v2 : {v | Even ((graftedHoleJumpExtTree k).degree v)} := ⟨_, hv2_ev⟩
    let v3 : {v | Even ((graftedHoleJumpExtTree k).degree v)} := ⟨_, hv3_ev⟩
    have hiso_u : ∀ (b : Fin 2) (w : {v | Even ((graftedHoleJumpExtTree k).degree v)}),
        ¬H.Adj ⟨some (Sum.inl (Sum.inr (b, false))), by
          show Even ((graftedHoleJumpExtTree k).degree _)
          rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]⟩ w := by
      intro b ⟨w, hw⟩ hadj
      cases w with
      | none => simp [H, graftedHoleJumpExtTree, leafExtendGraph, graftedHoleJumpZeroVertex] at hadj
      | some w0 =>
        have hmem : w0 ∈ (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inr (b, false))) :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
        rw [graftedHoleJumpTree_neighborFinset_short_mid k b] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        simp only [Set.mem_ofPred_eq] at hw
        rcases hmem with rfl | rfl
        · rw [hed, hdeg] at hw; dsimp only at hw; simp only [hne_z 0 (by omega) (by omega), true_or, ↓reduceIte, add_zero] at hw; rcases hw with ⟨r, hr⟩; omega
        · have hne_st : (Sum.inl (Sum.inr (b, true)) : GraftedHoleJumpVert k) ≠
              graftedHoleJumpZeroVertex k := by simp [graftedHoleJumpZeroVertex]
          rw [hed, ite_eq_right_iff.mpr (fun h => False.elim (hne_st h)), hdeg] at hw
          dsimp only at hw; rcases hw with ⟨r, hr⟩; omega
    refine ⟨H.connectedComponentMk v1, H.connectedComponentMk v2, H.connectedComponentMk v3,
      ?_, ?_, ?_⟩
    · intro h
      have heq := eq_of_reachable_isolated (hiso_u ⟨0, by omega⟩)
        (SimpleGraph.ConnectedComponent.eq.mp h).symm
      have hval := congrArg Subtype.val heq
      simp [v1] at hval
    · intro h
      have heq := eq_of_reachable_isolated (hiso_u ⟨1, by omega⟩)
        (SimpleGraph.ConnectedComponent.eq.mp h).symm
      have hval := congrArg Subtype.val heq
      simp [v1] at hval
    · intro h
      have heq := eq_of_reachable_isolated (hiso_u ⟨0, by omega⟩)
        (SimpleGraph.ConnectedComponent.eq.mp h)
      have hval := congrArg Subtype.val heq
      simp [v3] at hval
  · -- c = x_0 has degree 3 and no leaf neighbor
    refine ⟨?_, fun w hadj => ?_⟩
    · rw [hed, ite_eq_right_iff.mpr (fun h => False.elim (hne_z 0 (by omega) (by omega) h)), hdeg]
      simp
    cases w with
    | none =>
      exact False.elim (hne_z 0 (by omega) (by omega) hadj)
    | some w0 =>
      have hmem : w0 ∈ (graftedHoleJumpTree k).neighborFinset (Sum.inl (Sum.inl ⟨0, by omega⟩)) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [graftedHoleJumpTree_neighborFinset_leg0_zero k hk] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rw [hed, hdeg]; simp [hne_z 1 (by omega) (by omega), show 1 ≠ 6 * k by omega]
      · rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]
      · rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]
  · -- No simple path contains all degree-3 vertices
    rintro ⟨u, v, p, hp, hall⟩
    let c : Option (GraftedHoleJumpVert k) := some (Sum.inl (Sum.inl ⟨0, by omega⟩))
    let w0 : Option (GraftedHoleJumpVert k) := some (Sum.inl (Sum.inl ⟨6 * k, by omega⟩))
    let w1 : Option (GraftedHoleJumpVert k) := some (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))
    let w2 : Option (GraftedHoleJumpVert k) := some (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))
    let branch' : Option (GraftedHoleJumpVert k) → Fin 3
      | none => 0
      | some w => graftedHoleJumpBranch k w
    have hcut' : ∀ x y, (graftedHoleJumpExtTree k).Adj x y →
        branch' x = branch' y ∨ x = c ∨ y = c := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim hxy
        | some w => cases hxy; left; rfl
      | some w =>
        cases y with
        | none => cases hxy; left; rfl
        | some z =>
          rcases graftedHoleJumpBranch_cut k w z hxy with h | rfl | rfl
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    exact no_path_containing_three_branches c w0 w1 w2 branch' hcut'
      (by intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h)));
          dsimp at this; omega)
      (by simp [w1, c]) (by simp [w2, c])
      (by dsimp [w0, w1, branch', graftedHoleJumpBranch]; decide)
      (by dsimp [w0, w2, branch', graftedHoleJumpBranch]; decide)
      (by dsimp [w1, w2, branch', graftedHoleJumpBranch]; decide) p hp
      (hall w0 (by rw [hed, hdeg]; simp [hne_z (6 * k) (by omega) (by omega)]))
      (hall w1 (by rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]))
      (hall w2 (by rw [hed, hdeg]; simp [graftedHoleJumpZeroVertex]))

end StructuralInvariants

/-! ## Section 4: Corollary `cor:outside` — Exclusion from All 10 Prior Tree Classes (Table `tab:classes`) -/

section PriorClassExclusion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row 1 (Kaplan–Lev–Roditty 2009; Sierra–Liu–Toy 2023): trees with at most one vertex of
degree `2` (which includes every rooted tree where every non-leaf has at least two children). -/
def ClassAtMostOneDeg2 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1

/-- The Row 1 test (rooted form, KLR 2009) asks for a vertex `root` such that every other
vertex has degree different from `2`. It imposes no tree or root-degree condition. -/
def ClassRootedMinTwoChildren (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ root : V, ∀ v : V, v ≠ root → G.degree v ≠ 2

theorem ClassRootedMinTwoChildren.to_atMostOneDeg2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ClassRootedMinTwoChildren G) : ClassAtMostOneDeg2 G := by
  rcases h with ⟨root, hroot⟩
  have hsub : (Finset.univ.filter fun v : V => G.degree v = 2) ⊆ {root} := by
    intro v hv
    rw [Finset.mem_singleton]
    by_contra hne
    exact hroot v hne (Finset.mem_filter.mp hv).2
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Row 2 (Liang–Wong–Zhu 2014): either `V_2` and `V \ V_2` are both independent sets, or `V_2`
induces a connected path and all other vertices have odd degree. -/
def ClassLiangWongZhu (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.IsIndepSet {v : V | G.degree v = 2} ∧ G.IsIndepSet {v : V | G.degree v ≠ 2}) ∨
  ((G.induce {v : V | G.degree v = 2}).Connected ∧ ∀ v : V, G.degree v ≠ 2 → Odd (G.degree v))

/-- Row 3 (A. Lozano, M. Mora, C. Seara and J. Tey, *Trees whose even-degree vertices induce a
path are antimagic*, Discuss. Math. Graph Theory 42 (2022), 959–966; arXiv:1905.06595): the
excluded structural hypothesis is that even-degree vertices induce a connected path
(in particular, the induced subgraph on even-degree vertices is connected). -/
def ClassEvenDegInducesPath (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.induce {v : V | Even (G.degree v)}).Connected

/-- Row 4 (L. Meng, *Trees of odd order with at most two vertices of degree two are
edge-graceful*, arXiv:2608.23881 (2026), Theorem 2): trees of odd order with at most two
vertices of degree `2` (formalized here without the tree hypothesis as a broader structural
superset). -/
def ClassMengOddAtMostTwoDeg2 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Odd (Fintype.card V) ∧ (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 2

/-- Row 5 (K.-N. Kuo, W.-T. Li and Y.-T. Liu, *A generalization of the subdivision of antimagic
trees with at most one vertex of degree-2*, Involve 18 (2025), no. 5, 821–828,
doi:10.2140/involve.2025.18.821; publisher abstract read, full text paywalled so no theorem
number is cited): uniform `t`-subdivisions (`t ≥ 0`) of trees with at most one vertex
of degree `2`. When `t ≥ 1`, every original edge is subdivided so no two vertices of degree `≥ 3`
are adjacent; when `t = 0`, at most one vertex has degree `2`. -/
def ClassKuoLiLiuUniformSubdiv (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ u v : V, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) ∨
  (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1

/-- Row 6 (Shang 2015 spiders, Chang–Chin–Li–Pan 2017 double spiders, LMST 2021 caterpillars).
The test asks only for a path containing all vertices of degree exactly `3` in the graph. -/
def ClassBranchOnOnePath (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w : V, G.degree w = 3 → w ∈ p.support

/-- Row 7 (Mora–Tey 2024). The test keeps only the leaf-neighbor condition at vertices of
degree at least `3`, with no connectedness or edge-count requirement. -/
def ClassMoraTeyPendant (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, 3 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1

/-- Two disjoint copies of a graph `H` joined by a single edge between `Sum.inl w0` and
`Sum.inr w1` (Muthukkumar–Rajendran 2025). -/
def twoCopiesJoined {W : Type*} (H : SimpleGraph W) (w0 w1 : W) : SimpleGraph (W ⊕ W) where
  Adj x y :=
    Sum.casesOn x
      (fun u => Sum.casesOn y (fun v => H.Adj u v) (fun v => u = w0 ∧ v = w1))
      (fun u => Sum.casesOn y (fun v => u = w1 ∧ v = w0) (fun v => H.Adj u v))
  symm := ⟨fun x y =>
    Sum.casesOn x
      (fun _ => Sum.casesOn y (fun _ h => H.symm.symm _ _ h) (fun _ h => ⟨h.2, h.1⟩))
      (fun _ => Sum.casesOn y (fun _ h => ⟨h.2, h.1⟩) (fun _ h => H.symm.symm _ _ h))⟩
  loopless := ⟨fun x =>
    Sum.casesOn x (fun u => H.loopless.irrefl u) (fun u => H.loopless.irrefl u)⟩

instance instDecidableRelTwoCopiesJoined {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w0 w1 : W) : DecidableRel (twoCopiesJoined H w0 w1).Adj :=
  fun x y =>
    Sum.casesOn x
      (fun u => Sum.casesOn y
        (fun v => inferInstanceAs (Decidable (H.Adj u v)))
        (fun v => inferInstanceAs (Decidable (u = w0 ∧ v = w1))))
      (fun u => Sum.casesOn y
        (fun v => inferInstanceAs (Decidable (u = w1 ∧ v = w0)))
        (fun v => inferInstanceAs (Decidable (H.Adj u v))))

theorem twoCopiesJoined_degree_inl {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w0 w1 u : W) :
    (twoCopiesJoined H w0 w1).degree (Sum.inl u) = H.degree u + if u = w0 then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (twoCopiesJoined H w0 w1).neighborFinset (Sum.inl u) =
      if u = w0 then insert (Sum.inr w1) ((H.neighborFinset u).image Sum.inl)
      else (H.neighborFinset u).image Sum.inl := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    split_ifs with hu
    · subst hu
      cases x <;> simp [twoCopiesJoined, SimpleGraph.mem_neighborFinset]
    · cases x <;> simp [twoCopiesJoined, SimpleGraph.mem_neighborFinset, hu]
  rw [hset]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inl_injective]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective, add_zero]

theorem twoCopiesJoined_degree_inr {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w0 w1 u : W) :
    (twoCopiesJoined H w0 w1).degree (Sum.inr u) = H.degree u + if u = w1 then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (twoCopiesJoined H w0 w1).neighborFinset (Sum.inr u) =
      if u = w1 then insert (Sum.inl w0) ((H.neighborFinset u).image Sum.inr)
      else (H.neighborFinset u).image Sum.inr := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    split_ifs with hu
    · subst hu
      cases x <;> simp [twoCopiesJoined, SimpleGraph.mem_neighborFinset]
    · cases x <;> simp [twoCopiesJoined, SimpleGraph.mem_neighborFinset, hu]
  rw [hset]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inr_injective]
  · rw [Finset.card_image_of_injective _ Sum.inr_injective, add_zero]

/-- Row 8 (S. Muthukkumar and K. Rajendran, *Generation of anti-magic graphs*, International
Journal of Analysis and Applications 23 (2025), 30, doi:10.28924/2291-8639-23-2025-30,
Definition 3.2 and Theorem 3.1): two disjoint copies of a finite graph `H` joined by a single
edge `(w0, w1)`. Every tree `T̂` produced by Muthukkumar–Rajendran Definition 3.2 (two copies
of an antimagic tree `T` joined at their anti-magic maximum vertex `û`) lies in this class
with `H = T` and `w0 = w1 = û`. -/
def ClassMuthukkumarRajendran (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (w0 w1 : W),
    Nonempty (G ≃g twoCopiesJoined H w0 w1)

/-- Row 9 (Li–Wang 2022): trees of diameter `4` or `5`. -/
def ClassDiameterFourOrFive (G : SimpleGraph V) : Prop :=
  G.diam = 4 ∨ G.diam = 5

/-- Row 10 (Chawathe–Krishna 2002): complete `m`-ary trees (every vertex has degree `≤ 2`, or
at most one vertex — the root when `m = 2` — has degree `2`). -/
def ClassCompleteMaryTree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, G.degree v ≤ 2) ∨ (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1

omit [DecidableEq V] in
/-- Graph isomorphisms preserve vertex degrees. -/
theorem iso_degree_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (v : V) : H.degree (φ v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have himg : H.neighborFinset (φ v) = (G.neighborFinset v).map φ.toEquiv.toEmbedding := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    constructor
    · intro h
      refine ⟨φ.symm w, ?_, by simp⟩
      exact (φ.map_rel_iff).mp (by simpa using h)
    · rintro ⟨u, hu, rfl⟩
      exact (φ.map_rel_iff).mpr hu
  rw [himg, Finset.card_map]

omit [DecidableEq V] in
/-- Any graph of odd order fails `ClassMuthukkumarRajendran`, since `W ⊕ W` has even order
`2 * Fintype.card W`. -/
theorem not_classMuthukkumarRajendran_of_odd_card
    {G : SimpleGraph V} (hodd : Odd (Fintype.card V)) :
    ¬ClassMuthukkumarRajendran G := by
  rintro ⟨W, _, H, w0, w1, ⟨φ⟩⟩
  have hcard : Fintype.card V = 2 * Fintype.card W := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_sum, two_mul]
  rcases hodd with ⟨m, hm⟩
  omega

/-- Spine coordinate `0..6k` on `T_k'`: off-spine vertices take the coordinate of their
attachment point along the long leg `x_0, …, x_{6k}`. -/
def graftedHoleJumpExtSpinePos (k : ℕ) : Option (GraftedHoleJumpVert k) → ℕ
  | none => 3 * k
  | some (Sum.inl (Sum.inl i)) => i.1
  | some (Sum.inl (Sum.inr _)) => 0
  | some (Sum.inr (⟨0, _⟩, _)) => 6 * k
  | some (Sum.inr (⟨1, _⟩, _)) => 6 * k
  | some (Sum.inr (⟨2, _⟩, _)) => 6 * k
  | some (Sum.inr (⟨3, _⟩, _)) => 0
  | some (Sum.inr (⟨4, _⟩, _)) => 0

/-- Every vertex `v` of `T_k'` is linked to its spine base `x_{spinePos v}` by a short path
along which `spinePos` is constant; hence any `Bool`-coloring `isL` constant on all
constant-`spinePos` edges satisfies `isL v = isL (x_{spinePos v})`. -/
private theorem graftedHoleJumpExt_eq_spineBase_of_const {k : ℕ} (hk : 1 ≤ k)
    (isL : Option (GraftedHoleJumpVert k) → Bool)
    (hconst : ∀ u v : Option (GraftedHoleJumpVert k),
      (graftedHoleJumpExtTree k).Adj u v →
      graftedHoleJumpExtSpinePos k u = graftedHoleJumpExtSpinePos k v →
      isL u = isL v)
    (v : Option (GraftedHoleJumpVert k)) :
    isL v = isL (some (Sum.inl (Sum.inl
      ⟨graftedHoleJumpExtSpinePos k v, by
        rcases v with _ | ((i | ⟨b, f⟩) | ⟨i, f⟩)
        · dsimp [graftedHoleJumpExtSpinePos]; omega
        · exact i.2
        · dsimp [graftedHoleJumpExtSpinePos]; omega
        · fin_cases i <;> (dsimp [graftedHoleJumpExtSpinePos]; omega)⟩))) := by
  rcases v with _ | ((i | ⟨b, f⟩) | ⟨i, f⟩)
  · apply hconst
    · change (leafExtendGraph (graftedHoleJumpTree k) (graftedHoleJumpZeroVertex k)).Adj
        none (some (graftedHoleJumpZeroVertex k))
      simp [leafExtendGraph]
    · rfl
  · rfl
  · cases f with
    | false =>
      apply hconst
      · exact Or.inl ⟨Sum.inr (b, false), Sum.inl ⟨0, by omega⟩, rfl, rfl, rfl⟩
      · rfl
    | true =>
      have h1 : isL (some (Sum.inl (Sum.inr (b, true)))) =
          isL (some (Sum.inl (Sum.inr (b, false)))) := by
        apply hconst
        · exact Or.inl ⟨Sum.inr (b, true), Sum.inr (b, false), rfl, rfl, rfl⟩
        · rfl
      have h2 : isL (some (Sum.inl (Sum.inr (b, false)))) =
          isL (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) := by
        apply hconst
        · exact Or.inl ⟨Sum.inr (b, false), Sum.inl ⟨0, by omega⟩, rfl, rfl, rfl⟩
        · rfl
      exact h1.trans h2
  · fin_cases i
    · apply hconst
      · exact Or.inr ⟨(⟨0, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
      · rfl
    · have h1 : isL (some (Sum.inr (⟨1, by omega⟩, f))) =
          isL (some (Sum.inr (⟨0, by omega⟩, false))) := by
        apply hconst
        · exact Or.inr ⟨(⟨1, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        · rfl
      have h2 : isL (some (Sum.inr (⟨0, by omega⟩, false))) =
          isL (some (Sum.inl (Sum.inl ⟨6 * k, by omega⟩))) := by
        apply hconst
        · exact Or.inr ⟨(⟨0, by omega⟩, false), Or.inr ⟨rfl, rfl⟩⟩
        · rfl
      exact h1.trans h2
    · have h1 : isL (some (Sum.inr (⟨2, by omega⟩, f))) =
          isL (some (Sum.inr (⟨0, by omega⟩, true))) := by
        apply hconst
        · exact Or.inr ⟨(⟨2, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        · rfl
      have h2 : isL (some (Sum.inr (⟨0, by omega⟩, true))) =
          isL (some (Sum.inl (Sum.inl ⟨6 * k, by omega⟩))) := by
        apply hconst
        · exact Or.inr ⟨(⟨0, by omega⟩, true), Or.inr ⟨rfl, rfl⟩⟩
        · rfl
      exact h1.trans h2
    · have h1 : isL (some (Sum.inr (⟨3, by omega⟩, f))) =
          isL (some (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))) := by
        apply hconst
        · exact Or.inr ⟨(⟨3, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        · rfl
      have h2 : isL (some (Sum.inl (Sum.inr (⟨0, by omega⟩, true)))) =
          isL (some (Sum.inl (Sum.inr (⟨0, by omega⟩, false)))) := by
        apply hconst
        · exact Or.inl ⟨Sum.inr (⟨0, by omega⟩, true), Sum.inr (⟨0, by omega⟩, false), rfl, rfl, rfl⟩
        · rfl
      have h3 : isL (some (Sum.inl (Sum.inr (⟨0, by omega⟩, false)))) =
          isL (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) := by
        apply hconst
        · exact Or.inl ⟨Sum.inr (⟨0, by omega⟩, false), Sum.inl ⟨0, by omega⟩, rfl, rfl, rfl⟩
        · rfl
      exact h1.trans (h2.trans h3)
    · have h1 : isL (some (Sum.inr (⟨4, by omega⟩, f))) =
          isL (some (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))) := by
        apply hconst
        · exact Or.inr ⟨(⟨4, by omega⟩, f), Or.inr ⟨rfl, rfl⟩⟩
        · rfl
      have h2 : isL (some (Sum.inl (Sum.inr (⟨1, by omega⟩, true)))) =
          isL (some (Sum.inl (Sum.inr (⟨1, by omega⟩, false)))) := by
        apply hconst
        · exact Or.inl ⟨Sum.inr (⟨1, by omega⟩, true), Sum.inr (⟨1, by omega⟩, false), rfl, rfl, rfl⟩
        · rfl
      have h3 : isL (some (Sum.inl (Sum.inr (⟨1, by omega⟩, false)))) =
          isL (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) := by
        apply hconst
        · exact Or.inl ⟨Sum.inr (⟨1, by omega⟩, false), Sum.inl ⟨0, by omega⟩, rfl, rfl, rfl⟩
        · rfl
      exact h1.trans (h2.trans h3)

/-- For any `k ≥ 1`, every fiber `{v | spinePos v = p}` of `T_k'` has size at most `9`. -/
private theorem graftedHoleJumpExtSpinePos_fiber_le {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) =>
      graftedHoleJumpExtSpinePos k v = p).card ≤ 9 := by
  rw [card_filter_option, card_filter_sum, card_filter_sum]
  have h1 : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
      graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inl i))) = p).card ≤ 1 := by
    by_cases hp : p < 6 * k + 1
    · have hsub : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
          graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inl i))) = p) ⊆ {⟨p, hp⟩} := by
        intro i hi
        have hi' : i.1 = p := (Finset.mem_filter.mp hi).2
        exact Finset.mem_singleton.mpr (Fin.ext hi')
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hempty : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
          graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inl i))) = p).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; dsimp only [graftedHoleJumpExtSpinePos]; omega
      omega
  by_cases hp0 : p = 0
  · subst hp0
    have hnone : ¬(graftedHoleJumpExtSpinePos k none = 0) := by
      dsimp [graftedHoleJumpExtSpinePos]; omega
    have hshort : (Finset.univ.filter fun q : Fin 2 × Bool =>
        graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inr q))) = 0).card = 4 := by
      have heq : (Finset.univ.filter fun q : Fin 2 × Bool =>
          graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inr q))) = 0) = Finset.univ := by
        ext q; simp [graftedHoleJumpExtSpinePos]
      rw [heq]; decide
    have hgraft : (Finset.univ.filter fun q : Fin 5 × Bool =>
        graftedHoleJumpExtSpinePos k (some (Sum.inr q)) = 0).card = 4 := by
      have heq : (Finset.univ.filter fun q : Fin 5 × Bool =>
          graftedHoleJumpExtSpinePos k (some (Sum.inr q)) = 0) =
          Finset.univ.filter fun q : Fin 5 × Bool => q.1.1 = 3 ∨ q.1.1 = 4 := by
        ext ⟨i, f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        fin_cases i <;> dsimp only [graftedHoleJumpExtSpinePos] <;>
          first | exact iff_of_true rfl (by omega) | exact iff_of_false (by omega) (by omega)
      rw [heq]; decide
    simp only [hnone, ↓reduceIte, zero_add, hshort, hgraft]
    omega
  · have hshort : (Finset.univ.filter fun q : Fin 2 × Bool =>
        graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inr q))) = p).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _; dsimp only [graftedHoleJumpExtSpinePos]; exact Ne.symm hp0
    have hgraft : (Finset.univ.filter fun q : Fin 5 × Bool =>
        graftedHoleJumpExtSpinePos k (some (Sum.inr q)) = p).card ≤ 6 := by
      have hsub : (Finset.univ.filter fun q : Fin 5 × Bool =>
          graftedHoleJumpExtSpinePos k (some (Sum.inr q)) = p) ⊆
          Finset.univ.filter fun q : Fin 5 × Bool => q.1.1 < 3 := by
        intro ⟨i, f⟩ hq
        have hq' : graftedHoleJumpExtSpinePos k (some (Sum.inr (i, f))) = p :=
          (Finset.mem_filter.mp hq).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        fin_cases i
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
        · exfalso; exact hp0 hq'.symm
        · exfalso; exact hp0 hq'.symm
      exact (Finset.card_le_card hsub).trans (by decide)
    rw [hshort, add_zero]
    split_ifs <;> omega

/-- Exact prefix count `{v | spinePos v ≤ j}` in `T_k'` for any `j < 6 * k`. -/
private theorem graftedHoleJumpExtSpinePos_le_card {k j : ℕ} (_hk : 1 ≤ k) (hj : j < 6 * k) :
    (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) =>
      graftedHoleJumpExtSpinePos k v ≤ j).card =
      9 + j + if 3 * k ≤ j then 1 else 0 := by
  rw [card_filter_option, card_filter_sum, card_filter_sum]
  have h1 : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
      graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inl i))) ≤ j).card = j + 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (6 * k + 1) =>
        graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inl i))) ≤ j).card =
        (Finset.univ : Finset (Fin (j + 1))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1, by
          have hi' : i.1 ≤ j := (Finset.mem_filter.mp hi).2
          omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val (n := j + 1)) hab)
      · intro m _
        refine ⟨⟨m.1, by omega⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ m.2⟩
    rw [hbij, Finset.card_fin]
  have hshort : (Finset.univ.filter fun q : Fin 2 × Bool =>
      graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inr q))) ≤ j).card = 4 := by
    have heq : (Finset.univ.filter fun q : Fin 2 × Bool =>
        graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inr q))) ≤ j) = Finset.univ := by
      ext q; simp [graftedHoleJumpExtSpinePos]
    rw [heq]; decide
  have hgraft : (Finset.univ.filter fun q : Fin 5 × Bool =>
      graftedHoleJumpExtSpinePos k (some (Sum.inr q)) ≤ j).card = 4 := by
    have heq : (Finset.univ.filter fun q : Fin 5 × Bool =>
        graftedHoleJumpExtSpinePos k (some (Sum.inr q)) ≤ j) =
        Finset.univ.filter fun q : Fin 5 × Bool => q.1.1 = 3 ∨ q.1.1 = 4 := by
      ext ⟨i, f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases i <;> dsimp only [graftedHoleJumpExtSpinePos] <;>
        first | exact iff_of_true (Nat.zero_le j) (by omega) | exact iff_of_false (by omega) (by omega)
    rw [heq]; decide
  rw [h1, hshort, hgraft]
  dsimp only [graftedHoleJumpExtSpinePos]
  by_cases h3k : 3 * k ≤ j <;> simp [h3k] <;> omega

/-- Every edge `{u, v}` of `T_k'` with `spinePos u ≠ spinePos v` is a spine edge `{x_j, x_{j+1}}`. -/
private theorem graftedHoleJumpExt_adj_spinePos_ne {k : ℕ}
    {u v : Option (GraftedHoleJumpVert k)}
    (hadj : (graftedHoleJumpExtTree k).Adj u v)
    (hne : graftedHoleJumpExtSpinePos k u ≠ graftedHoleJumpExtSpinePos k v) :
    ∃ (i m : Fin (6 * k + 1)),
      u = some (Sum.inl (Sum.inl i)) ∧ v = some (Sum.inl (Sum.inl m)) ∧
      (i.1 + 1 = m.1 ∨ m.1 + 1 = i.1) := by
  cases u with
  | none =>
    cases v with
    | none => exact False.elim hadj
    | some w =>
      have hw : w = graftedHoleJumpZeroVertex k := hadj
      subst hw
      exact False.elim (hne rfl)
  | some w1 =>
    cases v with
    | none =>
      have hw : w1 = graftedHoleJumpZeroVertex k := hadj
      subst hw
      exact False.elim (hne rfl)
    | some w2 =>
      rcases hadj with ⟨a, b, rfl, rfl, hab⟩ | ⟨⟨j, f⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · cases a with
        | inl i =>
          cases b with
          | inl m => exact ⟨i, m, rfl, rfl, hab⟩
          | inr q =>
            rcases q with ⟨_, b0⟩
            cases b0
            · have hi0 : i.1 = 0 := hab
              exact False.elim (hne (by simp [graftedHoleJumpExtSpinePos, hi0]))
            · exact False.elim hab
        | inr p =>
          rcases p with ⟨b1, f1⟩
          cases b with
          | inl m =>
            cases f1
            · have hm0 : m.1 = 0 := hab
              exact False.elim (hne (by simp [graftedHoleJumpExtSpinePos, hm0]))
            · exact False.elim hab
          | inr q =>
            exact False.elim (hne rfl)
      · fin_cases j <;> cases f <;>
          exact False.elim (hne (by simp [graftedHoleJumpParent, graftedHoleJumpExtSpinePos]))
      · fin_cases j <;> cases f <;>
          exact False.elim (hne (by simp [graftedHoleJumpParent, graftedHoleJumpExtSpinePos]))

/-- For every `k ≥ 1`, the even-order tree `T_k'` fails the faithful Muthukkumar–Rajendran
structural superset `ClassMuthukkumarRajendran`: any bridge splitting `T_k'` into two equal halves
of order `3k + 8` must be the unique balanced edge `{x_{3k-1}, x_{3k}}`, whose two sides are
non-isomorphic because the `x_{6k}`-side contains adjacent degree-3 vertices (`x_{6k}` and
`(0, false)`) whereas the `x_0`-side has no adjacent vertices of degree `≥ 3`. -/
theorem graftedHoleJumpExtTree_not_classMuthukkumarRajendran (k : ℕ) (hk : 1 ≤ k) :
    ¬ClassMuthukkumarRajendran (graftedHoleJumpExtTree k) := by
  rintro ⟨W, _, H, w0, w1, ⟨φ⟩⟩
  classical
  let G := graftedHoleJumpExtTree k
  let isL : Option (GraftedHoleJumpVert k) → Bool := fun v => (φ v).isLeft
  let a : Option (GraftedHoleJumpVert k) := φ.symm (Sum.inl w0)
  let b : Option (GraftedHoleJumpVert k) := φ.symm (Sum.inr w1)
  have hcardV : Fintype.card (Option (GraftedHoleJumpVert k)) = 6 * k + 16 := by
    rw [Fintype.card_option, graftedHoleJumpVert_card]
  have hcardW : Fintype.card W = 3 * k + 8 := by
    have h := Fintype.card_congr φ.toEquiv
    rw [hcardV, Fintype.card_sum] at h
    omega
  have hcard_side : ∀ c : Bool,
      (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) => isL v = c).card =
        3 * k + 8 := by
    intro c
    have hbij : (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) => isL v = c).card =
        (Finset.univ.filter fun x : W ⊕ W => x.isLeft = c).card := by
      refine Finset.card_bij (fun v _ => φ v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isL] at hv ⊢
        exact hv
      · intro u _ v _ huv; exact φ.injective huv
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨φ.symm x, ?_, RelIso.apply_symm_apply φ x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isL, RelIso.apply_symm_apply]
        exact hx
    rw [hbij, card_filter_sum]
    cases c <;> simp [hcardW]
  have hab_adj : G.Adj a b := by
    rw [← φ.map_rel_iff]
    simp only [a, b, RelIso.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  have hisL_a : isL a = true := by simp [isL, a]
  have hisL_b : isL b = false := by simp [isL, b]
  have hcut : ∀ u v : Option (GraftedHoleJumpVert k),
      G.Adj u v → ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → isL u = isL v := by
    intro u v huv hne
    have h2 : (twoCopiesJoined H w0 w1).Adj (φ u) (φ v) := (φ.map_rel_iff).mpr huv
    cases hu : φ u with
    | inl x =>
      cases hv : φ v with
      | inl y => simp [isL, hu, hv]
      | inr y =>
        rw [hu, hv] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exfalso
        apply hne
        left
        exact ⟨φ.injective (by simp [hu, a]), φ.injective (by simp [hv, b])⟩
    | inr x =>
      cases hv : φ v with
      | inl y =>
        rw [hu, hv] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exfalso
        apply hne
        right
        exact ⟨φ.injective (by simp [hu, b]), φ.injective (by simp [hv, a])⟩
      | inr y => simp [isL, hu, hv]
  have hpos_ne : graftedHoleJumpExtSpinePos k a ≠ graftedHoleJumpExtSpinePos k b := by
    intro hpeq
    let p := graftedHoleJumpExtSpinePos k a
    have hspine_const : ∀ t : ℕ, (ht : t < 6 * k + 1) →
        isL (some (Sum.inl (Sum.inl ⟨t, ht⟩))) =
          isL (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hstep : isL (some (Sum.inl (Sum.inl ⟨t + 1, ht⟩))) =
            isL (some (Sum.inl (Sum.inl ⟨t, by omega⟩))) := by
          apply hcut
          · exact Or.inl ⟨Sum.inl ⟨t + 1, ht⟩, Sum.inl ⟨t, by omega⟩, rfl, rfl, Or.inr rfl⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have hp1 : t + 1 = graftedHoleJumpExtSpinePos k a :=
                congrArg (graftedHoleJumpExtSpinePos k) h1
              have hp2 : t = graftedHoleJumpExtSpinePos k b :=
                congrArg (graftedHoleJumpExtSpinePos k) h2
              omega
            · have hp1 : t + 1 = graftedHoleJumpExtSpinePos k b :=
                congrArg (graftedHoleJumpExtSpinePos k) h1
              have hp2 : t = graftedHoleJumpExtSpinePos k a :=
                congrArg (graftedHoleJumpExtSpinePos k) h2
              omega
        exact hstep.trans (ih (by omega))
    let c := isL (some (Sum.inl (Sum.inl ⟨0, by omega⟩)))
    have hoff : ∀ v : Option (GraftedHoleJumpVert k),
        graftedHoleJumpExtSpinePos k v ≠ p → isL v = c := by
      intro v hvp
      let isL' : Option (GraftedHoleJumpVert k) → Bool :=
        fun w => if graftedHoleJumpExtSpinePos k w = p then c else isL w
      have hconst' : ∀ u w : Option (GraftedHoleJumpVert k),
          G.Adj u w →
          graftedHoleJumpExtSpinePos k u = graftedHoleJumpExtSpinePos k w →
          isL' u = isL' w := by
        intro u w huw hp_uw
        by_cases hup : graftedHoleJumpExtSpinePos k u = p
        · simp [isL', hup, ← hp_uw]
        · have hwp : graftedHoleJumpExtSpinePos k w ≠ p := by omega
          simp only [isL', hup, hwp, ↓reduceIte]
          apply hcut u w huw
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hup rfl
          · exact hup hpeq.symm
      have hv_eq := graftedHoleJumpExt_eq_spineBase_of_const hk isL' hconst' v
      have hbase_ne : graftedHoleJumpExtSpinePos k (some (Sum.inl (Sum.inl
          ⟨graftedHoleJumpExtSpinePos k v, by
            rcases v with _ | ((i | ⟨b0, f0⟩) | ⟨i, f0⟩)
            · dsimp [graftedHoleJumpExtSpinePos]; omega
            · exact i.2
            · dsimp [graftedHoleJumpExtSpinePos]; omega
            · fin_cases i <;> (dsimp [graftedHoleJumpExtSpinePos]; omega)⟩))) ≠ p := by
        simpa [graftedHoleJumpExtSpinePos] using hvp
      simp only [isL', hvp, hbase_ne, ↓reduceIte] at hv_eq
      exact hv_eq.trans (hspine_const _ _)
    have hsub : (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) => isL v = !c) ⊆
        (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) =>
          graftedHoleJumpExtSpinePos k v = p) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      by_contra hvp
      have hvc := hoff v hvp
      rw [hvc] at hv
      cases c <;> simp at hv
    have hle := (Finset.card_le_card hsub).trans (graftedHoleJumpExtSpinePos_fiber_le hk p)
    rw [hcard_side (!c)] at hle
    omega
  obtain ⟨ia, ib, ha_eq, hb_eq, hab_step⟩ := graftedHoleJumpExt_adj_spinePos_ne hab_adj hpos_ne
  let j : ℕ := min ia.1 ib.1
  have hj_lt : j < 6 * k := by
    have hia := ia.2; have hib := ib.2; dsimp [j]; rcases hab_step with h | h <;> omega
  have hab_pair : (ia.1 = j ∧ ib.1 = j + 1) ∨ (ia.1 = j + 1 ∧ ib.1 = j) := by
    dsimp [j]; rcases hab_step with h | h <;> omega
  have hconst_off : ∀ u v : Option (GraftedHoleJumpVert k),
      G.Adj u v →
      graftedHoleJumpExtSpinePos k u = graftedHoleJumpExtSpinePos k v →
      isL u = isL v := by
    intro u v huv hpeq
    apply hcut u v huv
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hpos_ne hpeq
    · exact hpos_ne hpeq.symm
  let c0 := isL (some (Sum.inl (Sum.inl ⟨0, by omega⟩)))
  have hspine_le : ∀ t : ℕ, (ht : t < 6 * k + 1) → t ≤ j →
      isL (some (Sum.inl (Sum.inl ⟨t, ht⟩))) = c0 := by
    intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro ht hle
      have hstep : isL (some (Sum.inl (Sum.inl ⟨t + 1, ht⟩))) =
          isL (some (Sum.inl (Sum.inl ⟨t, by omega⟩))) := by
        apply hcut
        · exact Or.inl ⟨Sum.inl ⟨t + 1, ht⟩, Sum.inl ⟨t, by omega⟩, rfl, rfl, Or.inr rfl⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [ha_eq] at h1; rw [hb_eq] at h2
            have e1 : t + 1 = ia.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h1)))
            have e2 : t = ib.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h2)))
            omega
          · rw [hb_eq] at h1; rw [ha_eq] at h2
            have e1 : t + 1 = ib.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h1)))
            have e2 : t = ia.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h2)))
            omega
      exact hstep.trans (ih (by omega) (by omega))
  have hflip : isL (some (Sum.inl (Sum.inl ⟨j + 1, by omega⟩))) = !c0 := by
    have hxj : isL (some (Sum.inl (Sum.inl ⟨j, by omega⟩))) = c0 := hspine_le j (by omega) le_rfl
    rcases hab_pair with ⟨hia, hib⟩ | ⟨hia, hib⟩
    · have ha' : a = some (Sum.inl (Sum.inl ⟨j, by omega⟩)) := by
        rw [ha_eq]; congr 3; exact Fin.ext hia
      have hb' : b = some (Sum.inl (Sum.inl ⟨j + 1, by omega⟩)) := by
        rw [hb_eq]; congr 3; exact Fin.ext hib
      rw [← ha'] at hxj; rw [← hb']
      rw [hisL_a] at hxj; rw [hisL_b, ← hxj]; rfl
    · have ha' : a = some (Sum.inl (Sum.inl ⟨j + 1, by omega⟩)) := by
        rw [ha_eq]; congr 3; exact Fin.ext hia
      have hb' : b = some (Sum.inl (Sum.inl ⟨j, by omega⟩)) := by
        rw [hb_eq]; congr 3; exact Fin.ext hib
      rw [← hb'] at hxj; rw [← ha']
      rw [hisL_b] at hxj; rw [hisL_a, ← hxj]; rfl
  have hspine_gt : ∀ t : ℕ, (ht : t < 6 * k + 1) → j < t →
      isL (some (Sum.inl (Sum.inl ⟨t, ht⟩))) = !c0 := by
    intro t
    induction t with
    | zero => intro _ hlt; omega
    | succ t ih =>
      intro ht hlt
      by_cases htj : t = j
      · subst htj; exact hflip
      · have hstep : isL (some (Sum.inl (Sum.inl ⟨t + 1, ht⟩))) =
            isL (some (Sum.inl (Sum.inl ⟨t, by omega⟩))) := by
          apply hcut
          · exact Or.inl ⟨Sum.inl ⟨t + 1, ht⟩, Sum.inl ⟨t, by omega⟩, rfl, rfl, Or.inr rfl⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rw [ha_eq] at h1; rw [hb_eq] at h2
              have e1 : t + 1 = ia.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h1)))
              have e2 : t = ib.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h2)))
              omega
            · rw [hb_eq] at h1; rw [ha_eq] at h2
              have e1 : t + 1 = ib.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h1)))
              have e2 : t = ia.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj (Option.some.inj h2)))
              omega
        exact hstep.trans (ih (by omega) (by omega))
  have hisL_iff : ∀ v : Option (GraftedHoleJumpVert k),
      isL v = c0 ↔ graftedHoleJumpExtSpinePos k v ≤ j := by
    intro v
    rw [graftedHoleJumpExt_eq_spineBase_of_const hk isL hconst_off v]
    by_cases hle : graftedHoleJumpExtSpinePos k v ≤ j
    · exact iff_of_true (hspine_le _ _ hle) hle
    · have hne : (!c0) ≠ c0 := by cases c0 <;> decide
      exact iff_of_false (by rw [hspine_gt _ _ (by omega)]; exact hne) hle
  have hj_eq : j = 3 * k - 1 := by
    have hfeq : (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) => isL v = c0) =
        (Finset.univ.filter fun v : Option (GraftedHoleJumpVert k) =>
          graftedHoleJumpExtSpinePos k v ≤ j) := by
      ext v; simp [hisL_iff]
    have hc := hcard_side c0
    rw [hfeq, graftedHoleJumpExtSpinePos_le_card hk hj_lt] at hc
    split_ifs at hc <;> omega
  let β : Option (GraftedHoleJumpVert k) → Option (GraftedHoleJumpVert k) :=
    fun v => φ.symm (Sum.swap (φ v))
  have hβ_inj : Function.Injective β :=
    φ.symm.injective.comp ((Equiv.sumComm W W).injective.comp φ.injective)
  have hβ_isL : ∀ v, isL (β v) = !isL v := by
    intro v
    simp only [isL, β, RelIso.apply_symm_apply]
    cases φ v <;> rfl
  have hβ_adj : ∀ u v, isL u = isL v → G.Adj u v → G.Adj (β u) (β v) := by
    intro u v hside huv
    have h2 : (twoCopiesJoined H w0 w1).Adj (φ u) (φ v) := (φ.map_rel_iff).mpr huv
    rw [← φ.map_rel_iff]
    simp only [β, RelIso.apply_symm_apply]
    cases hu : φ u with
    | inl x =>
      cases hv : φ v with
      | inl y =>
        rw [hu, hv] at h2
        exact h2
      | inr y =>
        simp [isL, hu, hv] at hside
    | inr x =>
      cases hv : φ v with
      | inl y =>
        simp [isL, hu, hv] at hside
      | inr y =>
        rw [hu, hv] at h2
        exact h2
  let u1 : Option (GraftedHoleJumpVert k) := some (Sum.inl (Sum.inl ⟨6 * k, by omega⟩))
  let u2 : Option (GraftedHoleJumpVert k) := some (Sum.inr (⟨0, by omega⟩, false))
  let n1 : Option (GraftedHoleJumpVert k) := some (Sum.inl (Sum.inl ⟨6 * k - 1, by omega⟩))
  let n2 : Option (GraftedHoleJumpVert k) := some (Sum.inr (⟨0, by omega⟩, false))
  let n3 : Option (GraftedHoleJumpVert k) := some (Sum.inr (⟨0, by omega⟩, true))
  let m1 : Option (GraftedHoleJumpVert k) := some (Sum.inl (Sum.inl ⟨6 * k, by omega⟩))
  let m2 : Option (GraftedHoleJumpVert k) := some (Sum.inr (⟨1, by omega⟩, false))
  let m3 : Option (GraftedHoleJumpVert k) := some (Sum.inr (⟨1, by omega⟩, true))
  have hR : ∀ v : Option (GraftedHoleJumpVert k),
      j < graftedHoleJumpExtSpinePos k v → isL v = !c0 := by
    intro v hgt
    have hnot : isL v ≠ c0 := by intro h; exact absurd ((hisL_iff v).mp h) (by omega)
    cases h : isL v <;> cases hc : c0 <;> simp_all
  have hu1_R : isL u1 = !c0 := hR u1 (by dsimp [u1, graftedHoleJumpExtSpinePos]; omega)
  have hu2_R : isL u2 = !c0 := hR u2 (by dsimp [u2, graftedHoleJumpExtSpinePos]; omega)
  have hn1_R : isL n1 = !c0 := hR n1 (by dsimp [n1, graftedHoleJumpExtSpinePos]; omega)
  have hn2_R : isL n2 = !c0 := hR n2 (by dsimp [n2, graftedHoleJumpExtSpinePos]; omega)
  have hn3_R : isL n3 = !c0 := hR n3 (by dsimp [n3, graftedHoleJumpExtSpinePos]; omega)
  have hm1_R : isL m1 = !c0 := hR m1 (by dsimp [m1, graftedHoleJumpExtSpinePos]; omega)
  have hm2_R : isL m2 = !c0 := hR m2 (by dsimp [m2, graftedHoleJumpExtSpinePos]; omega)
  have hm3_R : isL m3 = !c0 := hR m3 (by dsimp [m3, graftedHoleJumpExtSpinePos]; omega)
  have hu12_adj : G.Adj u1 u2 := Or.inr ⟨(⟨0, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩
  have hu1_n1 : G.Adj u1 n1 :=
    Or.inl ⟨Sum.inl ⟨6 * k, by omega⟩, Sum.inl ⟨6 * k - 1, by omega⟩, rfl, rfl,
      Or.inr (by dsimp only; omega)⟩
  have hu1_n2 : G.Adj u1 n2 := hu12_adj
  have hu1_n3 : G.Adj u1 n3 := Or.inr ⟨(⟨0, by omega⟩, true), Or.inl ⟨rfl, rfl⟩⟩
  have hu2_m1 : G.Adj u2 m1 := Or.inr ⟨(⟨0, by omega⟩, false), Or.inr ⟨rfl, rfl⟩⟩
  have hu2_m2 : G.Adj u2 m2 := Or.inr ⟨(⟨1, by omega⟩, false), Or.inl ⟨rfl, rfl⟩⟩
  have hu2_m3 : G.Adj u2 m3 := Or.inr ⟨(⟨1, by omega⟩, true), Or.inl ⟨rfl, rfl⟩⟩
  let v1 := β u1
  let v2 := β u2
  have hv1_le : graftedHoleJumpExtSpinePos k v1 ≤ j :=
    (hisL_iff v1).mp (by simp [v1, hβ_isL, hu1_R])
  have hv2_le : graftedHoleJumpExtSpinePos k v2 ≤ j :=
    (hisL_iff v2).mp (by simp [v2, hβ_isL, hu2_R])
  have hv12_adj : G.Adj v1 v2 := hβ_adj u1 u2 (hu1_R.trans hu2_R.symm) hu12_adj
  have hdeg_ge3 : ∀ (u w1 w2 w3 : Option (GraftedHoleJumpVert k)),
      isL u = !c0 → isL w1 = !c0 → isL w2 = !c0 → isL w3 = !c0 →
      G.Adj u w1 → G.Adj u w2 → G.Adj u w3 →
      w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      3 ≤ (graftedHoleJumpExtTree k).degree (β u) := by
    intro u w1 w2 w3 hu hw1 hw2 hw3 ha1 ha2 ha3 h12 h13 h23
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({β w1, β w2, β w3} : Finset _) ⊆ (graftedHoleJumpExtTree k).neighborFinset (β u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact hβ_adj u w1 (hu.trans hw1.symm) ha1
      · exact hβ_adj u w2 (hu.trans hw2.symm) ha2
      · exact hβ_adj u w3 (hu.trans hw3.symm) ha3
    have hcard3 : ({β w1, β w2, β w3} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => h23 (hβ_inj h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => h12 (hβ_inj h), fun h => h13 (hβ_inj h)⟩
    have := Finset.card_le_card hsub
    omega
  have hv1_deg : 3 ≤ (graftedHoleJumpExtTree k).degree v1 :=
    hdeg_ge3 u1 n1 n2 n3 hu1_R hn1_R hn2_R hn3_R hu1_n1 hu1_n2 hu1_n3
      (by simp [n1, n2]) (by simp [n1, n3]) (by simp [n2, n3])
  have hv2_deg : 3 ≤ (graftedHoleJumpExtTree k).degree v2 :=
    hdeg_ge3 u2 m1 m2 m3 hu2_R hm1_R hm2_R hm3_R hu2_m1 hu2_m2 hu2_m3
      (by simp [m1, m2]) (by simp [m1, m3]) (by simp [m2, m3])
  have hdeg3_left : ∀ v : Option (GraftedHoleJumpVert k),
      graftedHoleJumpExtSpinePos k v ≤ j →
      3 ≤ (graftedHoleJumpExtTree k).degree v →
      v = some (Sum.inl (Sum.inl ⟨0, by omega⟩)) ∨
        v = some (Sum.inl (Sum.inr (⟨0, by omega⟩, true))) ∨
        v = some (Sum.inl (Sum.inr (⟨1, by omega⟩, true))) := by
    intro v hvle hvdeg
    have hdeg := graftedHoleJumpTree_degree k hk
    rcases v with _ | ((i | ⟨b0, f0⟩) | ⟨i, f0⟩)
    · rw [graftedHoleJumpExtTree_degree_none] at hvdeg; omega
    · dsimp [graftedHoleJumpExtSpinePos] at hvle
      rw [graftedHoleJumpExtTree_degree_some, hdeg] at hvdeg
      have hnz : (Sum.inl (Sum.inl i) : GraftedHoleJumpVert k) ≠ graftedHoleJumpZeroVertex k := by
        intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); dsimp at this; omega
      simp only [hnz, ↓reduceIte, add_zero] at hvdeg
      split_ifs at hvdeg with hi
      · rcases hi with hi0 | hi6
        · left; congr 3; exact Fin.ext hi0
        · omega
      · omega
    · rw [graftedHoleJumpExtTree_degree_some, hdeg] at hvdeg
      have hnz : (Sum.inl (Sum.inr (b0, f0)) : GraftedHoleJumpVert k) ≠ graftedHoleJumpZeroVertex k := by
        simp [graftedHoleJumpZeroVertex]
      simp only [hnz, ↓reduceIte, add_zero] at hvdeg
      cases f0 with
      | false => dsimp only at hvdeg; omega
      | true =>
        fin_cases b0
        · right; left; rfl
        · right; right; rfl
    · dsimp [graftedHoleJumpExtSpinePos] at hvle
      rw [graftedHoleJumpExtTree_degree_some, hdeg] at hvdeg
      have hnz : (Sum.inr (i, f0) : GraftedHoleJumpVert k) ≠ graftedHoleJumpZeroVertex k := by
        simp [graftedHoleJumpZeroVertex]
      simp only [hnz, ↓reduceIte, add_zero] at hvdeg
      fin_cases i
      · dsimp [graftedHoleJumpExtSpinePos] at hvle; omega
      · simp at hvdeg
      · simp at hvdeg
      · simp at hvdeg
      · simp at hvdeg
  have h1 := hdeg3_left v1 hv1_le hv1_deg
  have h2 := hdeg3_left v2 hv2_le hv2_deg
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at hv12_adj
  · exact G.loopless.irrefl _ hv12_adj
  · rcases hv12_adj with ⟨_, _, h1', h2', hab⟩ | ⟨⟨idx, f⟩, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
    · cases Sum.inl.inj h1'; cases Sum.inl.inj h2'; exact hab
    · cases h2'
    · cases h2'
  · rcases hv12_adj with ⟨_, _, h1', h2', hab⟩ | ⟨⟨idx, f⟩, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
    · cases Sum.inl.inj h1'; cases Sum.inl.inj h2'; exact hab
    · cases h2'
    · cases h2'
  · rcases hv12_adj with ⟨_, _, h1', h2', hab⟩ | ⟨⟨idx, f⟩, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
    · cases Sum.inl.inj h1'; cases Sum.inl.inj h2'; exact hab
    · cases h2'
    · cases h2'
  · exact G.loopless.irrefl _ hv12_adj
  · rcases hv12_adj with ⟨_, _, h1', h2', hab⟩ | ⟨⟨idx, f⟩, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
    · cases Sum.inl.inj h1'; cases Sum.inl.inj h2'; exact hab
    · cases h2'
    · cases h2'
  · rcases hv12_adj with ⟨_, _, h1', h2', hab⟩ | ⟨⟨idx, f⟩, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
    · cases Sum.inl.inj h1'; cases Sum.inl.inj h2'; exact hab
    · cases h2'
    · cases h2'
  · rcases hv12_adj with ⟨_, _, h1', h2', hab⟩ | ⟨⟨idx, f⟩, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
    · cases Sum.inl.inj h1'; cases Sum.inl.inj h2'; exact hab
    · cases h2'
    · cases h2'
  · exact G.loopless.irrefl _ hv12_adj

/-- Corollary `cor:outside` for `T_k`: for every `k ≥ 1`, `T_k` satisfies NONE of the ten
published antimagic tree classes in Table `tab:classes`. -/
theorem graftedHoleJumpTree_outside_all_classes (k : ℕ) (hk : 1 ≤ k) :
    ¬ClassAtMostOneDeg2 (graftedHoleJumpTree k) ∧
    ¬ClassRootedMinTwoChildren (graftedHoleJumpTree k) ∧
    ¬ClassLiangWongZhu (graftedHoleJumpTree k) ∧
    ¬ClassEvenDegInducesPath (graftedHoleJumpTree k) ∧
    ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpTree k) ∧
    ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpTree k) ∧
    ¬ClassBranchOnOnePath (graftedHoleJumpTree k) ∧
    ¬ClassMoraTeyPendant (graftedHoleJumpTree k) ∧
    ¬ClassMuthukkumarRajendran (graftedHoleJumpTree k) ∧
    ¬ClassDiameterFourOrFive (graftedHoleJumpTree k) ∧
    ¬ClassCompleteMaryTree (graftedHoleJumpTree k) := by
  obtain ⟨hmax, hhas3, hd2, hd3, _, hadj2, hadj3, ⟨_, c1, c2, _, h12, _, _⟩,
    ⟨hc3, hcnoleaf⟩, hnopath, ⟨_, hdiam⟩⟩ := graftedHoleJumpTree_invariants k hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ClassAtMostOneDeg2; omega
  · intro h; have := h.to_atMostOneDeg2; unfold ClassAtMostOneDeg2 at this; omega
  · rintro (⟨hind, _⟩ | ⟨hconn, _⟩)
    · rcases hadj2 with ⟨u, v, huv, hu, hv⟩
      exact hind hu hv huv.ne huv
    · -- Every even-degree vertex has degree 2 (since max degree ≤ 3 and T_k has no degree-0 vertex)
      have hdeg := graftedHoleJumpTree_degree k hk
      have hev_eq : ({v | (graftedHoleJumpTree k).degree v = 2} : Set (GraftedHoleJumpVert k)) =
          {v | Even ((graftedHoleJumpTree k).degree v)} := by
        ext v; simp only [Set.mem_ofPred_eq]
        rcases v with (i | ⟨b, f⟩) | ⟨i, f⟩
        · rw [hdeg]; dsimp only; split_ifs <;> decide
        · cases f <;> (rw [hdeg]; dsimp only; decide)
        · rw [hdeg]; dsimp only; split_ifs <;> decide
      rw [hev_eq] at hconn
      rcases c1.exists_rep with ⟨a, rfl⟩
      rcases c2.exists_rep with ⟨b, rfl⟩
      exact h12 (SimpleGraph.ConnectedComponent.eq.mpr (hconn a b))
  · intro hconn
    unfold ClassEvenDegInducesPath at hconn
    rcases c1.exists_rep with ⟨a, rfl⟩
    rcases c2.exists_rep with ⟨b, rfl⟩
    exact h12 (SimpleGraph.ConnectedComponent.eq.mpr (hconn a b))
  · rintro ⟨_, hle⟩; omega
  · rintro (hno3 | hle)
    · rcases hadj3 with ⟨u, v, huv, hu, hv⟩
      exact hno3 u v huv ⟨by omega, by omega⟩
    · omega
  · exact hnopath
  · intro hmt
    rcases hmt (Sum.inl (Sum.inl ⟨0, by omega⟩)) (by omega) with ⟨w, hadj, hleaf⟩
    exact hcnoleaf w hadj hleaf
  · exact not_classMuthukkumarRajendran_of_odd_card
      ⟨3 * k + 7, by rw [graftedHoleJumpVert_card]; omega⟩
  · unfold ClassDiameterFourOrFive; omega
  · rintro (hle2 | hle1)
    · rcases hhas3 with ⟨v, hv⟩; have := hle2 v; omega
    · omega

/-- Corollary `cor:outside` for `T_k'`: for every `k ≥ 1`, `T_k'` satisfies NONE of the ten
published antimagic tree classes in Table `tab:classes`. -/
theorem graftedHoleJumpExtTree_outside_all_classes (k : ℕ) (hk : 1 ≤ k) :
    ¬ClassAtMostOneDeg2 (graftedHoleJumpExtTree k) ∧
    ¬ClassRootedMinTwoChildren (graftedHoleJumpExtTree k) ∧
    ¬ClassLiangWongZhu (graftedHoleJumpExtTree k) ∧
    ¬ClassEvenDegInducesPath (graftedHoleJumpExtTree k) ∧
    ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpExtTree k) ∧
    ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpExtTree k) ∧
    ¬ClassBranchOnOnePath (graftedHoleJumpExtTree k) ∧
    ¬ClassMoraTeyPendant (graftedHoleJumpExtTree k) ∧
    ¬ClassMuthukkumarRajendran (graftedHoleJumpExtTree k) ∧
    ¬ClassDiameterFourOrFive (graftedHoleJumpExtTree k) ∧
    ¬ClassCompleteMaryTree (graftedHoleJumpExtTree k) := by
  obtain ⟨hmax, hhas3, hd2, hd3, _, hadj2, hadj3, ⟨_, c1, c2, _, h12, _, _⟩,
    ⟨hc3, hcnoleaf⟩, hnopath, ⟨_, hdiam⟩⟩ := graftedHoleJumpExtTree_invariants k hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ClassAtMostOneDeg2; omega
  · intro h; have := h.to_atMostOneDeg2; unfold ClassAtMostOneDeg2 at this; omega
  · rintro (⟨hind, _⟩ | ⟨hconn, _⟩)
    · rcases hadj2 with ⟨u, v, huv, hu, hv⟩
      exact hind hu hv huv.ne huv
    · have hdeg := graftedHoleJumpTree_degree k hk
      have hev_eq : ({v | (graftedHoleJumpExtTree k).degree v = 2} :
            Set (Option (GraftedHoleJumpVert k))) =
          {v | Even ((graftedHoleJumpExtTree k).degree v)} := by
        ext v; simp only [Set.mem_ofPred_eq]
        cases v with
        | none => rw [graftedHoleJumpExtTree_degree_none]; decide
        | some w =>
          rw [graftedHoleJumpExtTree_degree_some]
          by_cases hw : w = graftedHoleJumpZeroVertex k
          · subst hw
            rw [graftedHoleJumpZeroVertex, hdeg]; dsimp only
            simp only [show 3 * k ≠ 0 by omega, show 3 * k ≠ 6 * k by omega, or_self, ↓reduceIte]
            decide
          · simp only [hw, ↓reduceIte, add_zero]
            rcases w with (i | ⟨b, f⟩) | ⟨i, f⟩
            · rw [hdeg]; dsimp only; split_ifs <;> decide
            · cases f <;> (rw [hdeg]; dsimp only; decide)
            · rw [hdeg]; dsimp only; split_ifs <;> decide
      rw [hev_eq] at hconn
      rcases c1.exists_rep with ⟨a, rfl⟩
      rcases c2.exists_rep with ⟨b, rfl⟩
      exact h12 (SimpleGraph.ConnectedComponent.eq.mpr (hconn a b))
  · intro hconn
    unfold ClassEvenDegInducesPath at hconn
    rcases c1.exists_rep with ⟨a, rfl⟩
    rcases c2.exists_rep with ⟨b, rfl⟩
    exact h12 (SimpleGraph.ConnectedComponent.eq.mpr (hconn a b))
  · rintro ⟨_, hle⟩; omega
  · rintro (hno3 | hle)
    · rcases hadj3 with ⟨u, v, huv, hu, hv⟩
      exact hno3 u v huv ⟨by omega, by omega⟩
    · omega
  · exact hnopath
  · intro hmt
    rcases hmt (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) (by omega) with ⟨w, hadj, hleaf⟩
    exact hcnoleaf w hadj hleaf
  · exact graftedHoleJumpExtTree_not_classMuthukkumarRajendran k hk
  · unfold ClassDiameterFourOrFive; omega
  · rintro (hle2 | hle1)
    · rcases hhas3 with ⟨v, hv⟩; have := hle2 v; omega
    · omega

end PriorClassExclusion

end HartsfieldAntimagic
