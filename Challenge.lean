/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Hartsfield–Ringel Antimagic Labelings — Palomar Challenge Statements

Standalone, Mathlib-only specification of 31 headline theorems proved unconditionally in
pure-kernel Lean 4 + Mathlib in `HartsfieldAntimagic` (`Solution.lean`), covering all 3 of 3
main results, all 6 of 6 abstract claims, and all 24 of 24 numbered paper statements across
the 31 Comparator-selected theorems and audited library (every numbered theorem, proposition,
lemma, and corollary in the companion preprint, including the explicit modular shell-lifting
theorem `thm:lift`, the explicit labeling `ψ_k` of `prop:hole`, the long-leg sum formula
`lem:leg`, both parts of `prop:zero`, and the sign-reversing automorphism vanishing
proposition `prop:aut`; with two Comparator-scope notes: `cor:leaf`
(`even_order_zero_mod_leaf_extension`) is compared in its existential `IsAntimagic` form
with the label-preserving `m + 1` witness constructed inside the proof, and `prop:outside`
(`graftedHoleJump_invariants_all`) compares the aggregate structural invariants of `T_k` and
`T_k'` while the pointwise vertex-degree formulas `graftedHoleJumpTree_degree` and
`graftedHoleJumpExtTree_degree` are proved separately in `HartsfieldAntimagic/FamilyStructure.lean`
and axiom-checked in `Verify.lean` outside Comparator selection; additional results and proof
details outside the 24 tracked statements, including the Vandermonde antisymmetrization
identity, numbered Example 30 (`ex:F`), and the concrete unicyclic table entries, are likewise proved in the full library).

Every definition is a pure expression (zero `by` tactic blocks in any `def`).
-/

@[expose] public section

open Finset MvPolynomial

namespace HartsfieldAntimagic

/-! ## Core Antimagic & BSA Definitions -/

abbrev EdgeLabeling {V : Type*} (G : SimpleGraph V) : Type _ := G.edgeSet → ℕ

def IsBijectiveEdgeLabeling {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) : Prop :=
  Set.BijOn f Set.univ (Finset.Icc 1 G.edgeFinset.card : Set ℕ)

def vertexSum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) (v : V) : ℕ :=
  ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then f e else 0

def IsAntimagicLabeling {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) : Prop :=
  IsBijectiveEdgeLabeling G f ∧ Function.Injective (vertexSum G f)

def IsAntimagic {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  ∃ f : EdgeLabeling G, IsAntimagicLabeling G f

def IsModAntimagicLabeling {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) : Prop :=
  IsBijectiveEdgeLabeling G f ∧
    Function.Bijective (fun v : V => (vertexSum G f v : ZMod (G.edgeFinset.card + 1)))

noncomputable def antimagicCount {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : ℕ :=
  Nat.card { f : EdgeLabeling G // IsAntimagicLabeling G f }

def signedShell (q : ℕ) : Finset ℤ :=
  (Finset.Icc (-(q : ℤ)) (q : ℤ)).erase 0

def signedInterval (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(q : ℤ)) (q : ℤ)

abbrev SignedEdgeLabeling {V : Type*} (G : SimpleGraph V) : Type _ := G.edgeSet → ℤ

def signedVertexSum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (ψ : SignedEdgeLabeling G) (v : V) : ℤ :=
  ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then ψ e else 0

structure IsBSALabeling {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (q : ℕ) (ψ : SignedEdgeLabeling G) : Prop where
  pos_q : 1 ≤ q
  isTree : G.IsTree
  card_edges : G.edgeFinset.card = 2 * q
  card_verts : Fintype.card V = 2 * q + 1
  edge_bij : Set.BijOn ψ Set.univ (signedShell q : Set ℤ)
  sum_bij : Set.BijOn (signedVertexSum G ψ) Set.univ (signedInterval q : Set ℤ)

def IsBSACore {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (q : ℕ) : Prop :=
  ∃ ψ : SignedEdgeLabeling G, IsBSALabeling G q ψ

def IsEdgeTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e₁.1 = e₂.1

def Iso.edgeEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.edgeSet ≃ H.edgeSet where
  toFun := fun e => ⟨Sym2.map φ e.1,
    @Sym2.ind V (fun s => s ∈ G.edgeSet → Sym2.map φ s ∈ H.edgeSet)
      (fun _ _ h => H.mem_edgeSet.mpr (φ.map_rel_iff.mpr (G.mem_edgeSet.mp h)))
      e.1 e.2⟩
  invFun := fun e => ⟨Sym2.map φ.symm e.1,
    @Sym2.ind W (fun s => s ∈ H.edgeSet → Sym2.map φ.symm s ∈ G.edgeSet)
      (fun _ _ h => G.mem_edgeSet.mpr (φ.symm.map_rel_iff.mpr (H.mem_edgeSet.mp h)))
      e.1 e.2⟩
  left_inv := fun e => Subtype.ext (
    @Sym2.ind V (fun s => Sym2.map φ.symm (Sym2.map φ s) = s)
      (fun u v => Eq.trans
        (congrArg (fun a => s(a, φ.symm (φ v))) (φ.symm_apply_apply u))
        (congrArg (fun b => s(u, b)) (φ.symm_apply_apply v)))
      e.1)
  right_inv := fun e => Subtype.ext (
    @Sym2.ind W (fun s => Sym2.map φ (Sym2.map φ.symm s) = s)
      (fun u v => Eq.trans
        (congrArg (fun a => s(a, φ (φ.symm v))) (φ.apply_symm_apply u))
        (congrArg (fun b => s(u, b)) (φ.apply_symm_apply v)))
      e.1)

/-! ## Grafting, Leaf Extensions, and Named Graphs -/

structure IsEvenChildrenGrafting {V1 V2 : Type*} (T1 : SimpleGraph V1)
    (T : SimpleGraph (V1 ⊕ V2)) (r : ℕ)
    (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2) : Prop where
  loopless_graft : ∀ (i : Fin r) (b : Bool), parent i ≠ Sum.inr (child (i, b))
  no_reverse_edge : ∀ p₁ p₂ : Fin r × Bool,
    ¬(parent p₁.1 = Sum.inr (child p₂) ∧ parent p₂.1 = Sum.inr (child p₁))
  adj_iff : ∀ x y : V1 ⊕ V2,
    T.Adj x y ↔
      (∃ u v : V1, x = Sum.inl u ∧ y = Sum.inl v ∧ T1.Adj u v) ∨
      (∃ p : Fin r × Bool,
        (x = parent p.1 ∧ y = Sum.inr (child p)) ∨
        (y = parent p.1 ∧ x = Sum.inr (child p)))

def graftedGraph {V1 V2 : Type*} (T1 : SimpleGraph V1) {r : ℕ}
    (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2)
    (hloop : ∀ (i : Fin r) (b : Bool), parent i ≠ Sum.inr (child (i, b))) :
    SimpleGraph (V1 ⊕ V2) where
  Adj x y :=
    (∃ u v : V1, x = Sum.inl u ∧ y = Sum.inl v ∧ T1.Adj u v) ∨
    (∃ p : Fin r × Bool,
      (x = parent p.1 ∧ y = Sum.inr (child p)) ∨
      (y = parent p.1 ∧ x = Sum.inr (child p)))
  symm := ⟨fun _ _ h =>
    Or.elim h
      (fun h1 => Exists.elim h1 fun u h1 => Exists.elim h1 fun v h1 =>
        Or.inl ⟨v, u, h1.2.1, h1.1, T1.symm.symm _ _ h1.2.2⟩)
      (fun h2 => Exists.elim h2 fun p hp => Or.inr ⟨p, Or.symm hp⟩)⟩
  loopless := ⟨fun _ h =>
    Or.elim h
      (fun h1 => Exists.elim h1 fun u h1 => Exists.elim h1 fun _ h1 =>
        T1.loopless.irrefl u (Sum.inl.inj (h1.1.symm.trans h1.2.1) ▸ h1.2.2))
      (fun h2 => Exists.elim h2 fun p hp =>
        Or.elim hp
          (fun h => hloop p.1 p.2 (h.1.symm.trans h.2))
          (fun h => hloop p.1 p.2 (h.1.symm.trans h.2)))⟩

noncomputable def bsaShellLiftLabeling {V1 V2 : Type*} {T1 : SimpleGraph V1}
    {T : SimpleGraph (V1 ⊕ V2)} {q r : ℕ}
    {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    (ψ : SignedEdgeLabeling T1) : EdgeLabeling T :=
  let M : ℕ := 2 * q + 2 * r + 1
  let liftCore : ℤ → ℕ := fun z => if 0 < z then z.toNat else ((M : ℤ) + z).toNat
  let liftGraft : Fin r × Bool → ℕ := fun p =>
    Bool.casesOn p.2 (q + (p.1.1 + 1)) (M - q - (p.1.1 + 1))
  let pairVal : V1 ⊕ V2 → V1 ⊕ V2 → ℕ := fun x y =>
    Sum.casesOn x
      (fun u => Sum.casesOn y
        (fun v => @dite _ (T1.Adj u v) (Classical.propDecidable _)
          (fun h => liftCore (ψ ⟨s(u, v), T1.mem_edgeSet.mpr h⟩))
          (fun _ => 0))
        (fun v => liftGraft (child.symm v)))
      (fun u => Sum.casesOn y
        (fun _ => liftGraft (child.symm u))
        (fun v =>
          @ite _ (parent (child.symm v).1 = Sum.inr u) (Classical.propDecidable _)
            (liftGraft (child.symm v))
            (@ite _ (parent (child.symm u).1 = Sum.inr v) (Classical.propDecidable _)
              (liftGraft (child.symm u)) 0)))
  fun e => Sym2.lift ⟨pairVal, fun x y =>
    Sum.casesOn x
      (fun u => Sum.casesOn y
        (fun v => @dite _ (T1.Adj u v) (Classical.propDecidable _)
          (fun h =>
            have h1 : pairVal (Sum.inl u) (Sum.inl v) =
                liftCore (ψ ⟨s(u, v), T1.mem_edgeSet.mpr h⟩) := dite_eq_left h
            have h2 : liftCore (ψ ⟨s(u, v), T1.mem_edgeSet.mpr h⟩) =
                liftCore (ψ ⟨s(v, u), T1.mem_edgeSet.mpr (T1.symm.symm _ _ h)⟩) :=
              congrArg liftCore (congrArg ψ (Subtype.ext Sym2.eq_swap))
            have h3 : pairVal (Sum.inl v) (Sum.inl u) =
                liftCore (ψ ⟨s(v, u), T1.mem_edgeSet.mpr (T1.symm.symm _ _ h)⟩) :=
              dite_eq_left (T1.symm.symm _ _ h)
            Eq.trans h1 (Eq.trans h2 h3.symm))
          (fun h =>
            have h1 : pairVal (Sum.inl u) (Sum.inl v) = 0 := dite_eq_right h
            have h2 : pairVal (Sum.inl v) (Sum.inl u) = 0 :=
              dite_eq_right (fun h' => h (T1.symm.symm _ _ h'))
            Eq.trans h1 h2.symm))
        (fun _ => rfl))
      (fun u => Sum.casesOn y
        (fun _ => rfl)
        (fun v =>
          @dite _ (parent (child.symm v).1 = Sum.inr u) (Classical.propDecidable _)
            (fun hP =>
              have hnotQ : parent (child.symm u).1 ≠ Sum.inr v := fun hQ =>
                hg.no_reverse_edge (child.symm v) (child.symm u)
                  ⟨Eq.trans hP (congrArg Sum.inr (child.apply_symm_apply u).symm),
                   Eq.trans hQ (congrArg Sum.inr (child.apply_symm_apply v).symm)⟩
              have hL : pairVal (Sum.inr u) (Sum.inr v) = liftGraft (child.symm v) :=
                ite_eq_left hP
              have hR1 : pairVal (Sum.inr v) (Sum.inr u) =
                  @ite _ (parent (child.symm v).1 = Sum.inr u) (Classical.propDecidable _)
                    (liftGraft (child.symm v)) 0 := ite_eq_right hnotQ
              have hR2 : @ite _ (parent (child.symm v).1 = Sum.inr u) (Classical.propDecidable _)
                  (liftGraft (child.symm v)) 0 = liftGraft (child.symm v) := ite_eq_left hP
              Eq.trans hL (Eq.trans hR1 hR2).symm)
            (fun hnotP =>
              @dite _ (parent (child.symm u).1 = Sum.inr v) (Classical.propDecidable _)
                (fun hQ =>
                  have hL1 : pairVal (Sum.inr u) (Sum.inr v) =
                      @ite _ (parent (child.symm u).1 = Sum.inr v) (Classical.propDecidable _)
                        (liftGraft (child.symm u)) 0 := ite_eq_right hnotP
                  have hL2 : @ite _ (parent (child.symm u).1 = Sum.inr v) (Classical.propDecidable _)
                      (liftGraft (child.symm u)) 0 = liftGraft (child.symm u) := ite_eq_left hQ
                  have hR : pairVal (Sum.inr v) (Sum.inr u) = liftGraft (child.symm u) :=
                    ite_eq_left hQ
                  Eq.trans (Eq.trans hL1 hL2) hR.symm)
                (fun hnotQ =>
                  have hL1 : pairVal (Sum.inr u) (Sum.inr v) =
                      @ite _ (parent (child.symm u).1 = Sum.inr v) (Classical.propDecidable _)
                        (liftGraft (child.symm u)) 0 := ite_eq_right hnotP
                  have hL2 : @ite _ (parent (child.symm u).1 = Sum.inr v) (Classical.propDecidable _)
                      (liftGraft (child.symm u)) 0 = 0 := ite_eq_right hnotQ
                  have hR1 : pairVal (Sum.inr v) (Sum.inr u) =
                      @ite _ (parent (child.symm v).1 = Sum.inr u) (Classical.propDecidable _)
                        (liftGraft (child.symm v)) 0 := ite_eq_right hnotQ
                  have hR2 : @ite _ (parent (child.symm v).1 = Sum.inr u) (Classical.propDecidable _)
                      (liftGraft (child.symm v)) 0 = 0 := ite_eq_right hnotP
                  Eq.trans (Eq.trans hL1 hL2) (Eq.trans hR1 hR2).symm))))⟩ e.1

instance decidableRel_deleteEdges_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : DecidableRel (G.deleteEdges {e}).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ s(u, v) ≠ e)
    ⟨fun h => SimpleGraph.deleteEdges_adj.mpr ⟨h.1, fun hm => h.2 (Set.mem_singleton_iff.mp hm)⟩,
     fun h =>
       ⟨(SimpleGraph.deleteEdges_adj.mp h).1,
        fun heq => (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr heq)⟩⟩

def leafExtendGraph {V : Type*} (G : SimpleGraph V) (v0 : V) : SimpleGraph (Option V) where
  Adj x y :=
    Option.casesOn x
      (Option.casesOn y False (fun v => v = v0))
      (fun u => Option.casesOn y (u = v0) (fun v => G.Adj u v))
  symm := ⟨fun x y =>
    Option.casesOn x
      (Option.casesOn y (fun h => h) (fun _ h => h))
      (fun _ => Option.casesOn y (fun h => h) (fun _ h => G.symm.symm _ _ h))⟩
  loopless := ⟨fun x =>
    Option.casesOn x (fun h => h) (fun u => G.loopless.irrefl u)⟩

instance instDecidableRelLeafExtendGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v0 : V) : DecidableRel (leafExtendGraph G v0).Adj :=
  fun x y =>
    Option.casesOn x
      (Option.casesOn y (isFalse id) (fun v => inferInstanceAs (Decidable (v = v0))))
      (fun u => Option.casesOn y
        (inferInstanceAs (Decidable (u = v0)))
        (fun v => inferInstanceAs (Decidable (G.Adj u v))))

def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => Or.elim h (fun h1 => Nat.succ_ne_self i.1 h1) (fun h1 => Nat.succ_ne_self i.1 h1)⟩

instance instDecidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1) ∧ i ≠ j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance instDecidableRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => Or.elim h (fun h1 => h1.2 h1.1) (fun h1 => h1.2 h1.1)⟩

instance instDecidableRelStarGraph (m : ℕ) : DecidableRel (starGraph m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

abbrev SubdivStarVert (s : ℕ) := Option (Fin (2 * s + 1) × Bool)

def subdivStar (s : ℕ) : SimpleGraph (SubdivStarVert s) where
  Adj x y :=
    Option.casesOn x
      (Option.casesOn y False (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 True False))
      (fun p => Prod.casesOn p fun p1 p2 => Option.casesOn y
        (Bool.casesOn p2 True False)
        (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
          (Bool.casesOn q2 False (p1 = q1))
          (Bool.casesOn q2 (p1 = q1) False)))
  symm := ⟨fun x y =>
    Option.casesOn x
      (Option.casesOn y (fun h => h) (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (fun h => h) (fun h => h)))
      (fun p => Prod.casesOn p fun _ p2 => Option.casesOn y
        (Bool.casesOn p2 (fun h => h) (fun h => h))
        (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn p2
          (Bool.casesOn q2 (fun h => h) (fun h => h.symm))
          (Bool.casesOn q2 (fun h => h.symm) (fun h => h))))⟩
  loopless := ⟨fun x =>
    Option.casesOn x (fun h => h)
      (fun p => Prod.casesOn p fun _ p2 => Bool.casesOn p2 (fun h => h) (fun h => h))⟩

instance instDecidableRelSubdivStar (s : ℕ) : DecidableRel (subdivStar s).Adj :=
  fun x y =>
    Option.casesOn x
      (Option.casesOn y (isFalse id)
        (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (isTrue trivial) (isFalse id)))
      (fun p => Prod.casesOn p fun p1 p2 => Option.casesOn y
        (Bool.casesOn p2 (isTrue trivial) (isFalse id))
        (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
          (Bool.casesOn q2 (isFalse id) (inferInstanceAs (Decidable (p1 = q1))))
          (Bool.casesOn q2 (inferInstanceAs (Decidable (p1 = q1))) (isFalse id))))

abbrev HoleJumpVert (k : ℕ) := Fin (6 * k + 1) ⊕ (Fin 2 × Bool)

def holeJumpStar (k : ℕ) : SimpleGraph (HoleJumpVert k) where
  Adj x y :=
    Sum.casesOn x
      (fun i => Sum.casesOn y
        (fun j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
        (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (i.1 = 0) False))
      (fun p => Prod.casesOn p fun p1 p2 => Sum.casesOn y
        (fun j => Bool.casesOn p2 (j.1 = 0) False)
        (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
          (Bool.casesOn q2 False (p1 = q1))
          (Bool.casesOn q2 (p1 = q1) False)))
  symm := ⟨fun x y =>
    Sum.casesOn x
      (fun _ => Sum.casesOn y
        (fun _ h => h.symm)
        (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (fun h => h) (fun h => h)))
      (fun p => Prod.casesOn p fun _ p2 => Sum.casesOn y
        (fun _ => Bool.casesOn p2 (fun h => h) (fun h => h))
        (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn p2
          (Bool.casesOn q2 (fun h => h) (fun h => h.symm))
          (Bool.casesOn q2 (fun h => h.symm) (fun h => h))))⟩
  loopless := ⟨fun x =>
    Sum.casesOn x
      (fun i h => Or.elim h (fun h1 => Nat.succ_ne_self i.1 h1) (fun h1 => Nat.succ_ne_self i.1 h1))
      (fun p => Prod.casesOn p fun _ p2 => Bool.casesOn p2 (fun h => h) (fun h => h))⟩

instance instDecidableRelHoleJumpStar (k : ℕ) : DecidableRel (holeJumpStar k).Adj :=
  fun x y =>
    Sum.casesOn x
      (fun i => Sum.casesOn y
        (fun j => inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)))
        (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (inferInstanceAs (Decidable (i.1 = 0))) (isFalse id)))
      (fun p => Prod.casesOn p fun p1 p2 => Sum.casesOn y
        (fun j => Bool.casesOn p2 (inferInstanceAs (Decidable (j.1 = 0))) (isFalse id))
        (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
          (Bool.casesOn q2 (isFalse id) (inferInstanceAs (Decidable (p1 = q1))))
          (Bool.casesOn q2 (inferInstanceAs (Decidable (p1 = q1))) (isFalse id))))

def holeJumpM (k r : ℕ) : ℕ :=
  if r ≤ 2 * k then r else r + 1

def holeJumpZ (k j : ℕ) : ℤ :=
  if j % 2 = 0 then (holeJumpM k (3 * k - j / 2) : ℤ)
  else -(holeJumpM k (j / 2 + 1) : ℤ)

def holeJumpLeg0Val (k j : ℕ) : ℤ :=
  if j < 3 * k then holeJumpZ k j else -holeJumpZ k (6 * k - 1 - j)

def holeJumpBSALabeling (k : ℕ) : SignedEdgeLabeling (holeJumpStar k) :=
  let pairVal : HoleJumpVert k → HoleJumpVert k → ℤ := fun x y =>
    Sum.casesOn x
      (fun i => Sum.casesOn y
        (fun j => holeJumpLeg0Val k (min i.1 j.1))
        (fun q => if q.1.1 = 0 then -((2 * k + 1 : ℕ) : ℤ) else ((2 * k + 1 : ℕ) : ℤ)))
      (fun p => Sum.casesOn y
        (fun _ => if p.1.1 = 0 then -((2 * k + 1 : ℕ) : ℤ) else ((2 * k + 1 : ℕ) : ℤ))
        (fun q => if p.1.1 = 0 ∧ q.1.1 = 0 then ((3 * k + 2 : ℕ) : ℤ) else -((3 * k + 2 : ℕ) : ℤ)))
  fun e => Sym2.lift ⟨pairVal, fun x y =>
    Sum.casesOn x
      (fun i => Sum.casesOn y
        (fun j => congrArg (holeJumpLeg0Val k) (Nat.min_comm i.1 j.1))
        (fun _ => rfl))
      (fun _ => Sum.casesOn y
        (fun _ => rfl)
        (fun _ => if_congr and_comm rfl rfl))⟩ e.1

def graftedHoleJumpParent (k : ℕ) (i : Fin 5) : HoleJumpVert k ⊕ (Fin 5 × Bool) :=
  if i.1 = 0 then Sum.inl (Sum.inl ⟨6 * k, Nat.lt_succ_self (6 * k)⟩)
  else if i.1 = 1 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, false)
  else if i.1 = 2 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, true)
  else if i.1 = 3 then Sum.inl (Sum.inr (⟨0, Nat.zero_lt_succ 1⟩, true))
  else Sum.inl (Sum.inr (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, true))

def graftedHoleJumpTree (k : ℕ) : SimpleGraph (HoleJumpVert k ⊕ (Fin 5 × Bool)) :=
  graftedGraph (holeJumpStar k) (graftedHoleJumpParent k) (Equiv.refl _)
    (fun i _ h =>
      match i, h with
      | ⟨0, _⟩, h => Sum.inl_ne_inr h
      | ⟨1, _⟩, h => Nat.zero_ne_one (congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj h)))
      | ⟨2, _⟩, h => Nat.succ_ne_zero 1 (congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj h))).symm
      | ⟨3, _⟩, h => Sum.inl_ne_inr h
      | ⟨4, _⟩, h => Sum.inl_ne_inr h
      | ⟨_ + 5, hn⟩, _ => absurd hn (Nat.not_lt.mpr (Nat.le_add_left 5 _)))

abbrev GraftedHoleJumpVert (k : ℕ) := HoleJumpVert k ⊕ (Fin 5 × Bool)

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

def graftedHoleJumpZeroVertex (k : ℕ) : GraftedHoleJumpVert k :=
  Sum.inl (Sum.inl ⟨3 * k,
    Nat.lt_succ_of_le (Nat.mul_le_mul_right k
      (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 3)))))⟩)

abbrev graftedHoleJumpExtTree (k : ℕ) : SimpleGraph (Option (GraftedHoleJumpVert k)) :=
  leafExtendGraph (graftedHoleJumpTree k) (graftedHoleJumpZeroVertex k)

instance instDecidableRelGraftedHoleJumpExtTree (k : ℕ) :
    DecidableRel (graftedHoleJumpExtTree k).Adj :=
  instDecidableRelLeafExtendGraph (graftedHoleJumpTree k) (graftedHoleJumpZeroVertex k)

/-! ## Combinatorial Nullstellensatz Definitions -/

noncomputable def vertexSumPoly {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet)
    (v : Fin n) : MvPolynomial (Fin m) ℤ :=
  ∑ i : Fin m, if v ∈ ((e i : G.edgeSet) : Sym2 (Fin n)) then X i else 0

noncomputable def vertexDiffPoly {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet) :
    MvPolynomial (Fin m) ℤ :=
  ∏ u : Fin n, ∏ v ∈ Finset.Ioi u, (vertexSumPoly G e v - vertexSumPoly G e u)

noncomputable def edgeVandermondePoly (m : ℕ) : MvPolynomial (Fin m) ℤ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X j - X i)

noncomputable def boxMonomial (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => n - 1)

noncomputable def hefetzBoxCoeff (n : ℕ) (P : MvPolynomial (Fin n) ℤ) : ℤ :=
  (edgeVandermondePoly n * P).coeff (boxMonomial n)

def hefetzDegreeGap (n m : ℕ) : ℤ :=
  (Nat.choose n 2 : ℤ) - (Nat.choose m 2 : ℤ)

/-! ## Prior Antimagic Tree Classes (Table `tab:classes`) -/

section PriorClassExclusion
variable {V : Type*} [Fintype V] [DecidableEq V]

def ClassAtMostOneDeg2 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1

def ClassRootedMinTwoChildren (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ root : V, ∀ v : V, v ≠ root → G.degree v ≠ 2

def ClassLiangWongZhu (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.IsIndepSet {v : V | G.degree v = 2} ∧ G.IsIndepSet {v : V | G.degree v ≠ 2}) ∨
  ((G.induce {v : V | G.degree v = 2}).Connected ∧ ∀ v : V, G.degree v ≠ 2 → Odd (G.degree v))

def ClassEvenDegInducesPath (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.induce {v : V | Even (G.degree v)}).Connected

def ClassMengOddAtMostTwoDeg2 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Odd (Fintype.card V) ∧ (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 2

def ClassKuoLiLiuUniformSubdiv (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ u v : V, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) ∨
  (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1

def ClassBranchOnOnePath (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w : V, G.degree w = 3 → w ∈ p.support

def ClassMoraTeyPendant (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, 3 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1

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

def ClassMuthukkumarRajendran (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (w0 w1 : W),
    Nonempty (G ≃g twoCopiesJoined H w0 w1)

def ClassDiameterFourOrFive (G : SimpleGraph V) : Prop :=
  G.diam = 4 ∨ G.diam = 5

def ClassCompleteMaryTree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, G.degree v ≤ 2) ∨ (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1

end PriorClassExclusion

/-! ## 31 Compared Headline Theorems -/

section
variable {V : Type*}

/-- **Main Result 1 (`thm:deletion`):** Regular-graph deletion identity `A(G) = ∑_e A(G - e)` for every finite `r`-regular graph with nonempty edge set `|E(G)| ≥ 1`. -/
theorem regular_zero_shift_deletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hm : 1 ≤ G.edgeFinset.card) :
    antimagicCount G = ∑ e : G.edgeSet, antimagicCount (G.deleteEdges {e.1}) := by
  sorry

/-- Corollary `cor:edgetrans`: edge-transitive regular deletion identity `A(G) = m A(G - e_0)`. -/
theorem regular_edgeTransitive_deletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (het : IsEdgeTransitive G)
    (e0 : G.edgeSet) :
    antimagicCount G = G.edgeFinset.card * antimagicCount (G.deleteEdges {e0.1}) := by
  sorry

end

/-- Corollary `cor:cycle`: `A(C_n) = n A(P_n)` for all `n ≥ 3`. -/
theorem antimagicCount_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    antimagicCount (cycleGraph n) = n * antimagicCount (pathGraph n) := by
  sorry

/-- Corollary `cor:complete`: `A(K_n) = C(n, 2) A(K_n - e_0)`. -/
theorem antimagicCount_completeGraph (n : ℕ) (e0 : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    antimagicCount (⊤ : SimpleGraph (Fin n)) =
      Nat.choose n 2 * antimagicCount ((⊤ : SimpleGraph (Fin n)).deleteEdges {e0.1}) := by
  sorry

/-- Proposition `prop:starcount`: `A(K_{1, m}) = m!` for all `m ≥ 2`. -/
theorem antimagicCount_starGraph (m : ℕ) (hm : 2 ≤ m) :
    antimagicCount (starGraph m) = Nat.factorial m := by
  sorry

/-- **Main Result 2a (`prop:census` (a)):** Path `P_n` uniquely minimizes `A(T)` on `4 ≤ n ≤ 10`. -/
theorem prop_census_a_path_unique_min {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hlo : 4 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 10) :
    antimagicCount (pathGraph (Fintype.card V)) ≤ antimagicCount T ∧
      (antimagicCount T = antimagicCount (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V))) := by
  sorry

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Main Result 2b (`prop:census` (b)):** Star `K_{1, n-1}` uniquely attains `(n-1)!` on `4 ≤ n ≤ 10`. -/
theorem star_unique_all_antimagic_le_10 {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hlo : 4 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 10) :
    antimagicCount T = Nat.factorial (Fintype.card V - 1) ↔
      Nonempty (T ≃g starGraph (Fintype.card V - 1)) := by
  sorry

end

/-- **Main Result 2 (`prop:census`):** Full extremal trees theorem on `4 ≤ n ≤ 10`. -/
theorem prop_census_extremal_trees {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hlo : 4 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 10) :
    (antimagicCount (pathGraph (Fintype.card V)) ≤ antimagicCount T ∧
      (antimagicCount T = antimagicCount (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V)))) ∧
    (antimagicCount T ≤ Nat.factorial (Fintype.card V - 1) ∧
      (antimagicCount T = Nat.factorial (Fintype.card V - 1) ↔
        Nonempty (T ≃g starGraph (Fintype.card V - 1)))) := by
  sorry

/-- Proposition `prop:small` (a): exact path counts `A(P_4)..A(P_10)`. -/
theorem prop_small_a_path_counts :
    antimagicCount (pathGraph 4) = 2 ∧
    antimagicCount (pathGraph 5) = 6 ∧
    antimagicCount (pathGraph 6) = 16 ∧
    antimagicCount (pathGraph 7) = 92 ∧
    antimagicCount (pathGraph 8) = 352 ∧
    antimagicCount (pathGraph 9) = 1910 ∧
    antimagicCount (pathGraph 10) = 10892 := by
  sorry

/-- Proposition `prop:small` (b): every connected graph on `3 ≤ n ≤ 6` is antimagic with `A(G) ≥ 2`. -/
theorem prop_small_b_connected_le_6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlo : 3 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 6) (hconn : G.Connected) :
    IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  sorry

/-- Proposition `prop:small` combined. -/
theorem prop_small_paths_and_graphs.{u} :
    (antimagicCount (pathGraph 4) = 2 ∧
      antimagicCount (pathGraph 5) = 6 ∧
      antimagicCount (pathGraph 6) = 16 ∧
      antimagicCount (pathGraph 7) = 92 ∧
      antimagicCount (pathGraph 8) = 352 ∧
      antimagicCount (pathGraph 9) = 1910 ∧
      antimagicCount (pathGraph 10) = 10892) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ Fintype.card V → Fintype.card V ≤ 6 → G.Connected →
        IsAntimagic G ∧ 2 ≤ antimagicCount G) := by
  sorry

section
variable {V1 V2 : Type*} [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2]

/-- Theorem `thm:lift`: explicit modular shell-lifting labeling of any even-children grafting of a BSA core is `ZMod (2q + 2r + 1)`-antimagic. -/
theorem bsa_modular_shell_lifting {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {T : SimpleGraph (V1 ⊕ V2)} [Fintype T.edgeSet]
    {q r : ℕ} {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    {ψ : SignedEdgeLabeling T1} (hψ : IsBSALabeling T1 q ψ) :
    IsModAntimagicLabeling T (bsaShellLiftLabeling (q := q) hg ψ) := by
  sorry

/-- Corollary `cor:grafted`: every even-children grafting of a BSA core is antimagic. -/
theorem bsa_grafted_isAntimagic {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {T : SimpleGraph (V1 ⊕ V2)} [Fintype T.edgeSet]
    {q r : ℕ} {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    (hcore : IsBSACore T1 q) :
    IsAntimagic T := by
  sorry

end

section
variable {V : Type*} [DecidableEq V]

/-- Corollary `cor:leaf`: even-order zero-modulus leaf extension, certifying existence of a
zero-residue attachment vertex `v0` and existential `IsAntimagic (leafExtendGraph G v0)`
(proved in `BSAShellLifting.lean` via the explicit label-preserving `m + 1` leaf-edge
construction, which is internal to the proof rather than part of this compared signature). -/
theorem even_order_zero_mod_leaf_extension (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) (hm : 2 ≤ G.edgeFinset.card)
    {f : EdgeLabeling G} (hf : IsModAntimagicLabeling G f) :
    ∃ (v0 : V), (vertexSum G f v0 : ZMod (G.edgeFinset.card + 1)) = 0 ∧
      ∀ [Fintype (leafExtendGraph G v0).edgeSet], IsAntimagic (leafExtendGraph G v0) := by
  sorry

end

/-- Proposition `prop:path`: `P_{2t+1}` is a BSA core with parameter `t` (`t ≥ 1`). -/
theorem path_isBSACore (t : ℕ) (ht : 1 ≤ t) : IsBSACore (pathGraph (2 * t + 1)) t := by
  sorry

/-- Proposition `prop:star`: `S(2^{2s+1})` is a BSA core with parameter `2s + 1` (`s ≥ 1`). -/
theorem subdivStar_isBSACore (s : ℕ) (hs : 1 ≤ s) :
    IsBSACore (subdivStar s) (2 * s + 1) := by
  sorry

/-- Lemma `lem:leg`: exact signed vertex sums of `ψ_k` along the long leg of `S(6k, 2, 2)` (including `0` at `x_{3k}`). -/
theorem holeJump_sum_leg0 (k : ℕ) (hk : 1 ≤ k) (v : Fin (6 * k + 1)) :
    signedVertexSum (holeJumpStar k) (holeJumpBSALabeling k) (Sum.inl v) =
      if v.1 = 0 then ((3 * k + 1 : ℕ) : ℤ)
      else if v.1 < 2 * k then ((3 * k + 1 - v.1 : ℕ) : ℤ)
      else if v.1 < 3 * k then ((3 * k - v.1 : ℕ) : ℤ)
      else if v.1 = 3 * k then 0
      else if v.1 ≤ 4 * k then -((v.1 - 3 * k : ℕ) : ℤ)
      else if v.1 < 6 * k then -((v.1 + 1 - 3 * k : ℕ) : ℤ)
      else -((3 * k + 1 : ℕ) : ℤ) := by
  sorry

/-- Exact signed vertex sums of `ψ_k` on the four short-leg vertices of `S(6k, 2, 2)`. -/
theorem holeJump_sum_short (k : ℕ) (p : Fin 2 × Bool) :
    signedVertexSum (holeJumpStar k) (holeJumpBSALabeling k) (Sum.inr p) =
      match p with
      | (⟨0, _⟩, false) => ((k + 1 : ℕ) : ℤ)
      | (⟨0, _⟩, true) => ((3 * k + 2 : ℕ) : ℤ)
      | (⟨1, _⟩, false) => -((k + 1 : ℕ) : ℤ)
      | (⟨1, _⟩, true) => -((3 * k + 2 : ℕ) : ℤ) := by
  sorry

/-- Proposition `prop:hole`: the explicit labeling `ψ_k = holeJumpBSALabeling k` is a BSA labeling of `S(6k, 2, 2)` with parameter `3k + 2` (`k ≥ 1`). -/
theorem holeJumpStar_isBSALabeling (k : ℕ) (hk : 1 ≤ k) :
    IsBSALabeling (holeJumpStar k) (3 * k + 2) (holeJumpBSALabeling k) := by
  sorry

/-- Proposition `prop:hole` (BSA core): `S(6k, 2, 2)` is a BSA core with parameter `3k + 2` (`k ≥ 1`). -/
theorem holeJumpStar_isBSACore (k : ℕ) (hk : 1 ≤ k) :
    IsBSACore (holeJumpStar k) (3 * k + 2) := by
  sorry

/-- **Main Result 3 (`thm:family`):** `T_k` (`6k + 15` vertices) and a one-leaf extension (`6k + 16` vertices) are antimagic trees for all `k ≥ 1`. -/
theorem graftedHoleJump_odd_and_even_antimagic (k : ℕ) (hk : 1 ≤ k)
    [Fintype (graftedHoleJumpTree k).edgeSet] :
    (graftedHoleJumpTree k).IsTree ∧
      Fintype.card (HoleJumpVert k ⊕ (Fin 5 × Bool)) = 6 * k + 15 ∧
      IsAntimagic (graftedHoleJumpTree k) ∧
      ∃ (v0 : HoleJumpVert k ⊕ (Fin 5 × Bool)),
        ∀ [Fintype (leafExtendGraph (graftedHoleJumpTree k) v0).edgeSet],
          (leafExtendGraph (graftedHoleJumpTree k) v0).IsTree ∧
            Fintype.card (Option (HoleJumpVert k ⊕ (Fin 5 × Bool))) = 6 * k + 16 ∧
            IsAntimagic (leafExtendGraph (graftedHoleJumpTree k) v0) := by
  sorry

/-- Proposition `prop:zero` (part 1): `x_{3k}` is the unique vertex of `T_k` where the lifted labeling sum is divisible by `6k + 15`. -/
theorem graftedHoleJump_zero_mod_unique (k : ℕ) (hk : 1 ≤ k)
    [Fintype (graftedHoleJumpTree k).edgeSet] (v : GraftedHoleJumpVert k) :
    (6 * k + 15) ∣ vertexSum (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k) v ↔
      v = graftedHoleJumpZeroVertex k := by
  sorry

/-- Proposition `prop:zero` (part 2): `T_k'` (leaf at `x_{3k}`) is an antimagic tree of order `6k + 16`. -/
theorem graftedHoleJumpExtTree_isAntimagic (k : ℕ) (hk : 1 ≤ k)
    [Fintype (graftedHoleJumpTree k).edgeSet]
    [Fintype (graftedHoleJumpExtTree k).edgeSet] :
    (graftedHoleJumpExtTree k).IsTree ∧
      Fintype.card (Option (GraftedHoleJumpVert k)) = 6 * k + 16 ∧
      IsAntimagic (graftedHoleJumpExtTree k) := by
  sorry

/-- Proposition `prop:outside` (polymorphic `DecidableRel` form): aggregate structural
invariants of `T_k` and `T_k'` (degree bounds, degree multiplicities, adjacent degree-2/3
pairs, even-degree induced forest components, branch vertex `x_0`, no path through all
degree-3 vertices, and diameter `6k + 5`; the pointwise vertex-degree formulas
`graftedHoleJumpTree_degree` and `graftedHoleJumpExtTree_degree` are proved separately in
`HartsfieldAntimagic/FamilyStructure.lean` and axiom-checked in `Verify.lean`, outside the
31-theorem Comparator selection). -/
theorem graftedHoleJump_invariants_all (k : ℕ) (hk : 1 ≤ k)
    [DecidableRel (graftedHoleJumpTree k).Adj] [DecidableRel (graftedHoleJumpExtTree k).Adj] :
    ((∀ v, (graftedHoleJumpTree k).degree v ≤ 3) ∧
      (∃ v, (graftedHoleJumpTree k).degree v = 3) ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 2).card = 6 * k + 1 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 3).card = 6 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 1).card = 8 ∧
      (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
        (graftedHoleJumpTree k).degree u = 2 ∧ (graftedHoleJumpTree k).degree v = 2) ∧
      (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
        (graftedHoleJumpTree k).degree u = 3 ∧ (graftedHoleJumpTree k).degree v = 3) ∧
      (((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).IsAcyclic ∧
        ∃ c1 c2 c3 :
          ((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).ConnectedComponent,
          c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
      ((graftedHoleJumpTree k).degree (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩)) = 3 ∧
        ∀ w, (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩)) w →
          (graftedHoleJumpTree k).degree w ≠ 1) ∧
      (¬∃ (u v : GraftedHoleJumpVert k) (p : (graftedHoleJumpTree k).Walk u v),
        p.IsPath ∧ ∀ w, (graftedHoleJumpTree k).degree w = 3 → w ∈ p.support) ∧
      ((graftedHoleJumpTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
        (graftedHoleJumpTree k).diam = 6 * k + 5)) ∧
    ((∀ v, (graftedHoleJumpExtTree k).degree v ≤ 3) ∧
      (∃ v, (graftedHoleJumpExtTree k).degree v = 3) ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 2).card = 6 * k ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 3).card = 7 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 1).card = 9 ∧
      (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
        (graftedHoleJumpExtTree k).degree u = 2 ∧ (graftedHoleJumpExtTree k).degree v = 2) ∧
      (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
        (graftedHoleJumpExtTree k).degree u = 3 ∧ (graftedHoleJumpExtTree k).degree v = 3) ∧
      (((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).IsAcyclic ∧
        ∃ c1 c2 c3 :
          ((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).ConnectedComponent,
          c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
      ((graftedHoleJumpExtTree k).degree (some (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩))) = 3 ∧
        ∀ w, (graftedHoleJumpExtTree k).Adj (some (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩))) w →
          (graftedHoleJumpExtTree k).degree w ≠ 1) ∧
      (¬∃ (u v : Option (GraftedHoleJumpVert k)) (p : (graftedHoleJumpExtTree k).Walk u v),
        p.IsPath ∧ ∀ w, (graftedHoleJumpExtTree k).degree w = 3 → w ∈ p.support) ∧
      ((graftedHoleJumpExtTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
        (graftedHoleJumpExtTree k).diam = 6 * k + 5)) := by
  sorry

/-- Corollary `cor:outside` (polymorphic `DecidableRel` form): `T_k` and `T_k'` escape all 10 prior antimagic tree classes. -/
theorem graftedHoleJump_outside_all_classes_all (k : ℕ) (hk : 1 ≤ k)
    [DecidableRel (graftedHoleJumpTree k).Adj] [DecidableRel (graftedHoleJumpExtTree k).Adj] :
    (¬ClassAtMostOneDeg2 (graftedHoleJumpTree k) ∧
      ¬ClassRootedMinTwoChildren (graftedHoleJumpTree k) ∧
      ¬ClassLiangWongZhu (graftedHoleJumpTree k) ∧
      ¬ClassEvenDegInducesPath (graftedHoleJumpTree k) ∧
      ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpTree k) ∧
      ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpTree k) ∧
      ¬ClassBranchOnOnePath (graftedHoleJumpTree k) ∧
      ¬ClassMoraTeyPendant (graftedHoleJumpTree k) ∧
      ¬ClassMuthukkumarRajendran (graftedHoleJumpTree k) ∧
      ¬ClassDiameterFourOrFive (graftedHoleJumpTree k) ∧
      ¬ClassCompleteMaryTree (graftedHoleJumpTree k)) ∧
    (¬ClassAtMostOneDeg2 (graftedHoleJumpExtTree k) ∧
      ¬ClassRootedMinTwoChildren (graftedHoleJumpExtTree k) ∧
      ¬ClassLiangWongZhu (graftedHoleJumpExtTree k) ∧
      ¬ClassEvenDegInducesPath (graftedHoleJumpExtTree k) ∧
      ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpExtTree k) ∧
      ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpExtTree k) ∧
      ¬ClassBranchOnOnePath (graftedHoleJumpExtTree k) ∧
      ¬ClassMoraTeyPendant (graftedHoleJumpExtTree k) ∧
      ¬ClassMuthukkumarRajendran (graftedHoleJumpExtTree k) ∧
      ¬ClassDiameterFourOrFive (graftedHoleJumpExtTree k) ∧
      ¬ClassCompleteMaryTree (graftedHoleJumpExtTree k)) := by
  sorry

/-- Proposition `prop:gapiff`: Hefetz degree gap `Γ(n, m) ≤ 0 ↔ n ≤ m` (`n ≥ 2`). -/
theorem hefetzDegreeGap_le_zero_iff {n m : ℕ} (hn : 2 ≤ n) :
    hefetzDegreeGap n m ≤ 0 ↔ n ≤ m := by
  sorry

/-- Proposition `prop:nobox`: positive degree gap rules out every box-bounded monomial of total degree `C(n, 2) + C(m, 2)`. -/
theorem no_box_monomial_of_degreeGap_pos {n m : ℕ} (hgap : 0 < hefetzDegreeGap n m)
    (d : Fin m →₀ ℕ) (hd : ∀ i : Fin m, d i ≤ m - 1) :
    Finsupp.degree d ≠ Nat.choose m 2 + Nat.choose n 2 := by
  sorry

/-- Corollary `cor:treegap`: every tree on `n ≥ 2` vertices has `Γ(n, n - 1) = n - 1 > 0`. -/
theorem hefetzDegreeGap_isTree {n : ℕ} (hn : 2 ≤ n) (T : SimpleGraph (Fin n))
    [Fintype T.edgeSet] (hT : T.IsTree) :
    hefetzDegreeGap n T.edgeFinset.card = (n : ℤ) - 1 ∧
      0 < hefetzDegreeGap n T.edgeFinset.card := by
  sorry

/-- Proposition `prop:cn`: for any finite simple graph `G` with equally many vertices and
edges (`e : Fin n ≃ G.edgeSet`, including disconnected graphs; connected unicyclic graphs
are a special case), a nonzero box coefficient `hefetzBoxCoeff n (vertexDiffPoly G e) ≠ 0`
implies `IsAntimagic G`. -/
theorem isAntimagic_of_hefetzBoxCoeff_ne_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (e : Fin n ≃ G.edgeSet)
    (hnonzero : hefetzBoxCoeff n (vertexDiffPoly G e) ≠ 0) :
    IsAntimagic G := by
  sorry

/-- Proposition `prop:aut`: any automorphism with `sgn(φ_V) · sgn(φ_E) = -1` forces vanishing box coefficient. -/
theorem hefetzBoxCoeff_eq_zero_of_signReversingAut {n : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin n ≃ G.edgeSet) (φ : G ≃g G)
    (hrev : (Equiv.Perm.sign φ.toEquiv : ℤ) *
      (Equiv.Perm.sign (e.trans ((Iso.edgeEquiv φ).trans e.symm)) : ℤ) = -1) :
    hefetzBoxCoeff n (vertexDiffPoly G e) = 0 := by
  sorry

/-- Corollary `cor:even`: every even cycle `C_{2k}` (`k ≥ 2`) has vanishing box coefficient. -/
theorem evenCycle_hefetzBoxCoeff_eq_zero (k : ℕ) (hk : 2 ≤ k)
    (e : Fin (2 * k) ≃ (cycleGraph (2 * k)).edgeSet) :
    hefetzBoxCoeff (2 * k) (vertexDiffPoly (cycleGraph (2 * k)) e) = 0 := by
  sorry

end HartsfieldAntimagic
