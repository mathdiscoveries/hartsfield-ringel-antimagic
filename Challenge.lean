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

Standalone, Mathlib-only specification of 25 headline theorems proved unconditionally in
pure-kernel Lean 4 + Mathlib in `HartsfieldAntimagic` (`Solution.lean`), covering all 3 of 3
main results, all 6 of 6 abstract claims, and 24 of 24 numbered paper statements.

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

theorem graftedGraph_symm {V1 V2 : Type*} (T1 : SimpleGraph V1) {r : ℕ}
    (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2) :
    ∀ x y : V1 ⊕ V2,
      ((∃ u v : V1, x = Sum.inl u ∧ y = Sum.inl v ∧ T1.Adj u v) ∨
      (∃ p : Fin r × Bool,
        (x = parent p.1 ∧ y = Sum.inr (child p)) ∨
        (y = parent p.1 ∧ x = Sum.inr (child p)))) →
      ((∃ u v : V1, y = Sum.inl u ∧ x = Sum.inl v ∧ T1.Adj u v) ∨
      (∃ p : Fin r × Bool,
        (y = parent p.1 ∧ x = Sum.inr (child p)) ∨
        (x = parent p.1 ∧ y = Sum.inr (child p)))) := by
  intro x y h
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨p, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact Or.inl ⟨v, u, rfl, rfl, (T1.adj_comm _ _).mp huv⟩
  · exact Or.inr ⟨p, Or.inr ⟨h1, h2⟩⟩
  · exact Or.inr ⟨p, Or.inl ⟨h1, h2⟩⟩

theorem graftedGraph_loopless {V1 V2 : Type*} (T1 : SimpleGraph V1) {r : ℕ}
    (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2)
    (hloop : ∀ (i : Fin r) (b : Bool), parent i ≠ Sum.inr (child (i, b))) :
    ∀ x : V1 ⊕ V2,
      ¬((∃ u v : V1, x = Sum.inl u ∧ x = Sum.inl v ∧ T1.Adj u v) ∨
      (∃ p : Fin r × Bool,
        (x = parent p.1 ∧ x = Sum.inr (child p)) ∨
        (x = parent p.1 ∧ x = Sum.inr (child p)))) := by
  intro x h
  rcases h with ⟨u, v, hx1, hx2, huv⟩ | ⟨p, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · cases hx1.symm.trans hx2; exact T1.loopless.irrefl u huv
  · exact hloop p.1 p.2 (h1.symm.trans h2)
  · exact hloop p.1 p.2 (h1.symm.trans h2)

def graftedGraph {V1 V2 : Type*} (T1 : SimpleGraph V1) {r : ℕ}
    (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2)
    (hloop : ∀ (i : Fin r) (b : Bool), parent i ≠ Sum.inr (child (i, b))) :
    SimpleGraph (V1 ⊕ V2) where
  Adj x y :=
    (∃ u v : V1, x = Sum.inl u ∧ y = Sum.inl v ∧ T1.Adj u v) ∨
    (∃ p : Fin r × Bool,
      (x = parent p.1 ∧ y = Sum.inr (child p)) ∨
      (y = parent p.1 ∧ x = Sum.inr (child p)))
  symm := ⟨graftedGraph_symm T1 parent child⟩
  loopless := ⟨graftedGraph_loopless T1 parent child hloop⟩

instance decidableRel_deleteEdges_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : DecidableRel (G.deleteEdges {e}).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ s(u, v) ≠ e)
    ⟨fun ⟨h1, h2⟩ => SimpleGraph.deleteEdges_adj.mpr ⟨h1, fun hm => h2 (Set.mem_singleton_iff.mp hm)⟩,
     fun h => let ⟨h1, h2⟩ := SimpleGraph.deleteEdges_adj.mp h
       ⟨h1, fun heq => h2 (Set.mem_singleton_iff.mpr heq)⟩⟩

theorem leafExtendGraph_symm {V : Type*} (G : SimpleGraph V) (v0 : V) :
    ∀ x y : Option V,
      Option.casesOn x
        (Option.casesOn y False (fun v => v = v0))
        (fun u => Option.casesOn y (u = v0) (fun v => G.Adj u v)) →
      Option.casesOn y
        (Option.casesOn x False (fun v => v = v0))
        (fun u => Option.casesOn x (u = v0) (fun v => G.Adj u v)) := by
  intro x y h; cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]

theorem leafExtendGraph_loopless {V : Type*} (G : SimpleGraph V) (v0 : V) :
    ∀ x : Option V,
      ¬Option.casesOn x
        (Option.casesOn x False (fun v => v = v0))
        (fun u => Option.casesOn x (u = v0) (fun v => G.Adj u v)) := by
  intro x h; cases x <;> simp_all

def leafExtendGraph {V : Type*} (G : SimpleGraph V) (v0 : V) : SimpleGraph (Option V) where
  Adj x y :=
    Option.casesOn x
      (Option.casesOn y False (fun v => v = v0))
      (fun u => Option.casesOn y (u = v0) (fun v => G.Adj u v))
  symm := ⟨leafExtendGraph_symm G v0⟩
  loopless := ⟨leafExtendGraph_loopless G v0⟩

instance instDecidableRelLeafExtendGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v0 : V) : DecidableRel (leafExtendGraph G v0).Adj :=
  fun x y =>
    Option.casesOn x
      (Option.casesOn y (isFalse id) (fun v => inferInstanceAs (Decidable (v = v0))))
      (fun u => Option.casesOn y
        (inferInstanceAs (Decidable (u = v0)))
        (fun v => inferInstanceAs (Decidable (G.Adj u v))))

theorem pathGraph_loopless (n : ℕ) : ∀ i : Fin n, ¬(i.1 + 1 = i.1 ∨ i.1 + 1 = i.1) := by
  intro i h; omega

def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨pathGraph_loopless n⟩

instance instDecidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1) ∧ i ≠ j
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩

instance instDecidableRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem starGraph_loopless (m : ℕ) :
    ∀ u : Fin (m + 1), ¬((u.1 = 0 ∧ u.1 ≠ 0) ∨ (u.1 = 0 ∧ u.1 ≠ 0)) := by
  intro u h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1

def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨starGraph_loopless m⟩

instance instDecidableRelStarGraph (m : ℕ) : DecidableRel (starGraph m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

abbrev SubdivStarVert (s : ℕ) := Option (Fin (2 * s + 1) × Bool)

theorem subdivStar_symm (s : ℕ) :
    ∀ x y : SubdivStarVert s,
      Option.casesOn x
        (Option.casesOn y False (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 True False))
        (fun p => Prod.casesOn p fun p1 p2 => Option.casesOn y
          (Bool.casesOn p2 True False)
          (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
            (Bool.casesOn q2 False (p1 = q1))
            (Bool.casesOn q2 (p1 = q1) False))) →
      Option.casesOn y
        (Option.casesOn x False (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 True False))
        (fun p => Prod.casesOn p fun p1 p2 => Option.casesOn x
          (Bool.casesOn p2 True False)
          (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
            (Bool.casesOn q2 False (p1 = q1))
            (Bool.casesOn q2 (p1 = q1) False))) := by
  intro x y h
  cases x with
  | none => cases y with | none => exact h | some p => rcases p with ⟨j, b⟩; cases b <;> exact h
  | some p =>
    rcases p with ⟨j₁, b₁⟩
    cases y with
    | none => cases b₁ <;> exact h
    | some q => rcases q with ⟨j₂, b₂⟩; cases b₁ <;> cases b₂ <;> simp_all

theorem subdivStar_loopless (s : ℕ) :
    ∀ x : SubdivStarVert s,
      ¬Option.casesOn x
        (Option.casesOn x False (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 True False))
        (fun p => Prod.casesOn p fun p1 p2 => Option.casesOn x
          (Bool.casesOn p2 True False)
          (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
            (Bool.casesOn q2 False (p1 = q1))
            (Bool.casesOn q2 (p1 = q1) False))) := by
  intro x h
  cases x with
  | none => exact h
  | some p => rcases p with ⟨j, b⟩; cases b <;> exact h

def subdivStar (s : ℕ) : SimpleGraph (SubdivStarVert s) where
  Adj x y :=
    Option.casesOn x
      (Option.casesOn y False (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 True False))
      (fun p => Prod.casesOn p fun p1 p2 => Option.casesOn y
        (Bool.casesOn p2 True False)
        (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
          (Bool.casesOn q2 False (p1 = q1))
          (Bool.casesOn q2 (p1 = q1) False)))
  symm := ⟨subdivStar_symm s⟩
  loopless := ⟨subdivStar_loopless s⟩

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

theorem holeJumpStar_symm (k : ℕ) :
    ∀ x y : HoleJumpVert k,
      Sum.casesOn x
        (fun i => Sum.casesOn y
          (fun j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
          (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (i.1 = 0) False))
        (fun p => Prod.casesOn p fun p1 p2 => Sum.casesOn y
          (fun j => Bool.casesOn p2 (j.1 = 0) False)
          (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
            (Bool.casesOn q2 False (p1 = q1))
            (Bool.casesOn q2 (p1 = q1) False))) →
      Sum.casesOn y
        (fun i => Sum.casesOn x
          (fun j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
          (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (i.1 = 0) False))
        (fun p => Prod.casesOn p fun p1 p2 => Sum.casesOn x
          (fun j => Bool.casesOn p2 (j.1 = 0) False)
          (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
            (Bool.casesOn q2 False (p1 = q1))
            (Bool.casesOn q2 (p1 = q1) False))) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact h.symm
    | inr q => rcases q with ⟨b, f⟩; cases f <;> exact h
  | inr p =>
    rcases p with ⟨b₁, f₁⟩
    cases y with
    | inl j => cases f₁ <;> exact h
    | inr q => rcases q with ⟨b₂, f₂⟩; cases f₁ <;> cases f₂ <;> simp_all

theorem holeJumpStar_loopless (k : ℕ) :
    ∀ x : HoleJumpVert k,
      ¬Sum.casesOn x
        (fun i => Sum.casesOn x
          (fun j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
          (fun q => Prod.casesOn q fun _ q2 => Bool.casesOn q2 (i.1 = 0) False))
        (fun p => Prod.casesOn p fun p1 p2 => Sum.casesOn x
          (fun j => Bool.casesOn p2 (j.1 = 0) False)
          (fun q => Prod.casesOn q fun q1 q2 => Bool.casesOn p2
            (Bool.casesOn q2 False (p1 = q1))
            (Bool.casesOn q2 (p1 = q1) False))) := by
  intro x h
  cases x with
  | inl i => omega
  | inr p => rcases p with ⟨b, f⟩; cases f <;> exact h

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
  symm := ⟨holeJumpStar_symm k⟩
  loopless := ⟨holeJumpStar_loopless k⟩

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

def graftedHoleJumpParent (k : ℕ) (i : Fin 5) : HoleJumpVert k ⊕ (Fin 5 × Bool) :=
  if i.1 = 0 then Sum.inl (Sum.inl ⟨6 * k, Nat.lt_succ_self (6 * k)⟩)
  else if i.1 = 1 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, false)
  else if i.1 = 2 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, true)
  else if i.1 = 3 then Sum.inl (Sum.inr (⟨0, Nat.zero_lt_succ 1⟩, true))
  else Sum.inl (Sum.inr (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, true))

theorem graftedHoleJumpParent_loopless (k : ℕ) (i : Fin 5) (b : Bool) :
    graftedHoleJumpParent k i ≠ Sum.inr (Equiv.refl _ (i, b)) := by
  fin_cases i <;> cases b <;> simp [graftedHoleJumpParent]

def graftedHoleJumpTree (k : ℕ) : SimpleGraph (HoleJumpVert k ⊕ (Fin 5 × Bool)) :=
  graftedGraph (holeJumpStar k) (graftedHoleJumpParent k) (Equiv.refl _)
    (graftedHoleJumpParent_loopless k)

abbrev GraftedHoleJumpVert (k : ℕ) := HoleJumpVert k ⊕ (Fin 5 × Bool)

instance instDecidableRelGraftedHoleJumpTree (k : ℕ) :
    DecidableRel (graftedHoleJumpTree k).Adj :=
  fun x y =>
    letI : Decidable (∃ u v : HoleJumpVert k, x = Sum.inl u ∧ y = Sum.inl v ∧
        (holeJumpStar k).Adj u v) :=
      Sum.casesOn x
        (fun u => Sum.casesOn y
          (fun v => decidable_of_iff ((holeJumpStar k).Adj u v)
            ⟨fun h => ⟨u, v, rfl, rfl, h⟩,
             fun ⟨_, _, hu, hv, h⟩ => Sum.inl.inj hu ▸ Sum.inl.inj hv ▸ h⟩)
          (fun _ => isFalse (fun ⟨_, _, _, h, _⟩ => nomatch h)))
        (fun _ => isFalse (fun ⟨_, _, h, _, _⟩ => nomatch h))
    inferInstanceAs (Decidable (_ ∨ _))

theorem zero_lt_six_k_add_one (k : ℕ) : 3 * k < 6 * k + 1 := by omega

def graftedHoleJumpZeroVertex (k : ℕ) : GraftedHoleJumpVert k :=
  Sum.inl (Sum.inl ⟨3 * k, zero_lt_six_k_add_one k⟩)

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

theorem twoCopiesJoined_symm {W : Type*} (H : SimpleGraph W) (w0 : W) :
    ∀ x y : W ⊕ W,
      Sum.casesOn x
        (fun u => Sum.casesOn y (fun v => H.Adj u v) (fun v => u = w0 ∧ v = w0))
        (fun u => Sum.casesOn y (fun v => u = w0 ∧ v = w0) (fun v => H.Adj u v)) →
      Sum.casesOn y
        (fun u => Sum.casesOn x (fun v => H.Adj u v) (fun v => u = w0 ∧ v = w0))
        (fun u => Sum.casesOn x (fun v => u = w0 ∧ v = w0) (fun v => H.Adj u v)) := by
  intro x y h; cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]

theorem twoCopiesJoined_loopless {W : Type*} (H : SimpleGraph W) (w0 : W) :
    ∀ x : W ⊕ W,
      ¬Sum.casesOn x
        (fun u => Sum.casesOn x (fun v => H.Adj u v) (fun v => u = w0 ∧ v = w0))
        (fun u => Sum.casesOn x (fun v => u = w0 ∧ v = w0) (fun v => H.Adj u v)) := by
  intro x h; cases x <;> exact H.loopless.irrefl _ h

def twoCopiesJoined {W : Type*} (H : SimpleGraph W) (w0 : W) : SimpleGraph (W ⊕ W) where
  Adj x y :=
    Sum.casesOn x
      (fun u => Sum.casesOn y (fun v => H.Adj u v) (fun v => u = w0 ∧ v = w0))
      (fun u => Sum.casesOn y (fun v => u = w0 ∧ v = w0) (fun v => H.Adj u v))
  symm := ⟨twoCopiesJoined_symm H w0⟩
  loopless := ⟨twoCopiesJoined_loopless H w0⟩

instance instDecidableRelTwoCopiesJoined {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w0 : W) : DecidableRel (twoCopiesJoined H w0).Adj :=
  fun x y =>
    Sum.casesOn x
      (fun u => Sum.casesOn y
        (fun v => inferInstanceAs (Decidable (H.Adj u v)))
        (fun v => inferInstanceAs (Decidable (u = w0 ∧ v = w0))))
      (fun u => Sum.casesOn y
        (fun v => inferInstanceAs (Decidable (u = w0 ∧ v = w0)))
        (fun v => inferInstanceAs (Decidable (H.Adj u v))))

def ClassMuthukkumarRajendran (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
    (w0 : W), (∀ w : W, H.degree w ≤ H.degree w0) ∧ Nonempty (G ≃g twoCopiesJoined H w0)

def ClassDiameterFourOrFive (G : SimpleGraph V) : Prop :=
  G.diam = 4 ∨ G.diam = 5

def ClassCompleteMaryTree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, G.degree v ≤ 2) ∨ (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1

end PriorClassExclusion

/-! ## 25 Compared Headline Theorems -/

section
variable {V : Type*}

/-- **Main Result 1 (`thm:deletion`):** Regular-graph deletion identity `A(G) = ∑_e A(G - e)`. -/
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

/-- Corollary `cor:leaf`: even-order zero-modulus leaf extension. -/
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

/-- Proposition `prop:zero` (part 2): `T_k'` (leaf at `x_{3k}`) is an antimagic tree of order `6k + 16`. -/
theorem graftedHoleJumpExtTree_isAntimagic (k : ℕ) (hk : 1 ≤ k)
    [Fintype (graftedHoleJumpTree k).edgeSet]
    [Fintype (graftedHoleJumpExtTree k).edgeSet] :
    (graftedHoleJumpExtTree k).IsTree ∧
      Fintype.card (Option (GraftedHoleJumpVert k)) = 6 * k + 16 ∧
      IsAntimagic (graftedHoleJumpExtTree k) := by
  sorry

/-- Proposition `prop:outside` (polymorphic `DecidableRel` form): structural invariants of `T_k` and `T_k'`. -/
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

/-- Proposition `prop:nobox`: positive degree gap rules out every box-bounded monomial. -/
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

/-- Proposition `prop:cn`: nonzero unicyclic box coefficient implies antimagic. -/
theorem isAntimagic_of_hefetzBoxCoeff_ne_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (e : Fin n ≃ G.edgeSet)
    (hnonzero : hefetzBoxCoeff n (vertexDiffPoly G e) ≠ 0) :
    IsAntimagic G := by
  sorry

/-- Corollary `cor:even`: every even cycle `C_{2k}` (`k ≥ 2`) has vanishing box coefficient. -/
theorem evenCycle_hefetzBoxCoeff_eq_zero (k : ℕ) (hk : 2 ≤ k)
    (e : Fin (2 * k) ≃ (cycleGraph (2 * k)).edgeSet) :
    hefetzBoxCoeff (2 * k) (vertexDiffPoly (cycleGraph (2 * k)) e) = 0 := by
  sorry

end HartsfieldAntimagic
