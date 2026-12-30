/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# BSA Modular Shell Lifting, STEP II Zero-Sum Grafting, and Infinite BSA Core Families

Pure-kernel Lean 4 formalization of Prong 1 (`m1-report.md` §1):

- **Theorem 1.2 (`bsa_modular_shell_lifting`):** Unconditional Modular Shell Lifting and
  STEP II zero-sum $\bmod(m + 1)$ even-children pair grafting (motivated by the STEP II forest
  decomposition and complementary sibling-pair labeling of Kaplan–Lev–Roditty 2009,
  Liang–Wong–Zhu 2014, and Lozano–Mora–Seara–Tey 2022). Every BSA core `T₁` (`2q` edges)
  extended by any `IsEvenChildrenGrafting` (`2r` edges, forbidding self-loops and reverse
  parent-child edges without requiring acyclicity) is both $\mathbb{Z}_{m+1}$-antimagic
  and Hartsfield–Ringel antimagic (`m = 2q + 2r`); tree/forest structure requires an additional
  depth or acyclicity hypothesis (`IsEvenChildrenGrafting.isTree_of_depth`) and is proved
  here for `T_k` and in `FamilyStructure.lean` for `T_k'`, for `k ≥ 1`.
- **Corollary 1.3 (`even_order_zero_mod_leaf_extension`):** Classical even-order
  $0 \bmod (m + 1)$ leaf extension (LWZ 2014, proof of Theorem 3, correcting KLR 2009).
- **Proposition 1.4 (`path_isBSALabeling`, `path_isBSACore`):** Classical alternating
  two-pointer BSA core family $P_{2t+1}$ for all $t \ge 1$ (Rosa 1967 / LWZ 2014 / LMST 2022).
- **Theorem 1.5 (`subdivStar_isBSALabeling`, `subdivStar_isBSACore`):** Arbitrarily wide
  1-subdivided star BSA core family $S(2^{2s+1})$ for all $s \ge 1$.
- **Theorem 1.6 (`holeJumpStar_isBSALabeling`, `holeJumpStar_isBSACore`):** For $k \ge 1$,
  $S(6k,2,2)$ is a BSA core. `graftedHoleJump_odd_and_even_antimagic` proves that the grafted
  tree $T_k$ of order $6k+15$ is antimagic and has an antimagic one-leaf extension of order
  $6k+16$. `FamilyStructure.lean` proves this for the specific extension $T_k'$ at $x_{3k}$.
-/

@[expose] public section

open Finset

namespace HartsfieldAntimagic

/-! ## Section 1: Theorem 1.2 — BSA Modular Shell Lifting & STEP II Zero-Sum Grafting -/

section ModularShellLifting

variable {V1 V2 : Type*}

/-- Structural witness that `T : SimpleGraph (V1 ⊕ V2)` is obtained from a core graph
`T1 : SimpleGraph V1` by a broader even-children pair grafting adding `2r` edges partitioned
into `r` sibling pairs `{f_i^+, f_i^-}` (`i : Fin r`) sharing parent `parent i` and pointing
bijectively to the `2r` non-core vertices `V2` via `child : Fin r × Bool ≃ V2`, forbidding
self-loops and 2-cycles (reverse edges). Longer directed parent cycles are not excluded by
this predicate alone; forest or tree structure requires an additional depth or acyclicity
condition (see `IsEvenChildrenGrafting.isTree_of_depth`), while antimagicness holds at this
broader generality and tree structure for `T_k`, `T_k'` is proved separately. -/
structure IsEvenChildrenGrafting (T1 : SimpleGraph V1) (T : SimpleGraph (V1 ⊕ V2)) (r : ℕ)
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

/-- A graph obtained by grafting sibling pairs onto `T1` via `parent` and `child`. -/
def graftedGraph (T1 : SimpleGraph V1) {r : ℕ}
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

/-- `graftedGraph` satisfies `IsEvenChildrenGrafting` whenever `parent` is depth-decreasing
(no 2-cycle between grafted vertices). -/
theorem graftedGraph_isEvenChildrenGrafting (T1 : SimpleGraph V1) {r : ℕ}
    (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2)
    (hloop : ∀ (i : Fin r) (b : Bool), parent i ≠ Sum.inr (child (i, b)))
    (hnorev : ∀ p₁ p₂ : Fin r × Bool,
      ¬(parent p₁.1 = Sum.inr (child p₂) ∧ parent p₂.1 = Sum.inr (child p₁))) :
    IsEvenChildrenGrafting T1 (graftedGraph T1 parent child hloop) r parent child where
  loopless_graft := hloop
  no_reverse_edge := hnorev
  adj_iff := fun _ _ => Iff.rfl

/-- Canonical edge-set decomposition `T1.edgeSet ⊕ (Fin r × Bool) ≃ T.edgeSet` for an
even-children grafting `T` of `T1`. -/
noncomputable def IsEvenChildrenGrafting.edgeEquiv {T1 : SimpleGraph V1}
    {T : SimpleGraph (V1 ⊕ V2)} {r : ℕ} {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child) :
    T1.edgeSet ⊕ (Fin r × Bool) ≃ T.edgeSet :=
  Equiv.ofBijective
    (fun
      | Sum.inl e => ⟨Sym2.map Sum.inl e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            exact T.mem_edgeSet.mpr ((hg.adj_iff _ _).mpr
              (Or.inl ⟨u, v, rfl, rfl, T1.mem_edgeSet.mp he⟩))⟩
      | Sum.inr p => ⟨s(parent p.1, Sum.inr (child p)),
          T.mem_edgeSet.mpr ((hg.adj_iff _ _).mpr
            (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩))⟩)
    (by
      constructor
      · intro a b hab
        cases a with
        | inl e₁ =>
          cases b with
          | inl e₂ =>
            have hval : Sym2.map Sum.inl e₁.1 = Sym2.map Sum.inl e₂.1 :=
              congrArg Subtype.val hab
            congr 1
            apply Subtype.ext
            exact Sym2.map.injective Sum.inl_injective hval
          | inr p₂ =>
            exfalso
            have hval : Sym2.map Sum.inl e₁.1 = s(parent p₂.1, Sum.inr (child p₂)) :=
              congrArg Subtype.val hab
            have hmem : Sum.inr (child p₂) ∈ Sym2.map Sum.inl e₁.1 := by
              rw [hval]
              exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_map.mp hmem with ⟨_, _, hcontra⟩
            cases hcontra
        | inr p₁ =>
          cases b with
          | inl e₂ =>
            exfalso
            have hval : s(parent p₁.1, Sum.inr (child p₁)) = Sym2.map Sum.inl e₂.1 :=
              congrArg Subtype.val hab
            have hmem : Sum.inr (child p₁) ∈ Sym2.map Sum.inl e₂.1 := by
              rw [← hval]
              exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_map.mp hmem with ⟨_, _, hcontra⟩
            cases hcontra
          | inr p₂ =>
            have hval : s(parent p₁.1, Sum.inr (child p₁)) =
                s(parent p₂.1, Sum.inr (child p₂)) := congrArg Subtype.val hab
            congr 1
            rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact child.injective (Sum.inr.inj h2)
            · exfalso
              exact hg.no_reverse_edge p₁ p₂ ⟨h1, h2.symm⟩
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : T.Adj x y := T.mem_edgeSet.mp he
          rcases (hg.adj_iff x y).mp hadj with
            ⟨u, v, rfl, rfl, huv⟩ | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨Sum.inl ⟨s(u, v), T1.mem_edgeSet.mpr huv⟩, Subtype.ext rfl⟩
          · exact ⟨Sum.inr p, Subtype.ext rfl⟩
          · exact ⟨Sum.inr p, Subtype.ext (Sym2.eq_swap)⟩)

/-- An even-children grafting of `T1` (`2q` edges) with `r` sibling pairs has `2q + 2r` edges. -/
theorem IsEvenChildrenGrafting.card_edgeFinset {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {T : SimpleGraph (V1 ⊕ V2)} [Fintype T.edgeSet] {r : ℕ}
    {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child) :
    T.edgeFinset.card = T1.edgeFinset.card + 2 * r := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card,
    ← Fintype.card_congr hg.edgeEquiv, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

variable [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2]

omit [DecidableEq V1] [DecidableEq V2] in
/-- If `T1` is a tree and every grafted edge strictly increases a vertex depth function
(with `depth = 0` on the core), then the grafted graph `T` is also a tree. -/
theorem IsEvenChildrenGrafting.isTree_of_depth {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {T : SimpleGraph (V1 ⊕ V2)} [Fintype T.edgeSet] {r : ℕ}
    {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    (hT1 : T1.IsTree) (depth : V1 ⊕ V2 → ℕ)
    (hdepth : ∀ (i : Fin r) (b : Bool), depth (parent i) < depth (Sum.inr (child (i, b)))) :
    T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hcardV2 : Fintype.card V2 = 2 * r := by
    rw [← Fintype.card_congr child, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hT1_card : T1.edgeFinset.card + 1 = Fintype.card V1 := hT1.card_edgeFinset
  have hcard_eq : Nat.card T.edgeSet + 1 = Nat.card (V1 ⊕ V2) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      hg.card_edgeFinset, Fintype.card_sum, hcardV2]
    omega
  refine ⟨?_, hcard_eq⟩
  have hne1 : Nonempty V1 := hT1.connected.nonempty
  obtain ⟨v0⟩ := hne1
  have hreach_inl : ∀ v : V1, T.Reachable (Sum.inl v0) (Sum.inl v) := by
    intro v
    have h1 : T1.Reachable v0 v := hT1.connected v0 v
    rcases h1 with ⟨w⟩
    refine ⟨w.map ⟨Sum.inl, fun {a b} hab => (hg.adj_iff _ _).mpr (Or.inl ⟨a, b, rfl, rfl, hab⟩)⟩⟩
  have hreach : ∀ x : V1 ⊕ V2, T.Reachable (Sum.inl v0) x := by
    intro x
    induction hn : depth x using Nat.strong_induction_on generalizing x with
    | h d ih =>
      cases x with
      | inl v => exact hreach_inl v
      | inr u =>
        let p := child.symm u
        have hlt : depth (parent p.1) < d := by
          rw [← hn]
          have h := hdepth p.1 p.2
          simpa [p] using h
        have hpar : T.Reachable (Sum.inl v0) (parent p.1) := ih _ hlt (parent p.1) rfl
        have hadj : T.Adj (parent p.1) (Sum.inr u) := by
          rw [hg.adj_iff]
          refine Or.inr ⟨p, Or.inl ⟨rfl, ?_⟩⟩
          simp [p]
        exact hpar.trans hadj.reachable
  have : Nonempty (V1 ⊕ V2) := ⟨Sum.inl v0⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

/-- The explicit modular shell-lifting edge labeling `φ : E(T) → {1, ..., m}` of Theorem 1.2
(`m = 2q + 2r`, `M = m + 1 = 2q + 2r + 1`). -/
noncomputable def bsaShellLiftLabeling {T1 : SimpleGraph V1} {T : SimpleGraph (V1 ⊕ V2)}
    {q r : ℕ} {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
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

omit [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2] in
/-- Evaluation of `bsaShellLiftLabeling` on the canonical edge decomposition `hg.edgeEquiv`. -/
theorem bsaShellLiftLabeling_apply_edgeEquiv {T1 : SimpleGraph V1}
    {T : SimpleGraph (V1 ⊕ V2)} {q r : ℕ}
    {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    (ψ : SignedEdgeLabeling T1) (x : T1.edgeSet ⊕ (Fin r × Bool)) :
    bsaShellLiftLabeling (q := q) hg ψ (hg.edgeEquiv x) =
      let M : ℕ := 2 * q + 2 * r + 1
      match x with
      | Sum.inl e1 =>
          if 0 < ψ e1 then (ψ e1).toNat else ((M : ℤ) + ψ e1).toNat
      | Sum.inr (i, false) => q + (i.1 + 1)
      | Sum.inr (i, true) => M - q - (i.1 + 1) := by
  cases x with
  | inl e1 =>
    rcases e1 with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : T1.Adj u v := T1.mem_edgeSet.mp hs
      simp [bsaShellLiftLabeling, IsEvenChildrenGrafting.edgeEquiv, huv]
  | inr p =>
    rcases p with ⟨i, b⟩
    cases hp : parent i with
    | inl u =>
      cases b <;>
        simp [bsaShellLiftLabeling, IsEvenChildrenGrafting.edgeEquiv, hp]
    | inr u =>
      cases b <;>
        simp [bsaShellLiftLabeling, IsEvenChildrenGrafting.edgeEquiv, hp]

/-- Theorem 1.2 (BSA Modular Shell Lifting & Classical STEP II Zero-Sum Grafting;
pairing modulo $m+1$ adapted from Kaplan–Lev–Roditty 2009, Liang–Wong–Zhu 2014, and
Lozano–Mora–Seara–Tey 2022, whose Step II uses $m+2$).

For ANY BSA core tree `T1` (`2q` edges, `IsBSALabeling T1 q ψ`) and ANY even-children
grafted forest `T2` (`2r` edges, `r ≥ 0`) attached to `T1`, the explicit shell-lifting map
`φ = bsaShellLiftLabeling hg ψ` is a $\mathbb{Z}_{m+1}$-antimagic labeling (`m = 2q + 2r`),
and in particular a Hartsfield–Ringel antimagic labeling of `T`. -/
theorem bsa_modular_shell_lifting {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {T : SimpleGraph (V1 ⊕ V2)} [Fintype T.edgeSet]
    {q r : ℕ} {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    {ψ : SignedEdgeLabeling T1} (hψ : IsBSALabeling T1 q ψ) :
    IsModAntimagicLabeling T (bsaShellLiftLabeling (q := q) hg ψ) := by
  set φ := bsaShellLiftLabeling (q := q) hg ψ
  set m : ℕ := 2 * q + 2 * r
  set M : ℕ := m + 1
  have hm_card : T.edgeFinset.card = m := by
    rw [hg.card_edgeFinset, hψ.card_edges]
  have hcardV2 : Fintype.card V2 = 2 * r := by
    rw [← Fintype.card_congr child, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hcardV : Fintype.card (V1 ⊕ V2) = M := by
    rw [Fintype.card_sum, hψ.card_verts, hcardV2]
    omega
  have hψ_bounds : ∀ e1 : T1.edgeSet, -(q : ℤ) ≤ ψ e1 ∧ ψ e1 ≤ (q : ℤ) ∧ ψ e1 ≠ 0 :=
    fun e1 => mem_signedShell.mp (hψ.edge_bij.1 (Set.mem_univ e1))
  have hψ_inj : Function.Injective ψ :=
    fun a b hab => hψ.edge_bij.2.1 (Set.mem_univ a) (Set.mem_univ b) hab
  have hφ_core_val : ∀ e1 : T1.edgeSet,
      φ (hg.edgeEquiv (Sum.inl e1)) =
        if 0 < ψ e1 then (ψ e1).toNat else ((M : ℤ) + ψ e1).toNat := fun e1 =>
    bsaShellLiftLabeling_apply_edgeEquiv (q := q) hg ψ (Sum.inl e1)
  have hφ_graft_false : ∀ i : Fin r,
      φ (hg.edgeEquiv (Sum.inr (i, false))) = q + (i.1 + 1) := fun i =>
    bsaShellLiftLabeling_apply_edgeEquiv (q := q) hg ψ (Sum.inr (i, false))
  have hφ_graft_true : ∀ i : Fin r,
      φ (hg.edgeEquiv (Sum.inr (i, true))) = M - q - (i.1 + 1) := fun i =>
    bsaShellLiftLabeling_apply_edgeEquiv (q := q) hg ψ (Sum.inr (i, true))
  -- Step 1: φ is a bijection onto {1, ..., m}
  have hbij_edge : IsBijectiveEdgeLabeling T φ := by
    rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective, hm_card]
    constructor
    · intro e
      rw [Finset.mem_Icc]
      rcases h : hg.edgeEquiv.symm e with e1 | ⟨i, b⟩
      · have he : e = hg.edgeEquiv (Sum.inl e1) := (Equiv.symm_apply_eq _).mp h
        rw [he, hφ_core_val]
        have hb := hψ_bounds e1
        split_ifs <;> omega
      · have he : e = hg.edgeEquiv (Sum.inr (i, b)) := (Equiv.symm_apply_eq _).mp h
        cases b
        · rw [he, hφ_graft_false]
          have hi := i.2
          omega
        · rw [he, hφ_graft_true]
          have hi := i.2
          omega
    · intro e₁ e₂ heq
      apply hg.edgeEquiv.symm.injective
      rcases h₁ : hg.edgeEquiv.symm e₁ with a | ⟨i, b₁⟩ <;>
      rcases h₂ : hg.edgeEquiv.symm e₂ with c | ⟨j, b₂⟩
      · have he₁ : e₁ = hg.edgeEquiv (Sum.inl a) := (Equiv.symm_apply_eq _).mp h₁
        have he₂ : e₂ = hg.edgeEquiv (Sum.inl c) := (Equiv.symm_apply_eq _).mp h₂
        rw [he₁, he₂, hφ_core_val, hφ_core_val] at heq
        have ha := hψ_bounds a
        have hc := hψ_bounds c
        have hψeq : ψ a = ψ c := by
          split_ifs at heq <;> omega
        exact congrArg Sum.inl (hψ_inj hψeq)
      · exfalso
        have he₁ : e₁ = hg.edgeEquiv (Sum.inl a) := (Equiv.symm_apply_eq _).mp h₁
        have he₂ : e₂ = hg.edgeEquiv (Sum.inr (j, b₂)) := (Equiv.symm_apply_eq _).mp h₂
        have ha := hψ_bounds a
        have hj := j.2
        cases b₂
        · rw [he₁, he₂, hφ_core_val, hφ_graft_false] at heq
          split_ifs at heq <;> omega
        · rw [he₁, he₂, hφ_core_val, hφ_graft_true] at heq
          split_ifs at heq <;> omega
      · exfalso
        have he₁ : e₁ = hg.edgeEquiv (Sum.inr (i, b₁)) := (Equiv.symm_apply_eq _).mp h₁
        have he₂ : e₂ = hg.edgeEquiv (Sum.inl c) := (Equiv.symm_apply_eq _).mp h₂
        have hc := hψ_bounds c
        have hi := i.2
        cases b₁
        · rw [he₁, he₂, hφ_graft_false, hφ_core_val] at heq
          split_ifs at heq <;> omega
        · rw [he₁, he₂, hφ_graft_true, hφ_core_val] at heq
          split_ifs at heq <;> omega
      · have he₁ : e₁ = hg.edgeEquiv (Sum.inr (i, b₁)) := (Equiv.symm_apply_eq _).mp h₁
        have he₂ : e₂ = hg.edgeEquiv (Sum.inr (j, b₂)) := (Equiv.symm_apply_eq _).mp h₂
        have hi := i.2
        have hj := j.2
        cases b₁ <;> cases b₂
        · rw [he₁, he₂, hφ_graft_false, hφ_graft_false] at heq
          have hij : i = j := Fin.ext (by omega)
          rw [hij]
        · exfalso
          rw [he₁, he₂, hφ_graft_false, hφ_graft_true] at heq
          omega
        · exfalso
          rw [he₁, he₂, hφ_graft_true, hφ_graft_false] at heq
          omega
        · rw [he₁, he₂, hφ_graft_true, hφ_graft_true] at heq
          have hij : i = j := Fin.ext (by omega)
          rw [hij]
  -- Helper: sibling pairs sum to M ≡ 0 (mod M)
  have hsib_mod : ∀ i : Fin r,
      ((φ (hg.edgeEquiv (Sum.inr (i, false))) + φ (hg.edgeEquiv (Sum.inr (i, true))) : ℕ) :
        ZMod M) = 0 := by
    intro i
    rw [hφ_graft_false, hφ_graft_true]
    have hi := i.2
    have hsum : q + (i.1 + 1) + (M - q - (i.1 + 1)) = M := by omega
    rw [hsum, ZMod.natCast_self]
  -- Helper: core edge φ(e1) ≡ ψ(e1) (mod M)
  have hcore_mod : ∀ e1 : T1.edgeSet,
      ((φ (hg.edgeEquiv (Sum.inl e1)) : ℕ) : ZMod M) = (ψ e1 : ZMod M) := by
    intro e1
    rw [hφ_core_val]
    have hb := hψ_bounds e1
    split_ifs with hpos
    · have hcast : ((ψ e1).toNat : ℤ) = ψ e1 := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, hcast]
    · have hcast : (((M : ℤ) + ψ e1).toNat : ℤ) = (M : ℤ) + ψ e1 :=
        Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, hcast]
      simp
  -- Step 2: vertex sums modulo M on core vertices V1
  have hsum_core : ∀ v : V1,
      ((vertexSum T φ (Sum.inl v) : ℕ) : ZMod M) = (signedVertexSum T1 ψ v : ZMod M) := by
    intro v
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
  -- Step 3: vertex sums modulo M on grafted vertices V2
  have hsum_graft : ∀ u : V2,
      ((vertexSum T φ (Sum.inr u) : ℕ) : ZMod M) =
        ((φ (hg.edgeEquiv (Sum.inr (child.symm u))) : ℕ) : ZMod M) := by
    intro u
    let p0 := child.symm u
    have hsplit : vertexSum T φ (Sum.inr u) =
        φ (hg.edgeEquiv (Sum.inr p0)) +
        ∑ i : Fin r, ∑ b : Bool,
          if Sum.inr u = parent i then φ (hg.edgeEquiv (Sum.inr (i, b))) else 0 := by
      unfold vertexSum
      rw [Fintype.sum_equiv hg.edgeEquiv.symm _ (fun x =>
        if Sum.inr u ∈ ((hg.edgeEquiv x : T.edgeSet) : Sym2 (V1 ⊕ V2)) then
          φ (hg.edgeEquiv x) else 0) (fun e => by simp)]
      rw [Fintype.sum_sum_type]
      have hcore0 : (∑ e1 : T1.edgeSet,
          if Sum.inr u ∈ ((hg.edgeEquiv (Sum.inl e1) : T.edgeSet) : Sym2 (V1 ⊕ V2)) then
            φ (hg.edgeEquiv (Sum.inl e1)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e1 _ => ?_
        have hnot : Sum.inr u ∉ ((hg.edgeEquiv (Sum.inl e1) : T.edgeSet) : Sym2 (V1 ⊕ V2)) := by
          rcases e1 with ⟨e1, he1⟩
          induction e1 using Sym2.ind with
          | _ a b => simp [IsEvenChildrenGrafting.edgeEquiv]
        simp [hnot]
      rw [hcore0, zero_add]
      have hterm : ∀ p : Fin r × Bool,
          (if Sum.inr u ∈ ((hg.edgeEquiv (Sum.inr p) : T.edgeSet) : Sym2 (V1 ⊕ V2)) then
            φ (hg.edgeEquiv (Sum.inr p)) else 0) =
          (if p = p0 then φ (hg.edgeEquiv (Sum.inr p)) else 0) +
          (if Sum.inr u = parent p.1 then φ (hg.edgeEquiv (Sum.inr p)) else 0) := by
        intro p
        have hmem : Sum.inr u ∈ ((hg.edgeEquiv (Sum.inr p) : T.edgeSet) : Sym2 (V1 ⊕ V2)) ↔
            Sum.inr u = parent p.1 ∨ p = p0 := by
          simp only [IsEvenChildrenGrafting.edgeEquiv, Equiv.ofBijective_apply, Sym2.mem_iff,
            Sum.inr.injEq, p0]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · right; exact (Equiv.symm_apply_eq child).mpr h |>.symm
          · rintro (h | rfl)
            · exact Or.inl h
            · right; simp
        have hdisj : ¬(p = p0 ∧ Sum.inr u = parent p.1) := by
          rintro ⟨rfl, hpar⟩
          have hloop := hg.loopless_graft p0.1 p0.2
          apply hloop
          rw [← hpar]
          simp [p0]
        by_cases h1 : p = p0
        · have h2 : Sum.inr u ≠ parent p.1 := fun hc => hdisj ⟨h1, hc⟩
          have hm : Sum.inr u ∈ ((hg.edgeEquiv (Sum.inr p) : T.edgeSet) : Sym2 (V1 ⊕ V2)) :=
            hmem.mpr (Or.inr h1)
          rw [ite_eq_left hm, ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : Sum.inr u = parent p.1
          · have hm : Sum.inr u ∈ ((hg.edgeEquiv (Sum.inr p) : T.edgeSet) : Sym2 (V1 ⊕ V2)) :=
              hmem.mpr (Or.inl h2)
            rw [ite_eq_left hm, ite_eq_right h1, ite_eq_left h2, zero_add]
          · have hm : Sum.inr u ∉ ((hg.edgeEquiv (Sum.inr p) : T.edgeSet) : Sym2 (V1 ⊕ V2)) := by
              rw [hmem]; tauto
            rw [ite_eq_right hm, ite_eq_right h1, ite_eq_right h2, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Fintype.sum_prod_type]
    rw [hsplit, Nat.cast_add, Nat.cast_sum]
    have hzero : (∑ i : Fin r, ((∑ b : Bool,
        if Sum.inr u = parent i then φ (hg.edgeEquiv (Sum.inr (i, b))) else 0 : ℕ) : ZMod M)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Fintype.sum_bool]
      split_ifs
      · rw [add_comm]
        exact hsib_mod i
      · simp
    rw [hzero, add_zero]
  -- Step 4: vertex sums mod M are bijective onto ZMod M
  refine ⟨hbij_edge, ?_⟩
  have hM_eq : T.edgeFinset.card + 1 = M := by omega
  rw [hM_eq]
  have : NeZero M := ⟨by omega⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · -- Injectivity mod M
    intro x y hxy
    dsimp only at hxy
    have hcore_range : ∀ v : V1,
        -(q : ℤ) ≤ signedVertexSum T1 ψ v ∧ signedVertexSum T1 ψ v ≤ (q : ℤ) :=
      fun v => mem_signedInterval.mp (hψ.sum_bij.1 (Set.mem_univ v))
    have hgraft_range : ∀ p : Fin r × Bool,
        q + 1 ≤ φ (hg.edgeEquiv (Sum.inr p)) ∧ φ (hg.edgeEquiv (Sum.inr p)) ≤ M - q - 1 := by
      rintro ⟨i, b⟩
      have hi := i.2
      cases b
      · rw [hφ_graft_false]; omega
      · rw [hφ_graft_true]; omega
    cases x with
    | inl v₁ =>
      cases y with
      | inl v₂ =>
        rw [hsum_core, hsum_core] at hxy
        have h1 := hcore_range v₁
        have h2 := hcore_range v₂
        have hdvd : (M : ℤ) ∣ signedVertexSum T1 ψ v₁ - signedVertexSum T1 ψ v₂ := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hxy, sub_self]
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          have habs : -(2 * (q : ℤ)) ≤ (M : ℤ) * k ∧ (M : ℤ) * k ≤ 2 * (q : ℤ) := by omega
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have : (M : ℤ) * k ≤ -(M : ℤ) := by nlinarith
            omega
          · have : (M : ℤ) ≤ (M : ℤ) * k := by nlinarith
            omega
        have hseq : signedVertexSum T1 ψ v₁ = signedVertexSum T1 ψ v₂ := by
          rw [hk0, mul_zero] at hk
          omega
        exact congrArg Sum.inl (hψ.sum_bij.2.1 (Set.mem_univ v₁) (Set.mem_univ v₂) hseq)
      | inr u₂ =>
        exfalso
        rw [hsum_core, hsum_graft] at hxy
        have h1 := hcore_range v₁
        have h2 := hgraft_range (child.symm u₂)
        have hdvd : (M : ℤ) ∣ signedVertexSum T1 ψ v₁ - (φ (hg.edgeEquiv (Sum.inr (child.symm u₂))) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hxy, sub_self]
        rcases hdvd with ⟨k, hk⟩
        have hbounds : -(M : ℤ) + 1 ≤ (M : ℤ) * k ∧ (M : ℤ) * k ≤ -1 := by omega
        have hk_neg : k < 0 := by nlinarith
        have hk_gt : -1 < k := by nlinarith
        omega
    | inr u₁ =>
      cases y with
      | inl v₂ =>
        exfalso
        rw [hsum_graft, hsum_core] at hxy
        have h2 := hcore_range v₂
        have h1 := hgraft_range (child.symm u₁)
        have hdvd : (M : ℤ) ∣ signedVertexSum T1 ψ v₂ - (φ (hg.edgeEquiv (Sum.inr (child.symm u₁))) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hxy.symm, sub_self]
        rcases hdvd with ⟨k, hk⟩
        have hbounds : -(M : ℤ) + 1 ≤ (M : ℤ) * k ∧ (M : ℤ) * k ≤ -1 := by omega
        have hk_neg : k < 0 := by nlinarith
        have hk_gt : -1 < k := by nlinarith
        omega
      | inr u₂ =>
        rw [hsum_graft, hsum_graft] at hxy
        have h1 := hgraft_range (child.symm u₁)
        have h2 := hgraft_range (child.symm u₂)
        have heq_nat : φ (hg.edgeEquiv (Sum.inr (child.symm u₁))) =
            φ (hg.edgeEquiv (Sum.inr (child.symm u₂))) := by
          have hval := congrArg ZMod.val hxy
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          exact hval
        have hinj_φ := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective T φ).mp hbij_edge |>.2
        have hp : child.symm u₁ = child.symm u₂ :=
          Sum.inr.inj (hg.edgeEquiv.injective (hinj_φ heq_nat))
        exact congrArg Sum.inr (child.symm.injective hp)
  · rw [hcardV, ZMod.card]

/-- Immediate consequence of Theorem 1.2: any even-children grafting of any BSA core tree
is Hartsfield–Ringel antimagic. -/
theorem bsa_grafted_isAntimagic {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {T : SimpleGraph (V1 ⊕ V2)} [Fintype T.edgeSet]
    {q r : ℕ} {parent : Fin r → V1 ⊕ V2} {child : Fin r × Bool ≃ V2}
    (hg : IsEvenChildrenGrafting T1 T r parent child)
    (hcore : IsBSACore T1 q) :
    IsAntimagic T := by
  rcases hcore with ⟨ψ, hψ⟩
  exact ⟨_, (bsa_modular_shell_lifting hg hψ).isAntimagicLabeling T⟩

/-- Zero-grafting specialization (`r = 0`) of Theorem 1.2: every BSA core tree `T1` is itself
`ZMod (2q + 1)`-antimagic and Hartsfield–Ringel antimagic. -/
theorem bsa_core_isModAntimagic {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {q : ℕ} {ψ : SignedEdgeLabeling T1} (hψ : IsBSALabeling T1 q ψ) :
    ∃ φ : EdgeLabeling T1, IsModAntimagicLabeling T1 φ := by
  let child0 : Fin 0 × Bool ≃ Empty :=
    { toFun := fun p => Fin.elim0 p.1
      invFun := fun e => Empty.elim e
      left_inv := fun p => Fin.elim0 p.1
      right_inv := fun e => Empty.elim e }
  let parent0 : Fin 0 → V1 ⊕ Empty := fun i => Fin.elim0 i
  let T := graftedGraph T1 parent0 child0 (fun i => Fin.elim0 i)
  have hg : IsEvenChildrenGrafting T1 T 0 parent0 child0 :=
    graftedGraph_isEvenChildrenGrafting T1 parent0 child0 (fun i => Fin.elim0 i)
      (fun p => Fin.elim0 p.1)
  classical
  have hmod := bsa_modular_shell_lifting hg hψ
  let iso : T ≃g T1 :=
    { toFun := fun | Sum.inl v => v | Sum.inr e => Empty.elim e
      invFun := Sum.inl
      left_inv := fun | Sum.inl _ => rfl | Sum.inr e => Empty.elim e
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro a b
        cases a with
        | inr e => exact Empty.elim e
        | inl u =>
          cases b with
          | inr e => exact Empty.elim e
          | inl v =>
            simp only [T, graftedGraph, Equiv.coe_fn_mk]
            constructor
            · intro h; exact Or.inl ⟨u, v, rfl, rfl, h⟩
            · rintro (⟨u', v', hu, hv, huv⟩ | ⟨p, _⟩)
              · cases Sum.inl.inj hu; cases Sum.inl.inj hv; exact huv
              · exact Fin.elim0 p.1 }
  let φ0 := bsaShellLiftLabeling (q := q) hg ψ
  refine ⟨fun e => φ0 ((Iso.edgeEquiv iso).symm e), ?_, ?_⟩
  · have hcard : T.edgeFinset.card = T1.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
      exact Fintype.card_congr (Iso.edgeEquiv iso)
    have h1 := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective T φ0).mp hmod.1
    rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective]
    exact ⟨fun e => by rw [← hcard]; exact h1.1 _,
      fun a b hab => (Iso.edgeEquiv iso).symm.injective (h1.2 hab)⟩
  · have hcard : T.edgeFinset.card = T1.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
      exact Fintype.card_congr (Iso.edgeEquiv iso)
    have hsum : ∀ v : V1,
        vertexSum T1 (fun e => φ0 ((Iso.edgeEquiv iso).symm e)) v =
          vertexSum T φ0 (Sum.inl v) := by
      intro v
      unfold vertexSum
      refine Fintype.sum_equiv (Iso.edgeEquiv iso).symm _ _ fun e => ?_
      have hmem : v ∈ (e : Sym2 V1) ↔
          Sum.inl v ∈ (((Iso.edgeEquiv iso).symm e : T.edgeSet) : Sym2 (V1 ⊕ Empty)) := by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => simp [Iso.edgeEquiv, iso]
      simp [hmem]
    have hcomp : (fun v : V1 =>
        (vertexSum T1 (fun e => φ0 ((Iso.edgeEquiv iso).symm e)) v :
          ZMod (T1.edgeFinset.card + 1))) =
        (fun x : V1 ⊕ Empty => (vertexSum T φ0 x : ZMod (T1.edgeFinset.card + 1))) ∘
          iso.symm := by
      funext v
      simp [hsum, iso]
    rw [hcomp]
    have hbijT : Function.Bijective
        (fun x : V1 ⊕ Empty => (vertexSum T φ0 x : ZMod (T1.edgeFinset.card + 1))) := by
      rw [← hcard]
      exact hmod.2
    exact hbijT.comp iso.symm.bijective

/-- Every BSA core tree is Hartsfield–Ringel antimagic. -/
theorem bsa_core_isAntimagic {T1 : SimpleGraph V1} [Fintype T1.edgeSet]
    {q : ℕ} (hcore : IsBSACore T1 q) : IsAntimagic T1 := by
  rcases hcore with ⟨ψ, hψ⟩
  rcases bsa_core_isModAntimagic hψ with ⟨φ, hφ⟩
  exact ⟨φ, hφ.isAntimagicLabeling T1⟩

end ModularShellLifting

/-! ## Section 2: Corollary 1.3 — Even-Order `0 mod (m + 1)` Leaf-Extension -/

section LeafExtension

variable {V : Type*}

/-- Graph `G'` on `Option V` obtained by attaching a single new pendant leaf `none` to `some v0`. -/
def leafExtendGraph (G : SimpleGraph V) (v0 : V) : SimpleGraph (Option V) where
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

/-- Canonical edge equivalence `Option G.edgeSet ≃ (leafExtendGraph G v0).edgeSet`, where `none`
corresponds to the newly attached leaf edge `s(some v0, none)`. -/
noncomputable def leafExtendEdgeEquiv (G : SimpleGraph V) (v0 : V) :
    Option G.edgeSet ≃ (leafExtendGraph G v0).edgeSet :=
  Equiv.ofBijective
    (fun
      | none => ⟨s(some v0, none), (leafExtendGraph G v0).mem_edgeSet.mpr rfl⟩
      | some e => ⟨Sym2.map some e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v => exact (leafExtendGraph G v0).mem_edgeSet.mpr (G.mem_edgeSet.mp he)⟩)
    (by
      constructor
      · intro a b hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some e =>
            exfalso
            have hval : s(some v0, none) = Sym2.map some e.1 := congrArg Subtype.val hab
            have hmem : (none : Option V) ∈ Sym2.map some e.1 := by
              rw [← hval]; exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_map.mp hmem with ⟨_, _, hc⟩
            cases hc
        | some e₁ =>
          cases b with
          | none =>
            exfalso
            have hval : Sym2.map some e₁.1 = s(some v0, none) := congrArg Subtype.val hab
            have hmem : (none : Option V) ∈ Sym2.map some e₁.1 := by
              rw [hval]; exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_map.mp hmem with ⟨_, _, hc⟩
            cases hc
          | some e₂ =>
            have hval : Sym2.map some e₁.1 = Sym2.map some e₂.1 := congrArg Subtype.val hab
            congr 1
            exact Subtype.ext (Sym2.map.injective (Option.some_injective V) hval)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : (leafExtendGraph G v0).Adj x y :=
            (leafExtendGraph G v0).mem_edgeSet.mp he
          cases x with
          | none =>
            cases y with
            | none => exact False.elim hadj
            | some v =>
              cases hadj
              exact ⟨none, Subtype.ext Sym2.eq_swap⟩
          | some u =>
            cases y with
            | none =>
              cases hadj
              exact ⟨none, Subtype.ext rfl⟩
            | some v =>
              exact ⟨some ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, Subtype.ext rfl⟩)

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Attaching a leaf to a tree yields a tree with one additional edge. -/
theorem leafExtendGraph_isTree (G : SimpleGraph V) [Fintype G.edgeSet] (v0 : V)
    [Fintype (leafExtendGraph G v0).edgeSet] (hG : G.IsTree) :
    (leafExtendGraph G v0).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hcard : (leafExtendGraph G v0).edgeFinset.card = G.edgeFinset.card + 1 := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card,
      ← Fintype.card_congr (leafExtendEdgeEquiv G v0), Fintype.card_option]
  refine ⟨?_, ?_⟩
  · have hreach : ∀ x : Option V, (leafExtendGraph G v0).Reachable (some v0) x := by
      intro x
      cases x with
      | none =>
        have hadj : (leafExtendGraph G v0).Adj (some v0) none := rfl
        exact hadj.reachable
      | some v =>
        rcases hG.connected v0 v with ⟨w⟩
        exact ⟨w.map ⟨some, fun hab => hab⟩⟩
    exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      hcard, Fintype.card_option, hG.card_edgeFinset]

omit [Fintype V] in
/-- Corollary 1.3 (Even-Order `0 mod (m + 1)` Leaf-Extension, adapting the correction
to Kaplan–Lev–Roditty 2009 in Liang–Wong–Zhu 2014, proof of Theorem 3).

Given any connected graph `G` with `m ≥ 2` edges and a `ZMod (m + 1)`-antimagic bijection
`f : E(G) → {1, ..., m}`, this theorem certifies the existence of a zero-residue attachment
vertex `v0` satisfying `s_f(v0) ≡ 0 (mod m + 1)` together with the existential conclusion
`IsAntimagic (leafExtendGraph G v0)`. In the proof below, this existential conclusion is
witnessed by the label-preserving extension `φ'` that retains `f` on old edges and assigns
`m + 1` to the new leaf edge (that witness construction is internal to the proof rather than
part of the Comparator-checked statement). -/
theorem even_order_zero_mod_leaf_extension (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) (hm : 2 ≤ G.edgeFinset.card)
    {f : EdgeLabeling G} (hf : IsModAntimagicLabeling G f) :
    ∃ (v0 : V), (vertexSum G f v0 : ZMod (G.edgeFinset.card + 1)) = 0 ∧
      ∀ [Fintype (leafExtendGraph G v0).edgeSet], IsAntimagic (leafExtendGraph G v0) := by
  rcases hf.2.2 0 with ⟨v0, hv0⟩
  refine ⟨v0, hv0, ?_⟩
  intro instF
  set m := G.edgeFinset.card
  let φ' : EdgeLabeling (leafExtendGraph G v0) := fun e =>
    match (leafExtendEdgeEquiv G v0).symm e with
    | none => m + 1
    | some e0 => f e0
  have hcard' : (leafExtendGraph G v0).edgeFinset.card = m + 1 := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (leafExtendEdgeEquiv G v0),
      Fintype.card_option, SimpleGraph.card_edgeSet]
  have hf1 := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf.1
  have hbij' : IsBijectiveEdgeLabeling (leafExtendGraph G v0) φ' := by
    rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective, hcard']
    constructor
    · intro e
      rw [Finset.mem_Icc]
      rcases h : (leafExtendEdgeEquiv G v0).symm e with _ | e0
      · simp [φ', h]
      · have hm0 := hf1.1 e0
        rw [Finset.mem_Icc] at hm0
        simp [φ', h]
        omega
    · intro e₁ e₂ heq
      apply (leafExtendEdgeEquiv G v0).symm.injective
      rcases h₁ : (leafExtendEdgeEquiv G v0).symm e₁ with _ | a <;>
      rcases h₂ : (leafExtendEdgeEquiv G v0).symm e₂ with _ | b
      · rfl
      · exfalso
        have hb := hf1.1 b; rw [Finset.mem_Icc] at hb
        simp [φ', h₁, h₂] at heq; omega
      · exfalso
        have ha := hf1.1 a; rw [Finset.mem_Icc] at ha
        simp [φ', h₁, h₂] at heq; omega
      · simp [φ', h₁, h₂] at heq
        exact congrArg some (hf1.2 heq)
  -- Vertex sums in leafExtendGraph G v0
  have hsum_none : vertexSum (leafExtendGraph G v0) φ' none = m + 1 := by
    unfold vertexSum
    rw [Fintype.sum_equiv (leafExtendEdgeEquiv G v0).symm _
      (fun x => if none ∈ ((leafExtendEdgeEquiv G v0 x : (leafExtendGraph G v0).edgeSet) : Sym2 (Option V)) then
        φ' (leafExtendEdgeEquiv G v0 x) else 0) (fun _ => by simp)]
    rw [Fintype.sum_option]
    have hnone : none ∈ ((leafExtendEdgeEquiv G v0 none : (leafExtendGraph G v0).edgeSet) : Sym2 (Option V)) := by
      simp [leafExtendEdgeEquiv]
    have hsome : ∀ e : G.edgeSet,
        none ∉ ((leafExtendEdgeEquiv G v0 (some e) : (leafExtendGraph G v0).edgeSet) : Sym2 (Option V)) := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => simp [leafExtendEdgeEquiv]
    simp [hnone, hsome, φ']
  have hsum_some : ∀ v : V,
      vertexSum (leafExtendGraph G v0) φ' (some v) = vertexSum G f v + (if v = v0 then m + 1 else 0) := by
    intro v
    unfold vertexSum
    rw [Fintype.sum_equiv (leafExtendEdgeEquiv G v0).symm _
      (fun x => if some v ∈ ((leafExtendEdgeEquiv G v0 x : (leafExtendGraph G v0).edgeSet) : Sym2 (Option V)) then
        φ' (leafExtendEdgeEquiv G v0 x) else 0) (fun _ => by simp)]
    rw [Fintype.sum_option, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hmem : some v ∈ ((leafExtendEdgeEquiv G v0 (some e) : (leafExtendGraph G v0).edgeSet) : Sym2 (Option V)) ↔
          v ∈ (e : Sym2 V) := by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => simp [leafExtendEdgeEquiv]
      simp [hmem, φ']
    · have hmem : some v ∈ ((leafExtendEdgeEquiv G v0 none : (leafExtendGraph G v0).edgeSet) : Sym2 (Option V)) ↔
          v = v0 := by
        simp [leafExtendEdgeEquiv]
      simp [hmem, φ']
  -- Since G is connected with m ≥ 2 edges, v0 has an incident edge, hence s_f(v0) > 0
  have hv0_pos : 0 < vertexSum G f v0 := by
    have hne_edge : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne_edge with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      have hne_v : ∃ w : V, w ≠ v0 := by
        by_cases ha : a = v0
        · exact ⟨b, ha ▸ (G.ne_of_adj hab).symm⟩
        · exact ⟨a, ha⟩
      rcases hne_v with ⟨w, hw⟩
      rcases hconn v0 w with ⟨p⟩
      cases p with
      | nil => exact False.elim (hw rfl)
      | @cons _ u _ hadj _ =>
        let e0 : G.edgeSet := ⟨s(v0, u), G.mem_edgeSet.mpr hadj⟩
        have hf0 : 1 ≤ f e0 := (Finset.mem_Icc.mp (hf1.1 e0)).1
        have hle : f e0 ≤ vertexSum G f v0 := by
          unfold vertexSum
          calc f e0 = (if v0 ∈ (e0 : Sym2 V) then f e0 else 0) := by simp [e0]
            _ ≤ ∑ e : G.edgeSet, if v0 ∈ (e : Sym2 V) then f e else 0 :=
                Finset.single_le_sum
                  (f := fun e : G.edgeSet => if v0 ∈ (e : Sym2 V) then f e else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ e0)
        omega
  have hv0_ge : m + 1 ≤ vertexSum G f v0 := by
    have hdvd : m + 1 ∣ vertexSum G f v0 := (ZMod.natCast_eq_zero_iff _ _).mp hv0
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hk; omega
      · exact hpos
    nlinarith
  refine ⟨φ', hbij', ?_⟩
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v =>
      rw [hsum_none, hsum_some] at hxy
      by_cases hv : v = v0
      · subst hv; simp at hxy; omega
      · exfalso
        simp [hv] at hxy
        have hmod : (vertexSum G f v : ZMod (m + 1)) = 0 := by
          rw [← hxy, ZMod.natCast_self]
        exact hv (hf.2.1 (hmod.trans hv0.symm))
  | some u =>
    cases y with
    | none =>
      rw [hsum_none, hsum_some] at hxy
      by_cases hu : u = v0
      · subst hu; simp at hxy; omega
      · exfalso
        simp [hu] at hxy
        have hmod : (vertexSum G f u : ZMod (m + 1)) = 0 := by
          rw [hxy, ZMod.natCast_self]
        exact hu (hf.2.1 (hmod.trans hv0.symm))
    | some v =>
      rw [hsum_some, hsum_some] at hxy
      have hmod : (vertexSum G f u : ZMod (m + 1)) = (vertexSum G f v : ZMod (m + 1)) := by
        have h1 : ((vertexSum G f u + (if u = v0 then m + 1 else 0) : ℕ) : ZMod (m + 1)) =
            (vertexSum G f u : ZMod (m + 1)) := by
          split_ifs <;> simp
        have h2 : ((vertexSum G f v + (if v = v0 then m + 1 else 0) : ℕ) : ZMod (m + 1)) =
            (vertexSum G f v : ZMod (m + 1)) := by
          split_ifs <;> simp
        rw [← h1, ← h2, hxy]
      exact congrArg some (hf.2.1 hmod)

end LeafExtension

/-! ## Section 3: Proposition 1.4 — Classical Even-Edge Paths `P_{2t+1}` -/

section PathBSA

/-- The path graph `P_n` on vertex set `Fin n` with edges `{i, i + 1}`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => Or.elim h (fun h1 => Nat.succ_ne_self i.1 h1) (fun h1 => Nat.succ_ne_self i.1 h1)⟩

instance instDecidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Edge equivalence `Fin n ≃ (pathGraph (n + 1)).edgeSet` mapping `j ↦ {j, j + 1}`. -/
def pathGraphEdgeEquiv (n : ℕ) : Fin n ≃ (pathGraph (n + 1)).edgeSet where
  toFun j := ⟨s(⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩),
    (pathGraph (n + 1)).mem_edgeSet.mpr (Or.inl rfl)⟩
  invFun e :=
    ⟨Sym2.lift ⟨fun (a b : Fin (n + 1)) => min a.1 b.1, fun a b => min_comm a.1 b.1⟩ e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := (pathGraph (n + 1)).mem_edgeSet.mp he
        dsimp
        omega⟩
  left_inv j := by
    ext
    simp
  right_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      apply Subtype.ext
      have hadj : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := (pathGraph (n + 1)).mem_edgeSet.mp he
      dsimp
      rcases hadj with h | h
      · have hmin : min a.1 b.1 = a.1 := min_eq_left (by omega)
        have ha : (⟨min a.1 b.1, by omega⟩ : Fin (n + 1)) = a := Fin.ext (by dsimp; exact hmin)
        have hb : (⟨min a.1 b.1 + 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext (by dsimp; omega)
        rw [ha, hb]
      · have hmin : min a.1 b.1 = b.1 := min_eq_right (by omega)
        have hb : (⟨min a.1 b.1, by omega⟩ : Fin (n + 1)) = b := Fin.ext (by dsimp; exact hmin)
        have ha : (⟨min a.1 b.1 + 1, by omega⟩ : Fin (n + 1)) = a := Fin.ext (by dsimp; omega)
        rw [hb, ha, Sym2.eq_swap]

/-- `P_{n+1}` has exactly `n` edges. -/
theorem pathGraph_edgeFinset_card (n : ℕ) : (pathGraph (n + 1)).edgeFinset.card = n := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (pathGraphEdgeEquiv n), Fintype.card_fin]

/-- `P_{n+1}` is connected. -/
theorem pathGraph_connected (n : ℕ) : (pathGraph (n + 1)).Connected := by
  have hreach : ∀ k : ℕ, ∀ hk : k < n + 1, (pathGraph (n + 1)).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hadj : (pathGraph (n + 1)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact h1.trans hadj.reachable
  exact ⟨fun u v => (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩

/-- `P_{n+1}` is a tree for every `n : ℕ`. -/
theorem pathGraph_isTree (n : ℕ) : (pathGraph (n + 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected n, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    pathGraph_edgeFinset_card, Fintype.card_fin]

/-- First-half alternating two-pointer edge label `z_{j+1}` (`0 ≤ j < t`) of Proposition 1.4. -/
def pathHalfLabel (t j : ℕ) : ℤ :=
  if j % 2 = 0 then ((t - j / 2 : ℕ) : ℤ) else -((j / 2 + 1 : ℕ) : ℤ)

/-- Full palindromic antisymmetric edge label along `P_{2t+1}` (`0 ≤ j < 2t`). -/
def pathEdgeVal (t j : ℕ) : ℤ :=
  if j < t then pathHalfLabel t j else -pathHalfLabel t (2 * t - 1 - j)

/-- Classical alternating two-pointer BSA labeling `ψ` on `P_{2t+1}` (`Proposition 1.4`). -/
def pathBSALabeling (t : ℕ) : SignedEdgeLabeling (pathGraph (2 * t + 1)) :=
  fun e => pathEdgeVal t ((pathGraphEdgeEquiv (2 * t)).symm e).1

/-- Exact consecutive sum on the first half of `P_{2t+1}`: `z_j + z_{j+1} = t - j`
for `1 ≤ j < t` (0-indexed `j - 1` and `j`). -/
theorem pathHalfLabel_add_succ (t j : ℕ) (hj1 : 1 ≤ j) (hjt : j < t) :
    pathHalfLabel t (j - 1) + pathHalfLabel t j = (t : ℤ) - (j : ℤ) := by
  unfold pathHalfLabel
  by_cases hpar : j % 2 = 0
  · have hpar' : (j - 1) % 2 ≠ 0 := by omega
    simp only [hpar, hpar', ↓reduceIte]
    omega
  · have hpar' : (j - 1) % 2 = 0 := by omega
    simp only [hpar, hpar', ↓reduceIte]
    omega

/-- Exact vertex sum formula on `P_{2t+1}`: `σ_ψ(v) = t - v` for every vertex `v`. -/
theorem pathBSALabeling_vertexSum (t : ℕ) (ht : 1 ≤ t) (v : Fin (2 * t + 1)) :
    signedVertexSum (pathGraph (2 * t + 1)) (pathBSALabeling t) v = (t : ℤ) - (v.1 : ℤ) := by
  unfold signedVertexSum
  rw [Fintype.sum_equiv (pathGraphEdgeEquiv (2 * t)).symm _
    (fun j : Fin (2 * t) =>
      if v ∈ ((pathGraphEdgeEquiv (2 * t) j : (pathGraph (2 * t + 1)).edgeSet) :
          Sym2 (Fin (2 * t + 1))) then
        pathEdgeVal t j.1 else 0)
    (fun e => by simp [pathBSALabeling])]
  have hmem_iff : ∀ j : Fin (2 * t),
      v ∈ ((pathGraphEdgeEquiv (2 * t) j : (pathGraph (2 * t + 1)).edgeSet) :
          Sym2 (Fin (2 * t + 1))) ↔ j.1 = v.1 ∨ j.1 + 1 = v.1 := by
    intro j
    simp only [pathGraphEdgeEquiv, Equiv.coe_fn_mk, Sym2.mem_iff, Fin.ext_iff]
    omega
  simp_rw [hmem_iff]
  have hsum_split :
      (∑ j : Fin (2 * t), if j.1 = v.1 ∨ j.1 + 1 = v.1 then pathEdgeVal t j.1 else 0) =
      (if h1 : v.1 < 2 * t then pathEdgeVal t v.1 else 0) +
      (if h2 : 0 < v.1 then pathEdgeVal t (v.1 - 1) else 0) := by
    have hpt : ∀ j : Fin (2 * t),
        (if j.1 = v.1 ∨ j.1 + 1 = v.1 then pathEdgeVal t j.1 else 0) =
        (if j.1 = v.1 then pathEdgeVal t j.1 else 0) +
        (if j.1 + 1 = v.1 then pathEdgeVal t j.1 else 0) := by
      intro j
      split_ifs <;> omega
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · by_cases hv : v.1 < 2 * t
      · rw [dite_eq_left hv, Finset.sum_eq_single (⟨v.1, hv⟩ : Fin (2 * t))]
        · simp
        · intro j _ hj; simp [Fin.ext_iff] at hj; simp [hj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [dite_eq_right hv]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := j.2
        simp [show j.1 ≠ v.1 by omega]
    · by_cases hv : 0 < v.1
      · have hvlt : v.1 - 1 < 2 * t := by omega
        rw [dite_eq_left hv, Finset.sum_eq_single (⟨v.1 - 1, hvlt⟩ : Fin (2 * t))]
        · simp [show v.1 - 1 + 1 = v.1 by omega]
        · intro j _ hj
          simp [Fin.ext_iff] at hj
          simp [show j.1 + 1 ≠ v.1 by omega]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [dite_eq_right hv]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [show j.1 + 1 ≠ v.1 by omega]
  rw [hsum_split]
  by_cases hv0 : v.1 = 0
  · rw [dite_eq_left (by omega), dite_eq_right (by omega), add_zero, hv0]
    simp [pathEdgeVal, pathHalfLabel, show 0 < t by omega]
  · by_cases hv_lt : v.1 < t
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      simp only [pathEdgeVal, hv_lt, show v.1 - 1 < t by omega, ↓reduceIte]
      rw [add_comm]
      exact pathHalfLabel_add_succ t v.1 (by omega) hv_lt
    · by_cases hv_eq : v.1 = t
      · rw [dite_eq_left (by omega), dite_eq_left (by omega), hv_eq]
        simp only [pathEdgeVal, lt_irrefl, show t - 1 < t by omega, ↓reduceIte]
        have hidx : 2 * t - 1 - t = t - 1 := by omega
        rw [hidx]
        ring
      · by_cases hv_top : v.1 < 2 * t
        · rw [dite_eq_left hv_top, dite_eq_left (by omega)]
          have h1 : ¬(v.1 < t) := by omega
          have h2 : ¬(v.1 - 1 < t) := by omega
          simp only [pathEdgeVal, h1, h2, ↓reduceIte]
          have hadd := pathHalfLabel_add_succ t (2 * t - v.1) (by omega) (by omega)
          have hidx1 : 2 * t - 1 - v.1 = 2 * t - v.1 - 1 := by omega
          have hidx2 : 2 * t - 1 - (v.1 - 1) = 2 * t - v.1 := by omega
          rw [hidx1, hidx2]
          omega
        · have hv_last : v.1 = 2 * t := by omega
          rw [dite_eq_right (by omega), dite_eq_left (by omega), zero_add, hv_last]
          have hnot : ¬(2 * t - 1 < t) := by omega
          simp only [pathEdgeVal, hnot, ↓reduceIte]
          have hidx : 2 * t - 1 - (2 * t - 1) = 0 := by omega
          rw [hidx]
          simp [pathHalfLabel]
          omega

/-- Proposition 1.4 (Classical Even-Edge Paths `P_{2t+1}`; Rosa 1967 / LWZ 2014 / LMST 2022):
For every `t ≥ 1`, `pathBSALabeling t` is a BSA labeling of `P_{2t+1}`. -/
theorem path_isBSALabeling (t : ℕ) (ht : 1 ≤ t) :
    IsBSALabeling (pathGraph (2 * t + 1)) t (pathBSALabeling t) where
  pos_q := ht
  isTree := pathGraph_isTree (2 * t)
  card_edges := pathGraph_edgeFinset_card (2 * t)
  card_verts := Fintype.card_fin (2 * t + 1)
  edge_bij := by
    refine bijOn_finset_of_mapsTo_and_injective _ _
      (by rw [SimpleGraph.card_edgeSet, pathGraph_edgeFinset_card, card_signedShell]) ?_ ?_
    · intro e
      rw [mem_signedShell]
      unfold pathBSALabeling pathEdgeVal pathHalfLabel
      set j := ((pathGraphEdgeEquiv (2 * t)).symm e).1
      have hj : j < 2 * t := ((pathGraphEdgeEquiv (2 * t)).symm e).2
      split_ifs <;> omega
    · intro e₁ e₂ heq
      apply (pathGraphEdgeEquiv (2 * t)).symm.injective
      apply Fin.ext
      set j₁ := ((pathGraphEdgeEquiv (2 * t)).symm e₁).1
      set j₂ := ((pathGraphEdgeEquiv (2 * t)).symm e₂).1
      have hj₁ : j₁ < 2 * t := ((pathGraphEdgeEquiv (2 * t)).symm e₁).2
      have hj₂ : j₂ < 2 * t := ((pathGraphEdgeEquiv (2 * t)).symm e₂).2
      change pathEdgeVal t j₁ = pathEdgeVal t j₂ at heq
      unfold pathEdgeVal pathHalfLabel at heq
      split_ifs at heq <;> omega
  sum_bij := by
    refine bijOn_finset_of_mapsTo_and_injective _ _
      (by rw [Fintype.card_fin, card_signedInterval]) ?_ ?_
    · intro v
      rw [pathBSALabeling_vertexSum t ht v, mem_signedInterval]
      have hv := v.2
      omega
    · intro u v huv
      rw [pathBSALabeling_vertexSum t ht u, pathBSALabeling_vertexSum t ht v] at huv
      exact Fin.ext (by omega)

/-- Proposition 1.4 corollary: `P_{2t+1}` is a BSA core for every `t ≥ 1`. -/
theorem path_isBSACore (t : ℕ) (ht : 1 ≤ t) : IsBSACore (pathGraph (2 * t + 1)) t :=
  ⟨pathBSALabeling t, path_isBSALabeling t ht⟩

/-- Proposition 1.4 corollary: `P_{2t+1}` is antimagic for every `t ≥ 1`. -/
theorem path_isAntimagic (t : ℕ) (ht : 1 ≤ t) : IsAntimagic (pathGraph (2 * t + 1)) :=
  bsa_core_isAntimagic (path_isBSACore t ht)

end PathBSA

/-! ## Section 4: Theorem 1.5 — Arbitrarily Wide Subdivided Stars `S(2^{2s+1})` -/

section SubdivStarBSA

/-- Vertex type of the `1`-subdivided star `S(2^{2s+1})`:
- `none`: center `c`,
- `some (j, false)`: midpoint `u_j` (`0 ≤ j ≤ 2s`),
- `some (j, true)`: leaf `w_j` (`0 ≤ j ≤ 2s`). -/
abbrev SubdivStarVert (s : ℕ) := Option (Fin (2 * s + 1) × Bool)

/-- The `1`-subdivided star `S(2^{2s+1})` with `2s + 1` legs of length `2` (`q = 2s + 1`). -/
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

/-- Edge equivalence `Fin (2 * s + 1) × Bool ≃ (subdivStar s).edgeSet`, where `(j, false)` is
the inner edge `{c, u_j}` and `(j, true)` is the outer edge `{u_j, w_j}`. -/
noncomputable def subdivStarEdgeEquiv (s : ℕ) : Fin (2 * s + 1) × Bool ≃ (subdivStar s).edgeSet :=
  Equiv.ofBijective
    (fun p =>
      match p with
      | (j, false) => ⟨s(none, some (j, false)), (subdivStar s).mem_edgeSet.mpr trivial⟩
      | (j, true) => ⟨s(some (j, false), some (j, true)), (subdivStar s).mem_edgeSet.mpr rfl⟩)
    (by
      constructor
      · rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
        have hval := congrArg Subtype.val h
        cases b₁ <;> cases b₂ <;> simp_all
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : (subdivStar s).Adj x y := (subdivStar s).mem_edgeSet.mp he
          cases x with
          | none =>
            cases y with
            | none => exact False.elim hadj
            | some p =>
              rcases p with ⟨j, b⟩
              cases b
              · exact ⟨(j, false), Subtype.ext rfl⟩
              · exact False.elim hadj
          | some p =>
            rcases p with ⟨j₁, b₁⟩
            cases y with
            | none =>
              cases b₁
              · exact ⟨(j₁, false), Subtype.ext Sym2.eq_swap⟩
              · exact False.elim hadj
            | some q =>
              rcases q with ⟨j₂, b₂⟩
              cases b₁ <;> cases b₂
              · exact False.elim hadj
              · cases hadj
                exact ⟨(j₁, true), Subtype.ext rfl⟩
              · cases hadj
                exact ⟨(j₁, true), Subtype.ext Sym2.eq_swap⟩
              · exact False.elim hadj)

/-- `S(2^{2s+1})` has `2 * (2s + 1)` edges. -/
theorem subdivStar_edgeFinset_card (s : ℕ) :
    (subdivStar s).edgeFinset.card = 2 * (2 * s + 1) := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (subdivStarEdgeEquiv s),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- `S(2^{2s+1})` is a tree for every `s : ℕ`. -/
theorem subdivStar_isTree (s : ℕ) : (subdivStar s).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hreach : ∀ x : SubdivStarVert s, (subdivStar s).Reachable none x := by
      intro x
      cases x with
      | none => exact SimpleGraph.Reachable.refl _
      | some p =>
        rcases p with ⟨j, b⟩
        cases b
        · exact SimpleGraph.Adj.reachable (show (subdivStar s).Adj none (some (j, false)) from trivial)
        · exact (SimpleGraph.Adj.reachable (show (subdivStar s).Adj none (some (j, false)) from trivial)).trans
            (SimpleGraph.Adj.reachable (show (subdivStar s).Adj (some (j, false)) (some (j, true)) from rfl))
    exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      subdivStar_edgeFinset_card, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega

/-- Explicit signed edge value for Theorem 1.5 on leg `j` (`b = false` inner `a_j`, `b = true`
outer `b_j`). -/
def subdivStarEdgeVal (s : ℕ) : Fin (2 * s + 1) × Bool → ℤ
  | (j, b) =>
    if j.1 = 0 then
      if !b then ((2 * s + 1 : ℕ) : ℤ) else -((2 * s + 1 : ℕ) : ℤ)
    else if j.1 % 2 = 1 then
      let i := (j.1 + 1) / 2
      if !b then -((2 * s + 1 - 2 * i : ℕ) : ℤ) else ((2 * i : ℕ) : ℤ)
    else
      let i := j.1 / 2
      if !b then ((2 * s + 1 - 2 * i : ℕ) : ℤ) else -((2 * i : ℕ) : ℤ)

/-- Theorem 1.5 signed edge labeling `ψ` on `S(2^{2s+1})`. -/
noncomputable def subdivStarBSALabeling (s : ℕ) : SignedEdgeLabeling (subdivStar s) :=
  fun e => subdivStarEdgeVal s ((subdivStarEdgeEquiv s).symm e)

/-- Exact center vertex sum `σ_ψ(c) = +(2s + 1)` on `S(2^{2s+1})`. -/
theorem subdivStar_sum_center (s : ℕ) :
    signedVertexSum (subdivStar s) (subdivStarBSALabeling s) none = ((2 * s + 1 : ℕ) : ℤ) := by
  unfold signedVertexSum
  rw [Fintype.sum_equiv (subdivStarEdgeEquiv s).symm _
    (fun p : Fin (2 * s + 1) × Bool =>
      if none ∈ ((subdivStarEdgeEquiv s p : (subdivStar s).edgeSet) : Sym2 (SubdivStarVert s)) then
        subdivStarEdgeVal s p else 0)
    (fun e => by simp [subdivStarBSALabeling])]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin (2 * s + 1),
      (∑ b : Bool, if none ∈ ((subdivStarEdgeEquiv s (j, b) : (subdivStar s).edgeSet) :
          Sym2 (SubdivStarVert s)) then subdivStarEdgeVal s (j, b) else 0) =
      subdivStarEdgeVal s (j, false) := by
    intro j
    rw [Fintype.sum_bool]
    simp [subdivStarEdgeEquiv]
  simp_rw [hinner]
  rw [Fin.sum_univ_succ]
  have h0 : subdivStarEdgeVal s (0, false) = ((2 * s + 1 : ℕ) : ℤ) := by
    simp [subdivStarEdgeVal]
  rw [h0]
  have hrest : (∑ x : Fin (2 * s), subdivStarEdgeVal s (x.succ, false)) = 0 := by
    let heqv : Fin s × Bool ≃ Fin (2 * s) :=
      { toFun := fun ⟨i, b⟩ => ⟨2 * i.1 + (if b then 1 else 0), by cases b <;> dsimp <;> omega⟩
        invFun := fun k => (⟨k.1 / 2, by omega⟩, decide (k.1 % 2 = 1))
        left_inv := by
          rintro ⟨i, b⟩
          cases b
          · ext
            · simp
            · simp
          · ext
            · dsimp; omega
            · simp
        right_inv := by
          intro k
          ext
          dsimp
          by_cases hk : k.1 % 2 = 1 <;> simp [hk] <;> omega }
    rw [← Fintype.sum_equiv heqv (fun p => subdivStarEdgeVal s ((heqv p).succ, false)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Fintype.sum_bool]
    have hi := i.2
    simp only [heqv, Equiv.coe_fn_mk, subdivStarEdgeVal, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, Fin.val_succ, add_zero]
    have h1 : 2 * i.1 + 1 ≠ 0 := by omega
    have h2 : 2 * i.1 + 1 + 1 ≠ 0 := by omega
    have h3 : (2 * i.1 + 1) % 2 = 1 := by omega
    have h4 : (2 * i.1 + 1 + 1) % 2 ≠ 1 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hdiv : (2 * i.1 + 1 + 1) / 2 = i.1 + 1 := by omega
    rw [hdiv]
    ring
  rw [hrest, add_zero]

/-- Exact midpoint vertex sum `σ_ψ(u_j)` on `S(2^{2s+1})`. -/
theorem subdivStar_sum_mid (s : ℕ) (j : Fin (2 * s + 1)) :
    signedVertexSum (subdivStar s) (subdivStarBSALabeling s) (some (j, false)) =
      subdivStarEdgeVal s (j, false) + subdivStarEdgeVal s (j, true) := by
  unfold signedVertexSum
  rw [Fintype.sum_equiv (subdivStarEdgeEquiv s).symm _
    (fun p : Fin (2 * s + 1) × Bool =>
      if some (j, false) ∈ ((subdivStarEdgeEquiv s p : (subdivStar s).edgeSet) :
          Sym2 (SubdivStarVert s)) then subdivStarEdgeVal s p else 0)
    (fun e => by simp [subdivStarBSALabeling])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Fintype.sum_bool, add_comm]
    simp [subdivStarEdgeEquiv]
  · intro k _ hkj
    rw [Fintype.sum_bool]
    simp [subdivStarEdgeEquiv, Ne.symm hkj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Exact leaf vertex sum `σ_ψ(w_j)` on `S(2^{2s+1})`. -/
theorem subdivStar_sum_leaf (s : ℕ) (j : Fin (2 * s + 1)) :
    signedVertexSum (subdivStar s) (subdivStarBSALabeling s) (some (j, true)) =
      subdivStarEdgeVal s (j, true) := by
  unfold signedVertexSum
  rw [Fintype.sum_equiv (subdivStarEdgeEquiv s).symm _
    (fun p : Fin (2 * s + 1) × Bool =>
      if some (j, true) ∈ ((subdivStarEdgeEquiv s p : (subdivStar s).edgeSet) :
          Sym2 (SubdivStarVert s)) then subdivStarEdgeVal s p else 0)
    (fun e => by simp [subdivStarBSALabeling])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Fintype.sum_bool]
    simp [subdivStarEdgeEquiv]
  · intro k _ hkj
    rw [Fintype.sum_bool]
    simp [subdivStarEdgeEquiv, Ne.symm hkj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Theorem 1.5 (Arbitrarily Wide Subdivided Stars `S(2^{2s+1})`):
For every `s ≥ 1`, `subdivStarBSALabeling s` is a BSA labeling of `S(2^{2s+1})` with `q = 2s + 1`. -/
theorem subdivStar_isBSALabeling (s : ℕ) (hs : 1 ≤ s) :
    IsBSALabeling (subdivStar s) (2 * s + 1) (subdivStarBSALabeling s) where
  pos_q := by omega
  isTree := subdivStar_isTree s
  card_edges := subdivStar_edgeFinset_card s
  card_verts := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  edge_bij := by
    refine bijOn_finset_of_mapsTo_and_injective _ _
      (by rw [SimpleGraph.card_edgeSet, subdivStar_edgeFinset_card, card_signedShell]) ?_ ?_
    · intro e
      rw [mem_signedShell]
      unfold subdivStarBSALabeling subdivStarEdgeVal
      rcases p : (subdivStarEdgeEquiv s).symm e with ⟨j, b⟩
      have hj := j.2
      cases b <;> dsimp <;> split_ifs <;> omega
    · intro e₁ e₂ heq
      apply (subdivStarEdgeEquiv s).symm.injective
      rcases h₁ : (subdivStarEdgeEquiv s).symm e₁ with ⟨j₁, b₁⟩
      rcases h₂ : (subdivStarEdgeEquiv s).symm e₂ with ⟨j₂, b₂⟩
      have heq' : subdivStarEdgeVal s (j₁, b₁) = subdivStarEdgeVal s (j₂, b₂) := by
        simpa [subdivStarBSALabeling, h₁, h₂] using heq
      have hj₁ := j₁.2; have hj₂ := j₂.2
      simp only [subdivStarEdgeVal] at heq'
      cases b₁ <;> cases b₂
      · simp only [Bool.not_false, ↓reduceIte] at heq'
        have hj : j₁.1 = j₂.1 := by split_ifs at heq' <;> omega
        exact Prod.ext (Fin.ext hj) rfl
      · exfalso; simp only [Bool.not_false, Bool.not_true, ↓reduceIte] at heq'
        split_ifs at heq' <;> omega
      · exfalso; simp only [Bool.not_false, Bool.not_true, ↓reduceIte] at heq'
        split_ifs at heq' <;> omega
      · simp only [Bool.not_true] at heq'
        have hj : j₁.1 = j₂.1 := by split_ifs at heq' <;> omega
        exact Prod.ext (Fin.ext hj) rfl
  sum_bij := by
    refine bijOn_finset_of_mapsTo_and_injective _ _
      (by rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        card_signedInterval]; omega) ?_ ?_
    · intro v
      rw [mem_signedInterval]
      cases v with
      | none => rw [subdivStar_sum_center]; omega
      | some p =>
        rcases p with ⟨j, b⟩
        have hj := j.2
        cases b
        · rw [subdivStar_sum_mid]
          unfold subdivStarEdgeVal; dsimp; split_ifs <;> omega
        · rw [subdivStar_sum_leaf]
          unfold subdivStarEdgeVal; dsimp; split_ifs <;> omega
    · intro u v huv
      cases u with
      | none =>
        cases v with
        | none => rfl
        | some p =>
          exfalso
          rcases p with ⟨j, b⟩
          have hj := j.2
          rw [subdivStar_sum_center] at huv
          cases b
          · rw [subdivStar_sum_mid] at huv
            unfold subdivStarEdgeVal at huv; dsimp at huv; split_ifs at huv <;> omega
          · rw [subdivStar_sum_leaf] at huv
            unfold subdivStarEdgeVal at huv; dsimp at huv; split_ifs at huv <;> omega
      | some p₁ =>
        rcases p₁ with ⟨j₁, b₁⟩
        have hj₁ := j₁.2
        cases v with
        | none =>
          exfalso
          rw [subdivStar_sum_center] at huv
          cases b₁
          · rw [subdivStar_sum_mid] at huv
            unfold subdivStarEdgeVal at huv; dsimp at huv; split_ifs at huv <;> omega
          · rw [subdivStar_sum_leaf] at huv
            unfold subdivStarEdgeVal at huv; dsimp at huv; split_ifs at huv <;> omega
        | some p₂ =>
          rcases p₂ with ⟨j₂, b₂⟩
          have hj₂ := j₂.2
          cases b₁ <;> cases b₂
          · rw [subdivStar_sum_mid, subdivStar_sum_mid] at huv
            simp only [subdivStarEdgeVal, Bool.not_false, Bool.not_true, ↓reduceIte] at huv
            have hj : j₁.1 = j₂.1 := by split_ifs at huv <;> omega
            exact congrArg some (Prod.ext (Fin.ext hj) rfl)
          · exfalso
            rw [subdivStar_sum_mid, subdivStar_sum_leaf] at huv
            simp only [subdivStarEdgeVal, Bool.not_false, Bool.not_true, ↓reduceIte] at huv
            split_ifs at huv <;> omega
          · exfalso
            rw [subdivStar_sum_leaf, subdivStar_sum_mid] at huv
            simp only [subdivStarEdgeVal, Bool.not_false, Bool.not_true, ↓reduceIte] at huv
            split_ifs at huv <;> omega
          · rw [subdivStar_sum_leaf, subdivStar_sum_leaf] at huv
            simp only [subdivStarEdgeVal, Bool.not_true] at huv
            have hj : j₁.1 = j₂.1 := by split_ifs at huv <;> omega
            exact congrArg some (Prod.ext (Fin.ext hj) rfl)

/-- Theorem 1.5 corollary: `S(2^{2s+1})` is a BSA core for every `s ≥ 1`. -/
theorem subdivStar_isBSACore (s : ℕ) (hs : 1 ≤ s) :
    IsBSACore (subdivStar s) (2 * s + 1) :=
  ⟨subdivStarBSALabeling s, subdivStar_isBSALabeling s hs⟩

/-- Theorem 1.5 corollary: `S(2^{2s+1})` is antimagic for every `s ≥ 1`. -/
theorem subdivStar_isAntimagic (s : ℕ) (hs : 1 ≤ s) : IsAntimagic (subdivStar s) :=
  bsa_core_isAntimagic (subdivStar_isBSACore s hs)

end SubdivStarBSA

/-! ## Section 5: Theorem 1.6 — Non-Uniform Hole-Jump Subdivided Stars `S(6k, 2, 2)` -/

section HoleJumpBSA

/-- Vertex type of the non-uniform subdivided star `S(6k, 2, 2)`:
- `Sum.inl 0`: center `c`,
- `Sum.inl j` (`1 ≤ j ≤ 6k`): vertices along the long Leg `0` (leaf at `6k`),
- `Sum.inr (b, false)`: midpoint of short Leg `b + 1` (`b : Fin 2`),
- `Sum.inr (b, true)`: leaf of short Leg `b + 1` (`b : Fin 2`). -/
abbrev HoleJumpVert (k : ℕ) := Fin (6 * k + 1) ⊕ (Fin 2 × Bool)

/-- The non-uniform subdivided star `S(6k, 2, 2)` with `6k + 4` edges (`q = 3k + 2`). -/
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

/-- Edge equivalence `Fin (6 * k) ⊕ (Fin 2 × Bool) ≃ (holeJumpStar k).edgeSet`:
- `Sum.inl j`: Leg 0 edge `{j, j + 1}` (`0 ≤ j < 6k`),
- `Sum.inr (b, false)`: short-leg inner edge `{c, mid_b}`,
- `Sum.inr (b, true)`: short-leg outer edge `{mid_b, leaf_b}`. -/
noncomputable def holeJumpEdgeEquiv (k : ℕ) :
    Fin (6 * k) ⊕ (Fin 2 × Bool) ≃ (holeJumpStar k).edgeSet :=
  Equiv.ofBijective
    (fun
      | Sum.inl j =>
          ⟨s(Sum.inl ⟨j.1, by omega⟩, Sum.inl ⟨j.1 + 1, by omega⟩),
            (holeJumpStar k).mem_edgeSet.mpr (Or.inl rfl)⟩
      | Sum.inr (b, false) =>
          ⟨s(Sum.inl ⟨0, by omega⟩, Sum.inr (b, false)),
            (holeJumpStar k).mem_edgeSet.mpr rfl⟩
      | Sum.inr (b, true) =>
          ⟨s(Sum.inr (b, false), Sum.inr (b, true)),
            (holeJumpStar k).mem_edgeSet.mpr rfl⟩)
    (by
      constructor
      · intro a b hab
        have hval := congrArg Subtype.val hab
        cases a with
        | inl j₁ =>
          cases b with
          | inl j₂ =>
            dsimp at hval
            rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have h1' : (⟨j₁.1, by omega⟩ : Fin (6 * k + 1)) = ⟨j₂.1, by omega⟩ :=
                Sum.inl.inj h1
              exact congrArg Sum.inl (Fin.ext (Fin.mk.inj h1'))
            · exfalso
              have h1' : (⟨j₁.1, by omega⟩ : Fin (6 * k + 1)) = ⟨j₂.1 + 1, by omega⟩ :=
                Sum.inl.inj h1
              have h2' : (⟨j₁.1 + 1, by omega⟩ : Fin (6 * k + 1)) = ⟨j₂.1, by omega⟩ :=
                Sum.inl.inj h2
              have hv1 := congrArg Fin.val h1'
              have hv2 := congrArg Fin.val h2'
              dsimp at hv1 hv2; omega
          | inr p₂ =>
            rcases p₂ with ⟨b₂, f₂⟩
            cases f₂ <;> simp_all
        | inr p₁ =>
          rcases p₁ with ⟨b₁, f₁⟩
          cases b with
          | inl j₂ => cases f₁ <;> simp_all
          | inr p₂ =>
            rcases p₂ with ⟨b₂, f₂⟩
            cases f₁ <;> cases f₂ <;> simp_all
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : (holeJumpStar k).Adj x y := (holeJumpStar k).mem_edgeSet.mp he
          cases x with
          | inl i =>
            cases y with
            | inl j =>
              rcases hadj with h | h
              · refine ⟨Sum.inl ⟨i.1, by omega⟩, Subtype.ext ?_⟩
                have hi : (⟨i.1, by omega⟩ : Fin (6 * k + 1)) = i := Fin.ext rfl
                have hj : (⟨i.1 + 1, by omega⟩ : Fin (6 * k + 1)) = j := Fin.ext h
                simp [hi, hj]
              · refine ⟨Sum.inl ⟨j.1, by omega⟩, Subtype.ext ?_⟩
                have hj : (⟨j.1, by omega⟩ : Fin (6 * k + 1)) = j := Fin.ext rfl
                have hi : (⟨j.1 + 1, by omega⟩ : Fin (6 * k + 1)) = i := Fin.ext h
                simp [hi, hj, Sym2.eq_swap]
            | inr q =>
              rcases q with ⟨b, f⟩
              cases f
              · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hadj
                exact ⟨Sum.inr (b, false), Subtype.ext (by simp [hi0])⟩
              · exact False.elim hadj
          | inr p =>
            rcases p with ⟨b₁, f₁⟩
            cases y with
            | inl j =>
              cases f₁
              · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hadj
                exact ⟨Sum.inr (b₁, false), Subtype.ext (by simp [hj0, Sym2.eq_swap])⟩
              · exact False.elim hadj
            | inr q =>
              rcases q with ⟨b₂, f₂⟩
              cases f₁ <;> cases f₂
              · exact False.elim hadj
              · cases hadj
                exact ⟨Sum.inr (b₁, true), Subtype.ext rfl⟩
              · cases hadj
                exact ⟨Sum.inr (b₁, true), Subtype.ext Sym2.eq_swap⟩
              · exact False.elim hadj)

/-- `S(6k, 2, 2)` has `2 * (3k + 2) = 6k + 4` edges. -/
theorem holeJumpStar_edgeFinset_card (k : ℕ) :
    (holeJumpStar k).edgeFinset.card = 2 * (3 * k + 2) := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (holeJumpEdgeEquiv k),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  omega

/-- `S(6k, 2, 2)` is a tree for every `k : ℕ`. -/
theorem holeJumpStar_isTree (k : ℕ) : (holeJumpStar k).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hreach_inl : ∀ m : ℕ, ∀ hm : m < 6 * k + 1,
        (holeJumpStar k).Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans
          (SimpleGraph.Adj.reachable (show (holeJumpStar k).Adj
            (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, hm⟩) from Or.inl rfl))
    have hreach : ∀ x : HoleJumpVert k,
        (holeJumpStar k).Reachable (Sum.inl ⟨0, by omega⟩) x := by
      intro x
      cases x with
      | inl i => exact hreach_inl i.1 i.2
      | inr p =>
        rcases p with ⟨b, f⟩
        cases f
        · exact SimpleGraph.Adj.reachable (show (holeJumpStar k).Adj
            (Sum.inl ⟨0, by omega⟩) (Sum.inr (b, false)) from rfl)
        · exact (SimpleGraph.Adj.reachable (show (holeJumpStar k).Adj
            (Sum.inl ⟨0, by omega⟩) (Sum.inr (b, false)) from rfl)).trans
            (SimpleGraph.Adj.reachable (show (holeJumpStar k).Adj
              (Sum.inr (b, false)) (Sum.inr (b, true)) from rfl))
    exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      holeJumpStar_edgeFinset_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    omega

/-- The deleted-hole magnitude sequence `(m_1 < ... < m_{3k}) = {1, ..., 3k+1} \ {2k+1}`
(`1 ≤ r ≤ 3k`). -/
def holeJumpM (k r : ℕ) : ℕ :=
  if r ≤ 2 * k then r else r + 1

/-- First-half alternating two-pointer signed sequence `z_{j+1}` (`0 ≤ j < 3k`) on `holeJumpM`. -/
def holeJumpZ (k j : ℕ) : ℤ :=
  if j % 2 = 0 then (holeJumpM k (3 * k - j / 2) : ℤ)
  else -(holeJumpM k (j / 2 + 1) : ℤ)

/-- Full palindromic antisymmetric edge values along Leg 0 (`0 ≤ j < 6k`). -/
def holeJumpLeg0Val (k j : ℕ) : ℤ :=
  if j < 3 * k then holeJumpZ k j else -holeJumpZ k (6 * k - 1 - j)

/-- Explicit signed edge value for Theorem 1.6 on `Fin (6 * k) ⊕ (Fin 2 × Bool)`:
Leg 1 receives `(-a, +b)` and Leg 2 receives `(+a, -b)` with `a = 2k + 1`, `b = 3k + 2`. -/
def holeJumpEdgeVal (k : ℕ) : Fin (6 * k) ⊕ (Fin 2 × Bool) → ℤ
  | Sum.inl j => holeJumpLeg0Val k j.1
  | Sum.inr (⟨0, _⟩, false) => -((2 * k + 1 : ℕ) : ℤ)
  | Sum.inr (⟨0, _⟩, true) => ((3 * k + 2 : ℕ) : ℤ)
  | Sum.inr (⟨1, _⟩, false) => ((2 * k + 1 : ℕ) : ℤ)
  | Sum.inr (⟨1, _⟩, true) => -((3 * k + 2 : ℕ) : ℤ)

/-- Theorem 1.6 signed edge labeling `ψ` on `S(6k, 2, 2)`. -/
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

/-- Evaluation of `holeJumpBSALabeling` on the canonical edge enumeration `holeJumpEdgeEquiv`. -/
theorem holeJumpBSALabeling_apply_edgeEquiv (k : ℕ) (x : Fin (6 * k) ⊕ (Fin 2 × Bool)) :
    holeJumpBSALabeling k (holeJumpEdgeEquiv k x) = holeJumpEdgeVal k x := by
  rcases x with j | ⟨⟨b, hb⟩, f⟩
  · simp [holeJumpBSALabeling, holeJumpEdgeEquiv, holeJumpEdgeVal]
  · interval_cases b <;> cases f <;>
      simp [holeJumpBSALabeling, holeJumpEdgeEquiv, holeJumpEdgeVal]

/-- `holeJumpBSALabeling` agrees pointwise with `holeJumpEdgeVal ∘ (holeJumpEdgeEquiv k).symm`. -/
theorem holeJumpBSALabeling_eq_edgeVal (k : ℕ) (e : (holeJumpStar k).edgeSet) :
    holeJumpBSALabeling k e = holeJumpEdgeVal k ((holeJumpEdgeEquiv k).symm e) := by
  conv_lhs => rw [← (holeJumpEdgeEquiv k).apply_symm_apply e]
  exact holeJumpBSALabeling_apply_edgeEquiv k _

/-- Exact Phase I + Hole Jump + Phase II consecutive sum identity along Leg 0:
for `1 ≤ j < 3k`, `z_{j-1} + z_j = 3k + 1 - j` if `j < 2k`, and `3k - j` if `2k ≤ j < 3k`
(cleanly jumping over `k + 1` at `j = 2k`!). -/
theorem holeJumpZ_add_succ (k j : ℕ) (hj1 : 1 ≤ j) (hj3 : j < 3 * k) :
    holeJumpZ k (j - 1) + holeJumpZ k j =
      if j < 2 * k then ((3 * k + 1 - j : ℕ) : ℤ) else ((3 * k - j : ℕ) : ℤ) := by
  unfold holeJumpZ holeJumpM
  by_cases hpar : j % 2 = 0
  · have hpar' : (j - 1) % 2 ≠ 0 := by omega
    simp only [hpar, hpar', ↓reduceIte]
    split_ifs <;> omega
  · have hpar' : (j - 1) % 2 = 0 := by omega
    simp only [hpar, hpar', ↓reduceIte]
    split_ifs <;> omega

/-- Exact vertex sum along Leg 0 (`Sum.inl v`) for Theorem 1.6. -/
theorem holeJump_sum_leg0 (k : ℕ) (hk : 1 ≤ k) (v : Fin (6 * k + 1)) :
    signedVertexSum (holeJumpStar k) (holeJumpBSALabeling k) (Sum.inl v) =
      if v.1 = 0 then ((3 * k + 1 : ℕ) : ℤ)
      else if v.1 < 2 * k then ((3 * k + 1 - v.1 : ℕ) : ℤ)
      else if v.1 < 3 * k then ((3 * k - v.1 : ℕ) : ℤ)
      else if v.1 = 3 * k then 0
      else if v.1 ≤ 4 * k then -((v.1 - 3 * k : ℕ) : ℤ)
      else if v.1 < 6 * k then -((v.1 + 1 - 3 * k : ℕ) : ℤ)
      else -((3 * k + 1 : ℕ) : ℤ) := by
  unfold signedVertexSum
  rw [Fintype.sum_equiv (holeJumpEdgeEquiv k).symm _
    (fun x =>
      if Sum.inl v ∈ ((holeJumpEdgeEquiv k x : (holeJumpStar k).edgeSet) : Sym2 (HoleJumpVert k)) then
        holeJumpEdgeVal k x else 0)
    (fun e => by simp [holeJumpBSALabeling_eq_edgeVal])]
  rw [Fintype.sum_sum_type]
  -- Short legs contribute (-a) + (+a) = 0 at center v = 0, and 0 everywhere else!
  have hshort0 : (∑ p : Fin 2 × Bool,
      if Sum.inl v ∈ ((holeJumpEdgeEquiv k (Sum.inr p) : (holeJumpStar k).edgeSet) :
          Sym2 (HoleJumpVert k)) then holeJumpEdgeVal k (Sum.inr p) else 0) = 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
    simp only [holeJumpEdgeEquiv, Equiv.ofBijective_apply, Sym2.mem_iff, Sum.inl.injEq,
      reduceCtorEq, or_false, or_self, ↓reduceIte, holeJumpEdgeVal]
    split_ifs <;> ring
  rw [hshort0, add_zero]
  -- Leg 0 contribution splits cleanly into at most two adjacent edges j = v and j = v - 1
  have hmem_iff : ∀ j : Fin (6 * k),
      Sum.inl v ∈ ((holeJumpEdgeEquiv k (Sum.inl j) : (holeJumpStar k).edgeSet) :
          Sym2 (HoleJumpVert k)) ↔ j.1 = v.1 ∨ j.1 + 1 = v.1 := by
    intro j
    simp only [holeJumpEdgeEquiv, Equiv.ofBijective_apply, Sym2.mem_iff, Sum.inl.injEq,
      Fin.ext_iff]
    omega
  simp_rw [hmem_iff, holeJumpEdgeVal]
  have hsplit :
      (∑ j : Fin (6 * k), if j.1 = v.1 ∨ j.1 + 1 = v.1 then holeJumpLeg0Val k j.1 else 0) =
      (if v.1 < 6 * k then holeJumpLeg0Val k v.1 else 0) +
      (if 0 < v.1 then holeJumpLeg0Val k (v.1 - 1) else 0) := by
    have hpt : ∀ j : Fin (6 * k),
        (if j.1 = v.1 ∨ j.1 + 1 = v.1 then holeJumpLeg0Val k j.1 else 0) =
        (if j.1 = v.1 then holeJumpLeg0Val k j.1 else 0) +
        (if j.1 + 1 = v.1 then holeJumpLeg0Val k j.1 else 0) := by
      intro j; split_ifs <;> omega
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · by_cases hv : v.1 < 6 * k
      · rw [ite_eq_left hv, Finset.sum_eq_single (⟨v.1, hv⟩ : Fin (6 * k))]
        · simp
        · intro j _ hj; simp [Fin.ext_iff] at hj; simp [hj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [ite_eq_right hv]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := j.2; simp [show j.1 ≠ v.1 by omega]
    · by_cases hv : 0 < v.1
      · have hvlt : v.1 - 1 < 6 * k := by omega
        rw [ite_eq_left hv, Finset.sum_eq_single (⟨v.1 - 1, hvlt⟩ : Fin (6 * k))]
        · simp [show v.1 - 1 + 1 = v.1 by omega]
        · intro j _ hj; simp [Fin.ext_iff] at hj; simp [show j.1 + 1 ≠ v.1 by omega]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [ite_eq_right hv]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [show j.1 + 1 ≠ v.1 by omega]
  rw [hsplit]
  by_cases hv0 : v.1 = 0
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, ite_eq_left hv0, hv0]
    unfold holeJumpLeg0Val holeJumpZ holeJumpM
    split_ifs <;> omega
  · simp only [hv0, ↓reduceIte]
    by_cases hv2k : v.1 < 2 * k
    · simp only [show v.1 < 6 * k by omega, show 0 < v.1 by omega, hv2k, ↓reduceIte,
        holeJumpLeg0Val, show v.1 < 3 * k by omega, show v.1 - 1 < 3 * k by omega]
      rw [add_comm, holeJumpZ_add_succ k v.1 (by omega) (by omega)]
      simp only [hv2k, ↓reduceIte]
    · simp only [hv2k, ↓reduceIte]
      by_cases hv3k : v.1 < 3 * k
      · simp only [show v.1 < 6 * k by omega, show 0 < v.1 by omega, hv3k, ↓reduceIte,
          holeJumpLeg0Val, show v.1 - 1 < 3 * k by omega]
        rw [add_comm, holeJumpZ_add_succ k v.1 (by omega) hv3k]
        simp only [hv2k, ↓reduceIte]
      · simp only [hv3k, ↓reduceIte]
        by_cases hveq : v.1 = 3 * k
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hveq, hveq]
          simp only [holeJumpLeg0Val, lt_irrefl, show 3 * k - 1 < 3 * k by omega, ↓reduceIte]
          have hidx : 6 * k - 1 - 3 * k = 3 * k - 1 := by omega
          rw [hidx]; ring
        · simp only [hveq, ↓reduceIte]
          by_cases hv4k : v.1 ≤ 4 * k
          · simp only [show v.1 < 6 * k by omega, show 0 < v.1 by omega, hv4k, ↓reduceIte,
              holeJumpLeg0Val, show ¬(v.1 < 3 * k) by omega, show ¬(v.1 - 1 < 3 * k) by omega]
            have hadd := holeJumpZ_add_succ k (6 * k - v.1) (by omega) (by omega)
            simp only [show ¬(6 * k - v.1 < 2 * k) by omega, ↓reduceIte] at hadd
            have hidx1 : 6 * k - 1 - v.1 = 6 * k - v.1 - 1 := by omega
            have hidx2 : 6 * k - 1 - (v.1 - 1) = 6 * k - v.1 := by omega
            rw [hidx1, hidx2]
            omega
          · simp only [hv4k, ↓reduceIte]
            by_cases hv6k : v.1 < 6 * k
            · simp only [hv6k, show 0 < v.1 by omega, ↓reduceIte,
                holeJumpLeg0Val, show ¬(v.1 < 3 * k) by omega, show ¬(v.1 - 1 < 3 * k) by omega]
              have hadd := holeJumpZ_add_succ k (6 * k - v.1) (by omega) (by omega)
              simp only [show 6 * k - v.1 < 2 * k by omega, ↓reduceIte] at hadd
              have hidx1 : 6 * k - 1 - v.1 = 6 * k - v.1 - 1 := by omega
              have hidx2 : 6 * k - 1 - (v.1 - 1) = 6 * k - v.1 := by omega
              rw [hidx1, hidx2]
              omega
            · have hvlast : v.1 = 6 * k := by omega
              rw [ite_eq_right hv6k, ite_eq_left (by omega), zero_add, ite_eq_right hv6k, hvlast]
              simp only [holeJumpLeg0Val, show ¬(6 * k - 1 < 3 * k) by omega, ↓reduceIte]
              have hidx : 6 * k - 1 - (6 * k - 1) = 0 := by omega
              rw [hidx]
              unfold holeJumpZ holeJumpM
              split_ifs <;> omega

/-- Exact vertex sums on the four short-leg vertices `Sum.inr (b, f)` for Theorem 1.6. -/
theorem holeJump_sum_short (k : ℕ) (p : Fin 2 × Bool) :
    signedVertexSum (holeJumpStar k) (holeJumpBSALabeling k) (Sum.inr p) =
      match p with
      | (⟨0, _⟩, false) => ((k + 1 : ℕ) : ℤ)
      | (⟨0, _⟩, true) => ((3 * k + 2 : ℕ) : ℤ)
      | (⟨1, _⟩, false) => -((k + 1 : ℕ) : ℤ)
      | (⟨1, _⟩, true) => -((3 * k + 2 : ℕ) : ℤ) := by
  unfold signedVertexSum
  rw [Fintype.sum_equiv (holeJumpEdgeEquiv k).symm _
    (fun x =>
      if Sum.inr p ∈ ((holeJumpEdgeEquiv k x : (holeJumpStar k).edgeSet) : Sym2 (HoleJumpVert k)) then
        holeJumpEdgeVal k x else 0)
    (fun e => by simp [holeJumpBSALabeling_eq_edgeVal])]
  rw [Fintype.sum_sum_type]
  have hleg0 : (∑ j : Fin (6 * k),
      if Sum.inr p ∈ ((holeJumpEdgeEquiv k (Sum.inl j) : (holeJumpStar k).edgeSet) :
          Sym2 (HoleJumpVert k)) then holeJumpEdgeVal k (Sum.inl j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [holeJumpEdgeEquiv]
  rw [hleg0, zero_add, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
  rcases p with ⟨⟨b, hb⟩, f⟩
  interval_cases b <;> cases f <;>
    simp [holeJumpEdgeEquiv, holeJumpEdgeVal] <;> omega

/-- Theorem 1.6 (Non-Uniform Hole-Jump Subdivided Stars `S(6k, 2, 2)`):
For every `k ≥ 1`, `holeJumpBSALabeling k` is a BSA labeling of `S(6k, 2, 2)` with `q = 3k + 2`. -/
theorem holeJumpStar_isBSALabeling (k : ℕ) (hk : 1 ≤ k) :
    IsBSALabeling (holeJumpStar k) (3 * k + 2) (holeJumpBSALabeling k) where
  pos_q := by omega
  isTree := holeJumpStar_isTree k
  card_edges := holeJumpStar_edgeFinset_card k
  card_verts := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    omega
  edge_bij := by
    refine bijOn_finset_of_mapsTo_and_injective _ _
      (by rw [SimpleGraph.card_edgeSet, holeJumpStar_edgeFinset_card, card_signedShell]) ?_ ?_
    · intro e
      rw [mem_signedShell, holeJumpBSALabeling_eq_edgeVal]
      rcases hx : (holeJumpEdgeEquiv k).symm e with j | ⟨⟨b, hb⟩, f⟩
      · have hj := j.2
        simp only [holeJumpEdgeVal]
        unfold holeJumpLeg0Val holeJumpZ holeJumpM
        split_ifs <;> omega
      · interval_cases b <;> cases f <;> simp [holeJumpEdgeVal] <;> omega
    · intro e₁ e₂ heq
      apply (holeJumpEdgeEquiv k).symm.injective
      rcases h₁ : (holeJumpEdgeEquiv k).symm e₁ with j₁ | ⟨⟨b₁, hb₁⟩, f₁⟩ <;>
      rcases h₂ : (holeJumpEdgeEquiv k).symm e₂ with j₂ | ⟨⟨b₂, hb₂⟩, f₂⟩
      · have heq' : holeJumpLeg0Val k j₁.1 = holeJumpLeg0Val k j₂.1 := by
          simpa [holeJumpBSALabeling_eq_edgeVal, h₁, h₂, holeJumpEdgeVal] using heq
        have hj₁ := j₁.2; have hj₂ := j₂.2
        unfold holeJumpLeg0Val holeJumpZ holeJumpM at heq'
        exact congrArg Sum.inl (Fin.ext (by split_ifs at heq' <;> omega))
      · exfalso
        have heq' : holeJumpLeg0Val k j₁.1 = holeJumpEdgeVal k (Sum.inr (⟨b₂, hb₂⟩, f₂)) := by
          simpa [holeJumpBSALabeling_eq_edgeVal, h₁, h₂, holeJumpEdgeVal] using heq
        have hj₁ := j₁.2
        interval_cases b₂ <;> cases f₂ <;>
          simp only [holeJumpEdgeVal] at heq' <;>
          (unfold holeJumpLeg0Val holeJumpZ holeJumpM at heq'; split_ifs at heq' <;> omega)
      · exfalso
        have heq' : holeJumpEdgeVal k (Sum.inr (⟨b₁, hb₁⟩, f₁)) = holeJumpLeg0Val k j₂.1 := by
          simpa [holeJumpBSALabeling_eq_edgeVal, h₁, h₂, holeJumpEdgeVal] using heq
        have hj₂ := j₂.2
        interval_cases b₁ <;> cases f₁ <;>
          simp only [holeJumpEdgeVal] at heq' <;>
          (unfold holeJumpLeg0Val holeJumpZ holeJumpM at heq'; split_ifs at heq' <;> omega)
      · have heq' : holeJumpEdgeVal k (Sum.inr (⟨b₁, hb₁⟩, f₁)) =
            holeJumpEdgeVal k (Sum.inr (⟨b₂, hb₂⟩, f₂)) := by
          simpa [holeJumpBSALabeling_eq_edgeVal, h₁, h₂] using heq
        interval_cases b₁ <;> cases f₁ <;> interval_cases b₂ <;> cases f₂ <;>
          simp only [holeJumpEdgeVal] at heq' <;> (try rfl) <;> omega
  sum_bij := by
    refine bijOn_finset_of_mapsTo_and_injective _ _
      (by rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool, card_signedInterval]; omega) ?_ ?_
    · intro v
      rw [mem_signedInterval]
      cases v with
      | inl i =>
        rw [holeJump_sum_leg0 k hk i]
        have hi := i.2
        split_ifs <;> omega
      | inr p =>
        rw [holeJump_sum_short k p]
        rcases p with ⟨b, f⟩
        fin_cases b <;> cases f <;> dsimp <;> omega
    · intro u v huv
      have hleg0_ne : ∀ i : Fin (6 * k + 1),
          let s := signedVertexSum (holeJumpStar k) (holeJumpBSALabeling k) (Sum.inl i)
          s ≠ ((k + 1 : ℕ) : ℤ) ∧ s ≠ ((3 * k + 2 : ℕ) : ℤ) ∧
          s ≠ -((k + 1 : ℕ) : ℤ) ∧ s ≠ -((3 * k + 2 : ℕ) : ℤ) := by
        intro i
        dsimp only
        rw [holeJump_sum_leg0 k hk i]
        have hi := i.2
        split_ifs <;> omega
      cases u with
      | inl i₁ =>
        have hi₁ := i₁.2
        cases v with
        | inl i₂ =>
          have hi₂ := i₂.2
          rw [holeJump_sum_leg0 k hk i₁, holeJump_sum_leg0 k hk i₂] at huv
          exact congrArg Sum.inl (Fin.ext (by split_ifs at huv <;> omega))
        | inr p₂ =>
          exfalso
          have hne := hleg0_ne i₁
          rw [holeJump_sum_short k p₂] at huv
          rcases p₂ with ⟨b₂, f₂⟩
          fin_cases b₂ <;> cases f₂ <;> dsimp only at huv hne <;> omega
      | inr p₁ =>
        rcases p₁ with ⟨b₁, f₁⟩
        cases v with
        | inl i₂ =>
          exfalso
          have hne := hleg0_ne i₂
          rw [holeJump_sum_short k (b₁, f₁)] at huv
          fin_cases b₁ <;> cases f₁ <;> dsimp only at huv hne <;> omega
        | inr p₂ =>
          rcases p₂ with ⟨b₂, f₂⟩
          rw [holeJump_sum_short, holeJump_sum_short] at huv
          fin_cases b₁ <;> cases f₁ <;> fin_cases b₂ <;> cases f₂ <;>
            dsimp only at huv <;> (try rfl) <;> omega

/-- Theorem 1.6 corollary: `S(6k, 2, 2)` is a BSA core for every `k ≥ 1`. -/
theorem holeJumpStar_isBSACore (k : ℕ) (hk : 1 ≤ k) :
    IsBSACore (holeJumpStar k) (3 * k + 2) :=
  ⟨holeJumpBSALabeling k, holeJumpStar_isBSALabeling k hk⟩

/-- Theorem 1.6 corollary: `S(6k, 2, 2)` is antimagic for every `k ≥ 1`. -/
theorem holeJumpStar_isAntimagic (k : ℕ) (hk : 1 ≤ k) : IsAntimagic (holeJumpStar k) :=
  bsa_core_isAntimagic (holeJumpStar_isBSACore k hk)

/-! ### Section 5.1 — For `k ≥ 1`, the grafted tree `T_k` of order `6k + 15` admits an antimagic one-leaf extension of order `6k + 16` -/

/-- Parent assignment for the `r = 5` sibling pairs (`10` grafted edges) attached to `S(6k, 2, 2)`:
- pair `0`: cherry attached at Leg 0 tip `w_0 = Sum.inl (6k)` (level 1 children `(0, false)`, `(0, true)`),
- pair `1`: cherry attached at `(0, false)` (level 2),
- pair `2`: cherry attached at `(0, true)` (level 2),
- pair `3`: cherry attached at Leg 1 tip `w_1 = Sum.inr (0, true)` (level 1),
- pair `4`: cherry attached at Leg 2 tip `w_2 = Sum.inr (1, true)` (level 1). -/
def graftedHoleJumpParent (k : ℕ) (i : Fin 5) : HoleJumpVert k ⊕ (Fin 5 × Bool) :=
  if i.1 = 0 then Sum.inl (Sum.inl ⟨6 * k, Nat.lt_succ_self (6 * k)⟩)
  else if i.1 = 1 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, false)
  else if i.1 = 2 then Sum.inr (⟨0, Nat.zero_lt_succ 4⟩, true)
  else if i.1 = 3 then Sum.inl (Sum.inr (⟨0, Nat.zero_lt_succ 1⟩, true))
  else Sum.inl (Sum.inr (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, true))

/-- Depth function proving acyclicity and tree structure of the 2-level grafting `T_k`. -/
def graftedHoleJumpDepth (k : ℕ) : HoleJumpVert k ⊕ (Fin 5 × Bool) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (⟨0, _⟩, _) => 1
  | Sum.inr (⟨1, _⟩, _) => 2
  | Sum.inr (⟨2, _⟩, _) => 2
  | Sum.inr (⟨3, _⟩, _) => 1
  | Sum.inr (⟨4, _⟩, _) => 1

/-- Depth strictly increases along every grafted edge of `T_k`. -/
theorem graftedHoleJumpDepth_lt (k : ℕ) (i : Fin 5) (b : Bool) :
    graftedHoleJumpDepth k (graftedHoleJumpParent k i) <
      graftedHoleJumpDepth k (Sum.inr (i, b)) := by
  fin_cases i <;> cases b <;> simp [graftedHoleJumpDepth, graftedHoleJumpParent]

/-- No grafted edge of `T_k` is a loop: the parent of pair `i` is never its own child. -/
theorem graftedHoleJumpParent_loopless (k : ℕ) (i : Fin 5) (b : Bool) :
    graftedHoleJumpParent k i ≠ Sum.inr (Equiv.refl _ (i, b)) := by
  fin_cases i <;> cases b <;> simp [graftedHoleJumpParent]

/-- The odd-order 2-level grafted tree `T_k` on `6k + 15` vertices (`6k + 14` edges) built on
the non-uniform core `S(6k, 2, 2)`. -/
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

/-- For every `k ≥ 1`, `T_k = graftedHoleJumpTree k` is a Hartsfield–Ringel antimagic tree
on `6k + 15` vertices and admits an antimagic one-leaf tree extension on `6k + 16` vertices
(the proof constructs an intermediate `ZMod (6k + 15)`-antimagic labeling via
`bsa_modular_shell_lifting` and applies `even_order_zero_mod_leaf_extension` to obtain an
existential attachment vertex `v0`; the specifically identified midpoint extension `T_k'` at
`x_{3k}` is proved antimagic in `FamilyStructure.lean` by
`graftedHoleJumpExtTree_isAntimagic`). -/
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
  have hloop : ∀ (i : Fin 5) (b : Bool),
      graftedHoleJumpParent k i ≠ Sum.inr (i, b) := fun i b h => by
    have hlt := graftedHoleJumpDepth_lt k i b
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  have hnorev : ∀ p₁ p₂ : Fin 5 × Bool,
      ¬(graftedHoleJumpParent k p₁.1 = Sum.inr p₂ ∧
        graftedHoleJumpParent k p₂.1 = Sum.inr p₁) := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ⟨h1, h2⟩
    have hlt1 := graftedHoleJumpDepth_lt k i₁ b₁
    have hlt2 := graftedHoleJumpDepth_lt k i₂ b₂
    rw [h1] at hlt1
    rw [h2] at hlt2
    omega
  have hg : IsEvenChildrenGrafting (holeJumpStar k) (graftedHoleJumpTree k) 5
      (graftedHoleJumpParent k) (Equiv.refl _) :=
    graftedGraph_isEvenChildrenGrafting (holeJumpStar k) (graftedHoleJumpParent k)
      (Equiv.refl _) hloop hnorev
  have hTree : (graftedHoleJumpTree k).IsTree :=
    hg.isTree_of_depth (holeJumpStar_isTree k) (graftedHoleJumpDepth k)
      (graftedHoleJumpDepth_lt k)
  have hord : Fintype.card (HoleJumpVert k ⊕ (Fin 5 × Bool)) = 6 * k + 15 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  have hmod : IsModAntimagicLabeling (graftedHoleJumpTree k)
      (bsaShellLiftLabeling (q := 3 * k + 2) hg (holeJumpBSALabeling k)) :=
    bsa_modular_shell_lifting hg (holeJumpStar_isBSALabeling k hk)
  have hm2 : 2 ≤ (graftedHoleJumpTree k).edgeFinset.card := by
    rw [hg.card_edgeFinset, holeJumpStar_edgeFinset_card]
    omega
  obtain ⟨v0, _, hext⟩ :=
    even_order_zero_mod_leaf_extension (graftedHoleJumpTree k) hTree.connected hm2 hmod
  refine ⟨hTree, hord, ⟨_, hmod.isAntimagicLabeling (graftedHoleJumpTree k)⟩, v0, ?_⟩
  intro instF
  refine ⟨leafExtendGraph_isTree (graftedHoleJumpTree k) v0 hTree, ?_, hext⟩
  rw [Fintype.card_option, hord]

end HoleJumpBSA

end HartsfieldAntimagic
