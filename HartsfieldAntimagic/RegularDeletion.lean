/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.BSAShellLifting
public import HartsfieldAntimagic.NullstellensatzObstructions
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Regular-Graph Zero-Shift Deletion Theorem, Infinite Family Laws, and Exact Multiplicity Certifications

Pure-kernel Lean 4 formalization of Prong 3 (`m1-report.md` §3):

- **Theorem 3.1 (`regular_zero_shift_equiv`, `regular_zero_shift_deletion`,
  `regular_zero_shift_deletion_finset`):** For every finite `r`-regular graph `G` with
  `m = |E(G)| ≥ 1`, uniform edge-label shifting `f ↦ f - 1` (cf. Beck–Zaslavsky 2006)
  yields an explicit bijection onto `Σ e : G.edgeSet, Antimagic(G - e)`, proving
  $$A(G) = \sum_{e \in E(G)} A(G - e).$$
- **Edge-Transitive & Normalized Density Corollaries (`regular_edgeTransitive_deletion`,
  `regular_edgeTransitive_density`):** If `G` is `r`-regular and edge-transitive (`m ≥ 1`), then
  `A(G) = m · A(G - e)` and `A(G) / m! = A(G - e) / (m - 1)!`.
- **Infinite Family Multiplicity Laws (`antimagicCount_cycleGraph`, `antimagicCount_completeGraph`,
  `antimagicCount_starGraph`):**
  - `A(C_n) = n · A(P_n)` and equal normalized density for all `n ≥ 3`;
  - `A(K_n) = C(n, 2) · A(K_n - e)` and equal normalized density for all `n ≥ 2`;
  - `A(K_{1,m}) = m!` and normalized density `1` for all `m ≥ 2` (`H3a` star extremality).
- **Pure-Kernel Exact Multiplicity Counter (`countAntimagicEdges`, `antimagicCount_graphOfEdges_eq`)
  & Concrete Certifications (`m1-report.md` §3):** Exact kernel-reduced multiplicities for
  `P_3 (2)`, `C_3 (6)`, `P_4 (2)`, `C_4 (8)`, `K_{1,3} (6)`, `Paw (8)`, `P_5 (6)`, `C_5 (30)`,
  `K_{1,4} (24)`, `Tadpole_{3,2} (30)`, `Banner (48)`, `K_4 - e (40)`, `K_4 (240)`, `P_6 (16)`,
  and `C_6 (96)`, certifying all three regimes of the `H3b` normalized-density trichotomy and
  the `H3c` `P_3 → P_4` plateau witness (`A(P_3) = A(P_4) = 2`).
-/

@[expose] public section

open Finset

namespace HartsfieldAntimagic

/-! ## Section 1: Theorem 3.1 — Regular-Graph Zero-Shift Deletion Theorem -/

section RegularZeroShiftDeletion

variable {V : Type*}

/-- Computable `DecidableRel` instance for single-edge deletion `G.deleteEdges {e}`. -/
instance decidableRel_deleteEdges_singleton [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : DecidableRel (G.deleteEdges {e}).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ s(u, v) ≠ e)
    ⟨fun h => SimpleGraph.deleteEdges_adj.mpr ⟨h.1, fun hm => h.2 (Set.mem_singleton_iff.mp hm)⟩,
     fun h =>
       ⟨(SimpleGraph.deleteEdges_adj.mp h).1,
        fun heq => (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr heq)⟩⟩

/-- `antimagicCount` is independent of the `Fintype G.edgeSet` instance. -/
theorem antimagicCount_fintype_congr [DecidableEq V] (G : SimpleGraph V)
    (h1 h2 : Fintype G.edgeSet) :
    @antimagicCount V _ G h1 = @antimagicCount V _ G h2 := by
  have heq : h1 = h2 := Subsingleton.elim h1 h2
  subst heq
  rfl

/-- Deleting a single edge `e` erases `e` from `G.edgeFinset`. -/
theorem deleteEdge_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) :
    (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
  ext x
  simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]

/-- Deleting an existing edge `e0 : G.edgeSet` reduces `edgeFinset.card` by `1`. -/
theorem deleteEdge_edgeFinset_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e0 : G.edgeSet) :
    (G.deleteEdges {e0.1}).edgeFinset.card = G.edgeFinset.card - 1 := by
  rw [deleteEdge_edgeFinset, Finset.card_erase_of_mem (G.mem_edgeFinset.mpr e0.2)]

/-- Membership characterization of `(G.deleteEdges {e0}).edgeSet`. -/
theorem mem_edgeSet_deleteEdge {G : SimpleGraph V} {e0 x : Sym2 V} :
    x ∈ (G.deleteEdges {e0}).edgeSet ↔ x ∈ G.edgeSet ∧ x ≠ e0 := by
  simp [SimpleGraph.edgeSet_deleteEdges]

/-- Helper: shifting a positive labeling on an `r`-regular graph down by `1` and deleting the
unique edge `e0` with label `1` shifts every vertex sum down by `r`. -/
theorem vertexSum_deleteEdge_shift_add_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (e0 : G.edgeSet) (f : EdgeLabeling G) (hf_pos : ∀ e : G.edgeSet, 1 ≤ f e) (he0 : f e0 = 1)
    (g : EdgeLabeling (G.deleteEdges {e0.1}))
    (hg : ∀ e : (G.deleteEdges {e0.1}).edgeSet,
      g e = f ⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩ - 1)
    (v : V) :
    vertexSum (G.deleteEdges {e0.1}) g v + r = vertexSum G f v := by
  have hdeg : r = vertexSum G (fun _ => 1) v := by
    rw [vertexSum_const_one, hreg v]
  rw [hdeg]
  simp only [vertexSum]
  have hdel : (∑ e : (G.deleteEdges {e0.1}).edgeSet,
      if v ∈ (e : Sym2 V) then g e else 0) =
      ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then f e - 1 else 0 := by
    have herase : (∑ e ∈ Finset.univ.erase e0, if v ∈ (e : Sym2 V) then f e - 1 else 0) =
        ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then f e - 1 else 0 := by
      refine Finset.sum_subset (Finset.erase_subset e0 Finset.univ) fun e _ he => ?_
      have heq : e = e0 := by
        by_contra hne
        exact he (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e⟩)
      subst heq
      simp [he0]
    rw [← herase]
    refine Finset.sum_bij (fun e _ => ⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩)
      ?_ ?_ ?_ ?_
    · intro e _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval : e.1 = e0.1 := congrArg Subtype.val heq
      exact (mem_edgeSet_deleteEdge.mp e.2).2 hval
    · intro a _ b _ hab
      exact Subtype.ext (Subtype.mk.inj hab)
    · intro b hb
      have hne : b ≠ e0 := (Finset.mem_erase.mp hb).1
      have hmem : b.1 ∈ (G.deleteEdges {e0.1}).edgeSet :=
        mem_edgeSet_deleteEdge.mpr ⟨b.2, fun h => hne (Subtype.ext h)⟩
      exact ⟨⟨b.1, hmem⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro e _
      simp [hg e]
  rw [hdel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hv : v ∈ (e : Sym2 V)
  · simp only [hv, ite_true]
    have h1 := hf_pos e; omega
  · simp [hv]

/-- Theorem 3.1 (Bijection Form): For any finite `r`-regular graph `G` with `|E(G)| ≥ 1`,
antimagic labelings of `G` are in canonical bijection with pairs `(e0, g)` where `e0 ∈ E(G)`
is the edge carrying label `1` and `g` is an antimagic labeling of `G - e0`. -/
noncomputable def regular_zero_shift_equiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hm : 1 ≤ G.edgeFinset.card) :
    { f : EdgeLabeling G // IsAntimagicLabeling G f } ≃
      Σ e0 : G.edgeSet,
        { g : EdgeLabeling (G.deleteEdges {e0.1}) //
          IsAntimagicLabeling (G.deleteEdges {e0.1}) g } where
  toFun := fun ⟨f, hf⟩ =>
    have h1mem : (1 : ℕ) ∈ (Finset.Icc 1 G.edgeFinset.card : Set ℕ) := by simp [hm]
    have hex : ∃ e0 : G.edgeSet, f e0 = 1 := by
      rcases hf.1.2.2 h1mem with ⟨e0, _, he0⟩
      exact ⟨e0, he0⟩
    let e0 : G.edgeSet := Classical.choose hex
    have he0 : f e0 = 1 := Classical.choose_spec hex
    let g : EdgeLabeling (G.deleteEdges {e0.1}) :=
      fun e => f ⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩ - 1
    ⟨e0, ⟨g, by
      have hf_bij := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf.1
      refine ⟨?_, ?_⟩
      · rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective, deleteEdge_edgeFinset_card]
        refine ⟨fun e => ?_, fun a b hab => ?_⟩
        · have hmem := hf_bij.1 ⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩
          rw [Finset.mem_Icc] at hmem ⊢
          have hne : (⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩ : G.edgeSet) ≠ e0 := by
            intro heq
            exact (mem_edgeSet_deleteEdge.mp e.2).2 (congrArg Subtype.val heq)
          have hne1 : f ⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩ ≠ 1 := by
            intro h1
            exact hne (hf_bij.2 (h1.trans he0.symm))
          dsimp [g]
          omega
        · have ha := hf_bij.1 ⟨a.1, (mem_edgeSet_deleteEdge.mp a.2).1⟩
          have hb := hf_bij.1 ⟨b.1, (mem_edgeSet_deleteEdge.mp b.2).1⟩
          rw [Finset.mem_Icc] at ha hb
          dsimp [g] at hab
          have hfeq : f ⟨a.1, (mem_edgeSet_deleteEdge.mp a.2).1⟩ =
              f ⟨b.1, (mem_edgeSet_deleteEdge.mp b.2).1⟩ := by omega
          have hsub := hf_bij.2 hfeq
          exact Subtype.ext (Subtype.mk.inj hsub)
      · intro u v huv
        have hf_pos : ∀ e : G.edgeSet, 1 ≤ f e := fun e => (Finset.mem_Icc.mp (hf_bij.1 e)).1
        have hu := vertexSum_deleteEdge_shift_add_degree G hreg e0 f hf_pos he0 g (fun _ => rfl) u
        have hv := vertexSum_deleteEdge_shift_add_degree G hreg e0 f hf_pos he0 g (fun _ => rfl) v
        exact hf.2 (by omega)⟩⟩
  invFun := fun ⟨e0, ⟨g, hg⟩⟩ =>
    let f : EdgeLabeling G := fun e =>
      if h : e = e0 then 1
      else g ⟨e.1, mem_edgeSet_deleteEdge.mpr ⟨e.2, fun h' => h (Subtype.ext h')⟩⟩ + 1
    ⟨f, by
      have hg_bij := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective
        (G.deleteEdges {e0.1}) g).mp hg.1
      have hcard := deleteEdge_edgeFinset_card G e0
      refine ⟨?_, ?_⟩
      · rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective]
        refine ⟨fun e => ?_, fun a b hab => ?_⟩
        · dsimp [f]
          split_ifs with he
          · rw [Finset.mem_Icc]; exact ⟨le_rfl, hm⟩
          · have hmem := hg_bij.1 ⟨e.1, mem_edgeSet_deleteEdge.mpr
              ⟨e.2, fun h' => he (Subtype.ext h')⟩⟩
            rw [Finset.mem_Icc, hcard] at hmem
            rw [Finset.mem_Icc]
            omega
        · dsimp [f] at hab
          split_ifs at hab with ha hb hb
          · exact ha.trans hb.symm
          · have hmem := hg_bij.1 ⟨b.1, mem_edgeSet_deleteEdge.mpr
              ⟨b.2, fun h' => hb (Subtype.ext h')⟩⟩
            rw [Finset.mem_Icc] at hmem
            omega
          · have hmem := hg_bij.1 ⟨a.1, mem_edgeSet_deleteEdge.mpr
              ⟨a.2, fun h' => ha (Subtype.ext h')⟩⟩
            rw [Finset.mem_Icc] at hmem
            omega
          · have hgeq : g ⟨a.1, mem_edgeSet_deleteEdge.mpr
                ⟨a.2, fun h' => ha (Subtype.ext h')⟩⟩ =
                g ⟨b.1, mem_edgeSet_deleteEdge.mpr
                ⟨b.2, fun h' => hb (Subtype.ext h')⟩⟩ := by omega
            exact Subtype.ext (Subtype.mk.inj (hg_bij.2 hgeq))
      · intro u v huv
        have hf_pos : ∀ e : G.edgeSet, 1 ≤ f e := fun e => by
          dsimp [f]; split_ifs <;> omega
        have he0 : f e0 = 1 := by simp [f]
        have hgeq : ∀ e : (G.deleteEdges {e0.1}).edgeSet,
            g e = f ⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩ - 1 := by
          intro e
          have hne : (⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩ : G.edgeSet) ≠ e0 := by
            intro h
            exact (mem_edgeSet_deleteEdge.mp e.2).2 (congrArg Subtype.val h)
          dsimp [f]
          rw [dite_eq_right hne]
          simp
        have hu := vertexSum_deleteEdge_shift_add_degree G hreg e0 f hf_pos he0 g hgeq u
        have hv := vertexSum_deleteEdge_shift_add_degree G hreg e0 f hf_pos he0 g hgeq v
        exact hg.2 (by omega)⟩
  left_inv := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    funext e
    dsimp only
    have h1mem : (1 : ℕ) ∈ (Finset.Icc 1 G.edgeFinset.card : Set ℕ) := by simp [hm]
    have hex : ∃ e0 : G.edgeSet, f e0 = 1 := by
      rcases hf.1.2.2 h1mem with ⟨e0, _, he0⟩
      exact ⟨e0, he0⟩
    have he0 : f (Classical.choose hex) = 1 := Classical.choose_spec hex
    have hf_bij := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf.1
    split_ifs with he
    · rw [he, he0]
    · have hmem := hf_bij.1 e
      rw [Finset.mem_Icc] at hmem
      simp only [Subtype.eta]
      omega
  right_inv := by
    rintro ⟨e0, ⟨g, hg⟩⟩
    dsimp only
    let f : EdgeLabeling G := fun e =>
      if h : e = e0 then 1
      else g ⟨e.1, mem_edgeSet_deleteEdge.mpr ⟨e.2, fun h' => h (Subtype.ext h')⟩⟩ + 1
    have hg_bij := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective
      (G.deleteEdges {e0.1}) g).mp hg.1
    have hchoose_eq : ∀ (hex : ∃ e : G.edgeSet, f e = 1), Classical.choose hex = e0 := by
      intro hex
      have hspec : f (Classical.choose hex) = 1 := Classical.choose_spec hex
      by_contra hne
      dsimp [f] at hspec
      rw [dite_eq_right hne] at hspec
      have hmem := hg_bij.1 ⟨(Classical.choose hex).1, mem_edgeSet_deleteEdge.mpr
        ⟨(Classical.choose hex).2, fun h' => hne (Subtype.ext h')⟩⟩
      rw [Finset.mem_Icc] at hmem
      omega
    have hheq : ∀ (e1 : G.edgeSet) (heq : e1 = e0)
        (g1 : EdgeLabeling (G.deleteEdges {e1.1}))
        (hg1 : IsAntimagicLabeling (G.deleteEdges {e1.1}) g1),
        (∀ e : (G.deleteEdges {e0.1}).edgeSet, g1 ⟨e.1, by rw [heq]; exact e.2⟩ = g e) →
        HEq (⟨g1, hg1⟩ : { g' // IsAntimagicLabeling (G.deleteEdges {e1.1}) g' })
            (⟨g, hg⟩ : { g' // IsAntimagicLabeling (G.deleteEdges {e0.1}) g' }) := by
      rintro _ rfl g1 hg1 h
      exact heq_of_eq (Subtype.ext (funext h))
    refine Sigma.ext (hchoose_eq _) (hheq _ (hchoose_eq _) _ _ fun e => ?_)
    have hne : (⟨e.1, (mem_edgeSet_deleteEdge.mp e.2).1⟩ : G.edgeSet) ≠ e0 := by
      intro h
      exact (mem_edgeSet_deleteEdge.mp e.2).2 (congrArg Subtype.val h)
    dsimp only [f]
    rw [dite_eq_right hne]
    simp

/-- Theorem 3.1 (Regular-Graph Zero-Shift Deletion Theorem; cf. Beck–Zaslavsky 2006):
For every finite `r`-regular graph `G` with `|E(G)| ≥ 1`,
`A(G) = ∑_{e ∈ E(G)} A(G - e)`. -/
theorem regular_zero_shift_deletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hm : 1 ≤ G.edgeFinset.card) :
    antimagicCount G = ∑ e : G.edgeSet, antimagicCount (G.deleteEdges {e.1}) := by
  unfold antimagicCount
  rw [Nat.card_congr (regular_zero_shift_equiv G hreg hm)]
  classical
  have : ∀ e : G.edgeSet, Fintype { g : EdgeLabeling (G.deleteEdges {e.1}) //
      IsAntimagicLabeling (G.deleteEdges {e.1}) g } := fun _ => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.card_eq_fintype_card]

/-- `Finset`-indexed form of Theorem 3.1: `A(G) = ∑ e ∈ G.edgeFinset, A(G - e)`. -/
theorem regular_zero_shift_deletion_finset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hm : 1 ≤ G.edgeFinset.card) :
    antimagicCount G = ∑ e ∈ G.edgeFinset, antimagicCount (G.deleteEdges {e}) := by
  rw [regular_zero_shift_deletion G hreg hm]
  refine Finset.sum_bij (fun e _ => e.1) (fun e _ => G.mem_edgeFinset.mpr e.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, G.mem_edgeFinset.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- A graph `G` is edge-transitive if `Aut(G)` acts transitively on `G.edgeSet`. -/
def IsEdgeTransitive (G : SimpleGraph V) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e₁.1 = e₂.1

/-- An isomorphism `φ : G ≃g H` induces an isomorphism `G - e ≃g H - φ(e)`. -/
def Iso.deleteEdge {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) :
    G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map φ e} where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv]
    have hadj : H.Adj (φ u) (φ v) ↔ G.Adj u v := φ.map_rel_iff
    have heq : s(φ u, φ v) = Sym2.map φ e ↔ s(u, v) = e := by
      have hmap : s(φ u, φ v) = Sym2.map φ s(u, v) := rfl
      rw [hmap]
      exact ⟨fun h => (Sym2.map.injective φ.injective) h, fun h => congrArg (Sym2.map φ) h⟩
    rw [hadj, heq]

/-- Theorem 3.1 Corollary (Edge-Transitive Regular Graphs): If `G` is `r`-regular and
edge-transitive, then `A(G) = m · A(G - e0)` for any edge `e0 : G.edgeSet`. -/
theorem regular_edgeTransitive_deletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (het : IsEdgeTransitive G)
    (e0 : G.edgeSet) :
    antimagicCount G = G.edgeFinset.card * antimagicCount (G.deleteEdges {e0.1}) := by
  have hm : 1 ≤ G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card]
    exact Fintype.card_pos_iff.mpr ⟨e0⟩
  rw [regular_zero_shift_deletion G hreg hm]
  have hconst : ∀ e : G.edgeSet,
      antimagicCount (G.deleteEdges {e.1}) = antimagicCount (G.deleteEdges {e0.1}) := by
    intro e
    rcases het e e0 with ⟨φ, hφ⟩
    have hiso : G.deleteEdges {e.1} ≃g G.deleteEdges {e0.1} := by
      simpa [hφ] using Iso.deleteEdge φ e.1
    exact antimagicCount_congr hiso
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, SimpleGraph.card_edgeSet, smul_eq_mul]

/-- Normalized antimagic labeling density `A(G) / m! ∈ ℚ`. -/
noncomputable def normalizedAntimagicDensity [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : ℚ :=
  (antimagicCount G : ℚ) / (Nat.factorial G.edgeFinset.card : ℚ)

/-- Theorem 3.1 Corollary (Normalized Density Invariance): For any edge-transitive `r`-regular
graph `G` and any edge `e0 : G.edgeSet`, deleting `e0` preserves the normalized antimagic
density: `A(G) / m! = A(G - e0) / (m - 1)!`. -/
theorem regular_edgeTransitive_density [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (het : IsEdgeTransitive G)
    (e0 : G.edgeSet) :
    normalizedAntimagicDensity G = normalizedAntimagicDensity (G.deleteEdges {e0.1}) := by
  unfold normalizedAntimagicDensity
  rw [regular_edgeTransitive_deletion G hreg het e0, deleteEdge_edgeFinset_card G e0]
  have hm_pos : 0 < G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card]
    exact Fintype.card_pos_iff.mpr ⟨e0⟩
  have hfac : Nat.factorial G.edgeFinset.card =
      G.edgeFinset.card * Nat.factorial (G.edgeFinset.card - 1) := by
    cases h : G.edgeFinset.card with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfac]
  push_cast
  have hm_ne : (G.edgeFinset.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_mul_left _ _ hm_ne

end RegularZeroShiftDeletion

/-! ## Section 2: Infinite Family Multiplicity Laws (`C_n`, `K_n`, `K_{1,m}`) -/

section InfiniteFamilyLaws

/-- Every cycle `C_n` (`n ≥ 3`) is `2`-regular. -/
theorem cycleGraph_isRegularOfDegree (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let wPlus : Fin n := ⟨(v.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  let wMinus : Fin n := ⟨(v.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hne : wPlus ≠ wMinus := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [wPlus, wMinus] at hv
    have hvlt := v.2
    by_cases h0 : v.1 = 0
    · rw [h0] at hv
      have h1 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + n - 1) % n = n - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv; omega
    · by_cases hlast : v.1 + 1 = n
      · have h1 : (v.1 + 1) % n = 0 := by rw [hlast, Nat.mod_self]
        have h2 : (v.1 + n - 1) % n = v.1 - 1 := by
          rw [show v.1 + n - 1 = (v.1 - 1) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hv; omega
      · have h1 : (v.1 + 1) % n = v.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (v.1 + n - 1) % n = v.1 - 1 := by
          rw [show v.1 + n - 1 = (v.1 - 1) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hv; omega
  have hset : (cycleGraph n).neighborFinset v = {wPlus, wMinus} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    simp only [cycleGraph, wPlus, wMinus]
    constructor
    · rintro ⟨h1 | h2, _⟩
      · left; exact Fin.ext h1.symm
      · right
        apply Fin.ext
        dsimp only
        have hu := u.2; have hv := v.2
        by_cases hulast : u.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hulast] at h2
          have hsub : v.1 + n - 1 = u.1 + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        · have hue : u.1 + 1 = n := by omega
          rw [hue, Nat.mod_self] at h2
          rw [← h2, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
          omega
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩
        intro h
        have hval := congrArg Fin.val h; dsimp at hval
        have hv := v.2
        by_cases hlast : v.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlast] at hval; omega
        · have heq : v.1 + 1 = n := by omega
          rw [heq, Nat.mod_self] at hval; omega
      · refine ⟨Or.inr ?_, ?_⟩
        · dsimp only
          have hv := v.2
          by_cases hv0 : v.1 = 0
          · rw [hv0, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega),
              show n - 1 + 1 = n by omega, Nat.mod_self]
          · rw [show v.1 + n - 1 = (v.1 - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show v.1 - 1 < n by omega),
              show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv]
        · intro h
          have hval := congrArg Fin.val h; dsimp at hval
          have hv := v.2
          by_cases hv0 : v.1 = 0
          · rw [hv0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [show v.1 + n - 1 = (v.1 - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hval
            omega
  rw [hset, Finset.card_pair hne]

/-- Every cycle `C_n` (`n ≥ 3`) is edge-transitive via cyclic vertex rotations `v ↦ (v + d) % n`. -/
theorem cycleGraph_isEdgeTransitive (n : ℕ) (hn : 3 ≤ n) :
    IsEdgeTransitive (cycleGraph n) := by
  -- Define rotation automorphism by `d`
  have hrot : ∀ d : ℕ, ∃ φ : cycleGraph n ≃g cycleGraph n,
      ∀ v : Fin n, (φ v).1 = (v.1 + d) % n := by
    intro d
    let perm : Equiv.Perm (Fin n) :=
      { toFun := fun v => ⟨(v.1 + d) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun v => ⟨(v.1 + (n - d % n)) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun v => by
          ext; dsimp
          have h1 : ((v.1 + d) % n + (n - d % n)) % n = (v.1 + (d % n + (n - d % n))) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            conv_rhs => rw [← add_assoc, Nat.add_mod (v.1 + d % n), Nat.add_mod v.1 (d % n),
              Nat.mod_mod, ← Nat.add_mod v.1 d, ← Nat.add_mod]
          rw [h1, show d % n + (n - d % n) = n by have := Nat.mod_lt d (by omega : 0 < n); omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
        right_inv := fun v => by
          ext; dsimp
          have h1 : ((v.1 + (n - d % n)) % n + d) % n = (v.1 + ((n - d % n) + d % n)) % n := by
            rw [Nat.add_mod, Nat.mod_mod]
            conv_rhs => rw [← add_assoc, Nat.add_mod, Nat.mod_mod]
          rw [h1, show (n - d % n) + d % n = n by have := Nat.mod_lt d (by omega : 0 < n); omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt v.2] }
    have hadj_iff : ∀ u v : Fin n,
        (cycleGraph n).Adj (perm u) (perm v) ↔ (cycleGraph n).Adj u v := by
      have hsucc : ∀ a b : Fin n,
          ((perm a).1 + 1) % n = (perm b).1 ↔ (a.1 + 1) % n = b.1 := by
        intro a b
        dsimp [perm]
        have hL : ((a.1 + d) % n + 1) % n = ((a.1 + 1) % n + d) % n := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod, show a.1 + d + 1 = a.1 + 1 + d by omega]
        rw [hL]
        constructor
        · intro h
          have hsub : (((a.1 + 1) % n + d) % n + (n - d % n)) % n =
              ((b.1 + d) % n + (n - d % n)) % n := by rw [h]
          have hsimp : ∀ x : ℕ, x < n → ((x + d) % n + (n - d % n)) % n = x := by
            intro x hx
            have hlt := Nat.mod_lt d (by omega : 0 < n)
            have heq : ((x + d) % n + (n - d % n)) % n = (x + (d % n + (n - d % n))) % n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              conv_rhs => rw [← add_assoc, Nat.add_mod (x + d % n), Nat.add_mod x (d % n),
                Nat.mod_mod, ← Nat.add_mod x d, ← Nat.add_mod]
            rw [heq, show d % n + (n - d % n) = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          rw [hsimp _ (Nat.mod_lt _ (by omega)), hsimp b.1 b.2] at hsub
          exact hsub
        · intro h; rw [h]
      intro u v
      simp only [cycleGraph, hsucc, perm.injective.ne_iff]
    exact ⟨{ toEquiv := perm, map_rel_iff' := fun {u v} => hadj_iff u v }, fun _ => rfl⟩
  -- Every edge of C_n has the form {j, (j + 1) % n} via cycleEdgeEquiv
  intro e₁ e₂
  let j₁ := (cycleEdgeEquiv n hn).symm e₁
  let j₂ := (cycleEdgeEquiv n hn).symm e₂
  have he₁ : e₁.1 = s(j₁, ⟨(j₁.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    have h := (cycleEdgeEquiv n hn).apply_symm_apply e₁
    exact congrArg Subtype.val h.symm
  have he₂ : e₂.1 = s(j₂, ⟨(j₂.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    have h := (cycleEdgeEquiv n hn).apply_symm_apply e₂
    exact congrArg Subtype.val h.symm
  rcases hrot (j₂.1 + n - j₁.1) with ⟨φ, hφ⟩
  refine ⟨φ, ?_⟩
  rw [he₁, he₂]
  have h1 : φ j₁ = j₂ := by
    apply Fin.ext
    rw [hφ j₁]
    have hj₁ := j₁.2; have hj₂ := j₂.2
    rw [show j₁.1 + (j₂.1 + n - j₁.1) = j₂.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj₂]
  have h2 : φ ⟨(j₁.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
      ⟨(j₂.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    rw [hφ]
    dsimp
    have hj₁ := j₁.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j₁.1 + 1 + (j₂.1 + n - j₁.1) = (j₂.1 + 1) + n by omega, Nat.add_mod_right]
  change s(φ j₁, φ ⟨(j₁.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) = _
  rw [h1, h2]

/-- Deleting the wrap-around edge `{n - 1, 0}` from `cycleGraph n` (`n ≥ 3`) yields `pathGraph n`
identically on `Fin n`. -/
def cycleGraph_deleteEdge_iso_pathGraph (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).deleteEdges {s(⟨n - 1, by omega⟩, ⟨0, by omega⟩)} ≃g pathGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by
    intro u v
    simp only [Equiv.refl_apply, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      cycleGraph, pathGraph]
    have hu := u.2; have hv := v.2
    constructor
    · rintro (h | h)
      · refine ⟨⟨Or.inl ?_, fun heq => by rw [heq] at h; omega⟩, ?_⟩
        · rw [← h]; exact Nat.mod_eq_of_lt (by omega)
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
          · have : u.1 = n - 1 := congrArg Fin.val hu'; omega
          · have : v.1 = n - 1 := congrArg Fin.val hv'
            have : u.1 = 0 := congrArg Fin.val hu'; omega
      · refine ⟨⟨Or.inr ?_, fun heq => by rw [heq] at h; omega⟩, ?_⟩
        · rw [← h]; exact Nat.mod_eq_of_lt (by omega)
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
          · have : u.1 = n - 1 := congrArg Fin.val hu'
            have : v.1 = 0 := congrArg Fin.val hv'; omega
          · have : v.1 = n - 1 := congrArg Fin.val hv'; omega
    · rintro ⟨⟨h1 | h2, _⟩, hne⟩
      · by_cases hulast : u.1 + 1 < n
        · left; rw [Nat.mod_eq_of_lt hulast] at h1; exact h1
        · exfalso
          have hue : u.1 = n - 1 := by omega
          have hve : v.1 = 0 := by
            rw [show u.1 + 1 = n by omega, Nat.mod_self] at h1; exact h1.symm
          exact hne (by
            have hu' : u = ⟨n - 1, by omega⟩ := Fin.ext hue
            have hv' : v = ⟨0, by omega⟩ := Fin.ext hve
            rw [hu', hv'])
      · by_cases hvlast : v.1 + 1 < n
        · right; rw [Nat.mod_eq_of_lt hvlast] at h2; exact h2
        · exfalso
          have hve : v.1 = n - 1 := by omega
          have hue : u.1 = 0 := by
            rw [show v.1 + 1 = n by omega, Nat.mod_self] at h2; exact h2.symm
          exact hne (by
            have hu' : u = ⟨0, by omega⟩ := Fin.ext hue
            have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext hve
            rw [Sym2.eq_swap]
            exact congrArg₂ (fun x y => s(x, y)) hv' hu')

/-- Infinite Cycle Multiplicity Law (Theorem 3.1 applied to `C_n`):
For every `n ≥ 3`, `A(C_n) = n · A(P_n)`. -/
theorem antimagicCount_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    antimagicCount (cycleGraph n) = n * antimagicCount (pathGraph n) := by
  let e0 : (cycleGraph n).edgeSet :=
    ⟨s(⟨n - 1, by omega⟩, ⟨0, by omega⟩),
      (cycleGraph n).mem_edgeSet.mpr ⟨Or.inl (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]),
        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
  rw [regular_edgeTransitive_deletion (cycleGraph n) (cycleGraph_isRegularOfDegree n hn)
    (cycleGraph_isEdgeTransitive n hn) e0, cycleGraph_edgeFinset_card n hn,
    antimagicCount_congr (cycleGraph_deleteEdge_iso_pathGraph n hn)]

/-- Infinite Cycle Normalized Density Law: For every `n ≥ 3`,
`A(C_n) / n! = A(P_n) / (n - 1)!`. -/
theorem normalizedAntimagicDensity_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    normalizedAntimagicDensity (cycleGraph n) = normalizedAntimagicDensity (pathGraph n) := by
  let e0 : (cycleGraph n).edgeSet :=
    ⟨s(⟨n - 1, by omega⟩, ⟨0, by omega⟩),
      (cycleGraph n).mem_edgeSet.mpr ⟨Or.inl (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]),
        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
  rw [regular_edgeTransitive_density (cycleGraph n) (cycleGraph_isRegularOfDegree n hn)
    (cycleGraph_isEdgeTransitive n hn) e0]
  unfold normalizedAntimagicDensity
  have hiso := cycleGraph_deleteEdge_iso_pathGraph n hn
  have hcard : ((cycleGraph n).deleteEdges {e0.1}).edgeFinset.card = (pathGraph n).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr (Iso.edgeEquiv hiso)
  rw [antimagicCount_congr hiso, hcard]

/-- Complete graph `K_n = (⊤ : SimpleGraph (Fin n))` is `(n - 1)`-regular. -/
theorem completeGraph_isRegularOfDegree (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
  intro v
  have hset : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    simp [SimpleGraph.top_adj, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

/-- Complete graph `K_n` has `C(n, 2)` edges. -/
theorem completeGraph_edgeFinset_card (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
  have hsum : (∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v) = n * (n - 1) := by
    simp_rw [completeGraph_isRegularOfDegree n _, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have h2 := two_mul_choose_two n
  omega

/-- Complete graph `K_n` is edge-transitive (every permutation of `Fin n` is an automorphism). -/
theorem completeGraph_isEdgeTransitive (n : ℕ) :
    IsEdgeTransitive (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := (⊤ : SimpleGraph (Fin n)).ne_of_adj ((⊤ : SimpleGraph (Fin n)).mem_edgeSet.mp he₁)
      have hcd : c ≠ d := (⊤ : SimpleGraph (Fin n)).ne_of_adj ((⊤ : SimpleGraph (Fin n)).mem_edgeSet.mp he₂)
      let σ₁ : Equiv.Perm (Fin n) := Equiv.swap a c
      let b' : Fin n := σ₁ b
      have hb'c : b' ≠ c := by
        intro h
        have : b = a := σ₁.injective (by simpa [b', σ₁] using h)
        exact hab this.symm
      let σ₂ : Equiv.Perm (Fin n) := Equiv.swap b' d
      let σ : Equiv.Perm (Fin n) := σ₁.trans σ₂
      let φ : (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin n)) :=
        { toEquiv := σ
          map_rel_iff' := fun {x y} => by simp [SimpleGraph.top_adj] }
      refine ⟨φ, ?_⟩
      change s(σ a, σ b) = s(c, d)
      have ha : σ a = c := by
        dsimp [σ, σ₁, σ₂]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb'c.symm hcd]
      have hb : σ b = d := by
        dsimp [σ, σ₂, b']
        exact Equiv.swap_apply_left b' d
      rw [ha, hb]

/-- Infinite Complete-Graph Multiplicity Law (Theorem 3.1 applied to `K_n`):
For every `n ≥ 2` and any edge `e0 : (⊤ : SimpleGraph (Fin n)).edgeSet`,
`A(K_n) = C(n, 2) · A(K_n - e0)`. -/
theorem antimagicCount_completeGraph (n : ℕ) (e0 : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    antimagicCount (⊤ : SimpleGraph (Fin n)) =
      Nat.choose n 2 * antimagicCount ((⊤ : SimpleGraph (Fin n)).deleteEdges {e0.1}) := by
  rw [regular_edgeTransitive_deletion (⊤ : SimpleGraph (Fin n)) (completeGraph_isRegularOfDegree n)
    (completeGraph_isEdgeTransitive n) e0, completeGraph_edgeFinset_card n]

/-- Infinite Complete-Graph Normalized Density Law: For every `n ≥ 2` and any edge `e0`,
`A(K_n) / C(n, 2)! = A(K_n - e0) / (C(n, 2) - 1)!`. -/
theorem normalizedAntimagicDensity_completeGraph (n : ℕ) (e0 : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    normalizedAntimagicDensity (⊤ : SimpleGraph (Fin n)) =
      normalizedAntimagicDensity ((⊤ : SimpleGraph (Fin n)).deleteEdges {e0.1}) :=
  regular_edgeTransitive_density (⊤ : SimpleGraph (Fin n)) (completeGraph_isRegularOfDegree n)
    (completeGraph_isEdgeTransitive n) e0

/-- H3a Star Extremality Law: For every `m ≥ 2`, EVERY bijective edge labeling of the star
`K_{1,m}` (`starGraph m`) is antimagic, so `A(K_{1,m}) = m!`. -/
theorem antimagicCount_starGraph (m : ℕ) (hm : 2 ≤ m) :
    antimagicCount (starGraph m) = Nat.factorial m := by
  have hall : ∀ f : EdgeLabeling (starGraph m),
      IsBijectiveEdgeLabeling (starGraph m) f → IsAntimagicLabeling (starGraph m) f := by
    intro f hf
    refine ⟨hf, ?_⟩
    have hf_bij := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective (starGraph m) f).mp hf
    have hcard := starGraph_edgeFinset_card m
    -- Leaf vertex sum equals its single incident edge label
    have hleaf : ∀ i : Fin m,
        vertexSum (starGraph m) f i.succ = f (starEdgeEquiv m i) := by
      intro i
      unfold vertexSum
      rw [← Fintype.sum_equiv (starEdgeEquiv m)
        (fun j => if i.succ ∈ ((starEdgeEquiv m j : (starGraph m).edgeSet) : Sym2 (Fin (m + 1)))
          then f (starEdgeEquiv m j) else 0) _ (fun _ => rfl)]
      rw [Finset.sum_eq_single i]
      · have hmem : i.succ ∈ ((starEdgeEquiv m i : (starGraph m).edgeSet) : Sym2 (Fin (m + 1))) := by
          change i.succ ∈ s((0 : Fin (m + 1)), i.succ)
          simp
        simp [hmem]
      · intro j _ hji
        have hnotmem : ¬(i.succ ∈ ((starEdgeEquiv m j : (starGraph m).edgeSet) : Sym2 (Fin (m + 1)))) := by
          change ¬(i.succ ∈ s((0 : Fin (m + 1)), j.succ))
          simp [Sym2.mem_iff, hji.symm]
        simp [hnotmem]
      · intro hi; exfalso; exact hi (Finset.mem_univ i)
    -- Center vertex sum equals ∑_{k=1}^m k = m(m+1)/2 > m (since m ≥ 2)
    have hcenter : vertexSum (starGraph m) f 0 > m := by
      unfold vertexSum
      have hall0 : ∀ e : (starGraph m).edgeSet, (0 : Fin (m + 1)) ∈ (e : Sym2 (Fin (m + 1))) := by
        intro e
        have heq := (starEdgeEquiv m).apply_symm_apply e
        rw [← heq]
        change (0 : Fin (m + 1)) ∈ s((0 : Fin (m + 1)), ((starEdgeEquiv m).symm e).succ)
        simp
      simp_rw [hall0, ite_true]
      -- Pick the two distinct edges with labels m and 1 (or just sum over Icc 1 m)
      have hsum_eq : (∑ e : (starGraph m).edgeSet, f e) = ∑ k ∈ Finset.Icc 1 m, k := by
        refine Finset.sum_bij (fun e _ => f e) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro e _
          have := hf_bij.1 e
          rwa [hcard] at this
        · intro a _ b _ hab; exact hf_bij.2 hab
        · intro k hk
          rw [← hcard] at hk
          rcases hf.2.2 hk with ⟨e, _, rfl⟩
          exact ⟨e, Finset.mem_univ e, rfl⟩
      rw [hsum_eq]
      have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hne : (1 : ℕ) ≠ m := by omega
      have hpair : ({1, m} : Finset ℕ) ⊆ Finset.Icc 1 m := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun k => k) hpair
      rw [Finset.sum_pair hne] at hle
      omega
    intro u v huv
    cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => rfl
      | succ j =>
        exfalso
        rw [hleaf j] at huv
        have hmem := hf_bij.1 (starEdgeEquiv m j)
        rw [hcard, Finset.mem_Icc] at hmem
        omega
    | succ i =>
      cases v using Fin.cases with
      | zero =>
        exfalso
        rw [hleaf i] at huv
        have hmem := hf_bij.1 (starEdgeEquiv m i)
        rw [hcard, Finset.mem_Icc] at hmem
        omega
      | succ j =>
        rw [hleaf i, hleaf j] at huv
        exact congrArg Fin.succ ((starEdgeEquiv m).injective (hf_bij.2 huv))
  unfold antimagicCount
  have heqv : { f : EdgeLabeling (starGraph m) // IsAntimagicLabeling (starGraph m) f } ≃
      { f : EdgeLabeling (starGraph m) // IsBijectiveEdgeLabeling (starGraph m) f } :=
    { toFun := fun ⟨f, hf⟩ => ⟨f, hf.1⟩
      invFun := fun ⟨f, hf⟩ => ⟨f, hall f hf⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heqv, card_bijectiveEdgeLabeling, starGraph_edgeFinset_card]

/-- H3a Star Normalized Density Law: For every `m ≥ 2`, `A(K_{1,m}) / m! = 1`. -/
theorem normalizedAntimagicDensity_starGraph (m : ℕ) (hm : 2 ≤ m) :
    normalizedAntimagicDensity (starGraph m) = 1 := by
  unfold normalizedAntimagicDensity
  rw [antimagicCount_starGraph m hm, starGraph_edgeFinset_card]
  have hne : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact div_self hne

end InfiniteFamilyLaws

/-! ## Section 3: Pure-Kernel Exact Multiplicity Counter & Concrete Certifications (`m1-report.md` §3) -/

section ExactMultiplicityCounter

/-- Insert `x` at every position of `ys` (pure structural recursion for kernel reduction). -/
def insertEverywhere {α : Type*} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

/-- All permutations of a list `xs` (pure structural recursion, zero `WellFounded.fix`). -/
def permsOf {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permsOf xs).flatMap (insertEverywhere x)

theorem mem_insertEverywhere_iff {α : Type*} (x : α) (ys l : List α) :
    l ∈ insertEverywhere x ys ↔ ∃ l₁ l₂, ys = l₁ ++ l₂ ∧ l = l₁ ++ x :: l₂ := by
  induction ys generalizing l with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨l₁, l₂, h1, h2⟩
      rcases List.append_eq_nil_iff.mp h1.symm with ⟨rfl, rfl⟩
      exact h2
  | cons y ys ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨l', hl', rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · rcases (ih l').mp hl' with ⟨l₁, l₂, rfl, rfl⟩
        exact ⟨y :: l₁, l₂, rfl, rfl⟩
    · rintro ⟨l₁, l₂, h1, h2⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at h1 h2
        left; rw [h2, h1]
      | cons a l₁' =>
        simp only [List.cons_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        right
        refine ⟨l₁' ++ x :: l₂, (ih _).mpr ⟨l₁', l₂, rfl, rfl⟩, by simp [h2]⟩

theorem insertEverywhere_nodup {α : Type*} (x : α) (ys : List α) (hx : x ∉ ys) :
    (insertEverywhere x ys).Nodup := by
  induction ys with
  | nil => simp [insertEverywhere]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [insertEverywhere, List.nodup_cons, List.mem_map]
    refine ⟨?_, (ih hx.2).map (fun _ _ h => (List.cons.inj h).2)⟩
    rintro ⟨l', _, hcons⟩
    exact hx.1 (List.cons.inj hcons).1.symm

theorem insertEverywhere_disjoint {α : Type*} (x : α) {ys₁ ys₂ : List α}
    (hx₁ : x ∉ ys₁) (hx₂ : x ∉ ys₂) (hne : ys₁ ≠ ys₂) :
    ∀ l, l ∈ insertEverywhere x ys₁ → l ∉ insertEverywhere x ys₂ := by
  intro l h₁ h₂
  rcases (mem_insertEverywhere_iff x ys₁ l).mp h₁ with ⟨a₁, b₁, rfl, rfl⟩
  rcases (mem_insertEverywhere_iff x ys₂ (a₁ ++ x :: b₁)).mp h₂ with ⟨a₂, b₂, rfl, heq⟩
  have hlen : a₁.length = a₂.length := by
    by_contra hlen_ne
    rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
    · have hget : (a₁ ++ x :: b₁)[a₁.length]'(by simp) = (a₂ ++ x :: b₂)[a₁.length]'(by simp; omega) := by
        simp [heq]
      simp only [List.getElem_append_right (le_rfl), Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_left hlt] at hget
      have hmem : x ∈ a₂ := by rw [hget]; exact List.getElem_mem _
      exact hx₂ (List.mem_append_left b₂ hmem)
    · have hget : (a₁ ++ x :: b₁)[a₂.length]'(by simp; omega) = (a₂ ++ x :: b₂)[a₂.length]'(by simp) := by
        simp [heq]
      simp only [List.getElem_append_left hgt, List.getElem_append_right (le_rfl), Nat.sub_self,
        List.getElem_cons_zero] at hget
      have hmem : x ∈ a₁ := by rw [← hget]; exact List.getElem_mem _
      exact hx₁ (List.mem_append_left b₁ hmem)
  have hap := List.append_inj heq hlen
  rcases hap with ⟨rfl, htail⟩
  rcases List.cons.inj htail with ⟨_, rfl⟩
  exact hne rfl

theorem mem_permsOf_iff {α : Type*} (xs p : List α) :
    p ∈ permsOf xs ↔ p.Perm xs := by
  induction xs generalizing p with
  | nil => simp [permsOf]
  | cons x xs ih =>
    simp only [permsOf, List.mem_flatMap, mem_insertEverywhere_iff, ih]
    constructor
    · rintro ⟨ys, hperm, l₁, l₂, rfl, rfl⟩
      exact List.perm_middle.trans (List.Perm.cons x hperm)
    · intro hperm
      have hx : x ∈ p := hperm.mem_iff.mpr List.mem_cons_self
      rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
      refine ⟨l₁ ++ l₂, ?_, l₁, l₂, rfl, rfl⟩
      have h1 : (x :: (l₁ ++ l₂)).Perm (x :: xs) := List.perm_middle.symm.trans hperm
      exact (List.perm_cons x).mp h1

theorem nodup_permsOf {α : Type*} (xs : List α) (hxs : xs.Nodup) :
    (permsOf xs).Nodup := by
  induction xs with
  | nil => simp [permsOf]
  | cons x xs ih =>
    rw [List.nodup_cons] at hxs
    simp only [permsOf]
    rw [List.nodup_flatMap]
    refine ⟨fun ys hys => ?_, ?_⟩
    · have hperm := (mem_permsOf_iff xs ys).mp hys
      exact insertEverywhere_nodup x ys (fun h => hxs.1 (hperm.mem_iff.mp h))
    · refine List.Pairwise.imp_of_mem ?_ (ih hxs.2)
      intro ys₁ ys₂ hys₁ hys₂ hne
      have h1 := (mem_permsOf_iff xs ys₁).mp hys₁
      have h2 := (mem_permsOf_iff xs ys₂).mp hys₂
      exact List.disjoint_left.mpr fun l hl =>
        insertEverywhere_disjoint x (fun h => hxs.1 (h1.mem_iff.mp h))
          (fun h => hxs.1 (h2.mem_iff.mp h)) hne l hl

/-- Computable vertex sum for an edge-listed graph under an edge-label list `p : List ℕ`. -/
def vertexSumList {n m : ℕ} (edges : Fin m → Fin n × Fin n) (p : List ℕ) (v : Fin n) : ℕ :=
  ((List.finRange m).map fun i =>
    if v = (edges i).1 ∨ v = (edges i).2 then p.getD i.1 0 else 0).sum

/-- Computable structural `Nodup` check on a `List ℕ`. -/
def listNodupBool : List ℕ → Bool
  | [] => true
  | a :: t => !(t.elem a) && listNodupBool t

theorem listNodupBool_eq_true_iff (l : List ℕ) :
    listNodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listNodupBool]
  | cons a t ih =>
    simp [listNodupBool, List.nodup_cons, ih]

/-- Computable antimagic predicate on an edge-label permutation `p : List ℕ`. -/
def isAntimagicList {n m : ℕ} (edges : Fin m → Fin n × Fin n) (p : List ℕ) : Bool :=
  listNodupBool ((List.finRange n).map (vertexSumList edges p))

/-- Pure-kernel exact antimagic multiplicity counter for any edge-listed graph `graphOfEdges edges`. -/
def countAntimagicEdges {n m : ℕ} (edges : Fin m → Fin n × Fin n) : ℕ :=
  ((permsOf (List.range' 1 m)).filter (isAntimagicList edges)).length

/-- Master Pure-Kernel Multiplicity Soundness Theorem:
`antimagicCount (graphOfEdges edges) = countAntimagicEdges edges`. -/
theorem antimagicCount_graphOfEdges_eq {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hstrict : ∀ i : Fin m, (edges i).1 < (edges i).2)
    (hinj : Function.Injective edges) :
    antimagicCount (graphOfEdges edges) = countAntimagicEdges edges := by
  let G := graphOfEdges edges
  let eEquiv : Fin m ≃ G.edgeSet := edgeEquivOfEdges edges hstrict hinj
  have hcard : G.edgeFinset.card = m := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr eEquiv, Fintype.card_fin]
  have hrange_nodup : (List.range' 1 m).Nodup := List.nodup_range'
  have hperms_nodup : (permsOf (List.range' 1 m)).Nodup := nodup_permsOf _ hrange_nodup
  have hfilt_nodup : ((permsOf (List.range' 1 m)).filter (isAntimagicList edges)).Nodup :=
    hperms_nodup.filter _
  -- Helper connecting vertexSumList to vertexSum
  have hsum_eq : ∀ (f : EdgeLabeling G) (v : Fin n),
      vertexSumList edges ((List.finRange m).map fun i => f (eEquiv i)) v =
        vertexSum G f v := by
    intro f v
    unfold vertexSumList vertexSum
    rw [← Fintype.sum_equiv eEquiv
      (fun i => if v ∈ ((eEquiv i : G.edgeSet) : Sym2 (Fin n)) then f (eEquiv i) else 0)
      _ (fun _ => rfl)]
    rw [← Fin.sum_univ_def]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    have hget : ((List.finRange m).map fun j => f (eEquiv j)).getD i.1 0 = f (eEquiv i) := by
      have hlt : i.1 < ((List.finRange m).map fun j => f (eEquiv j)).length := by simp
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
      rfl
    have hmem : v ∈ ((eEquiv i : G.edgeSet) : Sym2 (Fin n)) ↔
        v = (edges i).1 ∨ v = (edges i).2 := by
      change v ∈ ((edgeEquivOfEdges edges hstrict hinj i).1 : Sym2 (Fin n)) ↔ _
      rw [edgeEquivOfEdges_val]
      simp [Sym2.mem_iff]
    rw [hget]
    simp [hmem]
  -- Bijection between antimagic labelings of G and elements of the filtered permutation list
  let eqv : { f : EdgeLabeling G // IsAntimagicLabeling G f } ≃
      { p : List ℕ // p ∈ (permsOf (List.range' 1 m)).filter (isAntimagicList edges) } :=
    { toFun := fun ⟨f, hf⟩ =>
        let p := (List.finRange m).map fun i => f (eEquiv i)
        ⟨p, by
          rw [List.mem_filter, mem_permsOf_iff]
          have hf_bij := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf.1
          constructor
          · refine (List.perm_ext_iff_of_nodup ?_ hrange_nodup).mpr ?_
            · exact (List.nodup_finRange m).map (fun a b hab => eEquiv.injective (hf_bij.2 hab))
            · intro x
              simp only [p, List.mem_map, List.mem_finRange, true_and, List.mem_range']
              constructor
              · rintro ⟨i, rfl⟩
                have hmem := hf_bij.1 (eEquiv i)
                rw [hcard, Finset.mem_Icc] at hmem
                exact ⟨f (eEquiv i) - 1, by omega, by omega⟩
              · rintro ⟨k, hk, rfl⟩
                have hmem : 1 + k ∈ (Finset.Icc 1 G.edgeFinset.card : Set ℕ) := by
                  rw [hcard]; simp; omega
                rcases hf.1.2.2 hmem with ⟨ed, _, hed⟩
                exact ⟨eEquiv.symm ed, by simpa using hed⟩
          · rw [isAntimagicList, listNodupBool_eq_true_iff]
            have hmap : (List.finRange n).map (vertexSumList edges p) =
                (List.finRange n).map (vertexSum G f) :=
              List.map_congr_left fun v _ => hsum_eq f v
            rw [hmap]
            exact (List.nodup_finRange n).map hf.2⟩
      invFun := fun ⟨p, hp⟩ =>
        have hp_filt := List.mem_filter.mp hp
        have hperm : p.Perm (List.range' 1 m) := (mem_permsOf_iff _ p).mp hp_filt.1
        have hlen : p.length = m := by rw [hperm.length_eq, List.length_range']
        have hnodup : p.Nodup := hperm.nodup_iff.mpr hrange_nodup
        let f : EdgeLabeling G := fun ed => p.getD (eEquiv.symm ed).1 0
        have hp_eq : (List.finRange m).map (fun i => f (eEquiv i)) = p := by
          apply List.ext_getElem (by simp [hlen])
          intro k hk₁ hk₂
          simp only [List.getElem_map, List.getElem_finRange]
          dsimp [f]
          rw [Equiv.symm_apply_apply, List.getD_eq_getElem _ _ hk₂]
        ⟨f, by
          refine ⟨?_, ?_⟩
          · rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective, hcard]
            refine ⟨fun ed => ?_, fun a b hab => ?_⟩
            · dsimp [f]
              have hlt : (eEquiv.symm ed).1 < p.length := by omega
              rw [List.getD_eq_getElem _ _ hlt]
              have hmem : p[(eEquiv.symm ed).1]'hlt ∈ List.range' 1 m :=
                hperm.mem_iff.mp (List.getElem_mem hlt)
              rw [List.mem_range'] at hmem
              rcases hmem with ⟨k, hk, heq⟩
              rw [Finset.mem_Icc]; omega
            · dsimp [f] at hab
              have ha : (eEquiv.symm a).1 < p.length := by omega
              have hb : (eEquiv.symm b).1 < p.length := by omega
              rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
              have hidx := congrArg Fin.val
                ((List.nodup_iff_injective_getElem.mp hnodup)
                  (a₁ := ⟨(eEquiv.symm a).1, ha⟩) (a₂ := ⟨(eEquiv.symm b).1, hb⟩) hab)
              exact eEquiv.symm.injective (Fin.ext hidx)
          · have ham := (listNodupBool_eq_true_iff _).mp hp_filt.2
            have hmap : (List.finRange n).map (vertexSum G f) =
                (List.finRange n).map (vertexSumList edges p) :=
              List.map_congr_left fun v _ => by rw [← hsum_eq f v, hp_eq]
            rw [← hmap] at ham
            intro u v huv
            have hu : u.1 < ((List.finRange n).map (vertexSum G f)).length := by simp
            have hv : v.1 < ((List.finRange n).map (vertexSum G f)).length := by simp
            have hget : ((List.finRange n).map (vertexSum G f))[u.1]'hu =
                ((List.finRange n).map (vertexSum G f))[v.1]'hv := by
              simpa using huv
            have hidx := congrArg Fin.val
              ((List.nodup_iff_injective_getElem.mp ham)
                (a₁ := ⟨u.1, hu⟩) (a₂ := ⟨v.1, hv⟩) hget)
            exact Fin.ext hidx⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext ed
        dsimp only
        have hlt : (eEquiv.symm ed).1 < ((List.finRange m).map fun i => f (eEquiv i)).length := by
          simp
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
        simp
      right_inv := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        have hperm : p.Perm (List.range' 1 m) := (mem_permsOf_iff _ p).mp (List.mem_filter.mp hp).1
        have hlen : p.length = m := by rw [hperm.length_eq, List.length_range']
        apply List.ext_getElem (by simp [hlen])
        intro k hk₁ hk₂
        simp only [List.getElem_map, List.getElem_finRange, Equiv.symm_apply_apply]
        exact List.getD_eq_getElem p 0 hk₂ }
  unfold antimagicCount countAntimagicEdges
  rw [Nat.card_congr eqv]
  -- Card of `{ p // p ∈ L }` equals `L.length` when `L.Nodup`
  let L := (permsOf (List.range' 1 m)).filter (isAntimagicList edges)
  have hfin : Nat.card { p : List ℕ // p ∈ L } = L.toFinset.card := by
    have heq2 : { p : List ℕ // p ∈ L } ≃ { p : List ℕ // p ∈ L.toFinset } :=
      Equiv.subtypeEquivRight fun _ => (List.mem_toFinset).symm
    rw [Nat.card_congr heq2, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hfin, List.toFinset_card_of_nodup hfilt_nodup]

/-! ### Exact Pure-Kernel Multiplicity Certifications (`m1-report.md` §3) -/

/-- Canonical edge lists for `P_3, P_4, P_5, P_6` and `K_4 - e`. -/
def pathEdges (n : ℕ) : Fin (n - 1) → Fin n × Fin n :=
  fun i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)

def k4MinusEEdges : Fin 5 → Fin 4 × Fin 4 :=
  ![(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- `graphOfEdges (pathEdges n)` equals `pathGraph n` identically for `n ≥ 1`. -/
def pathGraphIsoGraphOfEdges (n : ℕ) (hn : 1 ≤ n) :
    pathGraph n ≃g graphOfEdges (pathEdges n) where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by
    intro u v
    simp only [Equiv.refl_apply, graphOfEdges, pathGraph, pathEdges]
    have hu := u.2; have hv := v.2
    constructor
    · rintro ⟨⟨i, h | h⟩, _⟩
      · left
        have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) h
        have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) h
        dsimp at h1 h2; omega
      · right
        have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) h
        have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) h
        dsimp at h1 h2; omega
    · rintro (h | h)
      · refine ⟨⟨⟨u.1, by omega⟩, Or.inl (Prod.ext (Fin.ext rfl) (Fin.ext h))⟩,
          fun heq => by rw [heq] at h; omega⟩
      · refine ⟨⟨⟨v.1, by omega⟩, Or.inr (Prod.ext (Fin.ext rfl) (Fin.ext h))⟩,
          fun heq => by rw [heq] at h; omega⟩

/-- `(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}` equals `graphOfEdges k4MinusEEdges`. -/
def k4MinusEIsoGraphOfEdges :
    (⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 1)} ≃g graphOfEdges k4MinusEEdges where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- `A(P_3) = 2` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_3 : antimagicCount (pathGraph 3) = 2 := by
  rw [antimagicCount_congr (pathGraphIsoGraphOfEdges 3 (by omega)),
    antimagicCount_graphOfEdges_eq (pathEdges 3) (by decide) (by decide)]
  decide

/-- `A(C_3) = 6` (`= 3 · A(P_3)`, exact via Theorem 3.1). -/
theorem antimagicCount_cycleGraph_3 : antimagicCount (cycleGraph 3) = 6 := by
  rw [antimagicCount_cycleGraph 3 (by omega), antimagicCount_pathGraph_3]

/-- `A(P_4) = 2` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_4 : antimagicCount (pathGraph 4) = 2 := by
  rw [antimagicCount_congr (pathGraphIsoGraphOfEdges 4 (by omega)),
    antimagicCount_graphOfEdges_eq (pathEdges 4) (by decide) (by decide)]
  decide

/-- `A(C_4) = 8` (`= 4 · A(P_4)`, exact via Theorem 3.1). -/
theorem antimagicCount_cycleGraph_4 : antimagicCount (cycleGraph 4) = 8 := by
  rw [antimagicCount_cycleGraph 4 (by omega), antimagicCount_pathGraph_4]

/-- `A(K_{1,3}) = 6` (`= 3!`, exact via `antimagicCount_starGraph`). -/
theorem antimagicCount_starGraph_3 : antimagicCount (starGraph 3) = 6 := by
  rw [antimagicCount_starGraph 3 (by omega)]; decide

/-- `A(Paw) = 8` (exact pure-kernel certificate). -/
theorem antimagicCount_pawGraph : antimagicCount pawGraph = 8 := by
  rw [antimagicCount_graphOfEdges_eq pawEdges (by decide) (by decide)]
  decide

/-- `A(P_5) = 6` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_5 : antimagicCount (pathGraph 5) = 6 := by
  rw [antimagicCount_congr (pathGraphIsoGraphOfEdges 5 (by omega)),
    antimagicCount_graphOfEdges_eq (pathEdges 5) (by decide) (by decide)]
  decide

/-- `A(C_5) = 30` (`= 5 · A(P_5)`, exact via Theorem 3.1). -/
theorem antimagicCount_cycleGraph_5 : antimagicCount (cycleGraph 5) = 30 := by
  rw [antimagicCount_cycleGraph 5 (by omega), antimagicCount_pathGraph_5]

/-- `A(K_{1,4}) = 24` (`= 4!`, exact via `antimagicCount_starGraph`). -/
theorem antimagicCount_starGraph_4 : antimagicCount (starGraph 4) = 24 := by
  rw [antimagicCount_starGraph 4 (by omega)]; decide

/-- `A(Tadpole_{3,2}) = 30` (exact pure-kernel certificate). -/
theorem antimagicCount_tadpole32Graph : antimagicCount tadpole32Graph = 30 := by
  rw [antimagicCount_graphOfEdges_eq tadpole32Edges (by decide) (by decide)]
  decide

/-- `A(Banner) = A(Tadpole_{4,1}) = 48` (exact pure-kernel certificate). -/
theorem antimagicCount_bannerGraph : antimagicCount bannerGraph = 48 := by
  rw [antimagicCount_graphOfEdges_eq bannerEdges (by decide) (by decide)]
  decide

/-- `A(K_4 - e) = 40` (exact pure-kernel certificate). -/
theorem antimagicCount_K4_minus_e :
    antimagicCount ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 1)}) = 40 := by
  rw [antimagicCount_congr k4MinusEIsoGraphOfEdges,
    antimagicCount_graphOfEdges_eq k4MinusEEdges (by decide) (by decide)]
  decide

/-- `A(K_4) = 240` (`= C(4, 2) · A(K_4 - e) = 6 · 40`, exact via Theorem 3.1). -/
theorem antimagicCount_K4 : antimagicCount (⊤ : SimpleGraph (Fin 4)) = 240 := by
  let e0 : (⊤ : SimpleGraph (Fin 4)).edgeSet :=
    ⟨s((0 : Fin 4), 1), (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mpr (by decide)⟩
  rw [antimagicCount_completeGraph 4 e0, antimagicCount_K4_minus_e]
  decide

/-- `A(P_6) = 16` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_6 : antimagicCount (pathGraph 6) = 16 := by
  rw [antimagicCount_congr (pathGraphIsoGraphOfEdges 6 (by omega)),
    antimagicCount_graphOfEdges_eq (pathEdges 6) (by decide) (by decide)]
  decide

/-- `A(C_6) = 96` (`= 6 · A(P_6)`, exact via Theorem 3.1). -/
theorem antimagicCount_cycleGraph_6 : antimagicCount (cycleGraph 6) = 96 := by
  rw [antimagicCount_cycleGraph 6 (by omega), antimagicCount_pathGraph_6]

/-- `H3b` Normalized-Density Trichotomy & `H3c` Plateau Witness Theorem (`m1-report.md` §3.2):
Fixed-order edge addition exhibits all three normalized-density behaviors:
1. Strict increase (`P_5 → Banner`: `1/4 < 2/5`),
2. Non-regular equality (`P_4 → Paw`: `1/3 = 1/3`, and `P_5 → Tadpole_{3,2}`: `1/4 = 1/4`),
3. Strict decrease (`K_{1,3} → Paw`: `1 > 1/3`),
while pendant-leaf attachment exhibits the `P_3 → P_4` plateau `A(P_3) = A(P_4) = 2`. -/
theorem normalizedDensity_trichotomy_witnesses :
    normalizedAntimagicDensity (pathGraph 5) < normalizedAntimagicDensity bannerGraph ∧
    normalizedAntimagicDensity (pathGraph 4) = normalizedAntimagicDensity pawGraph ∧
    normalizedAntimagicDensity (pathGraph 5) = normalizedAntimagicDensity tadpole32Graph ∧
    normalizedAntimagicDensity pawGraph < normalizedAntimagicDensity (starGraph 3) ∧
    antimagicCount (pathGraph 3) = antimagicCount (pathGraph 4) := by
  have hcP4 : (pathGraph 4).edgeFinset.card = 3 := by decide
  have hcP5 : (pathGraph 5).edgeFinset.card = 4 := by decide
  have hcPaw : pawGraph.edgeFinset.card = 4 := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr pawEdgeEquiv, Fintype.card_fin]
  have hcTad : tadpole32Graph.edgeFinset.card = 5 := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr tadpole32EdgeEquiv, Fintype.card_fin]
  have hcBan : bannerGraph.edgeFinset.card = 5 := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr bannerEdgeEquiv, Fintype.card_fin]
  have hf3 : Nat.factorial 3 = 6 := rfl
  have hf4 : Nat.factorial 4 = 24 := rfl
  have hf5 : Nat.factorial 5 = 120 := rfl
  unfold normalizedAntimagicDensity
  rw [antimagicCount_pathGraph_3, antimagicCount_pathGraph_4, antimagicCount_pathGraph_5,
    antimagicCount_pawGraph, antimagicCount_tadpole32Graph, antimagicCount_bannerGraph,
    antimagicCount_starGraph_3, hcP4, hcP5, hcPaw, hcTad, hcBan, starGraph_edgeFinset_card,
    hf3, hf4, hf5]
  norm_num

end ExactMultiplicityCounter

end HartsfieldAntimagic
