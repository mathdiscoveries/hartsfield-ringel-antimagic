/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.Tauto

/-!
# Hartsfield–Ringel Antimagic Labelings and Balanced Signed Antimagic (BSA) Cores

Core definitions for the Hartsfield–Ringel (1990) antimagic graph labeling conjecture,
finite antimagic labeling multiplicity `antimagicCount G`, modular `ZMod (m + 1)`-antimagic
labelings, and Balanced Signed Antimagic (`BSA`) core trees (`Definition 1.1`).

All definitions act directly on finite `SimpleGraph V` instances without artificial proxies.
-/

@[expose] public section

open Finset

namespace HartsfieldAntimagic

section AntimagicCore

variable {V : Type*}

/-- An edge labeling of a simple graph `G` assigning a natural number to every edge. -/
abbrev EdgeLabeling (G : SimpleGraph V) : Type _ := G.edgeSet → ℕ

/-- An edge labeling `f : G.edgeSet → ℕ` is bijective if it maps `G.edgeSet` bijectively
onto `{1, ..., m}` where `m = G.edgeFinset.card`. -/
def IsBijectiveEdgeLabeling (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) : Prop :=
  Set.BijOn f Set.univ (Finset.Icc 1 G.edgeFinset.card : Set ℕ)

/-- The vertex sum `s_f(v) = ∑_{e ∋ v} f(e)` of an edge labeling `f` at vertex `v`. -/
def vertexSum [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) (v : V) : ℕ :=
  ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then f e else 0

/-- A Hartsfield–Ringel antimagic labeling of `G`: a bijective edge labeling onto
`{1, ..., m}` whose vertex sums `vertexSum G f` are pairwise distinct. -/
def IsAntimagicLabeling [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) : Prop :=
  IsBijectiveEdgeLabeling G f ∧ Function.Injective (vertexSum G f)

/-- A graph `G` is antimagic if it admits an antimagic labeling. -/
def IsAntimagic [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  ∃ f : EdgeLabeling G, IsAntimagicLabeling G f

/-- A modular `ZMod (m + 1)`-antimagic labeling of `G` (`m = |E(G)|`): a bijective edge
labeling onto `{1, ..., m}` whose vertex sums reduced modulo `m + 1` are bijective onto
`ZMod (m + 1)`. -/
def IsModAntimagicLabeling [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) : Prop :=
  IsBijectiveEdgeLabeling G f ∧
    Function.Bijective (fun v : V => (vertexSum G f v : ZMod (G.edgeFinset.card + 1)))

/-- The exact finite multiplicity `A(G)` of antimagic labelings of `G`. -/
noncomputable def antimagicCount [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ :=
  Nat.card { f : EdgeLabeling G // IsAntimagicLabeling G f }

/-- A modular `ZMod (m + 1)`-antimagic labeling is in particular Hartsfield–Ringel antimagic. -/
theorem IsModAntimagicLabeling.isAntimagicLabeling [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {f : EdgeLabeling G} (hf : IsModAntimagicLabeling G f) :
    IsAntimagicLabeling G f := by
  refine ⟨hf.1, ?_⟩
  intro u v huv
  apply hf.2.1
  simp [huv]

/-- Characterization of `IsBijectiveEdgeLabeling`: since `G.edgeSet` and `Icc 1 m` have equal
finite cardinality `m`, mapping into `Icc 1 m` plus injectivity suffices. -/
theorem isBijectiveEdgeLabeling_iff_mapsTo_and_injective (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : EdgeLabeling G) :
    IsBijectiveEdgeLabeling G f ↔
      (∀ e : G.edgeSet, f e ∈ Finset.Icc 1 G.edgeFinset.card) ∧ Function.Injective f := by
  constructor
  · intro hf
    exact ⟨fun e => hf.1 (Set.mem_univ e),
      fun a b hab => hf.2.1 (Set.mem_univ a) (Set.mem_univ b) hab⟩
  · rintro ⟨hmem, hinj⟩
    refine ⟨fun e _ => hmem e, fun a _ b _ hab => hinj hab, ?_⟩
    have hsub : Finset.univ.image f ⊆ Finset.Icc 1 G.edgeFinset.card := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact hmem e
    have hcard : (Finset.univ.image f).card = (Finset.Icc 1 G.edgeFinset.card).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, SimpleGraph.card_edgeSet,
        Nat.card_Icc]
      omega
    have heq : Finset.univ.image f = Finset.Icc 1 G.edgeFinset.card :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro y hy
    have hy' : y ∈ Finset.univ.image f := by
      rw [heq]
      exact hy
    rcases Finset.mem_image.mp hy' with ⟨e, _, rfl⟩
    exact ⟨e, Set.mem_univ e, rfl⟩

/-- `vertexSum` equals the sum over the graph's `incidenceFinset v`. -/
theorem vertexSum_eq_sum_incidenceFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : EdgeLabeling G) (v : V) :
    vertexSum G f v =
      ∑ e ∈ (G.incidenceFinset v).attach,
        f ⟨e.1, (G.mem_incidenceFinset.mp e.2).1⟩ := by
  unfold vertexSum
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e he => ⟨e.1, ?_⟩) ?_ ?_ ?_ ?_
  · rw [Finset.mem_filter] at he
    exact G.mem_incidenceFinset.mpr ⟨e.2, he.2⟩
  · intro _ _; exact Finset.mem_attach _ _
  · intro a _ b _ hab
    exact Subtype.ext (Subtype.mk.inj hab)
  · intro b _
    have hb := G.mem_incidenceFinset.mp b.2
    refine ⟨⟨b.1, hb.1⟩, ?_, rfl⟩
    simp [hb.2]
  · intro _ _; rfl

/-- Summing `1` over edges incident to `v` gives `G.degree v`. -/
theorem vertexSum_const_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    vertexSum G (fun _ => 1) v = G.degree v := by
  rw [vertexSum_eq_sum_incidenceFinset]
  simp [SimpleGraph.card_incidenceFinset_eq_degree]

/-- `vertexSum` equals the sum over `G.neighborFinset v`. -/
theorem vertexSum_eq_sum_neighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : EdgeLabeling G) (v : V) :
    vertexSum G f v =
      ∑ w ∈ (G.neighborFinset v).attach,
        f ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩ := by
  rw [vertexSum_eq_sum_incidenceFinset]
  refine Finset.sum_bij
    (fun e _ => ⟨Sym2.Mem.other (G.mem_incidenceFinset.mp e.2).2, ?_⟩)
    (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
  · have he := G.mem_incidenceFinset.mp e.2
    have hmem : s(v, Sym2.Mem.other he.2) ∈ G.edgeSet := by
      rw [Sym2.other_spec he.2]
      exact he.1
    exact (G.mem_neighborFinset v _).mpr (G.mem_edgeSet.mp hmem)
  · intro a _ b _ hab
    have ha := G.mem_incidenceFinset.mp a.2
    have hb := G.mem_incidenceFinset.mp b.2
    have hval : Sym2.Mem.other ha.2 = Sym2.Mem.other hb.2 := congrArg Subtype.val hab
    apply Subtype.ext
    rw [← Sym2.other_spec ha.2, ← Sym2.other_spec hb.2, hval]
  · intro w _
    have hw := (G.mem_neighborFinset v w.1).mp w.2
    have hinc : s(v, w.1) ∈ G.incidenceFinset v :=
      G.mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr hw, Sym2.mem_mk_left v w.1⟩
    refine ⟨⟨s(v, w.1), hinc⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    have hspec := Sym2.other_spec (G.mem_incidenceFinset.mp hinc).2
    rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e _
    have he := G.mem_incidenceFinset.mp e.2
    congr 1
    exact Subtype.ext (Sym2.other_spec he.2).symm

/-- Bijective edge labelings of `G` are in canonical equivalence with permutations
`G.edgeSet ≃ Fin G.edgeFinset.card`. -/
noncomputable def bijectiveLabelingEquivPerm (G : SimpleGraph V) [Fintype G.edgeSet] :
    { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f } ≃
      (G.edgeSet ≃ Fin G.edgeFinset.card) where
  toFun := fun ⟨f, hf⟩ =>
    let g : G.edgeSet → Fin G.edgeFinset.card := fun e =>
      ⟨f e - 1, by
        have hmem := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf |>.1 e
        rw [Finset.mem_Icc] at hmem
        omega⟩
    have hginj : Function.Injective g := by
      intro a b hab
      have ha := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf |>.1 a
      have hb := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf |>.1 b
      rw [Finset.mem_Icc] at ha hb
      have hval : f a - 1 = f b - 1 := congrArg Fin.val hab
      exact (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf |>.2 (by omega)
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by rw [SimpleGraph.card_edgeSet, Fintype.card_fin]⟩)
  invFun := fun σ =>
    ⟨fun e => (σ e : ℕ) + 1, by
      rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective]
      refine ⟨fun e => ?_, fun a b hab => σ.injective (Fin.ext (by dsimp at hab; omega))⟩
      rw [Finset.mem_Icc]
      exact ⟨by omega, (σ e).2⟩⟩
  left_inv := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    funext e
    have hmem := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf |>.1 e
    rw [Finset.mem_Icc] at hmem
    dsimp
    omega
  right_inv := by
    intro σ
    ext e
    simp

/-- The type of bijective edge labelings of a finite graph is finite. -/
instance finite_bijectiveEdgeLabeling (G : SimpleGraph V) [Fintype G.edgeSet] :
    Finite { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f } :=
  Finite.of_equiv _ (bijectiveLabelingEquivPerm G).symm

/-- The type of antimagic labelings of a finite graph is finite. -/
instance finite_antimagicLabeling [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Finite { f : EdgeLabeling G // IsAntimagicLabeling G f } := by
  let emb : { f : EdgeLabeling G // IsAntimagicLabeling G f } →
      { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f } := fun x => ⟨x.1, x.2.1⟩
  have hinj : Function.Injective emb := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    have hval : f = g := congrArg Subtype.val h
    exact Subtype.ext hval
  exact Finite.of_injective emb hinj

/-- Equivalence between antimagic labelings of `G` and edge-index bijections `G.edgeSet ≃ Fin m`
with injective vertex sums. -/
noncomputable def antimagicLabelingEquivPerm [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    { f : EdgeLabeling G // IsAntimagicLabeling G f } ≃
      { σ : G.edgeSet ≃ Fin G.edgeFinset.card //
        Function.Injective (fun v : V =>
          ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then (σ e : ℕ) + 1 else 0) } where
  toFun := fun ⟨f, hf⟩ =>
    ⟨bijectiveLabelingEquivPerm G ⟨f, hf.1⟩, by
      have heq : (fun v : V => ∑ e : G.edgeSet,
          if v ∈ (e : Sym2 V) then ((bijectiveLabelingEquivPerm G ⟨f, hf.1⟩ e : ℕ) + 1) else 0) =
          vertexSum G f := by
        funext v
        unfold vertexSum
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · have hmem := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf.1 |>.1 e
          rw [Finset.mem_Icc] at hmem
          dsimp [bijectiveLabelingEquivPerm]
          omega
        · rfl
      rw [heq]
      exact hf.2⟩
  invFun := fun ⟨σ, hσ⟩ =>
    ⟨fun e => (σ e : ℕ) + 1,
      ⟨(bijectiveLabelingEquivPerm G).symm σ |>.2, hσ⟩⟩
  left_inv := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    funext e
    have hmem := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf.1 |>.1 e
    rw [Finset.mem_Icc] at hmem
    dsimp [bijectiveLabelingEquivPerm]
    omega
  right_inv := by
    rintro ⟨σ, hσ⟩
    apply Subtype.ext
    exact (bijectiveLabelingEquivPerm G).right_inv σ

/-- The number of bijective edge labelings of `G` is `m!`. -/
theorem card_bijectiveEdgeLabeling (G : SimpleGraph V) [Fintype G.edgeSet] :
    Nat.card { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f } =
      Nat.factorial G.edgeFinset.card := by
  let e : G.edgeSet ≃ Fin G.edgeFinset.card :=
    Fintype.equivFinOfCardEq (SimpleGraph.card_edgeSet)
  let eqv : (G.edgeSet ≃ Fin G.edgeFinset.card) ≃ Equiv.Perm (Fin G.edgeFinset.card) :=
    Equiv.equivCongr e (Equiv.refl _)
  rw [Nat.card_congr (bijectiveLabelingEquivPerm G), Nat.card_congr eqv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Trivially `A(G) ≤ m!`. -/
theorem antimagicCount_le_factorial [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    antimagicCount G ≤ Nat.factorial G.edgeFinset.card := by
  rw [antimagicCount, ← card_bijectiveEdgeLabeling G]
  refine Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2.1⟩) ?_
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

/-- `A(G) ≥ 1` if and only if `G` is antimagic. -/
theorem antimagicCount_pos_iff [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    0 < antimagicCount G ↔ IsAntimagic G := by
  unfold antimagicCount IsAntimagic
  rw [Nat.card_pos_iff]
  exact ⟨fun ⟨⟨f, hf⟩, _⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨⟨f, hf⟩, inferInstance⟩⟩

/-- Transporting an edge labeling along a graph isomorphism `φ : G ≃g H`. -/
def Iso.edgeEquiv {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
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

/-- Graph isomorphisms preserve `IsAntimagic` and exact multiplicity `antimagicCount`. -/
theorem antimagicCount_congr {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (φ : G ≃g H) : antimagicCount G = antimagicCount H := by
  unfold antimagicCount
  have hcard : G.edgeFinset.card = H.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr (Iso.edgeEquiv φ)
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨f, hf⟩ => ⟨fun e => f ((Iso.edgeEquiv φ).symm e), ?_⟩
      invFun := fun ⟨g, hg⟩ => ⟨fun e => g (Iso.edgeEquiv φ e), ?_⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun e => by simp)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (funext fun e => by simp) }
  · have hf1 := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf.1
    refine ⟨?_, ?_⟩
    · rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective]
      refine ⟨fun e => ?_, fun a b hab => (Iso.edgeEquiv φ).symm.injective (hf1.2 hab)⟩
      rw [← hcard]
      exact hf1.1 _
    · intro u v huv
      have hsum : ∀ w : W, vertexSum H (fun e => f ((Iso.edgeEquiv φ).symm e)) w =
          vertexSum G f (φ.symm w) := by
        intro w
        unfold vertexSum
        refine Fintype.sum_equiv (Iso.edgeEquiv φ).symm _ _ fun e => ?_
        have hmem : w ∈ (e : Sym2 W) ↔
            φ.symm w ∈ (((Iso.edgeEquiv φ).symm e : G.edgeSet) : Sym2 V) := by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ x y => simp [Iso.edgeEquiv]
        simp [hmem]
      rw [hsum u, hsum v] at huv
      exact φ.symm.injective (hf.2 huv)
  · have hg1 := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective H g).mp hg.1
    refine ⟨?_, ?_⟩
    · rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective]
      refine ⟨fun e => ?_, fun a b hab => (Iso.edgeEquiv φ).injective (hg1.2 hab)⟩
      rw [hcard]
      exact hg1.1 _
    · intro u v huv
      have hsum : ∀ w : V, vertexSum G (fun e => g (Iso.edgeEquiv φ e)) w =
          vertexSum H g (φ w) := by
        intro w
        unfold vertexSum
        refine Fintype.sum_equiv (Iso.edgeEquiv φ) _ _ fun e => ?_
        have hmem : w ∈ (e : Sym2 V) ↔
            φ w ∈ ((Iso.edgeEquiv φ e : H.edgeSet) : Sym2 W) := by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ x y => simp [Iso.edgeEquiv]
        simp [hmem]
      rw [hsum u, hsum v] at huv
      exact φ.injective (hg.2 huv)

end AntimagicCore

section BSACore

variable {V : Type*}

/-- The punctured symmetric signed shell `S_q = {-q, ..., -1} ∪ {1, ..., q} ⊂ ℤ`. -/
def signedShell (q : ℕ) : Finset ℤ :=
  (Finset.Icc (-(q : ℤ)) (q : ℤ)).erase 0

/-- The full symmetric signed interval `[-q, q] = {-q, ..., 0, ..., q} ⊂ ℤ`. -/
def signedInterval (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(q : ℤ)) (q : ℤ)

/-- Cardinality of `signedInterval q` is `2q + 1`. -/
theorem card_signedInterval (q : ℕ) : (signedInterval q).card = 2 * q + 1 := by
  unfold signedInterval
  rw [Int.card_Icc]
  omega

/-- Cardinality of `signedShell q` is `2q`. -/
theorem card_signedShell (q : ℕ) : (signedShell q).card = 2 * q := by
  unfold signedShell
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

/-- Membership characterization for `signedShell q`. -/
theorem mem_signedShell {q : ℕ} {z : ℤ} :
    z ∈ signedShell q ↔ -(q : ℤ) ≤ z ∧ z ≤ (q : ℤ) ∧ z ≠ 0 := by
  unfold signedShell
  rw [Finset.mem_erase, Finset.mem_Icc]
  tauto

/-- Membership characterization for `signedInterval q`. -/
theorem mem_signedInterval {q : ℕ} {z : ℤ} :
    z ∈ signedInterval q ↔ -(q : ℤ) ≤ z ∧ z ≤ (q : ℤ) :=
  Finset.mem_Icc

/-- A signed integer edge labeling `ψ : G.edgeSet → ℤ`. -/
abbrev SignedEdgeLabeling (G : SimpleGraph V) : Type _ := G.edgeSet → ℤ

/-- The signed vertex sum `σ_ψ(v) = ∑_{e ∋ v} ψ(e) ∈ ℤ`. -/
def signedVertexSum [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (ψ : SignedEdgeLabeling G) (v : V) : ℤ :=
  ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then ψ e else 0

/-- Definition 1.1 (Balanced Signed Antimagic labeling):
A tree `T₁` on `2q` edges (`q ≥ 1`, `2q + 1` vertices) with a bijection `ψ : E₁ → S_q`
whose signed vertex sums `σ_ψ` map `V₁` bijectively onto `[-q, q]`. -/
structure IsBSALabeling [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : ℕ) (ψ : SignedEdgeLabeling G) : Prop where
  pos_q : 1 ≤ q
  isTree : G.IsTree
  card_edges : G.edgeFinset.card = 2 * q
  card_verts : Fintype.card V = 2 * q + 1
  edge_bij : Set.BijOn ψ Set.univ (signedShell q : Set ℤ)
  sum_bij : Set.BijOn (signedVertexSum G ψ) Set.univ (signedInterval q : Set ℤ)

/-- Definition 1.1: A tree `G` is a Balanced Signed Antimagic (`BSA`) core with parameter `q`
if it admits a BSA labeling `ψ`. -/
def IsBSACore [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : ℕ) : Prop :=
  ∃ ψ : SignedEdgeLabeling G, IsBSALabeling G q ψ

/-- Helper to construct `Set.BijOn` from a finite type into a `Finset` of matching cardinality
using only membership and injectivity. -/
theorem bijOn_finset_of_mapsTo_and_injective {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (S : Finset β) (hcard : Fintype.card α = S.card)
    (hmem : ∀ a : α, f a ∈ S) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (S : Set β) := by
  refine ⟨fun a _ => hmem a, fun a _ b _ hab => hinj hab, ?_⟩
  have hsub : Finset.univ.image f ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact hmem a
  have himg_card : (Finset.univ.image f).card = S.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  have heq : Finset.univ.image f = S :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq himg_card.symm)
  intro y hy
  have hy' : y ∈ Finset.univ.image f := by
    rw [heq]
    exact hy
  rcases Finset.mem_image.mp hy' with ⟨a, _, rfl⟩
  exact ⟨a, Set.mem_univ a, rfl⟩

/-- `signedVertexSum` equals the sum over `G.neighborFinset v`. -/
theorem signedVertexSum_eq_sum_neighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ψ : SignedEdgeLabeling G) (v : V) :
    signedVertexSum G ψ v =
      ∑ w ∈ (G.neighborFinset v).attach,
        ψ ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩ := by
  unfold signedVertexSum
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun e he => ⟨Sym2.Mem.other (Finset.mem_filter.mp he).2, ?_⟩)
    (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
  · have hmem_e : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp he).2
    have hmem : s(v, Sym2.Mem.other hmem_e) ∈ G.edgeSet := by
      rw [Sym2.other_spec hmem_e]
      exact e.2
    exact (G.mem_neighborFinset v _).mpr (G.mem_edgeSet.mp hmem)
  · intro a ha b hb hab
    have hma : v ∈ (a : Sym2 V) := (Finset.mem_filter.mp ha).2
    have hmb : v ∈ (b : Sym2 V) := (Finset.mem_filter.mp hb).2
    have hval : Sym2.Mem.other hma = Sym2.Mem.other hmb := congrArg Subtype.val hab
    apply Subtype.ext
    rw [← Sym2.other_spec hma, ← Sym2.other_spec hmb, hval]
  · intro w _
    have hw := (G.mem_neighborFinset v w.1).mp w.2
    have hmem_s : v ∈ s(v, w.1) := Sym2.mem_mk_left v w.1
    refine ⟨⟨s(v, w.1), G.mem_edgeSet.mpr hw⟩, ?_, ?_⟩
    · simp
    · apply Subtype.ext
      have hspec := Sym2.other_spec hmem_s
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  · intro e he
    have hmem_e : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp he).2
    congr 1
    exact Subtype.ext (Sym2.other_spec hmem_e).symm

end BSACore

end HartsfieldAntimagic
