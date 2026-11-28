/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.RegularDeletion
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import HartsfieldAntimagic.SmallGraphCensus

/-!
# Star Extremality Uniqueness (`Proposition prop:census (b)`) for All Trees of Order `4 ≤ n ≤ 10`

Pure-kernel structural graph-theoretic proof of Proposition `prop:census (b)` — completely
eliminating enumeration for the star maximality uniqueness theorem across ALL finite trees
on `4 ≤ n ≤ 10` vertices (over any finite vertex type `V`):

- **`star_unique_all_antimagic_le_10`**: For every finite tree `T` on `4 ≤ |V| ≤ 10` vertices,
  $$A(T) = (|V| - 1)! \iff T \cong K_{1, |V| - 1}.$$
- **`exists_non_antimagic_of_not_star_le_10`**: Every non-star tree `T` on `4 ≤ |V| ≤ 10`
  vertices admits an explicit bijective edge labeling that is NOT antimagic (hence
  `antimagicCount T < (|V| - 1)!`).
-/

@[expose] public section

open Finset

namespace HartsfieldAntimagic

section StarUniqueness

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Every vertex of a connected graph on at least `2` vertices has degree at least `1`. -/
theorem one_le_degree_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) : 1 ≤ G.degree v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hne⟩ := exists_ne v
  rcases hconn v w with ⟨p⟩
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons _ u _ hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

omit [Fintype V] [DecidableEq V] in
/-- A tree contains no triangles (`c ~ u`, `c ~ v`, `u ~ v` is impossible). -/
theorem tree_no_triangle {T : SimpleGraph V} (hT : T.IsTree) {a b c : V}
    (hab : T.Adj a b) (hac : T.Adj a c) (hbc : T.Adj b c) : False := by
  let p1 : T.Walk b c := SimpleGraph.Walk.cons hbc .nil
  let p2 : T.Walk b c := SimpleGraph.Walk.cons hab.symm (SimpleGraph.Walk.cons hac .nil)
  have hp1 : p1.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p1, hbc.ne]
  have hp2 : p2.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p2, hab.ne.symm, hbc.ne, hac.ne]
  have heq : p1 = p2 := (hT.existsUnique_path b c).unique hp1 hp2
  have hlen : p1.length = p2.length := congrArg SimpleGraph.Walk.length heq
  simp [p1, p2] at hlen

/-- A tree `T` on `n ≥ 2` vertices having a vertex `c` of degree `n - 1` is isomorphic to
`starGraph (n - 1)`. -/
theorem iso_starGraph_of_degree_eq_card_sub_one {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) {c : V} (hc : T.degree c = Fintype.card V - 1) :
    Nonempty (T ≃g starGraph (Fintype.card V - 1)) := by
  set m := Fintype.card V - 1
  have hcardV : Fintype.card V = m + 1 := by omega
  -- Every vertex other than c is adjacent to c
  have hne_adj : ∀ v : V, v ≠ c → T.Adj c v := by
    have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨((T.mem_neighborFinset c x).mp hx).ne.symm, Finset.mem_univ x⟩
    have hcard_eq : (T.neighborFinset c).card = (Finset.univ.erase c).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hc,
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro v hv
    have hv' : v ∈ T.neighborFinset c := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    exact (T.mem_neighborFinset c v).mp hv'
  -- No two vertices distinct from c are adjacent (otherwise they form a triangle with c)
  have hno_other : ∀ u v : V, u ≠ c → v ≠ c → ¬T.Adj u v := fun u v hu hv huv =>
    tree_no_triangle hT (hne_adj u hu) (hne_adj v hv) huv
  -- Build equivalence V ≃ Fin (m + 1) sending c ↦ 0
  have hcard_other : Fintype.card {v : V // v ≠ c} = m := by
    have h1 : Fintype.card {v : V // v ≠ c} = (Finset.univ.erase c).card := by
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  let eOther : {v : V // v ≠ c} ≃ Fin m := Fintype.equivFinOfCardEq hcard_other
  let eV : V ≃ Fin (m + 1) :=
    { toFun := fun v => if h : v = c then 0 else (eOther ⟨v, h⟩).succ
      invFun := fun i => Fin.cases c (fun j => (eOther.symm j).1) i
      left_inv := fun v => by
        by_cases h : v = c
        · subst h; simp
        · simp [h]
      right_inv := fun i => by
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          have hne : (eOther.symm j).1 ≠ c := (eOther.symm j).2
          simp [hne] }
  refine ⟨{ toEquiv := eV, map_rel_iff' := ?_ }⟩
  intro u v
  change (starGraph m).Adj (eV u) (eV v) ↔ T.Adj u v
  by_cases hu : u = c <;> by_cases hv : v = c
  · rw [hu, hv]
    have h1 : ¬(starGraph m).Adj (eV c) (eV c) := (starGraph m).loopless.irrefl _
    have h2 : ¬T.Adj c c := T.loopless.irrefl c
    exact iff_of_false h1 h2
  · rw [hu]
    have h1 : (starGraph m).Adj (eV c) (eV v) := by simp [eV, hv, starGraph]
    exact iff_of_true h1 (hne_adj v hv)
  · rw [hv]
    have h1 : (starGraph m).Adj (eV u) (eV c) := by simp [eV, hu, starGraph]
    exact iff_of_true h1 (hne_adj u hu).symm
  · have h1 : ¬(starGraph m).Adj (eV u) (eV v) := by simp [eV, hu, hv, starGraph]
    exact iff_of_false h1 (hno_other u v hu hv)

/-- A non-star tree on `n ≥ 3` vertices has at least two vertices of degree `≥ 2`. -/
theorem exists_two_internal_of_not_star {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V)
    (hnot : ¬Nonempty (T ≃g starGraph (Fintype.card V - 1))) :
    ∃ u v : V, u ≠ v ∧ 2 ≤ T.degree u ∧ 2 ≤ T.degree v := by
  have hsum : ∑ x : V, T.degree x = 2 * (Fintype.card V - 1) := by
    have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges T
    have h2 := hT.card_edgeFinset
    omega
  have hpos : ∀ x : V, 1 ≤ T.degree x := one_le_degree_of_connected hT.connected (by omega)
  have hex1 : ∃ u : V, 2 ≤ T.degree u := by
    by_contra hall
    push Not at hall
    have hle : ∑ x : V, T.degree x ≤ Fintype.card V := by
      calc ∑ x : V, T.degree x ≤ ∑ _x : V, 1 := Finset.sum_le_sum fun x _ => by have := hall x; omega
        _ = Fintype.card V := by simp
    omega
  obtain ⟨u, hu⟩ := hex1
  by_contra hno2
  push Not at hno2
  have hother : ∀ v : V, v ≠ u → T.degree v = 1 := by
    intro v hv
    have hlt := hno2 u v hv.symm hu
    have hp := hpos v
    omega
  have hsum_split : T.degree u + ∑ x ∈ Finset.univ.erase u, T.degree x = ∑ x : V, T.degree x :=
    Finset.add_sum_erase Finset.univ (fun x => T.degree x) (Finset.mem_univ u)
  have herase : ∑ x ∈ Finset.univ.erase u, T.degree x = Fintype.card V - 1 := by
    calc ∑ x ∈ Finset.univ.erase u, T.degree x
        = ∑ _x ∈ Finset.univ.erase u, 1 :=
          Finset.sum_congr rfl fun x hx => hother x (Finset.mem_erase.mp hx).1
      _ = (Finset.univ.erase u).card := by simp
      _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hdu : T.degree u = Fintype.card V - 1 := by omega
  exact hnot (iso_starGraph_of_degree_eq_card_sub_one hT (by omega) hdu)

/-- In a tree `T`, a vertex `ℓ` maximizing `T.dist u ℓ` over all vertices (when `|V| ≥ 2`) is a
leaf (`T.degree ℓ = 1`). -/
theorem degree_eq_one_of_max_dist {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (u ℓ : V)
    (hmax : ∀ x : V, T.dist u x ≤ T.dist u ℓ) : T.degree ℓ = 1 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos_d : 0 < T.dist u ℓ := by
    obtain ⟨w, hw⟩ := exists_ne u
    have h1 := hT.connected.pos_dist_of_ne hw.symm
    have h2 := hmax w
    omega
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u ℓ
  have hpath : p.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp
  let q := p.reverse
  have hq_path : q.IsPath := hpath.reverse
  have hq_len : q.length = T.dist u ℓ := by simp [q, hp]
  cases hq_eq : q with
  | nil =>
    simp at hpos_d
  | @cons _ v _ hadj rest =>
    have hset : T.neighborFinset ℓ = {v} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hlw
        by_contra hne_wv
        have hw_not_mem : w ∉ q.support := by
          intro hmem
          rw [hq_eq] at hmem
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem_rest
          · exact hlw.ne rfl
          · -- Two distinct paths from ℓ to w: direct edge (length 1) vs `ℓ - v - ... - w` (length ≥ 2)!
            have hrest_path : rest.IsPath := by
              rw [hq_eq] at hq_path; exact hq_path.of_cons
            let r := rest.takeUntil w hmem_rest
            have hr_path : r.IsPath := hrest_path.takeUntil hmem_rest
            have hℓ_not_r : ℓ ∉ r.support := by
              intro hℓm
              have hℓ_rest : ℓ ∈ rest.support := SimpleGraph.Walk.support_takeUntil_subset_support _ _ hℓm
              rw [hq_eq] at hq_path
              have hnd := hq_path.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 hℓ_rest
            let p1 : T.Walk ℓ w := SimpleGraph.Walk.cons hlw .nil
            let p2 : T.Walk ℓ w := SimpleGraph.Walk.cons hadj r
            have hp1 : p1.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]; simp [p1, hlw.ne]
            have hp2 : p2.IsPath := SimpleGraph.Walk.IsPath.cons hr_path hℓ_not_r
            have heq := (hT.existsUnique_path ℓ w).unique hp1 hp2
            have hlen : p1.length = p2.length := congrArg SimpleGraph.Walk.length heq
            have hr_pos : 1 ≤ r.length := by
              cases hr_eq : r with
              | nil =>
                exact False.elim (hne_wv rfl)
              | cons _ _ => simp
            have hlen1 : p1.length = 1 := rfl
            have hlen2 : p2.length = r.length + 1 := rfl
            omega
        let q' : T.Walk w u := SimpleGraph.Walk.cons hlw.symm q
        have hq'_path : q'.IsPath := SimpleGraph.Walk.IsPath.cons hq_path hw_not_mem
        obtain ⟨sw, hsw⟩ := hT.connected.exists_walk_length_eq_dist u w
        have hsw_path : sw.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist sw hsw
        have huniq : sw = q'.reverse := (hT.existsUnique_path u w).unique hsw_path hq'_path.reverse
        have hdw : T.dist u w = T.dist u ℓ + 1 := by
          rw [← hsw, huniq, SimpleGraph.Walk.length_reverse]
          simp [q', hq_len]
        have hle := hmax w
        omega
      · rintro rfl; exact hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_singleton]

/-- In a non-star tree `T`, every vertex `u` of degree `≥ 2` has a non-adjacent leaf `ℓ`
(`ℓ ≠ u`, `¬T.Adj u ℓ`, `T.degree ℓ = 1`). -/
theorem exists_nonadj_leaf {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    (hnot : ¬Nonempty (T ≃g starGraph (Fintype.card V - 1)))
    (u : V) (_hu : 2 ≤ T.degree u) :
    ∃ ℓ : V, ℓ ≠ u ∧ ¬T.Adj u ℓ ∧ T.degree ℓ = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ℓ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => T.dist u x) Finset.univ_nonempty
  have hmax' : ∀ x : V, T.dist u x ≤ T.dist u ℓ := fun x => hmax x (Finset.mem_univ x)
  have hleaf : T.degree ℓ = 1 := degree_eq_one_of_max_dist hT (by omega) u ℓ hmax'
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_internal_of_not_star hT (by omega) hnot
  have hex_other : ∃ w : V, w ≠ u ∧ 2 ≤ T.degree w := by
    by_cases hua : u = a
    · exact ⟨b, by rw [hua]; exact hab.symm, hb⟩
    · exact ⟨a, Ne.symm hua, ha⟩
  obtain ⟨w, hwu, hdw⟩ := hex_other
  have hdist2 : 2 ≤ T.dist u ℓ := by
    by_cases hadj : T.Adj u w
    · have hcard : 2 ≤ (T.neighborFinset w).card := by
        rwa [SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨x, hx, hxu⟩ := Finset.exists_mem_ne (by omega : 1 < (T.neighborFinset w).card) u
      have hwx : T.Adj w x := (T.mem_neighborFinset w x).mp hx
      have hnux : ¬T.Adj u x := fun hux => tree_no_triangle hT hadj hux hwx
      have hdx_pos : 0 < T.dist u x := hT.connected.pos_dist_of_ne hxu.symm
      have hdx_ne1 : T.dist u x ≠ 1 := fun h1 => hnux (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      have hle := hmax' x
      omega
    · have hdw_pos : 0 < T.dist u w := hT.connected.pos_dist_of_ne hwu.symm
      have hdw_ne1 : T.dist u w ≠ 1 := fun h1 => hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      have hle := hmax' w
      omega
  refine ⟨ℓ, ?_, ?_, hleaf⟩
  · intro h; subst h; simp at hdist2
  · intro h; have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega

/-- In a non-star tree `T`, a vertex `u` of minimum internal degree `a ≥ 2` has an adjacent
internal vertex `v` of degree `b ≥ a`. -/
theorem exists_min_internal_adj_pair {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    (hnot : ¬Nonempty (T ≃g starGraph (Fintype.card V - 1))) :
    ∃ u v : V, T.Adj u v ∧ 2 ≤ T.degree u ∧ T.degree u ≤ T.degree v := by
  obtain ⟨a0, b0, hab0, ha0, hb0⟩ := exists_two_internal_of_not_star hT (by omega) hnot
  let S := Finset.univ.filter fun x : V => 2 ≤ T.degree x
  have hSne : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
  obtain ⟨u, huS, humin⟩ := Finset.exists_min_image S (fun x => T.degree x) hSne
  have hu : 2 ≤ T.degree u := (Finset.mem_filter.mp huS).2
  have hex_other : ∃ w : V, w ≠ u ∧ 2 ≤ T.degree w := by
    by_cases hua : u = a0
    · exact ⟨b0, by rw [hua]; exact hab0.symm, hb0⟩
    · exact ⟨a0, Ne.symm hua, ha0⟩
  obtain ⟨w, hwu, hdw⟩ := hex_other
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u w
  have hpath : p.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp
  cases p with
  | nil => exact False.elim (hwu rfl)
  | @cons _ v _ huv rest =>
    have hdv : 2 ≤ T.degree v := by
      cases rest with
      | nil => exact hdw
      | @cons _ x _ hvx rest2 =>
        have hnd := hpath.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        have hux : u ≠ x := fun h => hnd.1.2 (h ▸ SimpleGraph.Walk.start_mem_support rest2)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hpair : ({u, x} : Finset V) ⊆ T.neighborFinset v := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy <;> rw [hy]
          · exact (T.mem_neighborFinset v u).mpr huv.symm
          · exact (T.mem_neighborFinset v x).mpr hvx
        have hcard := Finset.card_le_card hpair
        rw [Finset.card_pair hux] at hcard
        exact hcard
    have hle : T.degree u ≤ T.degree v :=
      humin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩)
    exact ⟨u, v, huv, hu, hle⟩

/-- Extending two disjoint edge subsets `A, B` to two disjoint value subsets `X, Y ⊆ {1, ..., m}`
of matching sizes produces a bijective edge labeling with `A.image f = X` and `B.image f = Y`. -/
theorem exists_bijectiveEdgeLabeling_extending_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset G.edgeSet) (hAB : Disjoint A B)
    (X Y : Finset ℕ) (hXY : Disjoint X Y)
    (hXsub : X ⊆ Finset.Icc 1 G.edgeFinset.card) (hYsub : Y ⊆ Finset.Icc 1 G.edgeFinset.card)
    (hcardA : A.card = X.card) (hcardB : B.card = Y.card) :
    ∃ f : EdgeLabeling G, IsBijectiveEdgeLabeling G f ∧ A.image f = X ∧ B.image f = Y := by
  let C : Finset G.edgeSet := Finset.univ \ (A ∪ B)
  let Z : Finset ℕ := Finset.Icc 1 G.edgeFinset.card \ (X ∪ Y)
  have hcard_compl : C.card = Z.card := by
    dsimp [C, Z]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.union_subset hXsub hYsub),
      Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hXY,
      Finset.card_univ, SimpleGraph.card_edgeSet, Nat.card_Icc]
    omega
  let eA : A ≃ X := Fintype.equivOfCardEq (by simp [hcardA])
  let eB : B ≃ Y := Fintype.equivOfCardEq (by simp [hcardB])
  let eC : C ≃ Z := Fintype.equivOfCardEq (by simp [hcard_compl])
  let f : EdgeLabeling G := fun e =>
    if hA : e ∈ A then (eA ⟨e, hA⟩).1
    else if hB : e ∈ B then (eB ⟨e, hB⟩).1
    else (eC ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simp [hA, hB]⟩⟩).1
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective]
    refine ⟨fun e => ?_, fun a b hab => ?_⟩
    · dsimp [f]
      split_ifs with hA hB
      · exact hXsub (eA ⟨e, hA⟩).2
      · exact hYsub (eB ⟨e, hB⟩).2
      · exact (Finset.mem_sdiff.mp (eC ⟨e, _⟩).2).1
    · dsimp [f] at hab
      by_cases haA : a ∈ A
      · rw [dite_eq_left haA] at hab
        by_cases hbA : b ∈ A
        · rw [dite_eq_left hbA] at hab
          exact congrArg Subtype.val (eA.injective (Subtype.ext hab))
        · rw [dite_eq_right hbA] at hab
          by_cases hbB : b ∈ B
          · rw [dite_eq_left hbB] at hab
            exact False.elim (Finset.disjoint_left.mp hXY (eA ⟨a, haA⟩).2 (hab ▸ (eB ⟨b, hbB⟩).2))
          · rw [dite_eq_right hbB] at hab
            exact False.elim ((Finset.mem_sdiff.mp (eC ⟨b, _⟩).2).2
              (Finset.mem_union_left Y (hab ▸ (eA ⟨a, haA⟩).2)))
      · rw [dite_eq_right haA] at hab
        by_cases haB : a ∈ B
        · rw [dite_eq_left haB] at hab
          by_cases hbA : b ∈ A
          · rw [dite_eq_left hbA] at hab
            exact False.elim (Finset.disjoint_right.mp hXY (eB ⟨a, haB⟩).2 (hab ▸ (eA ⟨b, hbA⟩).2))
          · rw [dite_eq_right hbA] at hab
            by_cases hbB : b ∈ B
            · rw [dite_eq_left hbB] at hab
              exact congrArg Subtype.val (eB.injective (Subtype.ext hab))
            · rw [dite_eq_right hbB] at hab
              exact False.elim ((Finset.mem_sdiff.mp (eC ⟨b, _⟩).2).2
                (Finset.mem_union_right X (hab ▸ (eB ⟨a, haB⟩).2)))
        · rw [dite_eq_right haB] at hab
          by_cases hbA : b ∈ A
          · rw [dite_eq_left hbA] at hab
            exact False.elim ((Finset.mem_sdiff.mp (eC ⟨a, _⟩).2).2
              (Finset.mem_union_left Y (hab.symm ▸ (eA ⟨b, hbA⟩).2)))
          · rw [dite_eq_right hbA] at hab
            by_cases hbB : b ∈ B
            · rw [dite_eq_left hbB] at hab
              exact False.elim ((Finset.mem_sdiff.mp (eC ⟨a, _⟩).2).2
                (Finset.mem_union_right X (hab.symm ▸ (eB ⟨b, hbB⟩).2)))
            · rw [dite_eq_right hbB] at hab
              exact congrArg Subtype.val (eC.injective (Subtype.ext hab))
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩; dsimp [f]; rw [dite_eq_left he]; exact (eA ⟨e, he⟩).2
    · intro hy
      let a := eA.symm ⟨y, hy⟩
      refine ⟨a.1, a.2, ?_⟩
      dsimp [f]; rw [dite_eq_left a.2]; exact congrArg Subtype.val (eA.apply_symm_apply ⟨y, hy⟩)
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hnotA : e ∉ A := Finset.disjoint_right.mp hAB he
      dsimp [f]; rw [dite_eq_right hnotA, dite_eq_left he]; exact (eB ⟨e, he⟩).2
    · intro hy
      let b := eB.symm ⟨y, hy⟩
      have hnotA : b.1 ∉ A := Finset.disjoint_right.mp hAB b.2
      refine ⟨b.1, b.2, ?_⟩
      dsimp [f]; rw [dite_eq_right hnotA, dite_eq_left b.2]
      exact congrArg Subtype.val (eB.apply_symm_apply ⟨y, hy⟩)

/-- Helper: the finset of edges in `G.edgeSet` incident to `v`. -/
def incidentEdges {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 V)

theorem card_incidentEdges {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (incidentEdges (G := G) v).card = G.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    exact G.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro x hx
    have hx' := G.mem_incidenceFinset.mp hx
    exact ⟨⟨x, hx'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.2⟩, rfl⟩

theorem vertexSum_eq_sum_incidentEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : EdgeLabeling G) (v : V) :
    vertexSum G f v = ∑ e ∈ incidentEdges (G := G) v, f e := by
  unfold vertexSum incidentEdges
  rw [Finset.sum_filter]

/-- Collision Lemma D1: if `u` has degree `a ≥ 2`, `ℓ` is a non-adjacent leaf (`ℓ ≠ u`,
`¬G.Adj u ℓ`, `G.degree ℓ = 1`), and `a * (a + 1) / 2 ≤ m`, then `G` admits a non-antimagic
bijective edge labeling. -/
theorem exists_non_antimagic_of_leaf_collision {G : SimpleGraph V} [DecidableRel G.Adj]
    {u ℓ : V} (hne : ℓ ≠ u) (hnadj : ¬G.Adj u ℓ)
    (ha : 2 ≤ G.degree u) (hℓ : G.degree ℓ = 1)
    (hm : G.degree u * (G.degree u + 1) / 2 ≤ G.edgeFinset.card) :
    ∃ f : EdgeLabeling G, IsBijectiveEdgeLabeling G f ∧ ¬IsAntimagicLabeling G f := by
  set a := G.degree u
  set s := a * (a + 1) / 2
  have h2dvd : 2 ∣ a * (a + 1) := Even.two_dvd (Nat.even_mul_succ_self a)
  have h2s : 2 * s = a * (a + 1) := Nat.mul_div_cancel' h2dvd
  have hs_gt : a < s := by
    have h2 : 2 * a < a * (a + 1) := by nlinarith
    omega
  let A := incidentEdges (G := G) u
  let B := incidentEdges (G := G) ℓ
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have hu : u ∈ (e : Sym2 V) := (Finset.mem_filter.mp heA).2
    have hlv : ℓ ∈ (e : Sym2 V) := (Finset.mem_filter.mp heB).2
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp he
      simp only [Sym2.mem_iff] at hu hlv
      rcases hu with rfl | rfl <;> rcases hlv with rfl | rfl
      · exact hne rfl
      · exact hnadj hxy
      · exact hnadj hxy.symm
      · exact hne rfl
  let X : Finset ℕ := Finset.Icc 1 a
  let Y : Finset ℕ := {s}
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hXsub : X ⊆ Finset.Icc 1 G.edgeFinset.card := by
    intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  have hYsub : Y ⊆ Finset.Icc 1 G.edgeFinset.card := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx; rw [Finset.mem_Icc]; omega
  have hcardA : A.card = X.card := by rw [card_incidentEdges, Nat.card_Icc]; omega
  have hcardB : B.card = Y.card := by rw [card_incidentEdges, hℓ, Finset.card_singleton]
  obtain ⟨f, hf_bij, hAf, hBf⟩ :=
    exists_bijectiveEdgeLabeling_extending_two A B hAB X Y hXY hXsub hYsub hcardA hcardB
  refine ⟨f, hf_bij, ?_⟩
  intro hf_am
  have hinj := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf_bij |>.2
  have hsum_u : vertexSum G f u = s := by
    rw [vertexSum_eq_sum_incidentEdges]
    have himg : ∑ x ∈ X, x = ∑ e ∈ A, f e := by
      rw [← hAf, Finset.sum_image (fun x _ y _ h => hinj h)]
    rw [← himg]
    have h1 : ∑ x ∈ X, x = ∑ x ∈ Finset.range (a + 1), x := by
      have heq : Finset.range (a + 1) = insert 0 X := by
        ext x; simp only [X, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [heq, Finset.sum_insert (by simp [X]), zero_add]
    rw [h1, Finset.sum_range_id (a + 1)]
    have : (a + 1) * a = a * (a + 1) := mul_comm _ _
    simp [s, this]
  have hsum_ℓ : vertexSum G f ℓ = s := by
    rw [vertexSum_eq_sum_incidentEdges]
    have himg : ∑ x ∈ Y, x = ∑ e ∈ B, f e := by
      rw [← hBf, Finset.sum_image (fun x _ y _ h => hinj h)]
    rw [← himg]
    simp [Y]
  exact hne (hf_am.2 (hsum_ℓ.trans hsum_u.symm))

/-- Collision Lemma D2: if `u, v` are adjacent vertices and `X, Y ⊆ {1, ..., m}` are disjoint
subsets of sizes `deg u - 1`, `deg v - 1` with equal sum, then `G` admits a non-antimagic
bijective edge labeling. -/
theorem exists_non_antimagic_of_adj_equal_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    (X Y : Finset ℕ) (hXY : Disjoint X Y)
    (hXsub : X ⊆ Finset.Icc 1 G.edgeFinset.card) (hYsub : Y ⊆ Finset.Icc 1 G.edgeFinset.card)
    (hcardX : X.card = G.degree u - 1) (hcardY : Y.card = G.degree v - 1)
    (hsum : ∑ x ∈ X, x = ∑ y ∈ Y, y) :
    ∃ f : EdgeLabeling G, IsBijectiveEdgeLabeling G f ∧ ¬IsAntimagicLabeling G f := by
  let e0 : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  let A := (incidentEdges (G := G) u).erase e0
  let B := (incidentEdges (G := G) v).erase e0
  have he0A : e0 ∈ incidentEdges (G := G) u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u v⟩
  have he0B : e0 ∈ incidentEdges (G := G) v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have hne : e ≠ e0 := (Finset.mem_erase.mp heA).1
    have hu : u ∈ (e : Sym2 V) := (Finset.mem_filter.mp (Finset.mem_erase.mp heA).2).2
    have hv : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp (Finset.mem_erase.mp heB).2).2
    apply hne
    apply Subtype.ext
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (huv.ne rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (huv.ne rfl)
  have hcardA : A.card = X.card := by
    rw [Finset.card_erase_of_mem he0A, card_incidentEdges, hcardX]
  have hcardB : B.card = Y.card := by
    rw [Finset.card_erase_of_mem he0B, card_incidentEdges, hcardY]
  obtain ⟨f, hf_bij, hAf, hBf⟩ :=
    exists_bijectiveEdgeLabeling_extending_two A B hAB X Y hXY hXsub hYsub hcardA hcardB
  refine ⟨f, hf_bij, ?_⟩
  intro hf_am
  have hinj := (isBijectiveEdgeLabeling_iff_mapsTo_and_injective G f).mp hf_bij |>.2
  have hsu : vertexSum G f u = f e0 + ∑ x ∈ X, x := by
    rw [vertexSum_eq_sum_incidentEdges, ← Finset.add_sum_erase _ _ he0A]
    congr 1
    rw [← hAf, Finset.sum_image (fun x _ y _ h => hinj h)]
  have hsv : vertexSum G f v = f e0 + ∑ y ∈ Y, y := by
    rw [vertexSum_eq_sum_incidentEdges, ← Finset.add_sum_erase _ _ he0B]
    congr 1
    rw [← hBf, Finset.sum_image (fun x _ y _ h => hinj h)]
  exact huv.ne (hf_am.2 (by rw [hsu, hsv, hsum]))

/-- Every non-star tree `T` on `4 ≤ |V| ≤ 10` vertices admits a bijective edge labeling that is
NOT antimagic. -/
theorem exists_non_antimagic_of_not_star_le_10 {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hlo : 4 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 10)
    (hnot : ¬Nonempty (T ≃g starGraph (Fintype.card V - 1))) :
    ∃ f : EdgeLabeling T, IsBijectiveEdgeLabeling T f ∧ ¬IsAntimagicLabeling T f := by
  have hm_eq : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  obtain ⟨u, v, huv, ha, hab⟩ := exists_min_internal_adj_pair hT hlo hnot
  set a := T.degree u with ha_def
  set b := T.degree v with hb_def
  set m := T.edgeFinset.card
  -- Lower bound m ≥ a + b - 1 (incident edges at u and v share only s(u, v))
  have hm_ge : a + b - 1 ≤ m := by
    let e0 : T.edgeSet := ⟨s(u, v), T.mem_edgeSet.mpr huv⟩
    have he0u : e0 ∈ incidentEdges (G := T) u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u v⟩
    have he0v : e0 ∈ incidentEdges (G := T) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right u v⟩
    have hdisj : Disjoint ((incidentEdges (G := T) u).erase e0)
        ((incidentEdges (G := T) v).erase e0) := by
      rw [Finset.disjoint_left]
      intro e heA heB
      have hne := (Finset.mem_erase.mp heA).1
      have hu := (Finset.mem_filter.mp (Finset.mem_erase.mp heA).2).2
      have hv := (Finset.mem_filter.mp (Finset.mem_erase.mp heB).2).2
      apply hne; apply Subtype.ext
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact False.elim (huv.ne rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (huv.ne rfl)
    have hnotmem : e0 ∉ ((incidentEdges (G := T) u).erase e0 ∪ (incidentEdges (G := T) v).erase e0) := by
      simp
    have hle := Finset.card_le_univ
      (insert e0 ((incidentEdges (G := T) u).erase e0 ∪ (incidentEdges (G := T) v).erase e0))
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem he0u, Finset.card_erase_of_mem he0v,
      card_incidentEdges, card_incidentEdges, SimpleGraph.card_edgeSet] at hle
    omega
  have ha_le : a ≤ 5 := by omega
  by_cases hleaf_ok : a * (a + 1) / 2 ≤ m
  · obtain ⟨ℓ, hne, hnadj, hℓ⟩ := exists_nonadj_leaf hT hlo hnot u ha
    exact exists_non_antimagic_of_leaf_collision hne hnadj ha hℓ hleaf_ok
  · have hsub : ∀ (S : Finset ℕ) (k : ℕ), S ⊆ Finset.Icc 1 k → k ≤ m →
        S ⊆ Finset.Icc 1 m := fun S k hS hk x hx => by
      have := Finset.mem_Icc.mp (hS hx); exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have ha_ge3 : 3 ≤ a := by
      by_contra hlt; have ha2 : a = 2 := by omega
      apply hleaf_ok; rw [ha2]; omega
    interval_cases ha_val : a
    · -- a = 3, m < 6 ⟹ m = 5, b = 3
      have hb3 : b = 3 := by omega
      exact exists_non_antimagic_of_adj_equal_sum huv ({1, 4} : Finset ℕ) ({2, 3} : Finset ℕ)
        (by decide) (hsub _ 5 (by decide) (by omega)) (hsub _ 5 (by decide) (by omega))
        (by rw [← ha_def]; decide) (by rw [← hb_def, hb3]; decide) (by decide)
    · -- a = 4, m ≤ 9 ⟹ b ∈ {4, 5, 6}
      have hb_le : b ≤ 6 := by omega
      have hb_ge : 4 ≤ b := by omega
      interval_cases hb_val : b
      · exact exists_non_antimagic_of_adj_equal_sum huv ({1, 5, 6} : Finset ℕ) ({2, 3, 7} : Finset ℕ)
          (by decide) (hsub _ 7 (by decide) (by omega)) (hsub _ 7 (by decide) (by omega))
          (by rw [← ha_def]; decide) (by rw [← hb_def]; decide) (by decide)
      · exact exists_non_antimagic_of_adj_equal_sum huv ({3, 6, 7} : Finset ℕ) ({1, 2, 5, 8} : Finset ℕ)
          (by decide) (hsub _ 8 (by decide) (by omega)) (hsub _ 8 (by decide) (by omega))
          (by rw [← ha_def]; decide) (by rw [← hb_def]; decide) (by decide)
      · exact exists_non_antimagic_of_adj_equal_sum huv ({5, 6, 7} : Finset ℕ) ({1, 2, 3, 4, 8} : Finset ℕ)
          (by decide) (hsub _ 9 (by decide) (by omega)) (hsub _ 9 (by decide) (by omega))
          (by rw [← ha_def]; decide) (by rw [← hb_def]; decide) (by decide)
    · -- a = 5, m ≤ 9 ⟹ m = 9, b = 5
      have hb5 : b = 5 := by omega
      exact exists_non_antimagic_of_adj_equal_sum huv ({1, 2, 7, 8} : Finset ℕ) ({3, 4, 5, 6} : Finset ℕ)
        (by decide) (hsub _ 9 (by decide) (by omega)) (hsub _ 9 (by decide) (by omega))
        (by rw [← ha_def]; decide) (by rw [← hb_def, hb5]; decide) (by decide)

/-- Strict inequality: a finite graph admitting at least one non-antimagic bijective edge labeling
satisfies `antimagicCount G < (G.edgeFinset.card)!`. -/
theorem antimagicCount_lt_factorial_of_non_antimagic {G : SimpleGraph V} [DecidableRel G.Adj]
    {f0 : EdgeLabeling G} (hbij : IsBijectiveEdgeLabeling G f0) (hnot : ¬IsAntimagicLabeling G f0) :
    antimagicCount G < Nat.factorial G.edgeFinset.card := by
  rw [antimagicCount, ← card_bijectiveEdgeLabeling G]
  classical
  let _ : Fintype { f : EdgeLabeling G // IsAntimagicLabeling G f } := Fintype.ofFinite _
  let _ : Fintype { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f } := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let emb : { f : EdgeLabeling G // IsAntimagicLabeling G f } ↪
      { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f } :=
    ⟨fun x => ⟨x.1, x.2.1⟩, fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
  have hlt : (Finset.univ.map emb).card <
      (Finset.univ : Finset { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f }).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
    intro heq
    have hmem : (⟨f0, hbij⟩ : { f : EdgeLabeling G // IsBijectiveEdgeLabeling G f }) ∈
        Finset.univ.map emb := by rw [heq]; exact Finset.mem_univ _
    rcases Finset.mem_map.mp hmem with ⟨⟨g, hg⟩, _, hge⟩
    have : g = f0 := congrArg Subtype.val hge
    exact hnot (this ▸ hg)
  simpa using hlt

/-- Proposition `prop:census (b)` (Full Pure-Kernel Uniqueness Theorem):
For every finite tree `T` on `4 ≤ |V| ≤ 10` vertices, all `(|V| - 1)!` bijective edge labelings
of `T` are antimagic if and only if `T` is isomorphic to the star `K_{1, |V| - 1}`. -/
theorem star_unique_all_antimagic_le_10 {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hlo : 4 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 10) :
    antimagicCount T = Nat.factorial (Fintype.card V - 1) ↔
      Nonempty (T ≃g starGraph (Fintype.card V - 1)) := by
  have hm : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  constructor
  · intro heq
    by_contra hnot
    obtain ⟨f0, hbij, hnam⟩ := exists_non_antimagic_of_not_star_le_10 hT hlo hhi hnot
    have hlt := antimagicCount_lt_factorial_of_non_antimagic hbij hnam
    rw [hm] at hlt
    omega
  · rintro ⟨φ⟩
    rw [antimagicCount_congr φ, antimagicCount_starGraph (Fintype.card V - 1) (by omega)]

end StarUniqueness

end HartsfieldAntimagic
