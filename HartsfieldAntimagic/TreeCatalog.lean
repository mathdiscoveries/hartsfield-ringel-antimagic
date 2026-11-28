/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.RegularDeletion
public import HartsfieldAntimagic.StarUniqueness
public import HartsfieldAntimagic.SmallGraphCensus
public import HartsfieldAntimagic.TreeCatalogData

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Inductive Tree Isomorphism Catalog Completeness (`3 ≤ n ≤ 10`, OEIS A000055)

Proves purely inside Lean 4's kernel (`0 sorry`, `0 native_decide`, standard 3 axioms) that
every finite tree `T : SimpleGraph V` of order `n ∈ {3, 4, 5, 6, 7, 8, 9, 10}` is isomorphic
to one of the canonical representatives in `canonTrees n` (of lengths 1, 2, 3, 6, 11, 23, 47,
106), with `P_n` at index `0`.

The proof peels a maximum-distance leaf (`degree_eq_one_of_max_dist` from `StarUniqueness`),
inducts on `n`, and certifies all `746` leaf-extension transitions via `isIsoPairs`.
-/

@[expose] public section

namespace HartsfieldAntimagic

set_option maxRecDepth 4096

/-! ## Section 1: Leaf-Peeling Induction Lemma for Finite Trees -/

section LeafPeeling

theorem iso_isTree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.IsTree ↔ H.IsTree := by
  constructor
  · intro h
    refine ⟨(iso_connected φ).mp h.connected, fun v c hc => ?_⟩
    have hc' : (c.map φ.symm.toHom).IsCycle := hc.map φ.symm.injective
    exact h.isAcyclic (c.map φ.symm.toHom) hc'
  · intro h
    refine ⟨(iso_connected φ).mpr h.connected, fun v c hc => ?_⟩
    have hc' : (c.map φ.toHom).IsCycle := hc.map φ.injective
    exact h.isAcyclic (c.map φ.toHom) hc'

/-- Every internal vertex of a simple path `p` has at least two distinct neighbors (`degree ≥ 2`). -/
theorem two_le_degree_of_mem_path_interior {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} (p : G.Walk u v) (hp : p.IsPath)
    (hw : w ∈ p.support) (hwu : w ≠ u) (hwv : w ≠ v) : 2 ≤ G.degree w := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact False.elim (hwu hw)
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw_rest
    · exact False.elim (hwu rfl)
    · by_cases hwb : w = b
      · subst hwb
        cases rest with
        | nil => exact False.elim (hwv rfl)
        | @cons _ d _ hbd rest2 =>
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          have had : a ≠ d := fun h => hnd.1.2 (h ▸ SimpleGraph.Walk.start_mem_support rest2)
          have hsub : ({a, d} : Finset V) ⊆ G.neighborFinset w := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx <;> rw [hx]
            · exact (G.mem_neighborFinset w a).mpr hab.symm
            · exact (G.mem_neighborFinset w d).mpr hbd
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair had, SimpleGraph.card_neighborFinset_eq_degree] at hle
          exact hle
      · exact ih hp.of_cons hw_rest hwb hwv

/-- Pull a walk in `H` on `Fin (n + 1)` that avoids vertex `last = ⟨n, _⟩` back to a walk in the
induced subgraph on `Fin n`. -/
def walkCastDown {n : ℕ} (H : SimpleGraph (Fin (n + 1)))
    (H' : SimpleGraph (Fin n))
    (hH' : ∀ x y : Fin n, H'.Adj x y ↔ H.Adj x.castSucc y.castSucc) :
    ∀ {u v : Fin (n + 1)} (p : H.Walk u v)
      (_havoid : ∀ x ∈ p.support, x ≠ Fin.last n)
      (hu : u.1 < n) (hv : v.1 < n),
      H'.Walk ⟨u.1, hu⟩ ⟨v.1, hv⟩
  | _, _, .nil, _, hu, hv => SimpleGraph.Walk.nil
  | a, _, .cons (v := b) hab rest, havoid, ha, hc =>
      have hb_ne : b ≠ Fin.last n := havoid b (by simp)
      have hb_lt : b.1 < n := by
        have h1 := b.2
        have h2 : b.1 ≠ n := fun h => hb_ne (Fin.ext h)
        omega
      have hab' : H'.Adj ⟨a.1, ha⟩ ⟨b.1, hb_lt⟩ := (hH' _ _).mpr (by simpa [Fin.castSucc] using hab)
      have havoid' : ∀ x ∈ rest.support, x ≠ Fin.last n :=
        fun x hx => havoid x (List.mem_cons_of_mem a hx)
      SimpleGraph.Walk.cons hab' (walkCastDown H H' hH' rest havoid' hb_lt hc)

/-- Leaf-peeling theorem: every tree `T` on `Fin (n + 1)` (`n ≥ 2`) is isomorphic to adding a
pendant leaf `(v0, n)` to some tree `T'` on `Fin n`. -/
theorem exists_leaf_peel {n : ℕ} (hn : 2 ≤ n) (T : SimpleGraph (Fin (n + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃ (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj) (v0 : Fin n),
      T'.IsTree ∧
      Nonempty (T ≃g
        ({ Adj := fun u v =>
            if hu : u.1 < n then
              if hv : v.1 < n then T'.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
              else u = v0.castSucc
            else
              if _ : v.1 < n then v = v0.castSucc
              else False
           symm := ⟨fun u v h => by
             split_ifs at h ⊢ with hu hv hv
             · exact h.symm
             · exact h
             · exact h⟩
           loopless := ⟨fun u h => by
             split_ifs at h with hu
             · exact T'.loopless.irrefl _ h⟩ } : SimpleGraph (Fin (n + 1)))) := by
  -- Find a leaf ℓ by maximizing distance from 0
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ℓ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => T.dist 0 x) hne
  have hleaf : T.degree ℓ = 1 :=
    degree_eq_one_of_max_dist hT (by rw [Fintype.card_fin]; omega) 0 ℓ
      (fun x => hmax x (Finset.mem_univ x))
  -- Swap ℓ to Fin.last n
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap ℓ (Fin.last n)
  let H : SimpleGraph (Fin (n + 1)) := permGraph T σ
  let φ : T ≃g H := isoPermGraph T σ
  have hH_tree : H.IsTree := (iso_isTree φ).mp hT
  have hH_deg : H.degree (Fin.last n) = 1 := by
    rw [permGraph_degree]
    exact (congrArg (fun x => T.degree x) (show σ.symm (Fin.last n) = ℓ by simp [σ])).trans hleaf
  have hcard1 : (H.neighborFinset (Fin.last n)).card = 1 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
  have hadj_lw : H.Adj (Fin.last n) w :=
    (H.mem_neighborFinset _ _).mp (by rw [hw]; exact Finset.mem_singleton_self w)
  have hw_ne : w ≠ Fin.last n := (H.ne_of_adj hadj_lw).symm
  have hw_lt : w.1 < n := by
    have h1 := w.2
    have h2 : w.1 ≠ n := fun h => hw_ne (Fin.ext h)
    omega
  let v0 : Fin n := ⟨w.1, hw_lt⟩
  have hv0_eq : v0.castSucc = w := Fin.ext rfl
  let T' : SimpleGraph (Fin n) :=
    { Adj := fun x y => H.Adj x.castSucc y.castSucc
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
  let _ : DecidableRel T'.Adj := fun x y => inferInstanceAs (Decidable (H.Adj x.castSucc y.castSucc))
  -- Prove T' is a tree (connected + acyclic)
  have hT'_conn : T'.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨p, hp⟩ := (hH_tree.existsUnique_path x.castSucc y.castSucc).exists
    have havoid : ∀ z ∈ p.support, z ≠ Fin.last n := by
      intro z hz hzl
      subst hzl
      have hzx : Fin.last n ≠ x.castSucc := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hzy : Fin.last n ≠ y.castSucc := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have h2 := two_le_degree_of_mem_path_interior p hp hz hzx hzy
      omega
    exact ⟨walkCastDown H T' (fun _ _ => Iff.rfl) p havoid x.2 y.2⟩
  have hT'_acyc : T'.IsAcyclic := by
    intro v c hc
    let emb : T' →g H := ⟨Fin.castSucc, fun h => h⟩
    have hc' : (c.map emb).IsCycle := hc.map (Fin.castSucc_injective n)
    exact hH_tree.isAcyclic (c.map emb) hc'
  refine ⟨T', inferInstance, v0, ⟨hT'_conn, hT'_acyc⟩, ⟨?_⟩⟩
  refine φ.trans { toEquiv := Equiv.refl (Fin (n + 1)), map_rel_iff' := fun {u v} => ?_ }
  dsimp only [Equiv.refl_apply]
  split_ifs with hu hv hv
  · exact Iff.rfl
  · have hv_last : v = Fin.last n := Fin.ext (by have := v.2; simp [Fin.val_last]; omega)
    subst hv_last
    rw [hv0_eq, SimpleGraph.adj_comm, ← H.mem_neighborFinset, hw, Finset.mem_singleton]
  · have hu_last : u = Fin.last n := Fin.ext (by have := u.2; simp [Fin.val_last]; omega)
    subst hu_last
    rw [hv0_eq, ← H.mem_neighborFinset, hw, Finset.mem_singleton]
  · have hu_last : u = Fin.last n := Fin.ext (by have := u.2; simp [Fin.val_last]; omega)
    have hv_last : v = Fin.last n := Fin.ext (by have := v.2; simp [Fin.val_last]; omega)
    subst hu_last; subst hv_last
    exact iff_of_false False.elim (H.loopless.irrefl _)

end LeafPeeling

/-! ## Section 2: Pure-Kernel Leaf-Extension Table Verification (`n = 3..10`) -/

section CatalogVerification

/-- Check that every edge in `es` has endpoints strictly less than `n`. -/
def allVertsLt (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all fun e => decide (e.1 < n ∧ e.2 < n)

/-- Check that every entry `(tid, v)` in `tbl` gives a valid isomorphism from extending
`prevTrees[tid]` with pendant leaf `(v, n)` to `nextTrees[nextTid]`. -/
def checkLeafExtTable (n : ℕ) (prevTrees nextTrees : List (List (ℕ × ℕ)))
    (tbl : List (List (ℕ × List ℕ))) : Bool :=
  (tbl.length == prevTrees.length) &&
  prevTrees.all (allVertsLt n) &&
  (List.range prevTrees.length).all fun tid =>
    match prevTrees[tid]?, tbl[tid]? with
    | some es, some row =>
      (row.length == n) &&
      (List.range n).all fun v =>
        match row[v]? with
        | some (nextTid, perm) =>
          match nextTrees[nextTid]? with
          | some target => isIsoPairs (n + 1) (es ++ [(v, n)]) target perm
          | none => false
        | none => false
    | _, _ => false

theorem hasPair_eq_false_of_allVertsLt {n : ℕ} {es : List (ℕ × ℕ)}
    (h : allVertsLt n es = true) {a b : ℕ} (hb : n ≤ b) : hasPair es a b = false := by
  rw [Bool.eq_false_iff]
  intro ht
  simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  simp only [allVertsLt, List.all_eq_true, decide_eq_true_eq] at h
  rcases ht with ⟨e, he, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
  · have := (h e he).2; omega
  · have := (h e he).1; omega

theorem leafExt_step_sound (n : ℕ) (hn : 2 ≤ n)
    (prevTrees nextTrees : List (List (ℕ × ℕ)))
    (tbl : List (List (ℕ × List ℕ)))
    (hcheck : checkLeafExtTable n prevTrees nextTrees tbl = true)
    (hprev : ∀ (T' : SimpleGraph (Fin n)) [DecidableRel T'.Adj], T'.IsTree →
      ∃ tid, ∃ h : tid < prevTrees.length, Nonempty (T' ≃g simpleGraphOfPairs n (prevTrees[tid]'h)))
    (T : SimpleGraph (Fin (n + 1))) [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ tid, ∃ h : tid < nextTrees.length, Nonempty (T ≃g simpleGraphOfPairs (n + 1) (nextTrees[tid]'h)) := by
  obtain ⟨T', _, v0, hT', ⟨φ1⟩⟩ := exists_leaf_peel hn T hT
  obtain ⟨tid, htid, ⟨φ2⟩⟩ := hprev T' hT'
  set es := prevTrees[tid]'htid
  set v := (φ2 v0).1
  have hv_lt : v < n := (φ2 v0).2
  simp only [checkLeafExtTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hcheck
  rcases hcheck with ⟨⟨htbl_len, hlt_all⟩, hall_tid⟩
  have hes_lt : allVertsLt n es = true := hlt_all es (List.getElem_mem htid)
  -- Build isomorphism from the leaf-extended graph to simpleGraphOfPairs (n + 1) (es ++ [(v, n)])
  let ψEquiv : Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun u => if hu : u.1 < n then (φ2 ⟨u.1, hu⟩).castSucc else Fin.last n
      invFun := fun u => if hu : u.1 < n then (φ2.symm ⟨u.1, hu⟩).castSucc else Fin.last n
      left_inv := fun u => by
        dsimp only
        by_cases hu : u.1 < n
        · simp [hu]
        · have hu_last : u = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := u.2; omega)
          subst hu_last; simp
      right_inv := fun u => by
        dsimp only
        by_cases hu : u.1 < n
        · simp [hu]
        · have hu_last : u = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := u.2; omega)
          subst hu_last; simp }
  have hiso_ext : T ≃g simpleGraphOfPairs (n + 1) (es ++ [(v, n)]) := by
    refine φ1.trans { toEquiv := ψEquiv, map_rel_iff' := fun {a b} => ?_ }
    change (ψEquiv a ≠ ψEquiv b ∧ hasPair (es ++ [(v, n)]) (ψEquiv a).1 (ψEquiv b).1 = true) ↔ _
    have hne : ψEquiv a ≠ ψEquiv b ↔ a ≠ b := ψEquiv.injective.ne_iff
    have hp_app : ∀ x y : ℕ, hasPair (es ++ [(v, n)]) x y =
        (hasPair es x y || ((v == x && n == y) || (v == y && n == x))) := by
      intro x y; simp [hasPair]
    dsimp only
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
    · simp only [ha, hb, ↓reduceDIte]
      have hpa : (ψEquiv a).1 = (φ2 ⟨a.1, ha⟩).1 := by simp [ψEquiv, ha]
      have hpb : (ψEquiv b).1 = (φ2 ⟨b.1, hb⟩).1 := by simp [ψEquiv, hb]
      have hpa_lt : (ψEquiv a).1 < n := hpa ▸ (φ2 ⟨a.1, ha⟩).2
      have hpb_lt : (ψEquiv b).1 < n := hpb ▸ (φ2 ⟨b.1, hb⟩).2
      rw [hp_app, show ((v == (ψEquiv a).1 && n == (ψEquiv b).1) ||
          (v == (ψEquiv b).1 && n == (ψEquiv a).1)) = false by
        simp [show n ≠ (ψEquiv b).1 by omega, show n ≠ (ψEquiv a).1 by omega]]
      rw [Bool.or_false, hpa, hpb]
      have hφ2 := φ2.map_rel_iff (a := ⟨a.1, ha⟩) (b := ⟨b.1, hb⟩)
      change (φ2 ⟨a.1, ha⟩ ≠ φ2 ⟨b.1, hb⟩ ∧ hasPair es (φ2 ⟨a.1, ha⟩).1 (φ2 ⟨b.1, hb⟩).1 = true) ↔
        T'.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ at hφ2
      rw [← hφ2]
      have hne2 : ψEquiv a ≠ ψEquiv b ↔ φ2 ⟨a.1, ha⟩ ≠ φ2 ⟨b.1, hb⟩ := by
        rw [hne, φ2.injective.ne_iff]
        constructor
        · intro h heq; exact h (Fin.ext (congrArg (fun x : Fin n => x.1) heq))
        · intro h heq; exact h (Fin.ext (congrArg (fun x : Fin (n + 1) => x.1) heq))
      rw [hne2]
    · simp only [ha, hb, ↓reduceDIte]
      have hpa : (ψEquiv a).1 = (φ2 ⟨a.1, ha⟩).1 := by simp [ψEquiv, ha]
      have hpb : (ψEquiv b).1 = n := by simp [ψEquiv, hb]
      have hab_ne : a ≠ b := fun h => by subst h; exact hb ha
      rw [hp_app, hpb, hasPair_eq_false_of_allVertsLt hes_lt le_rfl, hpa, hne]
      simp only [Bool.false_or, beq_self_eq_true, Bool.and_true,
        show (n == (φ2 ⟨a.1, ha⟩).1) = false by
          rw [beq_eq_false_iff_ne]; have := (φ2 ⟨a.1, ha⟩).2; omega,
        Bool.and_false, Bool.or_false, beq_iff_eq]
      constructor
      · rintro ⟨_, h⟩
        have hfin : φ2 ⟨a.1, ha⟩ = φ2 v0 := Fin.ext h.symm
        have ha0 : (⟨a.1, ha⟩ : Fin n) = v0 := φ2.injective hfin
        exact Fin.ext (by simp only [Fin.val_castSucc]; exact congrArg (fun x : Fin n => x.1) ha0)
      · intro h
        refine ⟨hab_ne, ?_⟩
        have ha0 : (⟨a.1, ha⟩ : Fin n) = v0 :=
          Fin.ext (by have := congrArg (fun x : Fin (n + 1) => x.1) h; simpa [Fin.val_castSucc] using this)
        rw [ha0]
    · simp only [ha, hb, ↓reduceDIte]
      have hpa : (ψEquiv a).1 = n := by simp [ψEquiv, ha]
      have hpb : (ψEquiv b).1 = (φ2 ⟨b.1, hb⟩).1 := by simp [ψEquiv, hb]
      have hab_ne : a ≠ b := fun h => by subst h; exact ha hb
      rw [hp_app, hasPair_comm es, hpa, hasPair_eq_false_of_allVertsLt hes_lt le_rfl, hpb, hne]
      simp only [Bool.false_or, beq_self_eq_true, Bool.and_true,
        show (n == (φ2 ⟨b.1, hb⟩).1) = false by
          rw [beq_eq_false_iff_ne]; have := (φ2 ⟨b.1, hb⟩).2; omega,
        Bool.and_false, Bool.false_or, beq_iff_eq]
      constructor
      · rintro ⟨_, h⟩
        have hfin : φ2 ⟨b.1, hb⟩ = φ2 v0 := Fin.ext h.symm
        have hb0 : (⟨b.1, hb⟩ : Fin n) = v0 := φ2.injective hfin
        exact Fin.ext (by simp only [Fin.val_castSucc]; exact congrArg (fun x : Fin n => x.1) hb0)
      · intro h
        refine ⟨hab_ne, ?_⟩
        have hb0 : (⟨b.1, hb⟩ : Fin n) = v0 :=
          Fin.ext (by have := congrArg (fun x : Fin (n + 1) => x.1) h; simpa [Fin.val_castSucc] using this)
        rw [hb0]
    · simp only [ha, hb, ↓reduceDIte]
      have ha_last : a = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := a.2; omega)
      have hb_last : b = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := b.2; omega)
      subst ha_last; subst hb_last
      simp
  -- Extract `(nextTid, perm)` from `hall_tid`
  have htid_ok := hall_tid tid htid
  rw [List.getElem?_eq_getElem htid, List.getElem?_eq_getElem (by omega : tid < tbl.length)] at htid_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at htid_ok
  rcases htid_ok with ⟨hrow_len, hrow_ok⟩
  have hv_ok := hrow_ok v hv_lt
  rw [List.getElem?_eq_getElem (by omega : v < (tbl[tid]'(by omega)).length)] at hv_ok
  rcases hpair : (tbl[tid]'(by omega))[v]'(by omega) with ⟨nextTid, perm⟩
  rw [hpair] at hv_ok
  cases hnt : nextTrees[nextTid]? with
  | none => simp [hnt] at hv_ok
  | some target =>
    simp only [hnt] at hv_ok
    have hnt_lt : nextTid < nextTrees.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hnt
      cases hnt
    have htarget_eq : target = nextTrees[nextTid]'hnt_lt := by
      rw [List.getElem?_eq_getElem hnt_lt] at hnt
      exact (Option.some.inj hnt).symm
    subst htarget_eq
    exact ⟨nextTid, hnt_lt, ⟨hiso_ext.trans (isoOfIsIsoPairs hv_ok)⟩⟩

/-! ### Base Case `n = 3` and Inductive Completeness for `n = 3..10` -/

theorem tree_fin3_iso_canon :
    ∀ (T : SimpleGraph (Fin 3)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees3.length,
        Nonempty (T ≃g simpleGraphOfPairs 3 (canonTrees3[tid]'h)) := by
  intro T _ hT
  refine ⟨0, by decide, ?_⟩
  -- Every tree on Fin 3 has exactly 2 edges among {01, 02, 12}
  by_cases h01 : T.Adj 0 1 <;> by_cases h02 : T.Adj 0 2 <;> by_cases h12 : T.Adj 1 2
  · exact False.elim (tree_no_triangle hT h01 h02 h12)
  · -- 0~1, 0~2, ¬1~2: map 1↦0, 0↦1, 2↦2
    refine ⟨{ toEquiv := Equiv.swap (0 : Fin 3) 1, map_rel_iff' := fun {a b} => ?_ }⟩
    have h10 : T.Adj 1 0 := h01.symm
    have h20 : T.Adj 2 0 := h02.symm
    have h21 : ¬T.Adj 2 1 := fun h => h12 h.symm
    fin_cases a <;> fin_cases b <;>
      simp [canonTrees3, simpleGraphOfPairs, hasPair, Equiv.swap_apply_def, h01, h02, h12, h10, h20, h21]
  · -- 0~1, ¬0~2, 1~2: identity!
    refine ⟨{ toEquiv := Equiv.refl (Fin 3), map_rel_iff' := fun {a b} => ?_ }⟩
    have h10 : T.Adj 1 0 := h01.symm
    have h20 : ¬T.Adj 2 0 := fun h => h02 h.symm
    have h21 : T.Adj 2 1 := h12.symm
    fin_cases a <;> fin_cases b <;>
      simp [canonTrees3, simpleGraphOfPairs, hasPair, h01, h02, h12, h10, h20, h21]
  · -- 0~1 only: 2 is isolated, contradicting T.Connected
    have h20 : ¬T.Adj 2 0 := fun h => h02 h.symm
    have h21 : ¬T.Adj 2 1 := fun h => h12 h.symm
    rcases hT.connected 0 2 with ⟨w⟩
    have hstay : ∀ (s t : Fin 3) (p : T.Walk s t), s ≠ 2 → t ≠ 2 := by
      intro s t p hs
      induction p with
      | nil => exact hs
      | @cons x y _ hxy _ ih =>
        apply ih
        fin_cases x <;> fin_cases y <;> simp_all
    exact False.elim (hstay 0 2 w (by decide) rfl)
  · -- ¬0~1, 0~2, 1~2: map 0↦0, 2↦1, 1↦2
    refine ⟨{ toEquiv := Equiv.swap (1 : Fin 3) 2, map_rel_iff' := fun {a b} => ?_ }⟩
    have h10 : ¬T.Adj 1 0 := fun h => h01 h.symm
    have h20 : T.Adj 2 0 := h02.symm
    have h21 : T.Adj 2 1 := h12.symm
    fin_cases a <;> fin_cases b <;>
      simp [canonTrees3, simpleGraphOfPairs, hasPair, Equiv.swap_apply_def, h01, h02, h12, h10, h20, h21]
  · -- 0~2 only: 1 is isolated
    have h10 : ¬T.Adj 1 0 := fun h => h01 h.symm
    have h21 : ¬T.Adj 2 1 := fun h => h12 h.symm
    rcases hT.connected 0 1 with ⟨w⟩
    have hstay : ∀ (s t : Fin 3) (p : T.Walk s t), s ≠ 1 → t ≠ 1 := by
      intro s t p hs
      induction p with
      | nil => exact hs
      | @cons x y _ hxy _ ih =>
        apply ih
        fin_cases x <;> fin_cases y <;> simp_all
    exact False.elim (hstay 0 1 w (by decide) rfl)
  · -- 1~2 only: 0 is isolated
    have h10 : ¬T.Adj 1 0 := fun h => h01 h.symm
    have h20 : ¬T.Adj 2 0 := fun h => h02 h.symm
    rcases hT.connected 1 0 with ⟨w⟩
    have hstay : ∀ (s t : Fin 3) (p : T.Walk s t), s ≠ 0 → t ≠ 0 := by
      intro s t p hs
      induction p with
      | nil => exact hs
      | @cons x y _ hxy _ ih =>
        apply ih
        fin_cases x <;> fin_cases y <;> simp_all
    exact False.elim (hstay 1 0 w (by decide) rfl)
  · -- no edges at all
    rcases hT.connected 0 1 with ⟨w⟩
    cases w with
    | @cons _ b _ h0b _ =>
      fin_cases b <;> simp_all

theorem leafExtTable3_valid : checkLeafExtTable 3 canonTrees3 canonTrees4 leafExtTable3 = true := rfl
theorem leafExtTable4_valid : checkLeafExtTable 4 canonTrees4 canonTrees5 leafExtTable4 = true := rfl
theorem leafExtTable5_valid : checkLeafExtTable 5 canonTrees5 canonTrees6 leafExtTable5 = true := rfl
theorem leafExtTable6_valid : checkLeafExtTable 6 canonTrees6 canonTrees7 leafExtTable6 = true := rfl
theorem leafExtTable7_valid : checkLeafExtTable 7 canonTrees7 canonTrees8 leafExtTable7 = true := rfl
theorem leafExtTable8_valid : checkLeafExtTable 8 canonTrees8 canonTrees9 leafExtTable8 = true := rfl

/-- Check a single row `tid` of `leafExtTable9` (splitting the 47 rows into 4 fast kernel chunks
so no `maxHeartbeats` bump is needed). -/
def checkLeafExt9Row (tid : ℕ) : Bool :=
  match canonTrees9[tid]?, leafExtTable9[tid]? with
  | some es, some row =>
    (row.length == 9) &&
    (List.range 9).all fun v =>
      match row[v]? with
      | some (nextTid, perm) =>
        match canonTrees10[nextTid]? with
        | some target => isIsoPairs (9 + 1) (es ++ [(v, 9)]) target perm
        | none => false
      | none => false
  | _, _ => false

theorem leafExtTable9_chunk0 : (List.range' 0 12).all checkLeafExt9Row = true := rfl
theorem leafExtTable9_chunk1 : (List.range' 12 12).all checkLeafExt9Row = true := rfl
theorem leafExtTable9_chunk2 : (List.range' 24 12).all checkLeafExt9Row = true := rfl
theorem leafExtTable9_chunk3 : (List.range' 36 11).all checkLeafExt9Row = true := rfl

theorem leafExtTable9_valid : checkLeafExtTable 9 canonTrees9 canonTrees10 leafExtTable9 = true := by
  unfold checkLeafExtTable
  have h1 : (leafExtTable9.length == canonTrees9.length) = true := rfl
  have h2 : canonTrees9.all (allVertsLt 9) = true := rfl
  have h3 : (List.range canonTrees9.length).all (fun tid => checkLeafExt9Row tid) = true := by
    have hsplit : List.range canonTrees9.length =
        List.range' 0 12 ++ List.range' 12 12 ++ List.range' 24 12 ++ List.range' 36 11 := rfl
    rw [hsplit]
    change (List.range' 0 12 ++ List.range' 12 12 ++ List.range' 24 12 ++ List.range' 36 11).all
        checkLeafExt9Row = true
    simp only [List.all_append, leafExtTable9_chunk0, leafExtTable9_chunk1,
      leafExtTable9_chunk2, leafExtTable9_chunk3, Bool.and_self]
  simpa only [h1, h2, Bool.and_true, Bool.true_and, checkLeafExt9Row] using h3

theorem tree_fin4_iso_canon :
    ∀ (T : SimpleGraph (Fin 4)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees4.length,
        Nonempty (T ≃g simpleGraphOfPairs 4 (canonTrees4[tid]'h)) :=
  leafExt_step_sound 3 (by omega) canonTrees3 canonTrees4 leafExtTable3
    leafExtTable3_valid tree_fin3_iso_canon

theorem tree_fin5_iso_canon :
    ∀ (T : SimpleGraph (Fin 5)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees5.length,
        Nonempty (T ≃g simpleGraphOfPairs 5 (canonTrees5[tid]'h)) :=
  leafExt_step_sound 4 (by omega) canonTrees4 canonTrees5 leafExtTable4
    leafExtTable4_valid tree_fin4_iso_canon

theorem tree_fin6_iso_canon :
    ∀ (T : SimpleGraph (Fin 6)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees6.length,
        Nonempty (T ≃g simpleGraphOfPairs 6 (canonTrees6[tid]'h)) :=
  leafExt_step_sound 5 (by omega) canonTrees5 canonTrees6 leafExtTable5
    leafExtTable5_valid tree_fin5_iso_canon

theorem tree_fin7_iso_canon :
    ∀ (T : SimpleGraph (Fin 7)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees7.length,
        Nonempty (T ≃g simpleGraphOfPairs 7 (canonTrees7[tid]'h)) :=
  leafExt_step_sound 6 (by omega) canonTrees6 canonTrees7 leafExtTable6
    leafExtTable6_valid tree_fin6_iso_canon

theorem tree_fin8_iso_canon :
    ∀ (T : SimpleGraph (Fin 8)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees8.length,
        Nonempty (T ≃g simpleGraphOfPairs 8 (canonTrees8[tid]'h)) :=
  leafExt_step_sound 7 (by omega) canonTrees7 canonTrees8 leafExtTable7
    leafExtTable7_valid tree_fin7_iso_canon

theorem tree_fin9_iso_canon :
    ∀ (T : SimpleGraph (Fin 9)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees9.length,
        Nonempty (T ≃g simpleGraphOfPairs 9 (canonTrees9[tid]'h)) :=
  leafExt_step_sound 8 (by omega) canonTrees8 canonTrees9 leafExtTable8
    leafExtTable8_valid tree_fin8_iso_canon

theorem tree_fin10_iso_canon :
    ∀ (T : SimpleGraph (Fin 10)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canonTrees10.length,
        Nonempty (T ≃g simpleGraphOfPairs 10 (canonTrees10[tid]'h)) :=
  leafExt_step_sound 9 (by omega) canonTrees9 canonTrees10 leafExtTable9
    leafExtTable9_valid tree_fin9_iso_canon

/-- Fast pure-kernel helper certifying `simpleGraphOfPairs n es ≃g pathGraph n` via identity map. -/
def isPathPairs (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      (decide (u ≠ v) && hasPair es u v) == decide (u + 1 = v ∨ v + 1 = u)

def isoPathGraphOfPairs {n : ℕ} {es : List (ℕ × ℕ)} (h : isPathPairs n es = true) :
    simpleGraphOfPairs n es ≃g pathGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := fun {u v} => by
    simp only [isPathPairs, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have huv := h u.1 u.2 v.1 v.2
    change (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ↔ (u ≠ v ∧ hasPair es u.1 v.1 = true)
    have hne : (u ≠ v) ↔ (u.1 ≠ v.1) := by
      constructor
      · intro h1 h2; exact h1 (Fin.ext h2)
      · intro h1 h2; exact h1 (congrArg Fin.val h2)
    rw [hne]
    cases hp : hasPair es u.1 v.1 <;> by_cases heq : u.1 = v.1 <;> simp_all

/-- For `n ∈ {4..10}`, `simpleGraphOfPairs n (canonTreesN[0])` is isomorphic to `pathGraph n`. -/
def canonTrees4_zero_iso_path : simpleGraphOfPairs 4 (canonTrees4[0]'(by decide)) ≃g pathGraph 4 :=
  isoPathGraphOfPairs rfl

def canonTrees5_zero_iso_path : simpleGraphOfPairs 5 (canonTrees5[0]'(by decide)) ≃g pathGraph 5 :=
  isoPathGraphOfPairs rfl

def canonTrees6_zero_iso_path : simpleGraphOfPairs 6 (canonTrees6[0]'(by decide)) ≃g pathGraph 6 :=
  isoPathGraphOfPairs rfl

def canonTrees7_zero_iso_path : simpleGraphOfPairs 7 (canonTrees7[0]'(by decide)) ≃g pathGraph 7 :=
  isoPathGraphOfPairs rfl

def canonTrees8_zero_iso_path : simpleGraphOfPairs 8 (canonTrees8[0]'(by decide)) ≃g pathGraph 8 :=
  isoPathGraphOfPairs rfl

def canonTrees9_zero_iso_path : simpleGraphOfPairs 9 (canonTrees9[0]'(by decide)) ≃g pathGraph 9 :=
  isoPathGraphOfPairs rfl

def canonTrees10_zero_iso_path : simpleGraphOfPairs 10 (canonTrees10[0]'(by decide)) ≃g pathGraph 10 :=
  isoPathGraphOfPairs rfl

end CatalogVerification

end HartsfieldAntimagic

