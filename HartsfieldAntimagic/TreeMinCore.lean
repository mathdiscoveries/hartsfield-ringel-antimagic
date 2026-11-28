/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.RegularDeletion
public import HartsfieldAntimagic.PathCountsCore
public import HartsfieldAntimagic.SmallGraphCensus
public import HartsfieldAntimagic.TreeMinEval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Soundness of the Pure-Kernel Witness-Trie Lower-Bound Evaluator (`TreeMinCore`)

Proves purely inside Lean 4's kernel (`0 sorry`, `0 native_decide`, standard 3 axioms) the
Master Witness-Trie Soundness Theorem `antimagicCount_ge_of_evalPlan`:
for any `n`, edge list `es`, `TreePlan`, and pruned witness trie `w`, if
`checkPlan n es plan = true` and `Nat.ble target (evalPlan plan (n - 1) w) = true`, then
`target ≤ antimagicCount (simpleGraphOfPairs n es)`.
-/

@[expose] public section

namespace HartsfieldAntimagic

/-! ## Section 1: Basic Helper Equivalences & List/Permutation Lemmas -/

section Helpers

theorem nat_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; subst heq; simp at h

theorem nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hq))

theorem nat_beq_eq_true_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nat_beq_eq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b :=
  ⟨nat_ne_of_beq_false, nat_beq_false_of_ne⟩

theorem nat_lt_of_blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  unfold Nat.blt at h
  exact Nat.le_of_ble_eq_true h

theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl

theorem inList_eq_true_iff (s : ℕ) (l : List ℕ) : inList s l = true ↔ s ∈ l := by
  induction l with
  | nil => simp [inList]
  | cons a rest ih =>
    unfold inList
    cases h : Nat.beq s a
    · simp only [ih, List.mem_cons]
      have hne : s ≠ a := nat_ne_of_beq_false h
      tauto
    · have heq : s = a := Nat.eq_of_beq_eq_true h
      subst heq
      simp

theorem inList_eq_false_iff (s : ℕ) (l : List ℕ) : inList s l = false ↔ s ∉ l := by
  rw [Bool.eq_false_iff, ne_eq, inList_eq_true_iff]

theorem nodupNat_eq_true_iff (l : List ℕ) : nodupNat l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupNat]
  | cons x xs ih =>
    unfold nodupNat
    cases h : inList x xs
    · simp [ih, List.nodup_cons, (inList_eq_false_iff x xs).mp h]
    · simp only [Bool.false_eq_true, List.nodup_cons, false_iff, not_and]
      intro hmem; exact False.elim (hmem ((inList_eq_true_iff x xs).mp h))

theorem inPairList_eq_true_iff (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    inPairList e es = true ↔ e ∈ es := by
  induction es with
  | nil => simp [inPairList]
  | cons x xs ih =>
    unfold inPairList
    cases h1 : Nat.beq e.1 x.1
    · have hne : e.1 ≠ x.1 := nat_ne_of_beq_false h1
      simp only [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (heq | hm)
        · exact False.elim (hne (congrArg Prod.fst heq))
        · exact hm
    · cases h2 : Nat.beq e.2 x.2
      · have hne : e.2 ≠ x.2 := nat_ne_of_beq_false h2
        simp only [ih, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (heq | hm)
          · exact False.elim (hne (congrArg Prod.snd heq))
          · exact hm
      · have heq1 : e.1 = x.1 := Nat.eq_of_beq_eq_true h1
        have heq2 : e.2 = x.2 := Nat.eq_of_beq_eq_true h2
        have heq : e = x := Prod.ext heq1 heq2
        subst heq
        simp

theorem nodupPairs_eq_true_iff (es : List (ℕ × ℕ)) : nodupPairs es = true ↔ es.Nodup := by
  induction es with
  | nil => simp [nodupPairs]
  | cons e rest ih =>
    unfold nodupPairs
    cases h : inPairList e rest
    · have hnm : e ∉ rest := by rw [← inPairList_eq_true_iff, h]; decide
      simp [ih, List.nodup_cons, hnm]
    · have hm : e ∈ rest := (inPairList_eq_true_iff e rest).mp h
      simp [List.nodup_cons, hm]

theorem sumNatList_eq_sum (l : List ℕ) : sumNatList l = l.sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [sumNatList, ih]

theorem factNat_eq_factorial (k : ℕ) : factNat k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp [factNat, Nat.factorial, ih]

theorem getAt_eq_getD (k : ℕ) (l : List ℕ) : getAt k l = l.getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k' => simpa [getAt] using ih k'

theorem addAt_length (k x : ℕ) (l : List ℕ) : (addAt k x l).length = l.length := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [addAt, ih]

theorem getAt_addAt (k i x : ℕ) (l : List ℕ) (hi : i < l.length) :
    getAt i (addAt k x l) = getAt i l + if i = k then x else 0 := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons a rest ih =>
    cases k with
    | zero =>
      cases i with
      | zero => simp [addAt, getAt]
      | succ i' => simp [addAt, getAt]
    | succ k' =>
      cases i with
      | zero => simp [addAt, getAt]
      | succ i' =>
        simp only [addAt, getAt, List.length_cons] at hi ⊢
        simpa [Nat.succ.injEq] using ih k' i' (by omega)

theorem getAt_replicate_zero (n i : ℕ) : getAt i (List.replicate n 0) = 0 := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

theorem removeOne_some_perm {x : ℕ} {l r : List ℕ} (h : removeOne x l = some r) :
    x ∈ l ∧ (x :: r).Perm l := by
  induction l generalizing r with
  | nil => simp [removeOne] at h
  | cons a rest ih =>
    unfold removeOne at h
    cases ha : Nat.beq a x
    · rw [ha] at h
      cases hrem : removeOne x rest with
      | none => simp [hrem] at h
      | some r' =>
        simp only [hrem, Option.some.injEq] at h
        subst h
        rcases ih hrem with ⟨hmem, hperm⟩
        exact ⟨List.mem_cons_of_mem a hmem,
          (List.Perm.swap a x r').trans (List.Perm.cons a hperm)⟩
    · rw [ha] at h
      simp only [Option.some.injEq] at h
      subst h
      have hax : a = x := by simpa using ha
      subst hax
      exact ⟨List.mem_cons_self, List.Perm.refl _⟩

theorem allDisjSeen_eq_true_iff (seen rem : List ℕ) :
    allDisjSeen seen rem = true ↔ ∀ x ∈ rem, x ∉ seen := by
  induction rem with
  | nil => simp [allDisjSeen]
  | cons x xs ih =>
    unfold allDisjSeen
    cases h : inList x seen
    · simp [ih, List.mem_cons, (inList_eq_false_iff x seen).mp h]
    · simp only [Bool.false_eq_true, List.mem_cons, forall_eq_or_imp, false_iff, not_and]
      intro hx; exact False.elim (hx ((inList_eq_true_iff x seen).mp h))

theorem okFresh_eq_true_iff (rem seen : List ℕ) (s : ℕ) :
    okFresh rem seen s = true ↔ s ∉ rem ∧ s ∉ seen := by
  unfold okFresh
  cases h1 : inList s rem
  · cases h2 : inList s seen
    · simp [(inList_eq_false_iff s rem).mp h1, (inList_eq_false_iff s seen).mp h2]
    · simp [(inList_eq_true_iff s seen).mp h2]
  · simp [(inList_eq_true_iff s rem).mp h1]

theorem ok3_eq_true_iff (a b c : ℕ) (seen : List ℕ) (s : ℕ) :
    ok3 a b c seen s = true ↔ s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ∉ seen := by
  unfold ok3
  cases h1 : Nat.beq s a <;> cases h2 : Nat.beq s b <;>
    cases h3 : Nat.beq s c <;> cases h4 : inList s seen <;>
    simp_all [nat_beq_eq_false_iff, inList_eq_true_iff, inList_eq_false_iff]

theorem ok4_eq_true_iff (a b c d : ℕ) (seen : List ℕ) (s : ℕ) :
    ok4 a b c d seen s = true ↔ s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ≠ d ∧ s ∉ seen := by
  unfold ok4
  cases h1 : Nat.beq s a <;> cases h2 : Nat.beq s b <;>
    cases h3 : Nat.beq s c <;> cases h4 : Nat.beq s d <;> cases h5 : inList s seen <;>
    simp_all [nat_beq_eq_false_iff, inList_eq_true_iff, inList_eq_false_iff]

theorem hasPairRaw_eq_hasPair (es : List (ℕ × ℕ)) (a b : ℕ) :
    hasPairRaw es a b = hasPair es a b := rfl

theorem isPermRaw_eq_isPermFin (n : ℕ) (perm : List ℕ) :
    isPermRaw n perm = isPermFin n perm := by
  unfold isPermRaw isPermFin
  have hnd : nodupNat perm = listNodupBool perm := by
    cases h : nodupNat perm <;> cases h2 : listNodupBool perm
    · rfl
    · have := (listNodupBool_eq_true_iff perm).mp h2
      rw [(nodupNat_eq_true_iff perm).mpr this] at h; cases h
    · have := (nodupNat_eq_true_iff perm).mp h
      rw [(listNodupBool_eq_true_iff perm).mpr this] at h2; cases h2
    · rfl
  rw [hnd]
  rfl

theorem isIsoRaw_eq_isIsoPairs (n : ℕ) (es1 es2 perm : List _) :
    isIsoRaw n es1 es2 perm = isIsoPairs n es1 es2 perm := by
  unfold isIsoRaw isIsoPairs
  rw [isPermRaw_eq_isPermFin]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro hall u hu v hv
    have h := hall u hu v hv
    cases hq : Nat.beq u v
    · have hbeq : (u == v) = false := hq
      rw [hq] at h
      simpa only [hbeq, Bool.false_eq_true, ↓reduceIte, hasPairRaw_eq_hasPair, getAt_eq_getD] using h
    · have hbeq : (u == v) = true := hq
      simp [hbeq]
  · intro hall u hu v hv
    have h := hall u hu v hv
    cases hq : Nat.beq u v
    · have hbeq : (u == v) = false := hq
      simpa only [hbeq, Bool.false_eq_true, ↓reduceIte, hasPairRaw_eq_hasPair, getAt_eq_getD] using h
    · rfl

theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  have hfs : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hfs
  rw [List.toFinset_card_of_nodup hnd₁] at hc
  exact hc.trans (List.toFinset_card_le l₂)

theorem perm_of_subset_length_nodup {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hlen : l₁.length = l₂.length)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.Perm l₂ := by
  have hfs : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard : l₁.toFinset.card = l₂.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd₁, List.toFinset_card_of_nodup hnd₂, hlen]
  have heq : l₁.toFinset = l₂.toFinset := Finset.eq_of_subset_of_card_le hfs (le_of_eq hcard.symm)
  refine (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x => ?_
  rw [← List.mem_toFinset, ← List.mem_toFinset, heq]

theorem perm_range_of_nodup_lt {n : ℕ} {l : List ℕ}
    (hlen : l.length = n) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.Perm (List.range n) :=
  perm_of_subset_length_nodup hnd List.nodup_range (by simp [hlen])
    (fun x hx => List.mem_range.mpr (hlt x hx))

theorem permsOf_perm_of_perm {α : Type*} {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (h : l₁.Perm l₂) :
    (permsOf l₁).Perm (permsOf l₂) := by
  have hnd₂ : l₂.Nodup := h.nodup_iff.mp hnd₁
  refine (List.perm_ext_iff_of_nodup (nodup_permsOf l₁ hnd₁) (nodup_permsOf l₂ hnd₂)).mpr fun p => ?_
  simp only [mem_permsOf_iff]
  exact ⟨fun hp => hp.trans h, fun hp => hp.trans h.symm⟩

theorem length_permsOf_aux (k : ℕ) :
    ∀ (l : List ℕ), l.length = k → l.Nodup → (permsOf l).length = k.factorial := by
  induction k with
  | zero =>
    intro l hlen _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hnd
    have hne : l ≠ [] := by intro h; subst h; simp at hlen
    have hperm := permsOf_perm_splits_flatMap l hnd hne
    rw [hperm.length_eq, List.length_flatMap]
    have hmap : ((splits l).map fun p => ((permsOf p.2).map (p.1 :: ·)).length) =
        List.replicate (k + 1) k.factorial := by
      apply List.ext_getElem
      · have hlen_sp : (splits l).length = l.length := by
          have := congrArg List.length (splits_map_fst l)
          simpa using this
        simp [hlen_sp, hlen]
      · intro i hi1 _
        simp only [List.getElem_map, List.length_map, List.getElem_replicate]
        set p := (splits l)[i]'(by simpa using hi1)
        have hsp : p ∈ splits l := List.getElem_mem _
        have hp := splits_perm hsp
        have hlen_p : p.2.length = k := by
          have := hp.length_eq; simp [hlen] at this; omega
        have hnd_p : p.2.Nodup := (List.nodup_cons.mp (hp.nodup_iff.mpr hnd)).2
        exact ih p.2 hlen_p hnd_p
    rw [hmap, List.sum_replicate, smul_eq_mul, Nat.factorial_succ]

theorem length_permsOf (l : List ℕ) (hnd : l.Nodup) : (permsOf l).length = l.length.factorial :=
  length_permsOf_aux l.length l rfl hnd

theorem sum_map_le_of_subset_nodup {α : Type*} [DecidableEq α] (f : α → ℕ)
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  have h1 : (l₁.map f).sum = ∑ x ∈ l₁.toFinset, f x := by
    rw [← List.sum_toFinset _ hnd₁]
  have h2 : (l₂.map f).sum = ∑ x ∈ l₂.toFinset, f x := by
    rw [← List.sum_toFinset _ hnd₂]
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset (fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))

/-- Strictly increasing valid tags `< k` collected from `tags` starting above `prevPlus1`. -/
def validTags (k : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prevPlus1, t :: rest =>
      match Nat.blt prevPlus1 (Nat.add t 1) with
      | false => []
      | true =>
        if t < k then t :: validTags k (Nat.add t 1) rest
        else validTags k (Nat.add t 1) rest

theorem validTags_props (k prevPlus1 : ℕ) (tags : List ℕ) :
    (validTags k prevPlus1 tags).Nodup ∧
    (∀ t ∈ validTags k prevPlus1 tags, prevPlus1 ≤ t ∧ t < k) := by
  induction tags generalizing prevPlus1 with
  | nil => simp [validTags]
  | cons t rest ih =>
    unfold validTags
    cases hlt : Nat.blt prevPlus1 (Nat.add t 1)
    · simp
    · have hle : prevPlus1 ≤ t := by
        have : prevPlus1 < t + 1 := nat_lt_of_blt_true hlt
        omega
      rcases ih (Nat.add t 1) with ⟨hnd, hmem⟩
      split_ifs with htk
      · refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
        · intro htm
          have := (hmem t htm).1
          rw [nat_add_eq] at this
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact ⟨hle, htk⟩
          · have := hmem x hxr
            rw [nat_add_eq] at this
            omega
      · refine ⟨hnd, fun x hx => ?_⟩
        have := hmem x hx
        rw [nat_add_eq] at this
        omega

theorem evalTags_eq_sum_validTags (f : ℕ → ℕ) (k prevPlus1 : ℕ) (tags : List ℕ)
    (hf0 : ∀ t, k ≤ t → f t = 0) :
    evalTags f prevPlus1 tags = ((validTags k prevPlus1 tags).map f).sum := by
  induction tags generalizing prevPlus1 with
  | nil => rfl
  | cons t rest ih =>
    unfold evalTags validTags
    cases hlt : Nat.blt prevPlus1 (Nat.add t 1)
    · simp
    · simp only [ih (Nat.add t 1)]
      split_ifs with htk
      · simp
      · have : f t = 0 := hf0 t (by omega)
        simp [this]

theorem evalTags_le_sum_range (f : ℕ → ℕ) (k : ℕ) (tags : List ℕ)
    (hf0 : ∀ t, k ≤ t → f t = 0) :
    evalTags f 0 tags ≤ ((List.range k).map f).sum := by
  rw [evalTags_eq_sum_validTags f k 0 tags hf0]
  rcases validTags_props k 0 tags with ⟨hnd, hmem⟩
  exact sum_map_le_of_subset_nodup f hnd List.nodup_range
    (fun t ht => List.mem_range.mpr (hmem t ht).2)

/-- Filter-length bound splitting `prev < p.headD 0` into `p.headD 0 = x` and `x < p.headD 0`. -/
theorem length_filter_head_split (L : List (List ℕ)) (prev x : ℕ) (hpx : prev < x)
    (Q : List ℕ → Bool) :
    (L.filter fun p => decide (p.headD 0 = x) && Q p).length +
    (L.filter fun p => decide (x < p.headD 0) && Q p).length ≤
    (L.filter fun p => decide (prev < p.headD 0) && Q p).length := by
  induction L with
  | nil => simp
  | cons p rest ih =>
    simp only [List.filter_cons]
    cases hq : Q p
    · simp only [Bool.and_false]
      exact ih
    · simp only [Bool.and_true]
      by_cases h1 : p.headD 0 = x <;> by_cases h2 : x < p.headD 0
      · omega
      · have h3 : prev < p.headD 0 := by omega
        rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · have h3 : prev < p.headD 0 := by omega
        rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · rw [decide_eq_false h1, decide_eq_false h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : prev < p.headD 0
        · rw [decide_eq_true h3]; simp only [↓reduceIte, List.length_cons]; omega
        · rw [decide_eq_false h3]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem length_filter_head_eq (rem : List ℕ) (hnd : rem.Nodup) (x : ℕ) (rem' : List ℕ)
    (hrem : removeOne x rem = some rem') (Q : List ℕ → Bool) :
    ((permsOf rem).filter fun p => decide (p.headD 0 = x) && Q p).length =
      ((permsOf rem').filter fun t => Q (x :: t)).length := by
  rcases removeOne_some_perm hrem with ⟨hx_mem, hperm_x⟩
  have hne : rem ≠ [] := List.ne_nil_of_mem hx_mem
  have hperm := (permsOf_perm_splits_flatMap rem hnd hne).filter
    (fun p => decide (p.headD 0 = x) && Q p)
  rw [hperm.length_eq, List.filter_flatMap, List.length_flatMap]
  -- Decompose splits rem at the unique entry with fst = x
  have hmem_fst : x ∈ (splits rem).map Prod.fst := by rw [splits_map_fst]; exact hx_mem
  rcases List.mem_map.mp hmem_fst with ⟨⟨x0, rem''⟩, hsp_mem, hx0⟩
  dsimp only at hx0
  rw [hx0] at hsp_mem
  rcases List.append_of_mem hsp_mem with ⟨sp1, sp2, hsp_eq⟩
  have hsp_nd : ((splits rem).map Prod.fst).Nodup := by rw [splits_map_fst]; exact hnd
  rw [hsp_eq, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hsp_nd
  have hzero : ∀ l : List (ℕ × List ℕ), (∀ p ∈ l, p.1 ≠ x) →
      (l.map fun p => (((permsOf p.2).map (p.1 :: ·)).filter
        fun q => decide (q.headD 0 = x) && Q q).length).sum = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ihl =>
      have hne_p : p.1 ≠ x := hl p List.mem_cons_self
      have hf_nil : (((permsOf p.2).map (p.1 :: ·)).filter
          fun q => decide (q.headD 0 = x) && Q q) = [] := by
        rw [List.filter_map]
        have hnone : ((permsOf p.2).filter ((fun q => decide (q.headD 0 = x) && Q q) ∘ (p.1 :: ·))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t _
          simp [hne_p]
        rw [hnone]; rfl
      rw [List.map_cons, List.sum_cons, hf_nil, List.length_nil, zero_add]
      exact ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hsp1_ne : ∀ p ∈ sp1, p.1 ≠ x := fun p hp heq =>
    hsp_nd.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) x (heq ▸ List.mem_cons_self) heq
  have hsp2_ne : ∀ p ∈ sp2, p.1 ≠ x := fun p hp heq =>
    hsp_nd.2.1.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
  rw [hsp_eq, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    hzero sp1 hsp1_ne, hzero sp2 hsp2_ne, zero_add, add_zero]
  rw [List.filter_map, List.length_map]
  have hrem''_perm : rem''.Perm rem' :=
    (List.perm_cons x).mp ((splits_perm hsp_mem).trans hperm_x.symm)
  have hrem''_nd : rem''.Nodup := (List.nodup_cons.mp ((splits_perm hsp_mem).nodup_iff.mpr hnd)).2
  have hperms_eq : (permsOf rem'').Perm (permsOf rem') :=
    permsOf_perm_of_perm hrem''_nd hrem''_perm
  have hflt_eq : ((permsOf rem'').filter ((fun p => decide (p.headD 0 = x) && Q p) ∘ (x :: ·))) =
      (permsOf rem'').filter (fun t => Q (x :: t)) := by
    refine List.filter_congr fun t _ => ?_
    simp
  change ((permsOf rem'').filter ((fun p => decide (p.headD 0 = x) && Q p) ∘ (x :: ·))).length = _
  rw [hflt_eq]
  exact (hperms_eq.filter fun t => Q (x :: t)).length_eq

theorem length_filter_le_of_imp {α : Type*} (L : List α) (P Q : α → Bool)
    (h : ∀ x ∈ L, P x = true → Q x = true) :
    (L.filter P).length ≤ (L.filter Q).length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hp : P a
    · cases Q a <;> simp <;> omega
    · have hq : Q a = true := h a List.mem_cons_self hp
      simp [hq]; omega

end Helpers

/-! ## Section 2: `chooseSplits` Soundness & Disjointness (for `cherryPair`) -/

section ChooseSplits

theorem chooseSplits_mem {k : ℕ} {l s1 s2 : List ℕ} (h : (s1, s2) ∈ chooseSplits k l) :
    s2.length = k ∧ (s1 ++ s2).Perm l := by
  induction l generalizing k s1 s2 with
  | nil =>
    cases k with
    | zero =>
      simp only [chooseSplits, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, List.Perm.refl []⟩
    | succ k' => simp [chooseSplits] at h
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [chooseSplits, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp⟩
    | succ k' =>
      simp only [chooseSplits, List.mem_append, List.mem_map] at h
      rcases h with ⟨⟨t1, t2⟩, ht, heq⟩ | ⟨⟨t1, t2⟩, ht, heq⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases ih ht with ⟨hlen, hperm⟩
        exact ⟨by simp [hlen], List.perm_middle.trans (List.Perm.cons a hperm)⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases ih ht with ⟨hlen, hperm⟩
        exact ⟨hlen, List.Perm.cons a hperm⟩

theorem chooseSplits_pairwise_not_perm {k : ℕ} {l : List ℕ} (hnd : l.Nodup) :
    (chooseSplits k l).Pairwise (fun p q => ¬p.1.Perm q.1) := by
  induction l generalizing k with
  | nil =>
    cases k <;> simp [chooseSplits]
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hrest_nd⟩
    cases k with
    | zero => simp [chooseSplits]
    | succ k' =>
      simp only [chooseSplits]
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (ih hrest_nd).imp fun h => h
      · rw [List.pairwise_map]
        exact (ih hrest_nd).imp fun h hp => h ((List.perm_cons a).mp hp)
      · intro p hp q hq hperm
        rcases List.mem_map.mp hp with ⟨⟨t1, t2⟩, ht, rfl⟩
        rcases List.mem_map.mp hq with ⟨⟨u1, u2⟩, hu, rfl⟩
        have ha_in_u : a ∈ a :: u1 := List.mem_cons_self
        have ha_in_t1 : a ∈ t1 := hperm.mem_iff.mpr ha_in_u
        have hperm_t := (chooseSplits_mem ht).2
        have ha_in_rest : a ∈ rest := hperm_t.mem_iff.mp (List.mem_append_left t2 ha_in_t1)
        exact ha_not ha_in_rest

end ChooseSplits

/-! ## Section 3: Step-by-Step Vertex Sums (`tailFinalSums` & `stepsFinalSums`) -/

section FinalSums

/-- Vertex sums finalized in the tail (`tail.verts` order) from partial sums `vsums` and tail labels `p`. -/
def tailFinalSums (tail : TreeTail) (vsums : List ℕ) (p : List ℕ) : List ℕ :=
  match tail, p with
  | .cherry par _, _ => (getAt par vsums + p.sum) :: p
  | .cherryPair p1 ls1 p2 _, _ =>
      let a := p.take ls1.length
      let b := p.drop ls1.length
      (getAt p1 vsums + a.sum) :: (getAt p2 vsums + b.sum) :: p
  | .leaf2_1_1 p1 _ _ p2 _ p3 _, [x1, x2, x3, x4] =>
      [getAt p1 vsums + (x1 + x2), getAt p2 vsums + x3, getAt p3 vsums + x4, x1, x2, x3, x4]
  | .leaf3 p1 _ p2 _ p3 _, [x1, x2, x3] =>
      [getAt p1 vsums + x1, getAt p2 vsums + x2, getAt p3 vsums + x3, x1, x2, x3]
  | .leaf4 p1 _ p2 _ p3 _ p4 _, [x1, x2, x3, x4] =>
      [getAt p1 vsums + x1, getAt p2 vsums + x2, getAt p3 vsums + x3, getAt p4 vsums + x4, x1, x2, x3, x4]
  | _, _ => []

/-- Vertex sums finalized across `steps` followed by `tail` (`preDoneVerts steps ++ tail.verts` order). -/
def stepsFinalSums (tail : TreeTail) :
    List (ℕ × ℕ × Bool × Bool) → List ℕ → List ℕ → List ℕ
  | [], vsums, p => tailFinalSums tail vsums p
  | (u, v, ud, vd) :: rest, vsums, x :: p =>
      let su := getAt u vsums + x
      let sv := getAt v vsums + x
      let vsums' := addAt v x (addAt u x vsums)
      (if ud then [su] else []) ++ (if vd then [sv] else []) ++
        stepsFinalSums tail rest vsums' p
  | _ :: _, _, [] => []

theorem edgeListVertexSum_nil (p : List ℕ) (v : ℕ) :
    edgeListVertexSum [] p v = 0 := rfl

theorem edgeListVertexSum_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (x : ℕ) (p : List ℕ) (v : ℕ) :
    edgeListVertexSum (e :: es) (x :: p) v =
      (if e.1 == v || e.2 == v then x else 0) + edgeListVertexSum es p v := by
  simp [edgeListVertexSum]

theorem edgeListVertexSum_append (es1 es2 : List (ℕ × ℕ)) (p1 p2 : List ℕ) (v : ℕ)
    (hlen : es1.length = p1.length) :
    edgeListVertexSum (es1 ++ es2) (p1 ++ p2) v =
      edgeListVertexSum es1 p1 v + edgeListVertexSum es2 p2 v := by
  unfold edgeListVertexSum
  rw [List.zip_append hlen, List.map_append, List.sum_append]

theorem edgeListVertexSum_eq_zero_of_not_hasVert (es : List (ℕ × ℕ)) (p : List ℕ) (v : ℕ)
    (h : hasVertPair es v = false) :
    edgeListVertexSum es p v = 0 := by
  induction es generalizing p with
  | nil => rfl
  | cons e rest ih =>
    cases p with
    | nil => rfl
    | cons x ps =>
      simp only [hasVertPair, List.any_cons, Bool.or_eq_false_iff] at h
      rw [edgeListVertexSum_cons]
      have hcond : (e.1 == v || e.2 == v) = false := Bool.or_eq_false_iff.mpr h.1
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih ps h.2

theorem edgeListVertexSum_cherry_parent (par : ℕ) (ls p : List ℕ) (hlen : ls.length = p.length) :
    edgeListVertexSum (ls.map fun l => (par, l)) p par = p.sum := by
  induction ls generalizing p with
  | nil => cases p <;> simp_all [edgeListVertexSum]
  | cons l rest ih =>
    cases p with
    | nil => simp at hlen
    | cons x ps =>
      rw [List.map_cons, edgeListVertexSum_cons]
      simp [ih ps (by simpa using hlen)]

theorem edgeListVertexSum_cherry_other (par w : ℕ) (ls p : List ℕ)
    (hpar : par ≠ w) (hl : ∀ l ∈ ls, l ≠ w) :
    edgeListVertexSum (ls.map fun l => (par, l)) p w = 0 := by
  refine edgeListVertexSum_eq_zero_of_not_hasVert _ p w ?_
  unfold hasVertPair
  rw [List.any_eq_false]
  intro e he
  rcases List.mem_map.mp he with ⟨l, hl_mem, rfl⟩
  have h1 : Nat.beq par w = false := nat_beq_false_of_ne hpar
  have h2 : Nat.beq l w = false := nat_beq_false_of_ne (hl l hl_mem)
  simp [h1, h2]

theorem edgeListVertexSum_cherry_leaf (par : ℕ) (ls p : List ℕ)
    (hnd : ls.Nodup) (hpar : ∀ l ∈ ls, par ≠ l) (hlen : ls.length = p.length) :
    ls.map (fun l => edgeListVertexSum (ls.map fun l' => (par, l')) p l) = p := by
  induction ls generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons l rest ih =>
    cases p with
    | nil => simp at hlen
    | cons x ps =>
      rcases List.nodup_cons.mp hnd with ⟨hl_not, hrest_nd⟩
      simp only [List.map_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
      congr 1
      · rw [edgeListVertexSum_cons]
        have hrest0 : edgeListVertexSum (rest.map fun l' => (par, l')) ps l = 0 :=
          edgeListVertexSum_cherry_other par l rest ps (hpar l List.mem_cons_self)
            (fun y hy heq => hl_not (heq ▸ hy))
        simp [hrest0]
      · have hmap_eq : rest.map (fun y => edgeListVertexSum ((par, l) :: rest.map fun l' => (par, l')) (x :: ps) y) =
            rest.map (fun y => edgeListVertexSum (rest.map fun l' => (par, l')) ps y) := by
          refine List.map_congr_left fun y hy => ?_
          rw [edgeListVertexSum_cons]
          have hne_par : par ≠ y := hpar y (List.mem_cons_of_mem _ hy)
          have hne_l : l ≠ y := fun heq => hl_not (heq ▸ hy)
          simp [hne_par, hne_l]
        rw [hmap_eq]
        exact ih ps hrest_nd (fun y hy => hpar y (List.mem_cons_of_mem _ hy)) hlen

theorem tailFinalSums_eq (n nv : ℕ) (tail : TreeTail) (vsums p : List ℕ)
    (htail : checkTail n nv tail = true) (hp : p.length = tail.edges.length) :
    tailFinalSums tail vsums p =
      tail.verts.map fun w =>
        (if w < nv then getAt w vsums else 0) + edgeListVertexSum tail.edges p w := by
  simp only [checkTail, Bool.and_eq_true, nodupNat_eq_true_iff, List.all_eq_true] at htail
  rcases htail with ⟨⟨⟨⟨hnd_p, hnd_l⟩, hp_lt⟩, hl_bounds⟩, hnonempty⟩
  have hp_lt' : ∀ u ∈ tail.parents, u < nv := fun u hu => nat_lt_of_blt_true (hp_lt u hu)
  have hl_ge' : ∀ l ∈ tail.leaves, nv ≤ l := fun l hl => Nat.le_of_ble_eq_true (hl_bounds l hl).1
  cases tail with
  | cherry par ls =>
    have hpar_lt : par < nv := hp_lt' par List.mem_cons_self
    have hlen : ls.length = p.length := by simpa [TreeTail.edges] using hp.symm
    simp only [tailFinalSums, TreeTail.verts, TreeTail.edges, List.map_cons, hpar_lt, ↓reduceIte,
      edgeListVertexSum_cherry_parent par ls p hlen]
    congr 1
    have hge_ls : ∀ l ∈ ls, ¬(l < nv) := fun l hl => by have := hl_ge' l hl; omega
    have hpar_ne : ∀ l ∈ ls, par ≠ l := fun l hl => by have := hl_ge' l hl; omega
    have hmap : ls.map (fun l => (if l < nv then getAt l vsums else 0) +
          edgeListVertexSum (ls.map fun l' => (par, l')) p l) =
        ls.map (fun l => edgeListVertexSum (ls.map fun l' => (par, l')) p l) := by
      refine List.map_congr_left fun l hl => ?_
      simp [hge_ls l hl]
    rw [hmap, edgeListVertexSum_cherry_leaf par ls p hnd_l hpar_ne hlen]
  | cherryPair p1 ls1 p2 ls2 =>
    have hp1_lt : p1 < nv := hp_lt' p1 (by simp [TreeTail.parents])
    have hp2_lt : p2 < nv := hp_lt' p2 (by simp [TreeTail.parents])
    have hp12 : p1 ≠ p2 := by
      simp only [TreeTail.parents, List.nodup_cons, List.mem_singleton] at hnd_p
      exact hnd_p.1
    have hlen_p : p.length = ls1.length + ls2.length := by simpa [TreeTail.edges] using hp
    set a := p.take ls1.length
    set b := p.drop ls1.length
    have ha_len : a.length = ls1.length := by simp [a]; omega
    have hb_len : b.length = ls2.length := by simp [b]; omega
    have hab : a ++ b = p := List.take_append_drop ls1.length p
    have hnd_all : (ls1 ++ ls2).Nodup := hnd_l
    rcases List.nodup_append.mp hnd_all with ⟨hnd1, hnd2, hdisj12⟩
    have hsplit_sum : ∀ w, edgeListVertexSum (TreeTail.edges (.cherryPair p1 ls1 p2 ls2)) p w =
        edgeListVertexSum (ls1.map (p1, ·)) a w + edgeListVertexSum (ls2.map (p2, ·)) b w := by
      intro w
      rw [← hab, TreeTail.edges]
      exact edgeListVertexSum_append _ _ a b w (by simp [ha_len])
    simp only [tailFinalSums, TreeTail.verts, List.map_cons, hp1_lt, hp2_lt, ↓reduceIte, hsplit_sum]
    have hp1_s1 : edgeListVertexSum (ls1.map (p1, ·)) a p1 = a.sum :=
      edgeListVertexSum_cherry_parent p1 ls1 a ha_len.symm
    have hp1_s2 : edgeListVertexSum (ls2.map (p2, ·)) b p1 = 0 :=
      edgeListVertexSum_cherry_other p2 p1 ls2 b hp12.symm
        (fun l hl => by have := hl_ge' l (List.mem_append_right _ hl); omega)
    have hp2_s1 : edgeListVertexSum (ls1.map (p1, ·)) a p2 = 0 :=
      edgeListVertexSum_cherry_other p1 p2 ls1 a hp12
        (fun l hl => by have := hl_ge' l (List.mem_append_left _ hl); omega)
    have hp2_s2 : edgeListVertexSum (ls2.map (p2, ·)) b p2 = b.sum :=
      edgeListVertexSum_cherry_parent p2 ls2 b hb_len.symm
    rw [hp1_s1, hp1_s2, hp2_s1, hp2_s2, add_zero, zero_add]
    refine congrArg (List.cons _) (congrArg (List.cons _) ?_)
    rw [List.map_append, ← hab]
    congr 1
    · have h1 : ls1.map (fun l => (if l < nv then getAt l vsums else 0) +
          (edgeListVertexSum (ls1.map (p1, ·)) a l + edgeListVertexSum (ls2.map (p2, ·)) b l)) =
          ls1.map (fun l => edgeListVertexSum (ls1.map (p1, ·)) a l) := by
        refine List.map_congr_left fun l hl => ?_
        have hl_ge : nv ≤ l := hl_ge' l (List.mem_append_left _ hl)
        have h0 : edgeListVertexSum (ls2.map (p2, ·)) b l = 0 :=
          edgeListVertexSum_cherry_other p2 l ls2 b (by omega)
            (fun y hy heq => hdisj12 l hl y hy heq.symm)
        simp [show ¬(l < nv) by omega, h0]
      rw [h1, edgeListVertexSum_cherry_leaf p1 ls1 a hnd1
        (fun l hl => by have := hl_ge' l (List.mem_append_left _ hl); omega) ha_len.symm]
    · have h2 : ls2.map (fun l => (if l < nv then getAt l vsums else 0) +
          (edgeListVertexSum (ls1.map (p1, ·)) a l + edgeListVertexSum (ls2.map (p2, ·)) b l)) =
          ls2.map (fun l => edgeListVertexSum (ls2.map (p2, ·)) b l) := by
        refine List.map_congr_left fun l hl => ?_
        have hl_ge : nv ≤ l := hl_ge' l (List.mem_append_right _ hl)
        have h0 : edgeListVertexSum (ls1.map (p1, ·)) a l = 0 :=
          edgeListVertexSum_cherry_other p1 l ls1 a (by omega)
            (fun y hy heq => hdisj12 y hy l hl heq)
        simp [show ¬(l < nv) by omega, h0]
      rw [h2, edgeListVertexSum_cherry_leaf p2 ls2 b hnd2
        (fun l hl => by have := hl_ge' l (List.mem_append_right _ hl); omega) hb_len.symm]
  | leaf2_1_1 p1 l1 l2 p2 l3 p3 l4 =>
    match p with
    | [x1, x2, x3, x4] =>
      simp only [TreeTail.parents, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_p
      simp only [TreeTail.leaves, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_l
      have hp1 : p1 < nv := hp_lt' p1 (by simp [TreeTail.parents])
      have hp2 : p2 < nv := hp_lt' p2 (by simp [TreeTail.parents])
      have hp3 : p3 < nv := hp_lt' p3 (by simp [TreeTail.parents])
      have hl1 : nv ≤ l1 := hl_ge' l1 (by simp [TreeTail.leaves])
      have hl2 : nv ≤ l2 := hl_ge' l2 (by simp [TreeTail.leaves])
      have hl3 : nv ≤ l3 := hl_ge' l3 (by simp [TreeTail.leaves])
      have hl4 : nv ≤ l4 := hl_ge' l4 (by simp [TreeTail.leaves])
      simp only [tailFinalSums, TreeTail.verts, TreeTail.edges, List.map_cons, List.map_nil,
        edgeListVertexSum, List.zip_cons_cons, List.zip_nil_right, List.sum_cons, List.sum_nil]
      have hne_pl : ∀ u l, u < nv → nv ≤ l → u ≠ l ∧ l ≠ u := fun u l hu hl => ⟨by omega, by omega⟩
      simp [hp1, hp2, hp3, show ¬(l1 < nv) by omega, show ¬(l2 < nv) by omega,
        show ¬(l3 < nv) by omega, show ¬(l4 < nv) by omega,
        hnd_p.1.1, Ne.symm hnd_p.1.1, hnd_p.1.2, Ne.symm hnd_p.1.2, hnd_p.2.1, Ne.symm hnd_p.2.1,
        hnd_l.1.1, Ne.symm hnd_l.1.1, hnd_l.1.2.1, Ne.symm hnd_l.1.2.1, hnd_l.1.2.2, Ne.symm hnd_l.1.2.2,
        hnd_l.2.1.1, Ne.symm hnd_l.2.1.1, hnd_l.2.1.2, Ne.symm hnd_l.2.1.2, hnd_l.2.2.1, Ne.symm hnd_l.2.2.1,
        (hne_pl p1 l1 hp1 hl1).1, (hne_pl p1 l2 hp1 hl2).1,
        (hne_pl p1 l3 hp1 hl3).1, (hne_pl p1 l3 hp1 hl3).2,
        (hne_pl p1 l4 hp1 hl4).1, (hne_pl p1 l4 hp1 hl4).2,
        (hne_pl p2 l1 hp2 hl1).1, (hne_pl p2 l1 hp2 hl1).2,
        (hne_pl p2 l2 hp2 hl2).1, (hne_pl p2 l2 hp2 hl2).2,
        (hne_pl p2 l4 hp2 hl4).1, (hne_pl p2 l4 hp2 hl4).2,
        (hne_pl p3 l1 hp3 hl1).1, (hne_pl p3 l1 hp3 hl1).2,
        (hne_pl p3 l2 hp3 hl2).1, (hne_pl p3 l2 hp3 hl2).2,
        (hne_pl p3 l3 hp3 hl3).1, (hne_pl p3 l3 hp3 hl3).2]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [TreeTail.edges] at hp
  | leaf3 p1 l1 p2 l2 p3 l3 =>
    match p with
    | [x1, x2, x3] =>
      simp only [TreeTail.parents, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_p
      simp only [TreeTail.leaves, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_l
      have hp1 : p1 < nv := hp_lt' p1 (by simp [TreeTail.parents])
      have hp2 : p2 < nv := hp_lt' p2 (by simp [TreeTail.parents])
      have hp3 : p3 < nv := hp_lt' p3 (by simp [TreeTail.parents])
      have hl1 : nv ≤ l1 := hl_ge' l1 (by simp [TreeTail.leaves])
      have hl2 : nv ≤ l2 := hl_ge' l2 (by simp [TreeTail.leaves])
      have hl3 : nv ≤ l3 := hl_ge' l3 (by simp [TreeTail.leaves])
      simp only [tailFinalSums, TreeTail.verts, TreeTail.edges, List.map_cons, List.map_nil,
        edgeListVertexSum, List.zip_cons_cons, List.zip_nil_right, List.sum_cons, List.sum_nil]
      have hne_pl : ∀ u l, u < nv → nv ≤ l → u ≠ l ∧ l ≠ u := fun u l hu hl => ⟨by omega, by omega⟩
      simp [hp1, hp2, hp3, show ¬(l1 < nv) by omega, show ¬(l2 < nv) by omega,
        show ¬(l3 < nv) by omega,
        hnd_p.1.1, Ne.symm hnd_p.1.1, hnd_p.1.2, Ne.symm hnd_p.1.2, hnd_p.2.1, Ne.symm hnd_p.2.1,
        hnd_l.1.1, Ne.symm hnd_l.1.1, hnd_l.1.2, Ne.symm hnd_l.1.2, hnd_l.2.1, Ne.symm hnd_l.2.1,
        (hne_pl p1 l2 hp1 hl2).1, (hne_pl p1 l2 hp1 hl2).2,
        (hne_pl p1 l3 hp1 hl3).1, (hne_pl p1 l3 hp1 hl3).2,
        (hne_pl p2 l1 hp2 hl1).1, (hne_pl p2 l1 hp2 hl1).2,
        (hne_pl p2 l3 hp2 hl3).1, (hne_pl p2 l3 hp2 hl3).2,
        (hne_pl p3 l1 hp3 hl1).1, (hne_pl p3 l1 hp3 hl1).2,
        (hne_pl p3 l2 hp3 hl2).1, (hne_pl p3 l2 hp3 hl2).2]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [TreeTail.edges] at hp
  | leaf4 p1 l1 p2 l2 p3 l3 p4 l4 =>
    match p with
    | [x1, x2, x3, x4] =>
      simp only [TreeTail.parents, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_p
      simp only [TreeTail.leaves, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_l
      have hp1 : p1 < nv := hp_lt' p1 (by simp [TreeTail.parents])
      have hp2 : p2 < nv := hp_lt' p2 (by simp [TreeTail.parents])
      have hp3 : p3 < nv := hp_lt' p3 (by simp [TreeTail.parents])
      have hp4 : p4 < nv := hp_lt' p4 (by simp [TreeTail.parents])
      have hl1 : nv ≤ l1 := hl_ge' l1 (by simp [TreeTail.leaves])
      have hl2 : nv ≤ l2 := hl_ge' l2 (by simp [TreeTail.leaves])
      have hl3 : nv ≤ l3 := hl_ge' l3 (by simp [TreeTail.leaves])
      have hl4 : nv ≤ l4 := hl_ge' l4 (by simp [TreeTail.leaves])
      simp only [tailFinalSums, TreeTail.verts, TreeTail.edges, List.map_cons, List.map_nil,
        edgeListVertexSum, List.zip_cons_cons, List.zip_nil_right, List.sum_cons, List.sum_nil]
      have hne_pl : ∀ u l, u < nv → nv ≤ l → u ≠ l ∧ l ≠ u := fun u l hu hl => ⟨by omega, by omega⟩
      simp [hp1, hp2, hp3, hp4, show ¬(l1 < nv) by omega, show ¬(l2 < nv) by omega,
        show ¬(l3 < nv) by omega, show ¬(l4 < nv) by omega,
        hnd_p.1.1, Ne.symm hnd_p.1.1, hnd_p.1.2.1, Ne.symm hnd_p.1.2.1, hnd_p.1.2.2, Ne.symm hnd_p.1.2.2,
        hnd_p.2.1.1, Ne.symm hnd_p.2.1.1, hnd_p.2.1.2, Ne.symm hnd_p.2.1.2, hnd_p.2.2.1, Ne.symm hnd_p.2.2.1,
        hnd_l.1.1, Ne.symm hnd_l.1.1, hnd_l.1.2.1, Ne.symm hnd_l.1.2.1, hnd_l.1.2.2, Ne.symm hnd_l.1.2.2,
        hnd_l.2.1.1, Ne.symm hnd_l.2.1.1, hnd_l.2.1.2, Ne.symm hnd_l.2.1.2, hnd_l.2.2.1, Ne.symm hnd_l.2.2.1,
        (hne_pl p1 l2 hp1 hl2).1, (hne_pl p1 l2 hp1 hl2).2,
        (hne_pl p1 l3 hp1 hl3).1, (hne_pl p1 l3 hp1 hl3).2,
        (hne_pl p1 l4 hp1 hl4).1, (hne_pl p1 l4 hp1 hl4).2,
        (hne_pl p2 l1 hp2 hl1).1, (hne_pl p2 l1 hp2 hl1).2,
        (hne_pl p2 l3 hp2 hl3).1, (hne_pl p2 l3 hp2 hl3).2,
        (hne_pl p2 l4 hp2 hl4).1, (hne_pl p2 l4 hp2 hl4).2,
        (hne_pl p3 l1 hp3 hl1).1, (hne_pl p3 l1 hp3 hl1).2,
        (hne_pl p3 l2 hp3 hl2).1, (hne_pl p3 l2 hp3 hl2).2,
        (hne_pl p3 l4 hp3 hl4).1, (hne_pl p3 l4 hp3 hl4).2,
        (hne_pl p4 l1 hp4 hl1).1, (hne_pl p4 l1 hp4 hl1).2,
        (hne_pl p4 l2 hp4 hl2).1, (hne_pl p4 l2 hp4 hl2).2,
        (hne_pl p4 l3 hp4 hl3).1, (hne_pl p4 l3 hp4 hl3).2]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [TreeTail.edges] at hp

theorem stepsFinalSums_eq (n nv : ℕ) (tail : TreeTail)
    (steps : List (ℕ × ℕ × Bool × Bool)) (vsums p : List ℕ)
    (hvlen : vsums.length = nv)
    (hsteps : checkSteps nv tail.edges steps = true)
    (htail : checkTail n nv tail = true)
    (hp : p.length = ((steps.map fun s => (s.1, s.2.1)) ++ tail.edges).length) :
    stepsFinalSums tail steps vsums p =
      (preDoneVerts steps ++ tail.verts).map fun w =>
        (if w < nv then getAt w vsums else 0) +
          edgeListVertexSum ((steps.map fun s => (s.1, s.2.1)) ++ tail.edges) p w := by
  induction steps generalizing vsums p with
  | nil =>
    simpa [stepsFinalSums, preDoneVerts] using tailFinalSums_eq n nv tail vsums p htail hp
  | cons st rest ih =>
    rcases st with ⟨u, v, ud, vd⟩
    cases p with
    | nil => simp at hp
    | cons x ps =>
      simp only [checkSteps, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsteps
      rcases hsteps with ⟨⟨⟨⟨huv_b, hvnv_b⟩, hud_ok⟩, hvd_ok⟩, hrest_ok⟩
      have huv : u < v := nat_lt_of_blt_true huv_b
      have hvnv : v < nv := nat_lt_of_blt_true hvnv_b
      have hunv : u < nv := Nat.lt_trans huv hvnv
      set restEdges := (rest.map fun s => (s.1, s.2.1)) ++ tail.edges
      set vsums' := addAt v x (addAt u x vsums)
      have hvlen' : vsums'.length = nv := by simp [vsums', addAt_length, hvlen]
      have hps_len : ps.length = restEdges.length := by simpa [restEdges] using hp
      have hih := ih vsums' ps hvlen' hrest_ok hps_len
      have hshift : ∀ w : ℕ,
          (if w < nv then getAt w vsums' else 0) + edgeListVertexSum restEdges ps w =
          (if w < nv then getAt w vsums else 0) + edgeListVertexSum ((u, v) :: restEdges) (x :: ps) w := by
        intro w
        rw [edgeListVertexSum_cons]
        by_cases hw : w < nv
        · simp only [hw, ↓reduceIte, vsums']
          rw [getAt_addAt v w x _ (by simp [addAt_length, hvlen, hw]),
              getAt_addAt u w x vsums (by omega)]
          by_cases hwu : w = u
          · subst w
            have hne : u ≠ v := by omega
            simp [hne]; omega
          · by_cases hwv : w = v
            · subst w
              have hne : u ≠ v := by omega
              simp [Ne.symm hne]; omega
            · have h1 : ¬(u = w) := Ne.symm hwu
              have h2 : ¬(v = w) := Ne.symm hwv
              simp [hwu, hwv, h1, h2]
        · have h1 : ¬(u = w) := by omega
          have h2 : ¬(v = w) := by omega
          simp [hw, h1, h2]
      have hrest_map :
          ((preDoneVerts rest ++ tail.verts).map fun w =>
            (if w < nv then getAt w vsums' else 0) + edgeListVertexSum restEdges ps w) =
          ((preDoneVerts rest ++ tail.verts).map fun w =>
            (if w < nv then getAt w vsums else 0) + edgeListVertexSum ((u, v) :: restEdges) (x :: ps) w) :=
        List.map_congr_left fun w _ => hshift w
      simp only [stepsFinalSums, preDoneVerts, List.map_append, List.map_cons, List.cons_append]
      rw [hih, hrest_map]
      simp only [List.append_assoc]
      have h_ud : (if ud then [getAt u vsums + x] else []) =
          (if ud then [u] else []).map fun w =>
            (if w < nv then getAt w vsums else 0) + edgeListVertexSum ((u, v) :: restEdges) (x :: ps) w := by
        cases ud
        · rfl
        · have hud_false : hasVertPair restEdges u = false := by
            rcases hud_ok with h | h
            · simp at h
            · exact h
          have hu0 := edgeListVertexSum_eq_zero_of_not_hasVert restEdges ps u hud_false
          simp [edgeListVertexSum_cons, hunv, hu0]
      have h_vd : (if vd then [getAt v vsums + x] else []) =
          (if vd then [v] else []).map fun w =>
            (if w < nv then getAt w vsums else 0) + edgeListVertexSum ((u, v) :: restEdges) (x :: ps) w := by
        cases vd
        · rfl
        · have hvd_false : hasVertPair restEdges v = false := by
            rcases hvd_ok with h | h
            · simp at h
            · exact h
          have hv0 := edgeListVertexSum_eq_zero_of_not_hasVert restEdges ps v hvd_false
          simp [edgeListVertexSum_cons, hvnv, hv0]
      rw [h_ud, h_vd, List.map_append]

theorem isAntimagicEdgeList_iff_stepsFinalSums_nodup (n : ℕ) (plan : TreePlan) (p : List ℕ)
    (hsteps : checkSteps plan.nv plan.tail.edges plan.pre = true)
    (htail : checkTail n plan.nv plan.tail = true)
    (hallV : (preDoneVerts plan.pre ++ plan.tail.verts).Perm (List.range n))
    (hp : p.length = plan.allEdges.length) :
    isAntimagicEdgeList n plan.allEdges p = true ↔
      (stepsFinalSums plan.tail plan.pre (List.replicate plan.nv 0) p).Nodup := by
  have hsf := stepsFinalSums_eq n plan.nv plan.tail plan.pre (List.replicate plan.nv 0) p
    (List.length_replicate) hsteps htail hp
  have hzero : ∀ w, (if w < plan.nv then getAt w (List.replicate plan.nv 0) else 0) +
      edgeListVertexSum plan.allEdges p w = edgeListVertexSum plan.allEdges p w := fun w => by
    split_ifs <;> simp [getAt_replicate_zero]
  have hsf' : stepsFinalSums plan.tail plan.pre (List.replicate plan.nv 0) p =
      (preDoneVerts plan.pre ++ plan.tail.verts).map (edgeListVertexSum plan.allEdges p) := by
    rw [hsf]
    exact List.map_congr_left fun w _ => hzero w
  unfold isAntimagicEdgeList
  rw [listNodupBool_eq_true_iff, hsf']
  exact (hallV.map (edgeListVertexSum plan.allEdges p)).nodup_iff.symm

end FinalSums

/-! ## Section 4: `evalTail` Soundness (All 5 `TreeTail` Constructors) -/

section TailSoundness

/-- Generic permutation-table equivalence: mapping an index permutation table `idxList` by an
injective function `f : Fin k → ℕ` yields a permutation of `permsOf ((List.finRange k).map f)`. -/
theorem perm_of_idxList {k : ℕ} (idxList : List (List (Fin k)))
    (hnd : idxList.Nodup) (hlen : idxList.length = k.factorial)
    (hall : ∀ idx ∈ idxList, idx.Perm (List.finRange k))
    (f : Fin k → ℕ) (hfinj : Function.Injective f) :
    (idxList.map (List.map f)).Perm (permsOf ((List.finRange k).map f)) := by
  have hf_nd : ((List.finRange k).map f).Nodup := (List.nodup_finRange k).map hfinj
  have h1_nd : (idxList.map (List.map f)).Nodup := hnd.map (List.map_injective_iff.mpr hfinj)
  have h2_nd : (permsOf ((List.finRange k).map f)).Nodup := nodup_permsOf _ hf_nd
  have h1_len : (idxList.map (List.map f)).length = (permsOf ((List.finRange k).map f)).length := by
    rw [List.length_map, length_permsOf _ hf_nd, List.length_map, List.length_finRange, hlen]
  refine perm_of_subset_length_nodup h1_nd h2_nd h1_len fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨idx, hidx, rfl⟩
  exact (mem_permsOf_iff _ _).mpr ((hall idx hidx).map f)

def perm3Idx : List (List (Fin 3)) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

theorem perm3Idx_perm : ∀ idx ∈ perm3Idx, idx.Perm (List.finRange 3) := by
  intro idx hidx
  have hnd : idx.Nodup := by
    have : perm3Idx.all (fun l => decide l.Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this idx hidx)
  have hlen : idx.length = 3 := by
    have : perm3Idx.all (fun l => decide (l.length = 3)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this idx hidx)
  exact perm_of_subset_length_nodup hnd (List.nodup_finRange 3) (by simp [hlen])
    (fun x _ => List.mem_finRange x)

def perm4Idx : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

theorem perm4Idx_perm : ∀ idx ∈ perm4Idx, idx.Perm (List.finRange 4) := by
  intro idx hidx
  have hnd : idx.Nodup := by
    have : perm4Idx.all (fun l => decide l.Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this idx hidx)
  have hlen : idx.length = 4 := by
    have : perm4Idx.all (fun l => decide (l.length = 4)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this idx hidx)
  exact perm_of_subset_length_nodup hnd (List.nodup_finRange 4) (by simp [hlen])
    (fun x _ => List.mem_finRange x)

/-- 12 unordered-first-pair × 2-swap index table (24 permutations) matching `evalLeaf211Tag`. -/
def perm211Idx : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [1, 0, 2, 3],
   [0, 1, 3, 2], [1, 0, 3, 2],
   [0, 2, 1, 3], [2, 0, 1, 3],
   [0, 2, 3, 1], [2, 0, 3, 1],
   [0, 3, 1, 2], [3, 0, 1, 2],
   [0, 3, 2, 1], [3, 0, 2, 1],
   [1, 2, 0, 3], [2, 1, 0, 3],
   [1, 2, 3, 0], [2, 1, 3, 0],
   [1, 3, 0, 2], [3, 1, 0, 2],
   [1, 3, 2, 0], [3, 1, 2, 0],
   [2, 3, 0, 1], [3, 2, 0, 1],
   [2, 3, 1, 0], [3, 2, 1, 0]]

theorem perm211Idx_perm : ∀ idx ∈ perm211Idx, idx.Perm (List.finRange 4) := by
  intro idx hidx
  have hnd : idx.Nodup := by
    have : perm211Idx.all (fun l => decide l.Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this idx hidx)
  have hlen : idx.length = 4 := by
    have : perm211Idx.all (fun l => decide (l.length = 4)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this idx hidx)
  exact perm_of_subset_length_nodup hnd (List.nodup_finRange 4) (by simp [hlen])
    (fun x _ => List.mem_finRange x)

theorem chk3Sums_le (a b c s1 s2 s3 : ℕ) (seen : List ℕ)
    (hnd : [a, b, c].Nodup) (hseen : seen.Nodup) (hdisj : ∀ x ∈ [a, b, c], x ∉ seen)
    (p : List ℕ) (hp : p.Perm [a, b, c]) :
    chk3Sums a b c seen s1 s2 s3 ≤ if ([s1, s2, s3] ++ p ++ seen).Nodup then 1 else 0 := by
  unfold chk3Sums
  cases h12 : Nat.beq s1 s2
  · cases h13 : Nat.beq s1 s3
    · cases h23 : Nat.beq s2 s3
      · cases ho1 : ok3 a b c seen s1
        · exact Nat.zero_le _
        · cases ho2 : ok3 a b c seen s2
          · exact Nat.zero_le _
          · cases ho3 : ok3 a b c seen s3
            · exact Nat.zero_le _
            · have hne12 : s1 ≠ s2 := nat_ne_of_beq_false h12
              have hne13 : s1 ≠ s3 := nat_ne_of_beq_false h13
              have hne23 : s2 ≠ s3 := nat_ne_of_beq_false h23
              rcases (ok3_eq_true_iff a b c seen s1).mp ho1 with ⟨h1a, h1b, h1c, h1s⟩
              rcases (ok3_eq_true_iff a b c seen s2).mp ho2 with ⟨h2a, h2b, h2c, h2s⟩
              rcases (ok3_eq_true_iff a b c seen s3).mp ho3 with ⟨h3a, h3b, h3c, h3s⟩
              have hnd_ps : (p ++ seen).Nodup := List.nodup_append.mpr
                ⟨hp.nodup_iff.mpr hnd, hseen, fun x hx y hy heq => hdisj x (hp.mem_iff.mp hx) (heq ▸ hy)⟩
              have hnot_mem : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ∉ seen → s ∉ p ++ seen := by
                intro s hsa hsb hsc hss hm
                rcases List.mem_append.mp hm with hmp | hms
                · have := hp.mem_iff.mp hmp; simp_all
                · exact hss hms
              have hgood : ([s1, s2, s3] ++ p ++ seen).Nodup := by
                rw [List.append_assoc]
                simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
                exact ⟨⟨hne12, hne13, hnot_mem s1 h1a h1b h1c h1s⟩,
                  ⟨hne23, hnot_mem s2 h2a h2b h2c h2s⟩,
                  hnot_mem s3 h3a h3b h3c h3s, hnd_ps⟩
              simp only [hgood, ite_true]
              exact le_rfl
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem chk211Sums_le (a b c d s1 s2 s3 : ℕ) (seen : List ℕ)
    (hnd : [a, b, c, d].Nodup) (hseen : seen.Nodup) (hdisj : ∀ x ∈ [a, b, c, d], x ∉ seen)
    (p1 p2 : List ℕ) (hp1 : p1.Perm [a, b, c, d]) (hp2 : p2.Perm [a, b, c, d]) :
    chk211Sums a b c d seen s1 s2 s3 ≤
      (if ([s1, s2, s3] ++ p1 ++ seen).Nodup then 1 else 0) +
      (if ([s1, s2, s3] ++ p2 ++ seen).Nodup then 1 else 0) := by
  unfold chk211Sums
  cases h12 : Nat.beq s1 s2
  · cases h13 : Nat.beq s1 s3
    · cases h23 : Nat.beq s2 s3
      · cases ho1 : ok4 a b c d seen s1
        · exact Nat.zero_le _
        · cases ho2 : ok4 a b c d seen s2
          · exact Nat.zero_le _
          · cases ho3 : ok4 a b c d seen s3
            · exact Nat.zero_le _
            · have hne12 : s1 ≠ s2 := nat_ne_of_beq_false h12
              have hne13 : s1 ≠ s3 := nat_ne_of_beq_false h13
              have hne23 : s2 ≠ s3 := nat_ne_of_beq_false h23
              rcases (ok4_eq_true_iff a b c d seen s1).mp ho1 with ⟨h1a, h1b, h1c, h1d, h1s⟩
              rcases (ok4_eq_true_iff a b c d seen s2).mp ho2 with ⟨h2a, h2b, h2c, h2d, h2s⟩
              rcases (ok4_eq_true_iff a b c d seen s3).mp ho3 with ⟨h3a, h3b, h3c, h3d, h3s⟩
              have hmk : ∀ p : List ℕ, p.Perm [a, b, c, d] → ([s1, s2, s3] ++ p ++ seen).Nodup := by
                intro p hp
                have hnd_ps : (p ++ seen).Nodup := List.nodup_append.mpr
                  ⟨hp.nodup_iff.mpr hnd, hseen, fun x hx y hy heq => hdisj x (hp.mem_iff.mp hx) (heq ▸ hy)⟩
                have hnot_mem : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → s ∉ seen → s ∉ p ++ seen := by
                  intro s hsa hsb hsc hsd hss hm
                  rcases List.mem_append.mp hm with hmp | hms
                  · have := hp.mem_iff.mp hmp; simp_all
                  · exact hss hms
                rw [List.append_assoc]
                simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
                exact ⟨⟨hne12, hne13, hnot_mem s1 h1a h1b h1c h1d h1s⟩,
                  ⟨hne23, hnot_mem s2 h2a h2b h2c h2d h2s⟩,
                  hnot_mem s3 h3a h3b h3c h3d h3s, hnd_ps⟩
              simp only [hmk p1 hp1, hmk p2 hp2, ite_true]
              exact le_rfl
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem chk4Sums_le (a b c d s1 s2 s3 s4 : ℕ) (seen : List ℕ)
    (hnd : [a, b, c, d].Nodup) (hseen : seen.Nodup) (hdisj : ∀ x ∈ [a, b, c, d], x ∉ seen)
    (p : List ℕ) (hp : p.Perm [a, b, c, d]) :
    chk4Sums a b c d seen s1 s2 s3 s4 ≤ if ([s1, s2, s3, s4] ++ p ++ seen).Nodup then 1 else 0 := by
  unfold chk4Sums
  cases h12 : Nat.beq s1 s2
  · cases h13 : Nat.beq s1 s3
    · cases h14 : Nat.beq s1 s4
      · cases h23 : Nat.beq s2 s3
        · cases h24 : Nat.beq s2 s4
          · cases h34 : Nat.beq s3 s4
            · cases ho1 : ok4 a b c d seen s1
              · exact Nat.zero_le _
              · cases ho2 : ok4 a b c d seen s2
                · exact Nat.zero_le _
                · cases ho3 : ok4 a b c d seen s3
                  · exact Nat.zero_le _
                  · cases ho4 : ok4 a b c d seen s4
                    · exact Nat.zero_le _
                    · have hne12 : s1 ≠ s2 := nat_ne_of_beq_false h12
                      have hne13 : s1 ≠ s3 := nat_ne_of_beq_false h13
                      have hne14 : s1 ≠ s4 := nat_ne_of_beq_false h14
                      have hne23 : s2 ≠ s3 := nat_ne_of_beq_false h23
                      have hne24 : s2 ≠ s4 := nat_ne_of_beq_false h24
                      have hne34 : s3 ≠ s4 := nat_ne_of_beq_false h34
                      rcases (ok4_eq_true_iff a b c d seen s1).mp ho1 with ⟨h1a, h1b, h1c, h1d, h1s⟩
                      rcases (ok4_eq_true_iff a b c d seen s2).mp ho2 with ⟨h2a, h2b, h2c, h2d, h2s⟩
                      rcases (ok4_eq_true_iff a b c d seen s3).mp ho3 with ⟨h3a, h3b, h3c, h3d, h3s⟩
                      rcases (ok4_eq_true_iff a b c d seen s4).mp ho4 with ⟨h4a, h4b, h4c, h4d, h4s⟩
                      have hnd_ps : (p ++ seen).Nodup := List.nodup_append.mpr
                        ⟨hp.nodup_iff.mpr hnd, hseen, fun x hx y hy heq => hdisj x (hp.mem_iff.mp hx) (heq ▸ hy)⟩
                      have hnot_mem : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → s ∉ seen → s ∉ p ++ seen := by
                        intro s hsa hsb hsc hsd hss hm
                        rcases List.mem_append.mp hm with hmp | hms
                        · have := hp.mem_iff.mp hmp; simp_all
                        · exact hss hms
                      have hgood : ([s1, s2, s3, s4] ++ p ++ seen).Nodup := by
                        rw [List.append_assoc]
                        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
                        exact ⟨⟨hne12, hne13, hne14, hnot_mem s1 h1a h1b h1c h1d h1s⟩,
                          ⟨hne23, hne24, hnot_mem s2 h2a h2b h2c h2d h2s⟩,
                          ⟨hne34, hnot_mem s3 h3a h3b h3c h3d h3s⟩,
                          hnot_mem s4 h4a h4b h4c h4d h4s, hnd_ps⟩
                      simp only [hgood, ite_true]
                      exact le_rfl
            · exact Nat.zero_le _
          · exact Nat.zero_le _
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem length_filter_eq_sum_ite {α : Type*} (L : List α) (P : α → Bool) :
    (L.filter P).length = (L.map fun x => if P x = true then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases P a <;> simp [ih, Nat.add_comm]

theorem evalCherrySplits_le (p1 : ℕ) (ls1 : List ℕ) (p2 : ℕ) (ls2 : List ℕ)
    (vsums rem seen : List ℕ) (hnd : rem.Nodup) (hseen : seen.Nodup)
    (hdisj : ∀ x ∈ rem, x ∉ seen) (hlen : rem.length = ls1.length + ls2.length)
    (splitsList : List (List ℕ × List ℕ))
    (hmem_sp : ∀ sp ∈ splitsList, sp.2.length = ls2.length ∧ (sp.1 ++ sp.2).Perm rem)
    (hpw : splitsList.Pairwise (fun sp1 sp2 => ¬sp1.1.Perm sp2.1)) :
    evalCherrySplits (getAt p1 vsums) (getAt p2 vsums)
      (Nat.mul (factNat ls1.length) (factNat ls2.length)) rem seen splitsList ≤
      ((permsOf rem).filter fun p =>
        decide ((tailFinalSums (.cherryPair p1 ls1 p2 ls2) vsums p ++ seen).Nodup)).length := by
  let v1 := getAt p1 vsums
  let v2 := getAt p2 vsums
  let mult := Nat.mul (factNat ls1.length) (factNat ls2.length)
  let P : List ℕ → Bool := fun p =>
    decide ((tailFinalSums (.cherryPair p1 ls1 p2 ls2) vsums p ++ seen).Nodup)
  -- For each passing split `(s1L, s2L)`, emit all `s1L.length! * s2L.length!` concatenated perms
  let block : List ℕ × List ℕ → List (List ℕ) := fun (s1L, s2L) =>
    let s1 := Nat.add v1 (sumNatList s1L)
    let s2 := Nat.add v2 (sumNatList s2L)
    match Nat.beq s1 s2 with
    | true => []
    | false =>
      match okFresh rem seen s1 with
      | false => []
      | true =>
        match okFresh rem seen s2 with
        | false => []
        | true => (permsOf s1L).flatMap fun a => (permsOf s2L).map fun b => a ++ b
  let good := splitsList.flatMap block
  have hblock_len : ∀ sp ∈ splitsList,
      (block sp).length =
        let s1 := Nat.add v1 (sumNatList sp.1)
        let s2 := Nat.add v2 (sumNatList sp.2)
        match Nat.beq s1 s2 with
        | true => 0
        | false =>
          match okFresh rem seen s1 with
          | false => 0
          | true =>
            match okFresh rem seen s2 with
            | false => 0
            | true => mult := by
    rintro ⟨s1L, s2L⟩ hsp
    rcases hmem_sp (s1L, s2L) hsp with ⟨hs2_len, hperm⟩
    dsimp only at hs2_len hperm
    have hs1_len : s1L.length = ls1.length := by
      have := hperm.length_eq; rw [List.length_append] at this; omega
    have hnd_app : (s1L ++ s2L).Nodup := hperm.nodup_iff.mpr hnd
    rcases List.nodup_append.mp hnd_app with ⟨hnd1, hnd2, _⟩
    dsimp only [block]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    rw [List.length_flatMap]
    have hmap : ((permsOf s1L).map fun a => ((permsOf s2L).map fun b => a ++ b).length) =
        List.replicate (permsOf s1L).length (permsOf s2L).length := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp
    rw [hmap, List.sum_replicate, smul_eq_mul, length_permsOf s1L hnd1, length_permsOf s2L hnd2,
      hs1_len, hs2_len]
    simp [mult, factNat_eq_factorial]
  have hgood_len : good.length = evalCherrySplits v1 v2 mult rem seen splitsList := by
    dsimp only [good]
    rw [List.length_flatMap]
    clear hpw
    induction splitsList with
    | nil => rfl
    | cons sp rest ih =>
      rcases sp with ⟨s1L, s2L⟩
      simp only [List.map_cons, List.sum_cons, evalCherrySplits]
      rw [hblock_len (s1L, s2L) List.mem_cons_self,
        ih (fun x hx => hmem_sp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hblock_len x (List.mem_cons_of_mem _ hx))]
      rfl
  have hblock_nd : ∀ sp ∈ splitsList, (block sp).Nodup := by
    rintro ⟨s1L, s2L⟩ hsp
    rcases hmem_sp (s1L, s2L) hsp with ⟨_, hperm⟩
    rcases List.nodup_append.mp (hperm.nodup_iff.mpr hnd) with ⟨hnd1, hnd2, _⟩
    dsimp only [block]
    split <;> try exact List.nodup_nil
    split <;> try exact List.nodup_nil
    split <;> try exact List.nodup_nil
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_permsOf s2L hnd2).map (fun _ _ h => List.append_cancel_left h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (nodup_permsOf s1L hnd1)
    intro a1 a2 ha1 ha2 hne
    refine List.disjoint_left.mpr fun p hp1 hp2 => ?_
    rcases List.mem_map.mp hp1 with ⟨b1, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨b2, _, heq⟩
    have hlen_a : a1.length = a2.length := by
      have h1 := ((mem_permsOf_iff s1L a1).mp ha1).length_eq
      have h2 := ((mem_permsOf_iff s1L a2).mp ha2).length_eq
      omega
    exact hne (List.append_inj heq hlen_a.symm).1.symm
  have hgood_nd : good.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨hblock_nd, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro sp1 sp2 hsp1 hsp2 hnot_perm
    refine List.disjoint_left.mpr fun p hp1 hp2 => ?_
    rcases hmem_sp sp1 hsp1 with ⟨hs2_1, hperm1⟩
    rcases hmem_sp sp2 hsp2 with ⟨hs2_2, hperm2⟩
    have hs1_1 : sp1.1.length = ls1.length := by
      have := hperm1.length_eq; rw [List.length_append] at this; omega
    have hs1_2 : sp2.1.length = ls1.length := by
      have := hperm2.length_eq; rw [List.length_append] at this; omega
    have hextract : ∀ (sp : List ℕ × List ℕ), sp.1.length = ls1.length → p ∈ block sp →
        (p.take ls1.length).Perm sp.1 := by
      intro ⟨u1, u2⟩ hu1 hp_mem
      dsimp only [block] at hp_mem
      cases h1 : Nat.beq (Nat.add v1 (sumNatList u1)) (Nat.add v2 (sumNatList u2))
      · rw [h1] at hp_mem
        cases h2 : okFresh rem seen (Nat.add v1 (sumNatList u1))
        · rw [h2] at hp_mem; simp at hp_mem
        · rw [h2] at hp_mem
          cases h3 : okFresh rem seen (Nat.add v2 (sumNatList u2))
          · rw [h3] at hp_mem; simp at hp_mem
          · rw [h3] at hp_mem
            rcases List.mem_flatMap.mp hp_mem with ⟨a, ha, hb_mem⟩
            rcases List.mem_map.mp hb_mem with ⟨b, _, rfl⟩
            have ha_perm : a.Perm u1 := (mem_permsOf_iff u1 a).mp ha
            have ha_len : a.length = ls1.length := ha_perm.length_eq.trans hu1
            simpa [List.take_left' ha_len] using ha_perm
      · rw [h1] at hp_mem; simp at hp_mem
    exact hnot_perm ((hextract sp1 hs1_1 hp1).symm.trans (hextract sp2 hs1_2 hp2))
  have hgood_sub : ∀ p ∈ good, p ∈ (permsOf rem).filter P := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨⟨s1L, s2L⟩, hsp, hp_blk⟩
    rcases hmem_sp (s1L, s2L) hsp with ⟨hs2_len, hperm_sp⟩
    dsimp only at hs2_len hperm_sp
    have hs1_len : s1L.length = ls1.length := by
      have := hperm_sp.length_eq; rw [List.length_append] at this; omega
    dsimp only [block] at hp_blk
    cases hne12 : Nat.beq (Nat.add v1 (sumNatList s1L)) (Nat.add v2 (sumNatList s2L))
    · rw [hne12] at hp_blk
      cases hok1 : okFresh rem seen (Nat.add v1 (sumNatList s1L))
      · rw [hok1] at hp_blk; simp at hp_blk
      · rw [hok1] at hp_blk
        cases hok2 : okFresh rem seen (Nat.add v2 (sumNatList s2L))
        · rw [hok2] at hp_blk; simp at hp_blk
        · rw [hok2] at hp_blk
          rcases List.mem_flatMap.mp hp_blk with ⟨a, ha, hb_mem⟩
          rcases List.mem_map.mp hb_mem with ⟨b, hb, rfl⟩
          have ha_perm : a.Perm s1L := (mem_permsOf_iff s1L a).mp ha
          have hb_perm : b.Perm s2L := (mem_permsOf_iff s2L b).mp hb
          have hab_perm : (a ++ b).Perm rem := (ha_perm.append hb_perm).trans hperm_sp
          rw [List.mem_filter]
          refine ⟨(mem_permsOf_iff rem (a ++ b)).mpr hab_perm, ?_⟩
          dsimp only [P]
          rw [decide_eq_true_eq]
          dsimp only [tailFinalSums]
          have ha_len : a.length = ls1.length := ha_perm.length_eq.trans hs1_len
          rw [List.take_left' ha_len, List.drop_left' ha_len, ha_perm.sum_eq, hb_perm.sum_eq]
          have hne : v1 + s1L.sum ≠ v2 + s2L.sum := by
            have := nat_ne_of_beq_false hne12
            simpa [nat_add_eq, sumNatList_eq_sum] using this
          rcases (okFresh_eq_true_iff rem seen _).mp hok1 with ⟨h1r, h1s⟩
          rcases (okFresh_eq_true_iff rem seen _).mp hok2 with ⟨h2r, h2s⟩
          rw [nat_add_eq, sumNatList_eq_sum] at h1r h1s h2r h2s
          have hnd_ps : (a ++ b ++ seen).Nodup := List.nodup_append.mpr
            ⟨hab_perm.nodup_iff.mpr hnd, hseen,
             fun x hx y hy heq => hdisj x (hab_perm.mem_iff.mp hx) (heq ▸ hy)⟩
          have h1not : v1 + s1L.sum ∉ a ++ b ++ seen := by
            intro hm; rcases List.mem_append.mp hm with h1 | h2
            · exact h1r (hab_perm.mem_iff.mp h1)
            · exact h1s h2
          have h2not : v2 + s2L.sum ∉ a ++ b ++ seen := by
            intro hm; rcases List.mem_append.mp hm with h1 | h2
            · exact h2r (hab_perm.mem_iff.mp h1)
            · exact h2s h2
          simp only [List.cons_append, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hne, h1not⟩, h2not, hnd_ps⟩
    · rw [hne12] at hp_blk; simp at hp_blk
  rw [← hgood_len]
  exact nodup_length_le_of_subset hgood_nd hgood_sub

theorem evalTail_le (tail : TreeTail) (vsums seen rem tags : List ℕ)
    (hnd : rem.Nodup) (hseen : seen.Nodup) (hlen : rem.length = tail.edges.length) :
    evalTail tail vsums seen rem tags ≤
      ((permsOf rem).filter fun p => decide ((tailFinalSums tail vsums p ++ seen).Nodup)).length := by
  unfold evalTail
  cases hdisj_b : allDisjSeen seen rem
  · exact Nat.zero_le _
  · have hdisj : ∀ x ∈ rem, x ∉ seen := (allDisjSeen_eq_true_iff seen rem).mp hdisj_b
    cases tail with
    | cherry par ls =>
      dsimp only
      cases hok : okFresh rem seen (Nat.add (getAt par vsums) (sumNatList rem))
      · exact Nat.zero_le _
      · rcases (okFresh_eq_true_iff rem seen _).mp hok with ⟨hpr, hps⟩
        rw [sumNatList_eq_sum] at hpr hps
        have hall : ∀ p ∈ permsOf rem,
            decide ((tailFinalSums (.cherry par ls) vsums p ++ seen).Nodup) = true := by
          intro p hp
          have hperm : p.Perm rem := (mem_permsOf_iff rem p).mp hp
          rw [decide_eq_true_eq]
          simp only [tailFinalSums, List.cons_append, List.nodup_cons, hperm.sum_eq]
          refine ⟨?_, List.nodup_append.mpr
            ⟨hperm.nodup_iff.mpr hnd, hseen,
             fun x hx y hy heq => hdisj x (hperm.mem_iff.mp hx) (heq ▸ hy)⟩⟩
          intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hpr (hperm.mem_iff.mp h1)
          · exact hps h2
        rw [List.filter_eq_self.mpr hall, length_permsOf rem hnd, factNat_eq_factorial]
        have hlen' : ls.length = rem.length := by simpa [TreeTail.edges] using hlen.symm
        rw [hlen']
    | cherryPair p1 ls1 p2 ls2 =>
      have hlen' : rem.length = ls1.length + ls2.length := by simpa [TreeTail.edges] using hlen
      exact evalCherrySplits_le p1 ls1 p2 ls2 vsums rem seen hnd hseen hdisj hlen'
        (chooseSplits ls2.length rem) (fun _ h => chooseSplits_mem h)
        (chooseSplits_pairwise_not_perm hnd)
    | leaf3 p1 l1 p2 l2 p3 l3 =>
      match rem with
      | [a, b, c] =>
        let f : Fin 3 → ℕ := ![a, b, c]
        have hfinj : Function.Injective f := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> omega
        have hperm_l : (perm3Idx.map (List.map f)).Perm (permsOf [a, b, c]) := by
          have hfr : (List.finRange 3).map f = [a, b, c] := rfl
          simpa [hfr] using perm_of_idxList perm3Idx (by decide) rfl perm3Idx_perm f hfinj
        let P : List ℕ → Bool := fun p =>
          decide ((tailFinalSums (.leaf3 p1 l1 p2 l2 p3 l3) vsums p ++ seen).Nodup)
        rw [← (hperm_l.filter P).length_eq, length_filter_eq_sum_ite]
        refine (evalTags_le_sum_range _ 6 tags (fun t ht => by
          unfold evalLeaf3Tag; match t with | 0|1|2|3|4|5 => omega | _+6 => rfl)).trans ?_
        rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
        have h1 : ∀ (x y z : ℕ), [x, y, z].Perm [a, b, c] →
            chk3Sums a b c seen (getAt p1 vsums + x) (getAt p2 vsums + y) (getAt p3 vsums + z) ≤
              if P [x, y, z] = true then 1 else 0 := by
          intro x y z hp
          have hc := chk3Sums_le a b c (getAt p1 vsums + x) (getAt p2 vsums + y) (getAt p3 vsums + z)
            seen hnd hseen hdisj [x, y, z] hp
          simpa [P, tailFinalSums, decide_eq_true_eq] using hc
        have h0 := h1 a b c (by simp)
        have h1' := h1 a c b (by apply List.Perm.cons; exact List.Perm.swap _ _ _)
        have h2 := h1 b a c (List.Perm.swap _ _ _)
        have h3 := h1 b c a ((List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap _ _ _))
        have h4 := h1 c a b ((List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c [])))
        have h5 := h1 c b a (((List.Perm.cons c (List.Perm.swap a b [])).trans (List.Perm.swap _ _ _)).trans (List.Perm.cons a (List.Perm.swap b c [])))
        simp only [perm3Idx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          evalLeaf3Tag, nat_add_eq, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact Nat.add_le_add h0 (Nat.add_le_add h1' (Nat.add_le_add h2
          (Nat.add_le_add h3 (Nat.add_le_add h4 (Nat.add_le_add h5 le_rfl)))))
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact Nat.zero_le _
    | leaf2_1_1 p1 l1 l2 p2 l3 p3 l4 =>
      match rem with
      | [a, b, c, d] =>
        let f : Fin 4 → ℕ := ![a, b, c, d]
        have hfinj : Function.Injective f := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> omega
        have hperm_l : (perm211Idx.map (List.map f)).Perm (permsOf [a, b, c, d]) := by
          have hfr : (List.finRange 4).map f = [a, b, c, d] := rfl
          simpa [hfr] using perm_of_idxList perm211Idx (by decide) rfl perm211Idx_perm f hfinj
        let P : List ℕ → Bool := fun p =>
          decide ((tailFinalSums (.leaf2_1_1 p1 l1 l2 p2 l3 p3 l4) vsums p ++ seen).Nodup)
        rw [← (hperm_l.filter P).length_eq, length_filter_eq_sum_ite]
        refine (evalTags_le_sum_range _ 12 tags (fun t ht => by
          unfold evalLeaf211Tag; match t with
          | 0|1|2|3|4|5|6|7|8|9|10|11 => omega | _+12 => rfl)).trans ?_
        have hmem_perm : ∀ idx ∈ perm211Idx, (idx.map f).Perm [a, b, c, d] := fun idx hidx => by
          have hfr : (List.finRange 4).map f = [a, b, c, d] := rfl
          simpa [hfr] using (perm211Idx_perm idx hidx).map f
        have hpair : ∀ (x y z w : ℕ), [x, y, z, w].Perm [a, b, c, d] →
            chk211Sums a b c d seen (getAt p1 vsums + (x + y)) (getAt p2 vsums + z) (getAt p3 vsums + w) ≤
              (if P [x, y, z, w] = true then 1 else 0) + (if P [y, x, z, w] = true then 1 else 0) := by
          intro x y z w hp1
          have hp2 : [y, x, z, w].Perm [a, b, c, d] := (List.Perm.swap x y [z, w]).trans hp1
          have hc := chk211Sums_le a b c d (getAt p1 vsums + (x + y)) (getAt p2 vsums + z) (getAt p3 vsums + w)
            seen hnd hseen hdisj [x, y, z, w] [y, x, z, w] hp1 hp2
          simpa [P, tailFinalSums, decide_eq_true_eq, Nat.add_comm y x] using hc
        have h0  := hpair a b c d (hmem_perm [0,1,2,3] (by decide))
        have h1  := hpair a b d c (hmem_perm [0,1,3,2] (by decide))
        have h2  := hpair a c b d (hmem_perm [0,2,1,3] (by decide))
        have h3  := hpair a c d b (hmem_perm [0,2,3,1] (by decide))
        have h4  := hpair a d b c (hmem_perm [0,3,1,2] (by decide))
        have h5  := hpair a d c b (hmem_perm [0,3,2,1] (by decide))
        have h6  := hpair b c a d (hmem_perm [1,2,0,3] (by decide))
        have h7  := hpair b c d a (hmem_perm [1,2,3,0] (by decide))
        have h8  := hpair b d a c (hmem_perm [1,3,0,2] (by decide))
        have h9  := hpair b d c a (hmem_perm [1,3,2,0] (by decide))
        have h10 := hpair c d a b (hmem_perm [2,3,0,1] (by decide))
        have h11 := hpair c d b a (hmem_perm [2,3,1,0] (by decide))
        rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]
        simp only [perm211Idx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          evalLeaf211Tag, nat_add_eq, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hstep : ∀ (u v1 v2 r1 r2 : ℕ), u ≤ v1 + v2 → r1 ≤ r2 → u + r1 ≤ v1 + (v2 + r2) :=
          fun _ _ _ _ _ h1 h2 => by omega
        exact hstep _ _ _ _ _ h0 (hstep _ _ _ _ _ h1 (hstep _ _ _ _ _ h2 (hstep _ _ _ _ _ h3
          (hstep _ _ _ _ _ h4 (hstep _ _ _ _ _ h5 (hstep _ _ _ _ _ h6 (hstep _ _ _ _ _ h7
          (hstep _ _ _ _ _ h8 (hstep _ _ _ _ _ h9 (hstep _ _ _ _ _ h10 (hstep _ _ _ _ _ h11 le_rfl)))))))))))
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact Nat.zero_le _
    | leaf4 p1 l1 p2 l2 p3 l3 p4 l4 =>
      match rem with
      | [a, b, c, d] =>
        let f : Fin 4 → ℕ := ![a, b, c, d]
        have hfinj : Function.Injective f := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> omega
        have hperm_l : (perm4Idx.map (List.map f)).Perm (permsOf [a, b, c, d]) := by
          have hfr : (List.finRange 4).map f = [a, b, c, d] := rfl
          simpa [hfr] using perm_of_idxList perm4Idx (by decide) rfl perm4Idx_perm f hfinj
        let P : List ℕ → Bool := fun p =>
          decide ((tailFinalSums (.leaf4 p1 l1 p2 l2 p3 l3 p4 l4) vsums p ++ seen).Nodup)
        rw [← (hperm_l.filter P).length_eq, length_filter_eq_sum_ite]
        refine (evalTags_le_sum_range _ 24 tags (fun t ht => by
          unfold evalLeaf4Tag; match t with
          | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23 => omega
          | _+24 => rfl)).trans ?_
        have hmem_perm : ∀ idx ∈ perm4Idx, (idx.map f).Perm [a, b, c, d] := fun idx hidx => by
          have hfr : (List.finRange 4).map f = [a, b, c, d] := rfl
          simpa [hfr] using (perm4Idx_perm idx hidx).map f
        have h1 : ∀ (x y z w : ℕ), [x, y, z, w].Perm [a, b, c, d] →
            chk4Sums a b c d seen (getAt p1 vsums + x) (getAt p2 vsums + y) (getAt p3 vsums + z) (getAt p4 vsums + w) ≤
              if P [x, y, z, w] = true then 1 else 0 := by
          intro x y z w hp
          have hc := chk4Sums_le a b c d (getAt p1 vsums + x) (getAt p2 vsums + y) (getAt p3 vsums + z) (getAt p4 vsums + w)
            seen hnd hseen hdisj [x, y, z, w] hp
          by_cases h : (tailFinalSums (.leaf4 p1 l1 p2 l2 p3 l3 p4 l4) vsums [x, y, z, w] ++ seen).Nodup
          · have hP : P [x, y, z, w] = true := decide_eq_true h
            simp only [hP, ite_true]
            have h' : ([getAt p1 vsums + x, getAt p2 vsums + y, getAt p3 vsums + z, getAt p4 vsums + w] ++
                [x, y, z, w] ++ seen).Nodup := h
            simpa only [h', ite_true] using hc
          · have hP : P [x, y, z, w] = false := decide_eq_false h
            simp only [hP, Bool.false_eq_true, ite_false]
            have h' : ¬([getAt p1 vsums + x, getAt p2 vsums + y, getAt p3 vsums + z, getAt p4 vsums + w] ++
                [x, y, z, w] ++ seen).Nodup := h
            simpa only [h', ite_false] using hc
        have q0  := h1 a b c d (hmem_perm [0,1,2,3] (by decide))
        have q1  := h1 a b d c (hmem_perm [0,1,3,2] (by decide))
        have q2  := h1 a c b d (hmem_perm [0,2,1,3] (by decide))
        have q3  := h1 a c d b (hmem_perm [0,2,3,1] (by decide))
        have q4  := h1 a d b c (hmem_perm [0,3,1,2] (by decide))
        have q5  := h1 a d c b (hmem_perm [0,3,2,1] (by decide))
        have q6  := h1 b a c d (hmem_perm [1,0,2,3] (by decide))
        have q7  := h1 b a d c (hmem_perm [1,0,3,2] (by decide))
        have q8  := h1 b c a d (hmem_perm [1,2,0,3] (by decide))
        have q9  := h1 b c d a (hmem_perm [1,2,3,0] (by decide))
        have q10 := h1 b d a c (hmem_perm [1,3,0,2] (by decide))
        have q11 := h1 b d c a (hmem_perm [1,3,2,0] (by decide))
        have q12 := h1 c a b d (hmem_perm [2,0,1,3] (by decide))
        have q13 := h1 c a d b (hmem_perm [2,0,3,1] (by decide))
        have q14 := h1 c b a d (hmem_perm [2,1,0,3] (by decide))
        have q15 := h1 c b d a (hmem_perm [2,1,3,0] (by decide))
        have q16 := h1 c d a b (hmem_perm [2,3,0,1] (by decide))
        have q17 := h1 c d b a (hmem_perm [2,3,1,0] (by decide))
        have q18 := h1 d a b c (hmem_perm [3,0,1,2] (by decide))
        have q19 := h1 d a c b (hmem_perm [3,0,2,1] (by decide))
        have q20 := h1 d b a c (hmem_perm [3,1,0,2] (by decide))
        have q21 := h1 d b c a (hmem_perm [3,1,2,0] (by decide))
        have q22 := h1 d c a b (hmem_perm [3,2,0,1] (by decide))
        have q23 := h1 d c b a (hmem_perm [3,2,1,0] (by decide))
        rw [show List.range 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] from rfl]
        simp only [perm4Idx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          evalLeaf4Tag, nat_add_eq, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact Nat.add_le_add q0 (Nat.add_le_add q1 (Nat.add_le_add q2 (Nat.add_le_add q3
          (Nat.add_le_add q4 (Nat.add_le_add q5 (Nat.add_le_add q6 (Nat.add_le_add q7
          (Nat.add_le_add q8 (Nat.add_le_add q9 (Nat.add_le_add q10 (Nat.add_le_add q11
          (Nat.add_le_add q12 (Nat.add_le_add q13 (Nat.add_le_add q14 (Nat.add_le_add q15
          (Nat.add_le_add q16 (Nat.add_le_add q17 (Nat.add_le_add q18 (Nat.add_le_add q19
          (Nat.add_le_add q20 (Nat.add_le_add q21 (Nat.add_le_add q22 (Nat.add_le_add q23 le_rfl)))))))))))))))))))))))
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact Nat.zero_le _

end TailSoundness

/-! ## Section 5: `evalTrie`, `evalChildren`, `evalRootBranch`, `sumRootBranches` Soundness -/

section TrieSoundness

def goodPerm (tail : TreeTail) (steps : List (ℕ × ℕ × Bool × Bool))
    (vsums seen : List ℕ) (p : List ℕ) : Bool :=
  decide ((stepsFinalSums tail steps vsums p ++ seen).Nodup)

theorem goodPerm_step_iff (tail : TreeTail) (u v : ℕ) (ud vd : Bool)
    (rest : List (ℕ × ℕ × Bool × Bool)) (vsums seen : List ℕ) (x : ℕ) (t : List ℕ) :
    let su := getAt u vsums + x
    let sv := getAt v vsums + x
    let vsums' := addAt v x (addAt u x vsums)
    let seen1 := if ud then su :: seen else seen
    let seen2 := if vd then sv :: seen1 else seen1
    (stepsFinalSums tail ((u, v, ud, vd) :: rest) vsums (x :: t) ++ seen).Nodup ↔
      (stepsFinalSums tail rest vsums' t ++ seen2).Nodup := by
  dsimp only
  simp only [stepsFinalSums]
  cases ud <;> cases vd
  · simp
  · have hp : ([getAt v vsums + x] ++ stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++ seen).Perm
        (stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++ (getAt v vsums + x) :: seen) := by
      simpa using List.perm_middle.symm
    simpa using hp.nodup_iff
  · have hp : ([getAt u vsums + x] ++ stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++ seen).Perm
        (stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++ (getAt u vsums + x) :: seen) := by
      simpa using List.perm_middle.symm
    simpa using hp.nodup_iff
  · have hp1 : ([getAt u vsums + x] ++ [getAt v vsums + x] ++
        stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++ seen).Perm
        (stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++
          (getAt v vsums + x) :: (getAt u vsums + x) :: seen) := by
      have h1 : ((getAt u vsums + x) :: (getAt v vsums + x) ::
          (stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++ seen)).Perm
          ((getAt v vsums + x) :: (stepsFinalSums tail rest (addAt v x (addAt u x vsums)) t ++
            (getAt u vsums + x) :: seen)) :=
        (List.Perm.swap _ _ _).trans (List.Perm.cons _ List.perm_middle.symm)
      simpa [List.append_assoc] using h1.trans List.perm_middle.symm
    simpa using hp1.nodup_iff

mutual
theorem evalTrie_le (tail : TreeTail) (steps : List (ℕ × ℕ × Bool × Bool))
    (rem vsums seen : List ℕ) (w : WNode)
    (hnd : rem.Nodup) (hseen : seen.Nodup) (hlen : rem.length = steps.length + tail.edges.length) :
    evalTrie tail steps rem vsums seen w ≤
      ((permsOf rem).filter (goodPerm tail steps vsums seen)).length := by
  match steps, w with
  | [], .lf =>
    have h := evalTail_le tail vsums seen rem [] hnd hseen (by simpa using hlen)
    exact h
  | [], .lft tags =>
    have h := evalTail_le tail vsums seen rem tags hnd hseen (by simpa using hlen)
    exact h
  | (u, v, ud, vd) :: rest, .br cs =>
    simp only [evalTrie]
    have hch := evalChildren_le tail u v ud vd rest rem vsums seen 0 cs hnd hseen hlen
    exact hch.trans (length_filter_le_of_imp (permsOf rem) _ _ fun p _ hp => ((Bool.and_eq_true _ _).mp hp).2)
  | [], .br _ | _ :: _, .lf | _ :: _, .lft _ =>
    exact Nat.zero_le _

theorem evalChildren_le (tail : TreeTail) (u v : ℕ) (ud vd : Bool)
    (rest : List (ℕ × ℕ × Bool × Bool)) (rem vsums seen : List ℕ) (prev : ℕ)
    (cs : List (ℕ × WNode))
    (hnd : rem.Nodup) (hseen : seen.Nodup)
    (hlen : rem.length = ((u, v, ud, vd) :: rest).length + tail.edges.length) :
    evalChildren tail u v ud vd rest rem vsums seen prev cs ≤
      ((permsOf rem).filter fun p =>
        decide (prev < p.headD 0) && goodPerm tail ((u, v, ud, vd) :: rest) vsums seen p).length := by
  match cs with
  | [] => exact Nat.zero_le _
  | (x, ch) :: more =>
    unfold evalChildren
    cases hlt_b : Nat.blt prev x
    · exact Nat.zero_le _
    · have hlt : prev < x := nat_lt_of_blt_true hlt_b
      cases hrem : removeOne x rem with
      | none => exact Nat.zero_le _
      | some rem' =>
        dsimp only
        rcases removeOne_some_perm hrem with ⟨_, hperm_x⟩
        have hnd' : rem'.Nodup := (List.nodup_cons.mp (hperm_x.nodup_iff.mpr hnd)).2
        have hlen' : rem'.length = rest.length + tail.edges.length := by
          have := hperm_x.length_eq; simp at this hlen; omega
        have hmore := evalChildren_le tail u v ud vd rest rem vsums seen x more hnd hseen hlen
        have hsplit := length_filter_head_split (permsOf rem) prev x hlt
          (goodPerm tail ((u, v, ud, vd) :: rest) vsums seen)
        rw [length_filter_head_eq rem hnd x rem' hrem] at hsplit
        set su := Nat.add (getAt u vsums) x
        set sv := Nat.add (getAt v vsums) x
        set vsums' := addAt v x (addAt u x vsums)
        have hcongr : ∀ (seen2 : List ℕ),
            (∀ t, goodPerm tail rest vsums' seen2 t = goodPerm tail ((u, v, ud, vd) :: rest) vsums seen (x :: t)) →
            seen2.Nodup →
            evalTrie tail rest rem' vsums' seen2 ch ≤
              ((permsOf rem').filter fun t => goodPerm tail ((u, v, ud, vd) :: rest) vsums seen (x :: t)).length := by
          intro seen2 heq hnd2
          have := evalTrie_le tail rest rem' vsums' seen2 ch hnd' hnd2 hlen'
          rwa [List.filter_congr fun t _ => heq t] at this
        rw [nat_add_eq]
        refine (Nat.add_le_add ?_ hmore).trans hsplit
        clear hmore hsplit
        cases ud
        · cases vd
          · exact hcongr seen (fun t => by
              unfold goodPerm
              simp only [goodPerm_step_iff tail u v false false rest vsums seen x t,
                Bool.false_eq_true, ↓reduceIte]; rfl) hseen
          · cases hv_in : inList sv seen
            · have hv_nm : sv ∉ seen := (inList_eq_false_iff sv seen).mp hv_in
              exact hcongr (sv :: seen) (fun t => by
                unfold goodPerm
                simp only [goodPerm_step_iff tail u v false true rest vsums seen x t,
                  Bool.false_eq_true, ↓reduceIte]; rfl) (List.nodup_cons.mpr ⟨hv_nm, hseen⟩)
            · exact Nat.zero_le _
        · cases hu_in : inList su seen
          · have hu_nm : su ∉ seen := (inList_eq_false_iff su seen).mp hu_in
            cases vd
            · exact hcongr (su :: seen) (fun t => by
                unfold goodPerm
                simp only [goodPerm_step_iff tail u v true false rest vsums seen x t,
                  Bool.false_eq_true, ↓reduceIte]; rfl) (List.nodup_cons.mpr ⟨hu_nm, hseen⟩)
            · cases hvu : Nat.beq sv su
              · have hne : sv ≠ su := nat_ne_of_beq_false hvu
                cases hv_in : inList sv seen
                · have hv_nm : sv ∉ seen := (inList_eq_false_iff sv seen).mp hv_in
                  have hnd2 : (sv :: su :: seen).Nodup :=
                    List.nodup_cons.mpr ⟨by simp [hne, hv_nm], List.nodup_cons.mpr ⟨hu_nm, hseen⟩⟩
                  exact hcongr (sv :: su :: seen) (fun t => by
                    unfold goodPerm
                    simp only [goodPerm_step_iff tail u v true true rest vsums seen x t,
                      ↓reduceIte]; rfl) hnd2
                · exact Nat.zero_le _
              · exact Nat.zero_le _
          · exact Nat.zero_le _
end

theorem evalRootBranch_le (plan : TreePlan) (rem : List ℕ) (enforceLt : Bool) (x : ℕ) (ch : WNode)
    (hnd : rem.Nodup) (hlen : rem.length = plan.pre.length + plan.tail.edges.length) :
    evalRootBranch plan rem enforceLt x ch ≤
      ((permsOf rem).filter fun p =>
        decide (p.headD 0 = x) &&
        ((if enforceLt then decide (p.getD 0 0 < p.getD 1 0) else true) &&
          goodPerm plan.tail plan.pre (List.replicate plan.nv 0) [] p)).length := by
  unfold evalRootBranch
  cases hpre : plan.pre with
  | nil => exact Nat.zero_le _
  | cons st rest =>
    rcases st with ⟨u, v, ud, vd⟩
    cases hrem : removeOne x rem with
    | none => exact Nat.zero_le _
    | some rem' =>
      dsimp only
      rcases removeOne_some_perm hrem with ⟨_, hperm_x⟩
      have hnd' : rem'.Nodup := (List.nodup_cons.mp (hperm_x.nodup_iff.mpr hnd)).2
      have hlen' : rem'.length = rest.length + plan.tail.edges.length := by
        have := hperm_x.length_eq; rw [hpre] at hlen; simp at this hlen; omega
      rw [length_filter_head_eq rem hnd x rem' hrem]
      set vsums := List.replicate plan.nv 0
      set su := Nat.add (getAt u vsums) x
      set sv := Nat.add (getAt v vsums) x
      set vsums' := addAt v x (addAt u x vsums)
      set seen1 : List ℕ := match ud with | true => [su] | false => []
      set seen2 : List ℕ := match vd with | true => sv :: seen1 | false => seen1
      have hseen2_eq : seen2 = (if vd then sv :: (if ud then [su] else []) else (if ud then [su] else [])) := by
        cases ud <;> cases vd <;> rfl
      have hgp_eq : ∀ t, goodPerm plan.tail rest vsums' seen2 t =
          goodPerm plan.tail ((u, v, ud, vd) :: rest) vsums [] (x :: t) := by
        intro t
        unfold goodPerm
        rw [hseen2_eq]
        simp only [goodPerm_step_iff plan.tail u v ud vd rest vsums [] x t]
        rfl
      cases enforceLt
      · have h1 : seen2.Nodup →
            evalTrie plan.tail rest rem' vsums' seen2 ch ≤
              ((permsOf rem').filter fun t =>
                (if false = true then decide ((x :: t).getD 0 0 < (x :: t).getD 1 0) else true) &&
                  goodPerm plan.tail ((u, v, ud, vd) :: rest) vsums [] (x :: t)).length := by
          intro hseen2_nd
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          have h := evalTrie_le plan.tail rest rem' vsums' seen2 ch hnd' hseen2_nd hlen'
          rwa [List.filter_congr fun t _ => hgp_eq t] at h
        cases ud <;> cases vd <;> dsimp only
        · exact h1 (by simp [seen2, seen1])
        · exact h1 (by simp [seen2, seen1])
        · exact h1 (by simp [seen2, seen1])
        · cases hbeq : Nat.beq sv su
          · exact h1 (by simp [seen2, seen1, nat_ne_of_beq_false hbeq])
          · exact Nat.zero_le _
      · cases rest with
        | nil =>
          cases ud <;> cases vd <;> first | exact Nat.zero_le _ | (cases Nat.beq sv su <;> exact Nat.zero_le _)
        | cons st1 rest1 =>
          rcases st1 with ⟨u1, v1, ud1, vd1⟩
          cases ch with
          | lf | lft _ =>
            cases ud <;> cases vd <;> first | exact Nat.zero_le _ | (cases Nat.beq sv su <;> exact Nat.zero_le _)
          | br cs1 =>
            have h1 : seen2.Nodup →
                evalChildren plan.tail u1 v1 ud1 vd1 rest1 rem' vsums' seen2 x cs1 ≤
                  ((permsOf rem').filter fun t =>
                    (if true = true then decide ((x :: t).getD 0 0 < (x :: t).getD 1 0) else true) &&
                      goodPerm plan.tail ((u, v, ud, vd) :: (u1, v1, ud1, vd1) :: rest1) vsums [] (x :: t)).length := by
              intro hseen2_nd
              simp only [↓reduceIte]
              have hch := evalChildren_le plan.tail u1 v1 ud1 vd1 rest1 rem' vsums' seen2 x cs1
                hnd' hseen2_nd hlen'
              have hcongr : ∀ t,
                  (decide (x < t.headD 0) && goodPerm plan.tail ((u1, v1, ud1, vd1) :: rest1) vsums' seen2 t) =
                  (decide ((x :: t).getD 0 0 < (x :: t).getD 1 0) &&
                    goodPerm plan.tail ((u, v, ud, vd) :: (u1, v1, ud1, vd1) :: rest1) vsums [] (x :: t)) := by
                intro t
                have hhd : (x :: t).getD 1 0 = t.headD 0 := by cases t <;> rfl
                have h0 : (x :: t).getD 0 0 = x := rfl
                rw [h0, hhd, hgp_eq t]
              rwa [List.filter_congr fun t _ => hcongr t] at hch
            cases ud <;> cases vd <;> dsimp only
            · exact h1 (by simp [seen2, seen1])
            · exact h1 (by simp [seen2, seen1])
            · exact h1 (by simp [seen2, seen1])
            · cases hbeq : Nat.beq sv su
              · exact h1 (by simp [seen2, seen1, nat_ne_of_beq_false hbeq])
              · exact Nat.zero_le _

theorem sumRootBranches_le (plan : TreePlan) (rem : List ℕ) (enforceLt : Bool)
    (prev : ℕ) (cs : List (ℕ × WNode))
    (hnd : rem.Nodup) (hlen : rem.length = plan.pre.length + plan.tail.edges.length)
    (hstrict : strictRootKeys prev cs = true) :
    sumRootBranches plan rem enforceLt cs ≤
      ((permsOf rem).filter fun p =>
        decide (prev < p.headD 0) &&
        ((if enforceLt then decide (p.getD 0 0 < p.getD 1 0) else true) &&
          goodPerm plan.tail plan.pre (List.replicate plan.nv 0) [] p)).length := by
  induction cs generalizing prev with
  | nil => exact Nat.zero_le _
  | cons xc rest ih =>
    rcases xc with ⟨x, ch⟩
    unfold strictRootKeys at hstrict
    cases hlt_b : Nat.blt prev x
    · rw [hlt_b] at hstrict; cases hstrict
    · rw [hlt_b] at hstrict
      have hlt : prev < x := nat_lt_of_blt_true hlt_b
      unfold sumRootBranches
      have h1 := evalRootBranch_le plan rem enforceLt x ch hnd hlen
      have h2 := ih x hstrict
      have hsp := length_filter_head_split (permsOf rem) prev x hlt
        (fun p => (if enforceLt then decide (p.getD 0 0 < p.getD 1 0) else true) &&
          goodPerm plan.tail plan.pre (List.replicate plan.nv 0) [] p)
      exact (Nat.add_le_add h1 h2).trans hsp

end TrieSoundness

/-! ## Section 6: Exact Graph Count & 2× Involution Edge-Swap Automorphism Bound -/

section GraphAndAut

theorem antimagicCount_simpleGraphOfPairs_eq (n : ℕ) (es : List (ℕ × ℕ))
    (hbounds : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hnd : es.Nodup) :
    antimagicCount (simpleGraphOfPairs n es) =
      ((permsOf (List.range' 1 es.length)).filter (isAntimagicEdgeList n es)).length := by
  set m := es.length
  let edges : Fin m → Fin n × Fin n := fun i =>
    let e := es[i.1]'i.2
    let hb := hbounds e (List.getElem_mem i.2)
    (⟨e.1, Nat.lt_trans hb.1 hb.2⟩, ⟨e.2, hb.2⟩)
  have hstrict : ∀ i : Fin m, (edges i).1 < (edges i).2 := fun i =>
    (hbounds (es[i.1]'i.2) (List.getElem_mem i.2)).1
  have hinj : Function.Injective edges := by
    intro i j hij
    have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) hij
    have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) hij
    dsimp [edges] at h1 h2
    have he : es[i.1]'i.2 = es[j.1]'j.2 := Prod.ext h1 h2
    exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i.1, i.2⟩) (a₂ := ⟨j.1, j.2⟩) he))
  have hiso : simpleGraphOfPairs n es ≃g graphOfEdges edges :=
    { toEquiv := Equiv.refl (Fin n)
      map_rel_iff' := fun {u v} => by
        simp only [Equiv.refl_apply, simpleGraphOfPairs, graphOfEdges, hasPair, List.any_eq_true,
          Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨i, hi | hi⟩, huv⟩
          · refine ⟨huv, es[i.1]'i.2, List.getElem_mem i.2, Or.inl ?_⟩
            exact ⟨congrArg (fun p : Fin n × Fin n => p.1.1) hi,
              congrArg (fun p : Fin n × Fin n => p.2.1) hi⟩
          · refine ⟨huv, es[i.1]'i.2, List.getElem_mem i.2, Or.inr ?_⟩
            exact ⟨congrArg (fun p : Fin n × Fin n => p.1.1) hi,
              congrArg (fun p : Fin n × Fin n => p.2.1) hi⟩
        · rintro ⟨huv, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
            exact ⟨⟨⟨idx, hidx⟩, Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))⟩, huv⟩
          · rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
            exact ⟨⟨⟨idx, hidx⟩, Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))⟩, huv⟩ }
  rw [antimagicCount_congr hiso, antimagicCount_graphOfEdges_eq edges hstrict hinj,
    countAntimagicEdges]
  congr 1
  refine List.filter_congr fun p hp => ?_
  have hplen : p.length = m := ((mem_permsOf_iff _ p).mp hp).length_eq.trans (List.length_range')
  have hmap : (List.finRange n).map (vertexSumList edges p) =
      (List.range n).map (edgeListVertexSum es p) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.cast_mk]
    unfold vertexSumList edgeListVertexSum
    congr 1
    apply List.ext_getElem (by simp [m, hplen])
    intro idx hidx1 _
    have hidx_lt : idx < m := by simpa using hidx1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_zip, Fin.cast_mk,
      List.getD_eq_getElem _ _ (by omega : idx < p.length)]
    dsimp [edges]
    by_cases hcond : k = (es[idx]'hidx_lt).1 ∨ k = (es[idx]'hidx_lt).2
    · rcases hcond with h1 | h2
      · simp [Fin.ext_iff, h1]
      · simp [Fin.ext_iff, h2]
    · push Not at hcond
      simp [Fin.ext_iff, hcond.1, hcond.2, Ne.symm hcond.1, Ne.symm hcond.2]
  unfold isAntimagicList isAntimagicEdgeList
  rw [hmap]

theorem edgeListVertexSum_eq_finRange (es : List (ℕ × ℕ)) (p : List ℕ) (v : ℕ)
    (hlen : p.length = es.length) :
    edgeListVertexSum es p v =
      ((List.finRange es.length).map fun i =>
        if (es[i.1]'i.2).1 == v || (es[i.1]'i.2).2 == v then p.getD i.1 0 else 0).sum := by
  unfold edgeListVertexSum
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro idx hidx1 _
  have hlt : idx < es.length := by simpa [hlen] using hidx1
  simp [List.getElem_zip, List.getElem?_eq_getElem (by omega : idx < p.length)]

/-- 2× Involution Edge-Swap Automorphism Bound: if `aut` is an involution automorphism of `es`
swapping `es[0]` and `es[1]`, then `2 * #{antimagic p | p[0] < p[1]} ≤ #{antimagic p}`. -/
theorem two_mul_lt_le_filter_antimagic (n : ℕ) (es : List (ℕ × ℕ)) (aut : List ℕ)
    (hbounds : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hnd : es.Nodup)
    (hm2 : 2 ≤ es.length) (haut : isSwapAutRaw n es aut = true) :
    2 * ((permsOf (List.range' 1 es.length)).filter fun p =>
      decide (p.getD 0 0 < p.getD 1 0) && isAntimagicEdgeList n es p).length ≤
      ((permsOf (List.range' 1 es.length)).filter (isAntimagicEdgeList n es)).length := by
  set m := es.length
  unfold isSwapAutRaw at haut
  simp only [Bool.and_eq_true, isIsoRaw_eq_isIsoPairs, List.all_eq_true, List.mem_range] at haut
  rcases haut with ⟨⟨hiso, hinvol_b⟩, hswap_b⟩
  have hinvol : ∀ u < n, getAt (getAt u aut) aut = u := fun u hu =>
    Nat.eq_of_beq_eq_true (hinvol_b u hu)
  simp only [isIsoPairs, isPermFin, Bool.and_eq_true, beq_iff_eq, listNodupBool_eq_true_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq] at hiso
  rcases hiso with ⟨⟨⟨haut_len, haut_nd⟩, haut_lt⟩, hadj⟩
  have haut_lt' : ∀ u < n, getAt u aut < n := fun u hu => by
    rw [getAt_eq_getD, List.getD_eq_getElem aut 0 (by omega)]
    exact haut_lt _ (List.getElem_mem _)
  have haut_inj : ∀ u < n, ∀ v < n, getAt u aut = getAt v aut → u = v := by
    intro u hu v hv heq
    have h1 := hinvol u hu
    have h2 := hinvol v hv
    rw [← h1, heq, h2]
  have haut_perm_range : aut.Perm (List.range n) :=
    perm_range_of_nodup_lt haut_len haut_nd haut_lt
  -- Build the induced edge-index involution σ : Fin m → Fin m
  have hex_edge : ∀ i : Fin m, ∃ j : Fin m,
      (es[j.1]'j.2).1 = min (getAt (es[i.1]'i.2).1 aut) (getAt (es[i.1]'i.2).2 aut) ∧
      (es[j.1]'j.2).2 = max (getAt (es[i.1]'i.2).1 aut) (getAt (es[i.1]'i.2).2 aut) := by
    intro i
    set a := (es[i.1]'i.2).1
    set b := (es[i.1]'i.2).2
    have hab := hbounds (es[i.1]'i.2) (List.getElem_mem i.2)
    have ha_lt : a < n := Nat.lt_trans hab.1 hab.2
    have hb_lt : b < n := hab.2
    have hab_ne : a ≠ b := by omega
    have hp_ab : hasPair es a b = true := by
      unfold hasPair
      exact List.any_eq_true.mpr ⟨es[i.1]'i.2, List.getElem_mem i.2, by simp [a, b]⟩
    have hpair := hadj a ha_lt b hb_lt
    simp only [hab_ne, ↓reduceIte, beq_iff_eq, ← getAt_eq_getD] at hpair
    rw [hp_ab] at hpair
    have hp_img : hasPair es (getAt a aut) (getAt b aut) = true := hpair.symm
    rcases List.any_eq_true.mp hp_img with ⟨e, he_mem, he_eq⟩
    rcases List.mem_iff_getElem.mp he_mem with ⟨j, hj, rfl⟩
    have he_lt := (hbounds (es[j]'hj) (List.getElem_mem hj)).1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he_eq
    refine ⟨⟨j, hj⟩, ?_⟩
    rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact ⟨(min_eq_left (le_of_lt he_lt)).symm, (max_eq_right (le_of_lt he_lt)).symm⟩
    · rw [← h1, ← h2]; exact ⟨(min_eq_right (le_of_lt he_lt)).symm, (max_eq_left (le_of_lt he_lt)).symm⟩
  let σ : Fin m → Fin m := fun i => Classical.choose (hex_edge i)
  have hσ_spec : ∀ i : Fin m,
      (es[(σ i).1]'(σ i).2).1 = min (getAt (es[i.1]'i.2).1 aut) (getAt (es[i.1]'i.2).2 aut) ∧
      (es[(σ i).1]'(σ i).2).2 = max (getAt (es[i.1]'i.2).1 aut) (getAt (es[i.1]'i.2).2 aut) :=
    fun i => Classical.choose_spec (hex_edge i)
  have hσ_invol : ∀ i : Fin m, σ (σ i) = i := by
    intro i
    rcases hσ_spec i with ⟨h1, h2⟩
    rcases hσ_spec (σ i) with ⟨h3, h4⟩
    set a := (es[i.1]'i.2).1
    set b := (es[i.1]'i.2).2
    have hab := hbounds (es[i.1]'i.2) (List.getElem_mem i.2)
    have ha_lt : a < n := Nat.lt_trans hab.1 hab.2
    have hb_lt : b < n := hab.2
    have hpair_eq : es[(σ (σ i)).1]'(σ (σ i)).2 = es[i.1]'i.2 := by
      rw [h1, h2] at h3 h4
      apply Prod.ext
      · rw [h3]
        by_cases hle : getAt a aut ≤ getAt b aut
        · rw [min_eq_left hle, max_eq_right hle, hinvol a ha_lt, hinvol b hb_lt, min_eq_left (le_of_lt hab.1)]
        · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle),
            hinvol a ha_lt, hinvol b hb_lt, min_eq_right (le_of_lt hab.1)]
      · rw [h4]
        by_cases hle : getAt a aut ≤ getAt b aut
        · rw [min_eq_left hle, max_eq_right hle, hinvol a ha_lt, hinvol b hb_lt, max_eq_right (le_of_lt hab.1)]
        · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle),
            hinvol a ha_lt, hinvol b hb_lt, max_eq_left (le_of_lt hab.1)]
    exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨(σ (σ i)).1, (σ (σ i)).2⟩) (a₂ := ⟨i.1, i.2⟩) hpair_eq))
  have hσ_inj : Function.Injective σ := fun i j hij => by
    have := congrArg σ hij; rwa [hσ_invol, hσ_invol] at this
  have hσ_perm : ((List.finRange m).map σ).Perm (List.finRange m) :=
    perm_of_subset_length_nodup ((List.nodup_finRange m).map hσ_inj) (List.nodup_finRange m)
      (by simp) (fun x _ => List.mem_finRange x)
  -- σ swaps index 0 and index 1
  have hσ_0 : σ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    obtain ⟨u0, v0, u1, v1, es2, hes_eq⟩ : ∃ u0 v0 u1 v1 es2, es = (u0, v0) :: (u1, v1) :: es2 := by
      have hm2' : 2 ≤ es.length := hm2
      match es, hm2' with
      | (u0, v0) :: (u1, v1) :: es2, _ => exact ⟨u0, v0, u1, v1, es2, rfl⟩
      | [], h => simp at h
      | [_], h => simp at h
    rw [hes_eq] at hswap_b
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hswap_b
    have he1_lt : u1 < v1 := (hbounds (u1, v1) (by rw [hes_eq]; simp)).1
    rcases hσ_spec ⟨0, by omega⟩ with ⟨h1, h2⟩
    have hget0 : es[0]'(by omega) = (u0, v0) := by simp [hes_eq]
    have hget1 : es[1]'(by omega) = (u1, v1) := by simp [hes_eq]
    rw [hget0] at h1 h2
    have hpair_eq : es[(σ ⟨0, by omega⟩).1]'(σ ⟨0, by omega⟩).2 = es[1]'(by omega) := by
      rw [hget1]
      rcases hswap_b with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · have ha0' := Nat.eq_of_beq_eq_true ha0
        have hb0' := Nat.eq_of_beq_eq_true hb0
        rw [ha0', hb0'] at h1 h2
        exact Prod.ext (by rw [h1, min_eq_left (le_of_lt he1_lt)])
          (by rw [h2, max_eq_right (le_of_lt he1_lt)])
      · have ha0' := Nat.eq_of_beq_eq_true ha0
        have hb0' := Nat.eq_of_beq_eq_true hb0
        rw [ha0', hb0'] at h1 h2
        exact Prod.ext (by rw [h1, min_eq_right (le_of_lt he1_lt)])
          (by rw [h2, max_eq_left (le_of_lt he1_lt)])
    exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨(σ ⟨0, by omega⟩).1, (σ ⟨0, by omega⟩).2⟩) (a₂ := ⟨1, by omega⟩) hpair_eq))
  have hσ_1 : σ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by rw [← hσ_0, hσ_invol]
  -- Define pullback action on edge-label lists
  let actP : List ℕ → List ℕ := fun p => (List.finRange m).map fun i => p.getD (σ i).1 0
  have hact_len : ∀ p, (actP p).length = m := fun p => by simp [actP]
  have hact_getD : ∀ p (i : Fin m), (actP p).getD i.1 0 = p.getD (σ i).1 0 := by
    intro p i
    rw [List.getD_eq_getElem _ _ (by simp [actP])]
    simp [actP]
  have hact_invol : ∀ p, p.length = m → actP (actP p) = p := by
    intro p hp
    apply List.ext_getElem (by simp [actP, hp])
    intro k hk1 _
    have hk : k < m := by simpa [actP] using hk1
    simp only [actP, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hσ_invol,
      List.getD_eq_getElem _ _ (by omega : k < p.length)]
  have hact_perm : ∀ p, p.length = m → (actP p).Perm p := by
    intro p hp
    have h1 : actP p = ((List.finRange m).map σ).map (fun j => p.getD j.1 0) := by
      simp [actP, List.map_map]
    have h2 : (List.finRange m).map (fun j => p.getD j.1 0) = p := by
      apply List.ext_getElem (by simp [hp])
      intro k hk1 _
      have hk : k < m := by simpa using hk1
      simp [List.getElem?_eq_getElem (by omega : k < p.length)]
    rw [h1]
    exact (hσ_perm.map (fun j => p.getD j.1 0)).trans (List.Perm.of_eq h2)
  have hact_vsum : ∀ p, p.length = m → ∀ w < n,
      edgeListVertexSum es (actP p) w = edgeListVertexSum es p (getAt w aut) := by
    intro p hp w hw
    rw [edgeListVertexSum_eq_finRange es (actP p) w (hact_len p),
        edgeListVertexSum_eq_finRange es p (getAt w aut) hp]
    have hcond : ∀ i : Fin m,
        ((es[i.1]'i.2).1 == w || (es[i.1]'i.2).2 == w) =
        ((es[(σ i).1]'(σ i).2).1 == getAt w aut || (es[(σ i).1]'(σ i).2).2 == getAt w aut) := by
      intro i
      rcases hσ_spec i with ⟨h1, h2⟩
      set a := (es[i.1]'i.2).1
      set b := (es[i.1]'i.2).2
      have hab := hbounds (es[i.1]'i.2) (List.getElem_mem i.2)
      have ha_lt : a < n := Nat.lt_trans hab.1 hab.2
      have hb_lt : b < n := hab.2
      rw [h1, h2]
      have hiff : (a = w ∨ b = w) ↔ (min (getAt a aut) (getAt b aut) = getAt w aut ∨
          max (getAt a aut) (getAt b aut) = getAt w aut) := by
        have hminmax : (min (getAt a aut) (getAt b aut) = getAt w aut ∨
            max (getAt a aut) (getAt b aut) = getAt w aut) ↔
            (getAt a aut = getAt w aut ∨ getAt b aut = getAt w aut) := by
          by_cases hle : getAt a aut ≤ getAt b aut
          · rw [min_eq_left hle, max_eq_right hle]
          · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle), or_comm]
        rw [hminmax]
        constructor
        · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro (heq | heq)
          · exact Or.inl (haut_inj a ha_lt w hw heq)
          · exact Or.inr (haut_inj b hb_lt w hw heq)
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact hiff
    have hmap_eq : ((List.finRange m).map fun i =>
        if (es[i.1]'i.2).1 == w || (es[i.1]'i.2).2 == w then (actP p).getD i.1 0 else 0) =
        ((List.finRange m).map σ).map fun j =>
          if (es[j.1]'j.2).1 == getAt w aut || (es[j.1]'j.2).2 == getAt w aut then p.getD j.1 0 else 0 := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp]
      rw [hcond i, hact_getD p i]
    rw [hmap_eq]
    exact (hσ_perm.map _).sum_eq
  have hact_am : ∀ p, p.length = m → isAntimagicEdgeList n es (actP p) = isAntimagicEdgeList n es p := by
    intro p hp
    unfold isAntimagicEdgeList
    have hmap1 : (List.range n).map (edgeListVertexSum es (actP p)) =
        aut.map (edgeListVertexSum es p) := by
      apply List.ext_getElem (by simp [haut_len])
      intro k hk1 _
      have hk : k < n := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range]
      rw [hact_vsum p hp k hk, getAt_eq_getD, List.getD_eq_getElem aut 0 (by omega)]
    have hperm_sums : ((List.range n).map (edgeListVertexSum es (actP p))).Perm
        ((List.range n).map (edgeListVertexSum es p)) := by
      rw [hmap1]
      exact haut_perm_range.map _
    apply Bool.eq_iff_iff.mpr
    rw [listNodupBool_eq_true_iff, listNodupBool_eq_true_iff]
    exact hperm_sums.nodup_iff
  -- Disjoint union of `S_lt` and `S_lt.map actP` inside `L`
  set L := (permsOf (List.range' 1 m)).filter (isAntimagicEdgeList n es)
  set S_lt := (permsOf (List.range' 1 m)).filter fun p =>
    decide (p.getD 0 0 < p.getD 1 0) && isAntimagicEdgeList n es p
  set S_gt := S_lt.map actP
  have hL_nd : L.Nodup := (nodup_permsOf _ List.nodup_range').filter _
  have hS_nd : S_lt.Nodup := (nodup_permsOf _ List.nodup_range').filter _
  have hS_len : ∀ p ∈ S_lt, p.length = m := fun p hp =>
    ((mem_permsOf_iff _ p).mp (List.mem_filter.mp hp).1).length_eq.trans List.length_range'
  have hSgt_nd : S_gt.Nodup := by
    refine List.nodup_map_iff_inj_on hS_nd |>.mpr ?_
    intro p1 hp1 p2 hp2 heq
    have := congrArg actP heq
    rwa [hact_invol p1 (hS_len p1 hp1), hact_invol p2 (hS_len p2 hp2)] at this
  have hdisj : S_lt.Disjoint S_gt := by
    refine List.disjoint_left.mpr fun p hp1 hp2 => ?_
    have hlt1 : p.getD 0 0 < p.getD 1 0 :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp1).2).1
    rcases List.mem_map.mp hp2 with ⟨q, hq, rfl⟩
    have hlt_q : q.getD 0 0 < q.getD 1 0 :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hq).2).1
    have h0 : (actP q).getD 0 0 = q.getD 1 0 := by
      simpa [hσ_0] using hact_getD q ⟨0, by omega⟩
    have h1 : (actP q).getD 1 0 = q.getD 0 0 := by
      simpa [hσ_1] using hact_getD q ⟨1, by omega⟩
    rw [h0, h1] at hlt1
    omega
  have hall_nd : (S_lt ++ S_gt).Nodup :=
    List.nodup_append.mpr ⟨hS_nd, hSgt_nd, fun a ha b hb heq => List.disjoint_left.mp hdisj ha (heq ▸ hb)⟩
  have hall_sub : ∀ p ∈ S_lt ++ S_gt, p ∈ L := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · rcases List.mem_filter.mp hp1 with ⟨hpm, hcond⟩
      exact List.mem_filter.mpr ⟨hpm, ((Bool.and_eq_true _ _).mp hcond).2⟩
    · rcases List.mem_map.mp hp2 with ⟨q, hq, rfl⟩
      rcases List.mem_filter.mp hq with ⟨hqm, hcond⟩
      have hqlen : q.length = m := ((mem_permsOf_iff _ q).mp hqm).length_eq.trans List.length_range'
      have ham_q : isAntimagicEdgeList n es q = true := ((Bool.and_eq_true _ _).mp hcond).2
      refine List.mem_filter.mpr ⟨(mem_permsOf_iff _ _).mpr ((hact_perm q hqlen).trans ((mem_permsOf_iff _ q).mp hqm)), ?_⟩
      rw [hact_am q hqlen, ham_q]
  have hle := nodup_length_le_of_subset hall_nd hall_sub
  rw [List.length_append, List.length_map] at hle
  omega

end GraphAndAut

/-! ## Section 7: Master Witness-Trie Soundness Theorem -/

section MasterTheorem

/-- **Master Pure-Kernel Witness-Trie Lower-Bound Theorem:**
For any `n`, edge list `es`, structural `TreePlan`, and pruned witness trie `w`,
if `checkPlan n es plan = true` and `Nat.ble target (evalPlan plan (n - 1) w) = true`, then
`target ≤ antimagicCount (simpleGraphOfPairs n es)`. -/
theorem antimagicCount_ge_of_evalPlan (n target : ℕ) (es : List (ℕ × ℕ))
    (plan : TreePlan) (w : WNode)
    (hplan : checkPlan n es plan = true)
    (hbound : Nat.ble target (evalPlan plan (n - 1) w) = true) :
    target ≤ antimagicCount (simpleGraphOfPairs n es) := by
  have hle_eval : target ≤ evalPlan plan (n - 1) w := Nat.le_of_ble_eq_true hbound
  refine hle_eval.trans ?_
  unfold checkPlan at hplan
  simp only [Bool.and_eq_true, nodupPairs_eq_true_iff, nodupNat_eq_true_iff,
    isIsoRaw_eq_isIsoPairs, List.all_eq_true] at hplan
  rcases hplan with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1_b, hnv_b⟩, hes_len_b⟩, hes_bounds_b⟩, hes_nd⟩, hsteps⟩, htail⟩,
    hallV_len_b⟩, hallV_nd⟩, hallV_lt_b⟩, hiso_b⟩, hswap_ok⟩
  set es' := plan.allEdges
  set allV := preDoneVerts plan.pre ++ plan.tail.verts
  have hes_len : es'.length = n - 1 := Nat.eq_of_beq_eq_true hes_len_b
  have hes_bounds : ∀ e ∈ es', e.1 < e.2 ∧ e.2 < n := fun e he =>
    ⟨nat_lt_of_blt_true (hes_bounds_b e he).1, nat_lt_of_blt_true (hes_bounds_b e he).2⟩
  have hallV_len : allV.length = n := Nat.eq_of_beq_eq_true hallV_len_b
  have hallV_lt : ∀ v ∈ allV, v < n := fun v hv => nat_lt_of_blt_true (hallV_lt_b v hv)
  have hallV_perm : allV.Perm (List.range n) :=
    perm_range_of_nodup_lt hallV_len hallV_nd hallV_lt
  -- Transfer antimagicCount across the certified isomorphism `es ≃g es'`
  have hiso : simpleGraphOfPairs n es ≃g simpleGraphOfPairs n es' := isoOfIsIsoPairs hiso_b
  rw [antimagicCount_congr hiso, antimagicCount_simpleGraphOfPairs_eq n es' hes_bounds hes_nd,
    hes_len]
  set rem := List.range' 1 (n - 1)
  have hrem_nd : rem.Nodup := List.nodup_range'
  have hrem_len : rem.length = plan.pre.length + plan.tail.edges.length := by
    have h1 : es'.length = plan.pre.length + plan.tail.edges.length := by
      simp [es', TreePlan.allEdges]
    rw [List.length_range', ← hes_len, h1]
  have hgp_eq_am : ∀ p ∈ permsOf rem,
      goodPerm plan.tail plan.pre (List.replicate plan.nv 0) [] p =
        isAntimagicEdgeList n es' p := by
    intro p hp
    have hplen : p.length = es'.length :=
      ((mem_permsOf_iff rem p).mp hp).length_eq.trans (by rw [List.length_range', hes_len])
    apply Bool.eq_iff_iff.mpr
    unfold goodPerm
    rw [List.append_nil, decide_eq_true_eq]
    exact (isAntimagicEdgeList_iff_stepsFinalSums_nodup n plan p hsteps htail hallV_perm hplen).symm
  unfold evalPlan
  cases hpre : plan.pre with
  | nil =>
    have h1 := evalTrie_le plan.tail [] rem (List.replicate plan.nv 0) [] w hrem_nd List.nodup_nil
      (by simpa [hpre] using hrem_len)
    have hflt : (permsOf rem).filter (goodPerm plan.tail [] (List.replicate plan.nv 0) []) =
        (permsOf rem).filter (isAntimagicEdgeList n es') := by
      refine List.filter_congr fun p hp => ?_
      simpa [hpre] using hgp_eq_am p hp
    simpa [rem, hflt] using h1
  | cons st rest =>
    cases w with
    | lf | lft _ => exact Nat.zero_le _
    | br cs =>
      dsimp only
      cases hsk : strictRootKeys 0 cs
      · exact Nat.zero_le _
      · dsimp only
        cases hsw : plan.swapAut with
        | none =>
          dsimp only
          have h1 := sumRootBranches_le plan rem false 0 cs hrem_nd hrem_len hsk
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and] at h1
          refine h1.trans (length_filter_le_of_imp (permsOf rem) _ _ fun p hp hcond => ?_)
          have hgp := ((Bool.and_eq_true _ _).mp hcond).2
          rwa [← hgp_eq_am p hp]
        | some aut =>
          dsimp only
          rw [hsw] at hswap_ok
          rcases (Bool.and_eq_true _ _).mp hswap_ok with ⟨hpre2_b, haut_ok⟩
          have hpre2 : 2 ≤ plan.pre.length := Nat.le_of_ble_eq_true hpre2_b
          have hes2 : 2 ≤ es'.length := by
            have : es'.length = plan.pre.length + plan.tail.edges.length := by
              simp [es', TreePlan.allEdges]
            omega
          have h1 := sumRootBranches_le plan rem true 0 cs hrem_nd hrem_len hsk
          simp only [↓reduceIte] at h1
          have h2 : sumRootBranches plan rem true cs ≤
              ((permsOf rem).filter fun p =>
                decide (p.getD 0 0 < p.getD 1 0) && isAntimagicEdgeList n es' p).length := by
            refine h1.trans (length_filter_le_of_imp (permsOf rem) _ _ fun p hp hcond => ?_)
            have hcond2 := ((Bool.and_eq_true _ _).mp hcond).2
            rcases (Bool.and_eq_true _ _).mp hcond2 with ⟨hlt01, hgp⟩
            rw [Bool.and_eq_true]
            exact ⟨hlt01, by rwa [← hgp_eq_am p hp]⟩
          have h3 := two_mul_lt_le_filter_antimagic n es' aut hes_bounds hes_nd hes2 haut_ok
          rw [hes_len] at h3
          exact (Nat.mul_le_mul_left 2 h2).trans h3

end MasterTheorem

end HartsfieldAntimagic
