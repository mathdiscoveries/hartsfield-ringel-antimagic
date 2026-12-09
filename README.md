# A Deletion Identity for Antimagic Labelings of Regular Graphs, Counts for Small Trees, and a Lean Check of Trees Grafted on S(6k, 2, 2)

Complete pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes ([ORCID](https://orcid.org/0000-0001-6221-9014))
- **Companion page:** https://mathdiscoveries.org/results/hartsfield-ringel-antimagic
- **Repository:** https://github.com/mathdiscoveries/hartsfield-ringel-antimagic
- **License:** Apache-2.0

## Scope and Coverage

- **Main results:** 3 of 3 in pure-kernel Lean 4 (100%), 6 of 6 abstract claims (100%), and 24 of 24 numbered paper statements in full (100%), with `#print axioms` on the 1,449 declarations explicitly listed in `HartsfieldAntimagic/VerifyDraft2.lean` across 34 Lean modules (mostly public theorems and lemmas, together with selected definitions such as `EdgeLabeling`, `vertexSum`, and `antimagicCount`; not every public definition is listed): zero `sorry` and zero `native_decide` in `Solution.lean` and the audited library declarations, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only. `Challenge.lean` states the 31 compared theorems with intentional `sorry` placeholders, as the Palomar Comparator interface requires; `Solution.lean` proves them, and Comparator checks `Solution.lean` against `Challenge.lean` when the package is replayed after submission. All 24 numbered paper statements (every theorem, proposition, lemma, and corollary in the companion preprint) are covered in full by the 31 Comparator-selected theorems; auxiliary unnumbered proof internals such as the Vandermonde antisymmetrization identity, Example `ex:F`, and the concrete unicyclic table entries are additionally proved in the full library.
- **Compared headline theorems (`Challenge.lean` / `Solution.lean`, 31 statements):**
  1. Regular-graph deletion identity `A(G) = sum_e A(G - e)` (`regular_zero_shift_deletion`), edge-transitive corollary (`regular_edgeTransitive_deletion`), `A(C_n) = n A(P_n)` (`antimagicCount_cycleGraph`), `A(K_n) = C(n, 2) A(K_n - e_0)` (`antimagicCount_completeGraph`), and `A(K_{1,m}) = m!` (`antimagicCount_starGraph`).
  2. Complete small-tree extremal classification on `4 <= n <= 10` vertices (`prop_census_a_path_unique_min`, `star_unique_all_antimagic_le_10`, `prop_census_extremal_trees`): `P_n` uniquely minimizes `A(T)` (via leaf-peeling completeness of all 199 canonical trees and pruned witness-trie certificates for all 191 non-path trees) and `K_{1, n-1}` uniquely attains `(n - 1)!`.
  3. Exact path counts `A(P_4)..A(P_10)` (`prop_small_a_path_counts`) and `IsAntimagic G /\ 2 <= A(G)` for every finite connected graph on `3 <= n <= 6` vertices (`prop_small_b_connected_le_6`, `prop_small_paths_and_graphs`).
  4. Super edge-graceful (BSA) modular shell lifting (`bsa_modular_shell_lifting`, `bsa_grafted_isAntimagic`, `even_order_zero_mod_leaf_extension`), BSA core families and the explicit labeling `psi_k` of `S(6k, 2, 2)` (`path_isBSACore`, `subdivStar_isBSACore`, `holeJump_sum_leg0`, `holeJump_sum_short`, `holeJumpStar_isBSALabeling`, `holeJumpStar_isBSACore`), grafted infinite families and unique zero-modulus midpoint `x_{3k}` (`graftedHoleJump_odd_and_even_antimagic`, `graftedHoleJump_zero_mod_unique`, `graftedHoleJumpExtTree_isAntimagic`), exact structural invariants (`graftedHoleJump_invariants_all`), and exclusion of `T_k` and `T_k'` from all 10 listed prior antimagic tree classes (`graftedHoleJump_outside_all_classes_all`).
  5. Combinatorial Nullstellensatz degree-gap, box-coefficient, and sign-reversing automorphism theorems (`hefetzDegreeGap_le_zero_iff`, `no_box_monomial_of_degreeGap_pos`, `hefetzDegreeGap_isTree`, `isAntimagic_of_hefetzBoxCoeff_ne_zero`, `hefetzBoxCoeff_eq_zero_of_signReversingAut`, `evenCycle_hefetzBoxCoeff_eq_zero`).
- **Open:** The general Hartsfield–Ringel antimagic conjecture (even for all trees) remains open.

## Build and Verification

```bash
lake build
lake env lean HartsfieldAntimagic/VerifyDraft2.lean
```

## Prior Work and Antecedents

- **John Mitchem and Andrew Simoson**, *"On edge-graceful and super-edge-graceful graphs"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=1282552`) — Read in full. Introduces super edge-graceful labelings, pair grafting, and path/regular-spider cores.
- **Jonathan Keene and Andrew Simoson**, *"Balanced strands for asymmetric, edge-graceful spiders"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=1387886`) — Read in full. Establishes edge-gracefulness of odd-order three-legged spiders via super edge-graceful labelings.
- **Antolin Lozano, Merce Mora, Carlos Seara, and Joaquin Tey**, *"Trees whose even-degree vertices induce a path are antimagic"* (`https://arxiv.org/abs/1905.06595`) — Read in full (arXiv:1905.06595); Discuss. Math. Graph Theory 42 (2022), 959–966. The excluded structural hypothesis is that the even-degree vertices induce a connected subgraph (a path), which fails for T_k and T_k'; the exclusion concerns this hypothesis, not antimagic or modular labelability of these trees.
- **Lingsen Meng**, *"Trees of odd order with at most two vertices of degree two are edge-graceful"* (`https://arxiv.org/abs/2608.23881`) — Read in full (arXiv:2608.23881v1). Theorem 2 proves every odd-order tree with at most two degree-2 vertices is edge-graceful and hence antimagic; prior class row 4 (`ClassMengOddAtMostTwoDeg2` in FamilyStructure.lean) formalizes the broader structural superset without the tree hypothesis.
- **Kuo-Nan Kuo, Wei-Tian Li, and Yu-Ting Liu**, *"A generalization of the subdivision of antimagic trees with at most one vertex of degree-2"* (`https://doi.org/10.2140/involve.2025.18.821`) — Background only (Involve 18 (2025), issue 5, 821–828; prior class row 5 `ClassKuoLiLiuUniformSubdiv` excluded for T_k and T_k'); publisher abstract read, full text paywalled and unread so no theorem number is cited.
- **S. Muthukkumar and K. Rajendran**, *"Generation of anti-magic graphs"* (`https://doi.org/10.28924/2291-8639-23-2025-30`) — Read in full; International Journal of Analysis and Applications 23 (2025), 30. Definition 3.2 and Theorem 3.1 join two copies of an antimagic tree at their anti-magic maximum vertices; prior class row 8 (`ClassMuthukkumarRajendran` in FamilyStructure.lean and Challenge.lean) formalizes the strictly broader structural superset of two disjoint copies of any finite graph joined by a single edge.
- **Gil Kaplan, Arieh Lev, and Yehuda Roditty**, *"On zero-sum partitions and anti-magic trees"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=2510327`) — Cited in BSAShellLifting.lean for odd-to-even leaf-extension context on zero-sum partitions.
- **Yu-Chang Liang, Tsai-Lien Wong, and Xuding Zhu**, *"Anti-magic labeling of trees"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=3229119`) — Cited in BSAShellLifting.lean and excluded as a prior antimagic tree class for T_k and T_k'.
- **Matthias Beck and Thomas Zaslavsky**, *"Inside-out polytopes"* (`https://doi.org/10.1016/j.aim.2005.07.006`) — Cited in RegularDeletion.lean for geometric context on antimagic labeling counts.

## Provenance and Review Status

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
