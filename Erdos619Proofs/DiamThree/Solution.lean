/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Solution: Erdős Problem 619, diameter-3 completion and upper bound $h_3(G) \le n$

Sorry-free Lean 4 proof of both `Erdos619.erdos_619.variants.add_edges_diam_three` and
`Erdos619.erdos_619.variants.h_three_le` (Erdős–Gyárfás–Ruszinkó 1998 [EGR98]).

## Proof overview

We prove a single strong-induction lemma on an "unsettled" vertex set `S : Finset V` such that
every pair `(x, y)` with `x ∉ S ∨ y ∉ S` already has `H.edist x y ≤ 3`. At each step with `s ∈ S`,
we choose a maximum-cardinality subset `A ⊆ S.erase s` such that adding the star edges
`{s(s, a) | a ∈ A}` preserves triangle-freeness. Maximality implies every vertex `z ∈ S` lies at
extended distance at most `2` from `s` in the augmented graph `H₁`, hence every vertex in
`{s} ∪ A` lies at extended distance at most `3` from every vertex in `V`. Removing `{s} ∪ A` from
`S` strictly shrinks `S` by `1 + A.card` while adding at most `A.card` edges, yielding a total of
at most `S.card` added edges (in fact at most `S.card - 1`). Taking `S = Finset.univ` establishes
both target theorems simultaneously without case splits on `Fintype.card V`.
-/

@[expose] public section

open SimpleGraph

namespace Erdos619

/--
For a graph $G$, `minNewEdges r G` is the smallest number of edges that need to be added
to $G$ so that it has diameter at most $r$, while preserving the property of being
triangle-free. Erdős, Gyárfás and Ruszinkó denote this quantity by $h_r(G)$ in [EGR98].

Adding edges is formalised as passing to a supergraph `H ≥ G` on the same vertex set, the
number of added edges being the (finite) cardinality of the edge set of `H \ G`. We use
the extended diameter `SimpleGraph.ediam` (valued in `ℕ∞`) so that disconnected
supergraphs, which have infinite diameter, do not qualify. If no triangle-free supergraph
of `G` of diameter at most `r` exists, then `minNewEdges r G = 0` by the `Nat.sInf`
convention on the empty set; `erdos_619.variants.add_edges_diam_three` shows this
degenerate case does not occur for connected triangle-free `G` when `3 ≤ r`.
-/
noncomputable def minNewEdges {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ H : SimpleGraph V,
    G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ r ∧ (H \ G).edgeSet.ncard = k}

/--
Supergraph obtained from `H` by adding all non-loop edges between a center `s` and the vertices
in `A`.
-/
def addStar {V : Type*} (H : SimpleGraph V) (s : V) (A : Finset V) : SimpleGraph V :=
  H ⊔ SimpleGraph.fromEdgeSet ((fun a ↦ s(s, a)) '' (A : Set V))

/--
Inserting a vertex `z` into the star leaf set `A` adds the single edge `s(s, z)` to `addStar`.

- **Intuition**: `fromEdgeSet` distributes over inserting one element into the image set, and
  graph join `⊔` is associative.
- **Necessity of hypotheses**: none beyond `[DecidableEq V]` for `insert`; the identity even holds
  when `z = s` (both sides ignore the diagonal loop) or `z ∈ A` (idempotence of `⊔`).
-/
lemma addStar_insert {V : Type*} [DecidableEq V] (H : SimpleGraph V) (s z : V) (A : Finset V) :
    addStar H s (insert z A) = addStar H s A ⊔ SimpleGraph.fromEdgeSet {s(s, z)} := by
  ext u v
  simp only [addStar, sup_adj, fromEdgeSet_adj, Finset.coe_insert, Set.image_insert_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/--
Adding a star centered at `s` with leaf set `A` introduces at most `A.card` new edges.

- **Intuition**: Every edge of `addStar H s A \ H` lies in the image `{s(s, a) | a ∈ A}`, whose
  cardinality is at most `A.card` (strictly less if `s ∈ A` or some `s(s, a)` is already in `H`).
- **Necessity of hypotheses**: `A` must be finite (`Finset V`) for the right-hand side `A.card`
  and `Set.ncard` finiteness; no disjointness or `s ∉ A` assumption is needed for the upper bound.
-/
lemma addStar_sdiff_edgeSet_ncard_le {V : Type*} (H : SimpleGraph V) (s : V) (A : Finset V) :
    (addStar H s A \ H).edgeSet.ncard ≤ A.card := by
  have hsub : (addStar H s A \ H).edgeSet ⊆ (fun a ↦ s(s, a)) '' (A : Set V) := by
    rw [Set.subset_def]
    refine Sym2.ind fun u v he ↦ ?_
    rw [mem_edgeSet, sdiff_adj, addStar, sup_adj, fromEdgeSet_adj] at he
    rcases he with ⟨hH | ⟨hmem, -⟩, hnot⟩
    · exact False.elim (hnot hH)
    · exact hmem
  calc
    (addStar H s A \ H).edgeSet.ncard
      ≤ ((fun a ↦ s(s, a)) '' (A : Set V)).ncard :=
        Set.ncard_le_ncard hsub (A.finite_toSet.image _)
    _ ≤ (A : Set V).ncard := Set.ncard_image_le A.finite_toSet
    _ = A.card := Set.ncard_coe_finset A

/--
Subadditivity of added edge counts along a chain of graphs on a finite vertex set.

- **Intuition**: Any edge in `H₂ \ H` is either absent from `H₁` (hence in `H₂ \ H₁`) or present
  in `H₁` (hence in `H₁ \ H`), so `(H₂ \ H).edgeSet ⊆ (H₂ \ H₁).edgeSet ∪ (H₁ \ H).edgeSet`.
- **Necessity of hypotheses**: `[Finite V]` (provided here via `[Fintype V]`) ensures the edge
  sets are finite so `Set.ncard` is subadditive; on an infinite graph `Set.ncard` returns `0` for
  infinite sets and the inequality could fail if `H₂ \ H` were finite while `H₂ \ H₁` were
  infinite.
-/
lemma sdiff_edgeSet_ncard_triangle {V : Type*} [Fintype V] (H H₁ H₂ : SimpleGraph V) :
    (H₂ \ H).edgeSet.ncard ≤ (H₂ \ H₁).edgeSet.ncard + (H₁ \ H).edgeSet.ncard := by
  have hsub : (H₂ \ H).edgeSet ⊆ (H₂ \ H₁).edgeSet ∪ (H₁ \ H).edgeSet := by
    intro e he
    simp only [Set.mem_union, edgeSet_sdiff, Set.mem_sdiff] at he ⊢
    by_cases h1 : e ∈ H₁.edgeSet
    · exact Or.inr ⟨h1, he.2⟩
    · exact Or.inl ⟨he.1, h1⟩
  have hfin : ((H₂ \ H₁).edgeSet ∪ (H₁ \ H).edgeSet).Finite := Set.toFinite _
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)

/--
If adding the single edge `s(s, z)` to a triangle-free graph `H` creates a triangle, then `s` and
`z` already share a common neighbor in `H`.

- **Intuition**: A triangle `{a, b, c}` in `H ⊔ fromEdgeSet {s(s, z)}` cannot lie wholly in `H`
  (which is triangle-free), so one of its three edges must be `{s, z}`; the third vertex `w` is
  distinct from both `s` and `z`, forcing its two incident triangle edges to lie in `H`.
- **Necessity of hypotheses**:
  - Without `hH : H.CliqueFree 3`, `H` could already contain a triangle disjoint from `{s, z}`
    (e.g. `K₃ ⊔ E₂` with isolated `s, z`), so `hnot` holds yet `s` and `z` have no common neighbor.
  - Without `hnot`, non-adjacent vertices at distance `≥ 3` (e.g. endpoints of `P₄`) have no common
    neighbor.
-/
lemma exists_common_neighbor_of_not_cliqueFree_sup_single {V : Type*}
    {H : SimpleGraph V} {s z : V} (hH : H.CliqueFree 3)
    (hnot : ¬ (H ⊔ SimpleGraph.fromEdgeSet {s(s, z)}).CliqueFree 3) :
    ∃ w : V, H.Adj s w ∧ H.Adj w z := by
  classical
  simp only [CliqueFree, not_forall, not_not] at hnot
  obtain ⟨t, ht⟩ := hnot
  rw [is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  have hab_ne : a ≠ b := hab.ne
  have hac_ne : a ≠ c := hac.ne
  have hbc_ne : b ≠ c := hbc.ne
  simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab hac hbc
  rcases hab with habH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · rcases hac with hacH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · rcases hbc with hbcH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact False.elim (hH {a, b, c} (is3Clique_triple_iff.mpr ⟨habH, hacH, hbcH⟩))
      · exact ⟨a, habH.symm, hacH⟩
      · exact ⟨a, hacH.symm, habH⟩
    · rcases hbc with hbcH | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
      · exact ⟨b, habH, hbcH⟩
      · simp_all
      · simp_all
    · rcases hbc with hbcH | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
      · exact ⟨b, hbcH.symm, habH.symm⟩
      · simp_all
      · simp_all
  · rcases hac with hacH | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
    · rcases hbc with hbcH | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
      · exact ⟨c, hacH, hbcH.symm⟩
      · simp_all
      · simp_all
    · simp_all
    · simp_all
  · rcases hac with hacH | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
    · rcases hbc with hbcH | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
      · exact ⟨c, hbcH, hacH.symm⟩
      · simp_all
      · simp_all
    · simp_all
    · simp_all

/--
Two vertices with a common neighbor `w` lie at extended distance at most `2`.

- **Intuition**: The explicit 2-step walk `s - w - z` witnesses `H.edist s z ≤ 2`.
- **Necessity of hypotheses**: Both `H.Adj s w` and `H.Adj w z` are required; dropping either
  allows `s` and `z` to lie in different connected components (`H.edist s z = ⊤`).
-/
lemma edist_le_two_of_common_neighbor {V : Type*} {H : SimpleGraph V} {s w z : V}
    (hsw : H.Adj s w) (hwz : H.Adj w z) : H.edist s z ≤ 2 := by
  simpa using (Walk.cons hsw (Walk.cons hwz .nil)).edist_le

/--
One-step maximal star augmentation: given a triangle-free graph `H`, a vertex set `S`, and
`s ∈ S`, there exists `A ⊆ S.erase s` such that `addStar H s A` stays triangle-free and places
every vertex of `S` at extended distance at most `2` from `s`.

- **Intuition**: Pick `A ⊆ S.erase s` of maximum cardinality such that `addStar H s A` is
  triangle-free (the candidate family is finite and contains `∅`). Any `z ∈ S` is either `s`
  (distance `0`), in `A` (adjacent to `s`, distance `1`), or outside `{s} ∪ A`, in which case
  inserting `z` into `A` creates a triangle and yields a common neighbor of `s` and `z`
  (distance `≤ 2`).
- **Necessity of hypotheses**:
  - Without `hH : H.CliqueFree 3`, the candidate family `{A | (addStar H s A).CliqueFree 3}` is
    empty (adding edges cannot destroy an existing triangle).
  - Note: `hs : s ∈ S` is not strictly needed for this step itself, but ensures `S.erase s` has
    cardinality `S.card - 1` in the outer induction.
-/
lemma exists_maximal_star_step {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (hH : H.CliqueFree 3) (S : Finset V) (s : V) :
    ∃ A : Finset V, A ⊆ S.erase s ∧
      (addStar H s A).CliqueFree 3 ∧
      ∀ z ∈ S, (addStar H s A).edist s z ≤ 2 := by
  classical
  let F : Finset (Finset V) :=
    (S.erase s).powerset.filter fun A ↦ (addStar H s A).CliqueFree 3
  have hF_nonempty : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    have h0 : addStar H s ∅ = H := by
      simp [addStar, fromEdgeSet_empty]
    rwa [h0]
  obtain ⟨A, hAF, hAmax⟩ := Finset.exists_max_image F Finset.card hF_nonempty
  obtain ⟨hApow, hAcf⟩ := Finset.mem_filter.mp hAF
  have hAsub : A ⊆ S.erase s := Finset.mem_powerset.mp hApow
  refine ⟨A, hAsub, hAcf, fun z hz ↦ ?_⟩
  by_cases hzs : z = s
  · subst hzs
    simp
  · by_cases hzA : z ∈ A
    · have hadj : (addStar H s A).Adj s z := by
        rw [addStar, sup_adj, fromEdgeSet_adj]
        exact Or.inr ⟨⟨z, hzA, rfl⟩, Ne.symm hzs⟩
      rw [edist_eq_one_iff_adj.mpr hadj]
      exact one_le_two
    · have hnot : ¬ (addStar H s A ⊔ SimpleGraph.fromEdgeSet {s(s, z)}).CliqueFree 3 := by
        intro hcf
        have hins_sub : insert z A ⊆ S.erase s :=
          Finset.insert_subset (Finset.mem_erase.mpr ⟨hzs, hz⟩) hAsub
        have hins_mem : insert z A ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, ?_⟩
          rwa [addStar_insert]
        have hle := hAmax (insert z A) hins_mem
        rw [Finset.card_insert_of_notMem hzA] at hle
        omega
      obtain ⟨w, hsw, hwz⟩ := exists_common_neighbor_of_not_cliqueFree_sup_single hAcf hnot
      exact edist_le_two_of_common_neighbor hsw hwz

/--
Core strong-induction theorem: if `H` is triangle-free and every pair of vertices not both in `S`
already lies at extended distance at most `3`, then `H` extends to a triangle-free supergraph `H'`
of extended diameter at most `3` by adding at most `S.card` edges.

- **Intuition**: Induct on `S.card`. If `S = ∅`, `H` already has diameter `≤ 3`. Otherwise pick
  `s ∈ S`, apply `exists_maximal_star_step` to obtain `A ⊆ S.erase s` and `H₁ = addStar H s A`,
  and set `S' = (S.erase s) \ A`. Every `z ∈ S` has `H₁.edist s z ≤ 2`, so every `x ∈ {s} ∪ A`
  has `H₁.edist x y ≤ 1 + 2 = 3` to all `y ∈ S` (and `≤ 3` to `y ∉ S` by monotonicity from `H`).
  Thus `S'` satisfies the invariant with `S'.card + A.card = S.card - 1 < S.card`, and the total
  number of added edges is bounded by `S'.card + A.card ≤ S.card`.
- **Necessity of hypotheses**:
  - Without `hH : H.CliqueFree 3`, no supergraph `H' ≥ H` can be triangle-free.
  - Without `hdist`, vertices outside `S` could be at distance `> 3` and require more than
    `S.card` edges to connect (e.g., `S = ∅` on the empty graph `E₄` has `ediam = ⊤ > 3`).
  - Without `[Fintype V]`, `H' \ H` can have infinitely many edges (`ncard = 0`) and finite
    exhaustion of `V` fails for `S = Finset.univ`.
-/
lemma exists_diam_three_supergraph_of_subset {V : Type*} [Fintype V]
    (S : Finset V) (H : SimpleGraph V) (hH : H.CliqueFree 3)
    (hdist : ∀ x y : V, (x ∉ S ∨ y ∉ S) → H.edist x y ≤ 3) :
    ∃ H' : SimpleGraph V, H ≤ H' ∧ H'.CliqueFree 3 ∧ H'.ediam ≤ 3 ∧
      (H' \ H).edgeSet.ncard ≤ S.card := by
  classical
  suffices h : ∀ n : ℕ, ∀ (S : Finset V), S.card = n →
      ∀ (H : SimpleGraph V), H.CliqueFree 3 →
        (∀ x y : V, (x ∉ S ∨ y ∉ S) → H.edist x y ≤ 3) →
        ∃ H' : SimpleGraph V, H ≤ H' ∧ H'.CliqueFree 3 ∧ H'.ediam ≤ 3 ∧
          (H' \ H).edgeSet.ncard ≤ S.card from
    h S.card S rfl H hH hdist
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard H hH hdist
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · refine ⟨H, le_rfl, hH, ediam_le_of_edist_le fun u v ↦ hdist u v (Or.inl (by simp)), ?_⟩
      simp
    · obtain ⟨A, hAsub, hAcf, hAdist⟩ := exists_maximal_star_step H hH S s
      let H₁ := addStar H s A
      let S' := (S.erase s) \ A
      have hH_le_H₁ : H ≤ H₁ := le_sup_left
      have hS'_card : S'.card + A.card + 1 = S.card := by
        have h1 : S'.card + A.card = (S.erase s).card :=
          Finset.card_sdiff_add_card_eq_card hAsub
        have h2 : (S.erase s).card + 1 = S.card := Finset.card_erase_add_one hs
        omega
      have hS'_lt : S'.card < n := by omega
      have hdist₁ : ∀ x y : V, (x ∉ S' ∨ y ∉ S') → H₁.edist x y ≤ 3 := by
        have haux : ∀ x y : V, x ∉ S' → H₁.edist x y ≤ 3 := by
          intro x y hx
          by_cases hxS : x ∈ S
          · by_cases hyS : y ∈ S
            · have hx' : x = s ∨ x ∈ A := by
                by_cases hxs : x = s
                · exact Or.inl hxs
                · by_cases hxA : x ∈ A
                  · exact Or.inr hxA
                  · exact False.elim
                      (hx (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxs, hxS⟩, hxA⟩))
              rcases hx' with rfl | hxA
              · exact (hAdist y hyS).trans (by norm_cast)
              · have hxs_ne : x ≠ s := (Finset.mem_erase.mp (hAsub hxA)).1
                have hadj : H₁.Adj x s := by
                  rw [show H₁ = addStar H s A from rfl, addStar, sup_adj, fromEdgeSet_adj]
                  exact Or.inr ⟨⟨x, hxA, Sym2.eq_swap⟩, hxs_ne⟩
                calc
                  H₁.edist x y ≤ H₁.edist x s + H₁.edist s y := H₁.edist_triangle
                  _ ≤ 1 + 2 := add_le_add (edist_eq_one_iff_adj.mpr hadj).le (hAdist y hyS)
                  _ = 3 := by norm_cast
            · exact (edist_anti hH_le_H₁).trans (hdist x y (Or.inr hyS))
          · exact (edist_anti hH_le_H₁).trans (hdist x y (Or.inl hxS))
        intro x y hxy
        rcases hxy with hx | hy
        · exact haux x y hx
        · rw [edist_comm]
          exact haux y x hy
      obtain ⟨H', hH₁_le, hH'cf, hH'diam, hH'card⟩ := ih S'.card hS'_lt S' rfl H₁ hAcf hdist₁
      refine ⟨H', hH_le_H₁.trans hH₁_le, hH'cf, hH'diam, ?_⟩
      have htri := sdiff_edgeSet_ncard_triangle H H₁ H'
      have hstep : (H₁ \ H).edgeSet.ncard ≤ A.card := addStar_sdiff_edgeSet_ncard_le H s A
      omega

/--
Erdős, Gyárfás and Ruszinkó [EGR98]: every connected triangle-free graph on a finite
vertex set can be extended, by adding edges, to a triangle-free graph of diameter at
most $3$. This shows that the infimum defining `minNewEdges r G` ranges over a nonempty
set for every `3 ≤ r`.
-/
theorem erdos_619.variants.add_edges_diam_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 3 := by
  rcases hG with ⟨_, _⟩
  obtain ⟨H, hle, hcf, hdiam, -⟩ :=
    exists_diam_three_supergraph_of_subset Finset.univ G hG' (by simp)
  exact ⟨H, hle, hcf, hdiam⟩

/--
Erdős, Gyárfás and Ruszinkó [EGR98]: $h_3(G) \leq n$ for every connected triangle-free
graph $G$ on $n$ vertices.
-/
theorem erdos_619.variants.h_three_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
    minNewEdges 3 G ≤ Fintype.card V := by
  rcases hG with ⟨_, _⟩
  obtain ⟨H, hle, hcf, hdiam, hcard⟩ :=
    exists_diam_three_supergraph_of_subset Finset.univ G hG' (by simp)
  have hmem : (H \ G).edgeSet.ncard ∈
      {k | ∃ H' : SimpleGraph V,
        G ≤ H' ∧ H'.CliqueFree 3 ∧ H'.ediam ≤ (3 : ℕ) ∧ (H' \ G).edgeSet.ncard = k} :=
    ⟨H, hle, hcf, by simpa using hdiam, rfl⟩
  exact (Nat.sInf_le hmem).trans (by simpa using hcard)

end Erdos619
