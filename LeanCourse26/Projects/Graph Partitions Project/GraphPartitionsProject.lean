module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Tactic.Linarith
public import Init.Data.Nat.Div.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Minimal
public import Mathlib.Tactic.FinCases
namespace SimpleGraph

#click_suggestions


variable {V : Type*} {v w : V} {G : SimpleGraph V} {s t : Set V}

/-General lemmas-/

-- The degree of v in G[S] is the number of neighbors of v that belong to S.
lemma degree_in_part
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ = (G.neighborFinset v ∩ S).card := by
  have neighbors :
      ((G.induce (S : Set V)).neighborFinset ⟨v, hv⟩).map (.subtype (· ∈ S)) =
        G.neighborFinset v ∩ S := by
    ext w
    simp
  rw [← neighbors]
  simp

-- Removing v from S deletes one edge of G[S] for each neighbor of v in S.
lemma edges_after_removing_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (hv : v ∈ S) :
    (G.induce ((S \ {v} : Finset V) : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨v, hv⟩ =
      (G.induce (S : Set V)).edgeFinset.card := by
  let H := G.induce (S : Set V)
  let p : S := ⟨v, hv⟩
  -- Deleting p from H gives the graph induced on S \ {v}.
  let e : H.induce ({p}ᶜ : Set S) ≃g G.induce ((S \ {v} : Finset V) : Set V) :=
    { toEquiv :=
        (Equiv.subtypeEquivRight (fun x : S =>
          show x ∈ ({p}ᶜ : Set S) ↔ x.val ∈ S \ {v} from by
            simp [p, Finset.mem_sdiff, ← Subtype.val_inj])).trans
          (Equiv.subtypeSubtypeEquivSubtype (fun hx => (Finset.mem_sdiff.mp hx).1))
      map_rel_iff' := Iff.rfl }
  change _ + H.degree p = H.edgeFinset.card
  rw [← e.card_edgeFinset_eq, H.card_edgeFinset_induce_compl_singleton,
    H.card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (H.degree_le_card_edgeFinset p)



/-Lemmas and definitions for Problem 1-/

-- Calculate the number of edges divided by max degree in each part; sum results.
noncomputable def partitionWeightP1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℕ) (A B : Finset V) : Rat :=
  ((G.induce (A : Set V)).edgeFinset.card : Rat) / a +
  ((G.induce (B : Set V)).edgeFinset.card : Rat) / b

-- Choosing A ⊆ S determines both parts, A and S \ A, so we minimize over A alone.
lemma exists_min_partitionWeightP1
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℕ) (S : Finset V) :
    ∃ A ∈ S.powerset, ∀ C ∈ S.powerset,
      partitionWeightP1 G a b A (S \ A) ≤
      partitionWeightP1 G a b C (S \ C) :=
  Finset.exists_min_image S.powerset
    (fun A => partitionWeightP1 G a b A (S \ A))
    (Finset.powerset_nonempty S)


/- Problem 1-/

theorem exists_partition_maxDegree_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hsum : d₁ + d₂ = G.maxDegree - 1) :
    ∃ V₁ V₂ : Finset V,
      (Disjoint V₁ V₂) ∧
      (V₁ ∪ V₂ = Finset.univ) ∧
      (G.induce (V₁ : Set V)).maxDegree ≤ d₁ ∧
      (G.induce (V₂ : Set V)).maxDegree ≤ d₂ := by
        obtain ⟨A, hA, hmin⟩ := exists_min_partitionWeightP1 G d₁ d₂ Finset.univ
        use A, Finset.univ \ A
        constructor
        · exact disjoint_sdiff_self_right
        · constructor
          · apply Finset.union_sdiff_of_subset
            apply Finset.subset_univ
          · constructor
            · apply SimpleGraph.maxDegree_le_of_forall_degree_le
              intro v₁
              by_contra hv₁
              push Not at hv₁
              have hAv₁ : (partitionWeightP1 G d₁ d₂ (A \ {(v₁ : V)}) ((Finset.univ \ A) ∪ {(v₁ : V)})) < (partitionWeightP1 G d₁ d₂ A (Finset.univ \ A)) := by
                rw[partitionWeightP1, partitionWeightP1]
                have hX := edges_after_removing_vertex G A v₁ v₁.property
                rw [← hX]
                have idfk : ((Finset.univ \ A) ∪ {(v₁ : V)}) \ {(v₁ : V)} = (Finset.univ \ A) := by
                  apply Finset.union_sdiff_cancel_right
                  rw [Finset.disjoint_singleton_right]
                  apply Finset.notMem_sdiff_of_mem_right
                  apply v₁.property
                have wtf :  ↑v₁ ∈ Finset.univ \ A ∪ {↑v₁} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
                have hY := edges_after_removing_vertex G ((Finset.univ \ A) ∪ {(v₁ : V)}) v₁ wtf
                rw [idfk] at hY
                rw [← hY]
                have hdegle : (G.induce (A)).degree v₁ + (G.induce (((Finset.univ \ A) ∪ {(v₁ : V)} : Finset V) : Set V)).degree ⟨v₁, wtf⟩ ≤ G.degree v₁ := by
                  rw [degree_in_part, degree_in_part, ← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
                  · exact Finset.card_le_card
                      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
                  · rw [Finset.disjoint_left]
                    intro x hx hx'
                    simp at hx hx'
                    apply hx'.2
                    apply hx.2
                sorry
              sorry


            · apply SimpleGraph.maxDegree_le_of_forall_degree_le
              intro v₂
              by_contra hv₂
              push Not at hv₂
              sorry             -- move v₂ into A




/-! ## Theorem 3

**Statement.** Let `k ≥ 2` and `f 0, …, f (k-1) : V → ℕ` with `deg v < ∑ i, f i v` for all `v`.
Then `V` splits into `k` disjoint parts `A i` such that each `v ∈ A i` has fewer than `f i v`
neighbours in `A i`.

**Idea (local search).** Take two parts with bounds `p, q`, where `deg v < p v + q v`.
Call `v ∈ A` *unhappy* if it has at least `p v` neighbours in `A` (same for `B` with `q`).
Give every split an energy

  `weight (A, B) = e(A) + e(B) + ∑_{v ∈ A} q v + ∑_{v ∈ B} p v`,

the edges inside the parts plus, for each vertex, the bound of the part it is *not* in.
Moving an unhappy `v` from `A` to `B` always lowers the energy. With `a`, `b` its neighbours
in `A`, `B`, the edges change by `b - a` and its own term changes from `q v` to `p v`.
Unhappy means `a ≥ p v`, and `a + b < p v + q v` then forces `b < q v`, so the change
`(b - q v) + (p v - a)` is negative. Hence a split of minimum energy has no unhappy vertex.

For `k` parts, treat parts `1, …, k-1` as one big part with bound `f 1 + ⋯ + f (k-1)`,
split off part `0` as above, then split the big part again (induction on `k`).

**Plan of the Lean proof.**
1. `degree_lt_of_min_weight`: the exchange argument above, for one side.
2. `exists_degree_split`: both sides at once, using the symmetry `partitionWeight_swap`.
3. `prepend_degree_part`: lift a partition of `G[Aᶜ]` back to `V` and put `A` in front.
4. `exists_partition_with_vertex_degree_bounds`: induction on the number of parts.
-/

/-! ### Definitions -/

/-- The weight we minimise: edges inside `A` and `B`, plus, for every vertex, the bound of
the part it is *not* in (`q` on `A`, `p` on `B`). -/
noncomputable def partitionWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p q : V → ℕ) (A B : Finset V) : ℕ :=
  (G.induce (A : Set V)).edgeFinset.card +
  (G.induce (B : Set V)).edgeFinset.card +
  ((∑ v ∈ A, q v) + (∑ v ∈ B, p v))

/-- The bound for "all parts except the first": `f 1 v + ⋯ + f (n+1) v`. -/
def tailBound {V : Type*} {n : ℕ}
    (f : Fin (n + 2) → V → ℕ) (v : V) : ℕ :=
  ∑ i : Fin (n + 1), f i.succ v

/-- `∑ i, f i v = f 0 v + tailBound f v`. -/
lemma sum_eq_first_add_tail {V : Type*} {n : ℕ}
    (f : Fin (n + 2) → V → ℕ) (v : V) :
    (∑ i : Fin (n + 2), f i v) = f 0 v + tailBound f v := by
  unfold tailBound
  exact Fin.sum_univ_succ (fun i => f i v)

/-- A minimum-weight split `(A, S \ A)` of `S` exists (finitely many choices of `A ⊆ S`). -/
lemma exists_min_partitionWeight
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p q : V → ℕ) (S : Finset V) :
    ∃ A ∈ S.powerset, ∀ C ∈ S.powerset,
      partitionWeight G p q A (S \ A) ≤
      partitionWeight G p q C (S \ C) := by
  apply Finset.exists_min_image S.powerset
    (fun A => partitionWeight G p q A (S \ A))
  exact Finset.powerset_nonempty S

/-- Degrees in a part `C ⊆ B` are the same whether `C` is seen inside `G[B]` or inside `G`. -/
lemma degree_in_subpart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (C : Finset B) (w : B) (hw : w ∈ C) :
    (G.induce (C.map (.subtype (· ∈ B)) : Set V)).degree
        ⟨(w : V), Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩ =
      ((G.induce (B : Set V)).induce (C : Set B)).degree ⟨w, hw⟩ := by
  -- The embedding sends a vertex ⟨v, hv⟩ of B to its underlying vertex v in V.
  let e : B ↪ V := .subtype (· ∈ B)
  have hCB : C.map e ⊆ B := Finset.map_subtype_subset (t := (B : Set V)) C
  -- The neighbors of w in G[B], viewed in V, are exactly its neighbors in G that lie in B.
  have neighborsInB : ((G.induce (B : Set V)).neighborFinset w).map e =
      G.neighborFinset (w : V) ∩ B := by
    ext v
    simp [e]
  -- Restrict to C. The image of C in V already lies in B.
  have neighbors :
      ((G.induce (B : Set V)).neighborFinset w ∩ C).map e =
        G.neighborFinset (w : V) ∩ C.map e := by
    rw [Finset.map_inter, neighborsInB, Finset.inter_assoc, Finset.inter_eq_right.mpr hCB]
  -- The degree counts these neighbors, and the embedding preserves their number.
  rw [degree_in_part, degree_in_part, ← neighbors, Finset.card_map]

/-! ### Key lemmas -/

namespace Theorem3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Swapping the parts together with their bounds does not change the weight. -/
lemma partitionWeight_swap (p q : V → ℕ) (A B : Finset V) :
    partitionWeight G p q A B = partitionWeight G q p B A := by
  unfold partitionWeight
  ac_rfl

/-- **Step 1 (exchange argument).** If `(A, Aᶜ)` has minimum weight, every `v ∈ A` has fewer
than `p v` neighbours in `A`; otherwise moving `v` to `Aᶜ` would lower the weight. -/
lemma degree_lt_of_min_weight (p q : V → ℕ) (A : Finset V)
    (hsum : ∀ v, G.degree v < p v + q v)
    (hmin : ∀ C : Finset V, partitionWeight G p q A Aᶜ ≤ partitionWeight G p q C Cᶜ)
    (v : V) (hv : v ∈ A) : (G.induce (A : Set V)).degree ⟨v, hv⟩ < p v := by
  -- a = neighbours of v in A, b = neighbours of v in Aᶜ, so a + b = deg v.
  let a := (G.neighborFinset v ∩ A).card
  let b := (G.neighborFinset v ∩ Aᶜ).card
  have total : a + b < p v + q v := calc
    a + b = G.degree v := by simp [a, b, ← Finset.sdiff_eq_inter_compl]
    _ < p v + q v := hsum v
  -- Moving v from A to Aᶜ: A loses a edges, Aᶜ gains b edges.
  have hvB : v ∉ Aᶜ := by simp [hv]
  have lost := edges_after_removing_vertex G A v hv
  have gained := edges_after_removing_vertex G (insert v Aᶜ) v (Finset.mem_insert_self v _)
  rw [Finset.sdiff_singleton_eq_erase] at lost gained
  rw [Finset.erase_insert hvB] at gained
  simp only [degree_in_part, Finset.inter_insert_of_notMem (G.notMem_neighborFinset_self v)]
    at lost gained
  -- Minimality: weight before ≤ weight after the move. Cancel the common terms.
  have old_le_new : a + q v ≤ b + p v := by
    have weights := hmin (A.erase v)
    rw [Finset.compl_erase, partitionWeight, partitionWeight, Finset.sum_insert hvB,
      ← Finset.add_sum_erase A q hv, ← lost, ← gained] at weights
    dsimp only [a, b]
    omega
  -- If v were unhappy (a ≥ p v), then `total` gives b < q v, so b + p v < a + q v:
  -- the move would lower the weight, contradicting `old_le_new`.
  rw [degree_in_part]
  change a < p v
  omega

/-- **Step 2 (two parts).** A minimum split satisfies both bounds: apply Step 1 to `A` with
`(p, q)`, and to `Aᶜ` with the roles swapped. -/
lemma exists_degree_split (p q : V → ℕ) (hsum : ∀ v, G.degree v < p v + q v) :
    ∃ A : Finset V,
      (∀ v (hv : v ∈ A), (G.induce (A : Set V)).degree ⟨v, hv⟩ < p v) ∧
      (∀ v (hv : v ∈ Aᶜ), (G.induce (Aᶜ : Finset V)).degree ⟨v, hv⟩ < q v) := by
  obtain ⟨A, _, hA⟩ := exists_min_partitionWeight G p q Finset.univ
  have hmin (C : Finset V) : partitionWeight G p q A Aᶜ ≤ partitionWeight G p q C Cᶜ :=
    hA C (by simp)
  refine ⟨A, degree_lt_of_min_weight G p q A hsum hmin, ?_⟩
  -- Aᶜ is a minimum split for the swapped bounds (q, p).
  apply degree_lt_of_min_weight G q p Aᶜ
  · intro v
    simpa only [Nat.add_comm (q v)] using hsum v
  · intro C
    simpa only [partitionWeight_swap G q p, compl_compl] using hmin Cᶜ

/-- The conclusion of Theorem 3: the parts are pairwise disjoint, cover `V`, and every vertex
satisfies the bound of its own part. -/
def IsDegreePartition {k : ℕ} (f : Fin k → V → ℕ) (P : Fin k → Finset V) : Prop :=
  Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = Finset.univ ∧
    ∀ i v (hv : v ∈ P i), (G.induce (P i : Set V)).degree ⟨v, hv⟩ < f i v

/-- **Step 3 (reassembly).** A good first part `A` plus a good partition of `G[Aᶜ]` for the
remaining bounds give a good partition of `G`. -/
lemma prepend_degree_part {n : ℕ} (f : Fin (n + 2) → V → ℕ) (A : Finset V)
    (hA : ∀ v (hv : v ∈ A), (G.induce (A : Set V)).degree ⟨v, hv⟩ < f 0 v)
    (C : Fin (n + 1) → Finset ↥(Aᶜ))
    (hC : IsDegreePartition (G.induce (Aᶜ : Finset V)) (fun i v => f i.succ v) C) :
    ∃ P, IsDegreePartition G f P := by
  obtain ⟨hdisC, hcoverC, hdegC⟩ := hC
  -- Lift each part C i ⊆ Aᶜ to a finset D i ⊆ V.
  let D (i : Fin (n + 1)) := (C i).map (.subtype (· ∈ Aᶜ))
  have hAD (i) : Disjoint A (D i) :=
    disjoint_compl_right.mono_right (Finset.map_subtype_subset (C i))
  have hcoverD : Finset.univ.biUnion D = Aᶜ := calc
    _ = (Finset.univ.biUnion C).map (.subtype (· ∈ Aᶜ)) := by
      simp only [D, Finset.map_eq_image, Finset.biUnion_image]
    _ = Aᶜ := by rw [hcoverC, Finset.univ_eq_attach, Finset.attach_map_val]
  -- The partition is A, D 0, …, D n.
  refine ⟨Fin.cons A D, ?_, ?_, ?_⟩
  -- Disjoint: A against each D i, and D i against D j.
  · rw [pairwise_fin_succ_iff]
    refine ⟨fun i => (hAD i).symm, hAD, ?_⟩
    intro i j hij
    exact (Finset.disjoint_map _).mpr (hdisC hij)
  -- Covers V: A ∪ Aᶜ.
  · calc
      Finset.univ.biUnion (Fin.cons A D) = A ∪ Finset.univ.biUnion D := by
        ext v
        simp [Fin.exists_fin_succ]
      _ = Finset.univ := by rw [hcoverD, Finset.union_compl]
  -- Degrees: hA for A; for D j, transfer the bound from C j.
  · intro i
    refine Fin.cases hA ?_ i
    intro j v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact (degree_in_subpart G Aᶜ (C j) w hw).trans_lt (hdegC j w hw)

end Theorem3

/-! ### The theorem -/

/-- **Theorem 3.** Partition the vertices into `k` parts so that each vertex `v` in part `i`
has fewer than `f i v` neighbours in that part.

Proof by induction on `k = m + 1`. For one part, take all of `V`. Otherwise split off a
first part `A` (Step 2), partition `G[Aᶜ]` by induction, and reassemble (Step 3).
(`hk` and `hpos` are not needed by the proof; they are kept to match the original statement.) -/
theorem exists_partition_with_vertex_degree_bounds
  {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (k : ℕ) (hk : 2 ≤ k)
  (f : Fin k → V → ℕ)
  (hpos : ∀ (i : Fin k) (v : V), 1 ≤ f i v)
  (hsum : ∀ v : V, G.degree v < ∑ i : Fin k, f i v) :
  ∃ A : Fin k → Finset V,
    (∀ i j : Fin k, i ≠ j → Disjoint (A i) (A j)) ∧
    (Finset.univ.biUnion A = Finset.univ) ∧
    ∀ (i : Fin k) (v : V) (hv : v ∈ A i),
      (G.induce (A i : Set V)).degree ⟨v, hv⟩ < f i v := by
  -- Write k = m + 1 and induct on m (the case k = 1 is trivial, so `hk` is not needed).
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  change ∃ P, Theorem3.IsDegreePartition G f P
  induction m generalizing V with
  | zero =>
    -- One part: all of V. Its degree bound is exactly `hsum`.
    refine ⟨fun _ => Finset.univ, ?_, by simp, ?_⟩
    · intro i j hij
      omega
    · intro i v hv
      rw [degree_in_part, Finset.inter_univ, G.card_neighborFinset_eq_degree, Fin.eq_zero i]
      simpa using hsum v
  | succ n ih =>
    -- Split off A: first bound against the sum of all the others.
    have hsplit (v : V) : G.degree v < f 0 v + tailBound f v := by
      simpa only [sum_eq_first_add_tail] using hsum v
    obtain ⟨A, hdegA, hdegB⟩ :=
      Theorem3.exists_degree_split G (f 0) (tailBound f) hsplit
    -- Induction on H = G[B] with the remaining bounds g.
    let B := Aᶜ
    let H := G.induce (B : Set V)
    let g (i : Fin (n + 1)) (v : B) := f i.succ v
    have hg (v : B) : H.degree v < ∑ i, g i v := hdegB v v.property
    obtain ⟨C, hC⟩ := ih H g (fun i v => hpos i.succ v) hg
    -- Put A in front of the parts of B.
    exact Theorem3.prepend_degree_part G f A hdegA C hC

/-! ### Colouring formulation (loading ...)

The same statement phrased with a colouring `c : V → Fin k` instead of a family of parts.
The intended proof minimises a weight over colourings and recolours a single vertex. -/

open Finset in
/-- Colouring version: every vertex has fewer than `f (c v) v` neighbours of its own colour. -/
theorem Borodin_coloring {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (k : ℕ) (f : Fin k → V → ℕ) (hf' : ∀ v, G.degree v < ∑ i, f i v) :
    ∃ c : V → Fin k, ∀ v, #{u ∈ G.neighborFinset v | c u = c v} < f (c v) v := by
  -- no vertices: nothing to prove; otherwise `hf'` forces at least one colour
  obtain hV | ⟨⟨v₀⟩⟩ := isEmpty_or_nonempty V
  · exact ⟨isEmptyElim, isEmptyElim⟩
  have hk : 0 < k := by
    rcases k with _ | k
    · simpa using hf' v₀
    · omega
  -- Each monochromatic edge is counted twice, so the unused-colour penalties are doubled too.
  let w (c : V → Fin k) : ℕ :=
    ∑ v, #{u ∈ G.neighborFinset v | c u = c v} + 2 * ∑ v, ∑ j ∈ univ.erase (c v), f j v
  obtain ⟨c, -, hmin⟩ := exists_min_image univ w ⟨fun _ => ⟨0, hk⟩, mem_univ _⟩
  refine ⟨c, fun v => ?_⟩
  by_contra! h
  -- pigeonhole: some colour `j` has fewer than `f j v` neighbours of `v`
  obtain ⟨j, hj⟩ : ∃ j, #{u ∈ G.neighborFinset v | c u = j} < f j v := by
    by_contra! hall
    have hdeg := card_eq_sum_card_fiberwise (f := c) (s := G.neighborFinset v) (t := univ)
      fun _ _ => mem_univ _
    rw [G.card_neighborFinset_eq_degree] at hdeg
    have hsum : (∑ j, f j v) ≤ G.degree v := by
      rw [hdeg]
      exact Finset.sum_le_sum fun j _ => hall j
    exact (not_lt_of_ge hsum) (hf' v)
  -- TODO: Compare the weights before and after changing only the colour of v.
  have key : w (Function.update c v j) < w c := by
    sorry
  exact absurd (hmin _ (mem_univ _)) (not_le.mpr key)


/- Theorem 2 (corollary of Theorem 3)-/

theorem exists_partition_maxDegree_k
  {V : Type*} [Fintype V] [DecidableEq V] [CompleteLattice V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (k : ℕ) (hk: 2 ≤ k)
  (d : Fin k → ℕ) (hsum : ∑ i : Fin k, d i ≥ G.maxDegree - k + 1) :
    ∃ g : Fin k → Finset V,
      (∀ i j : Fin k, i ≠ j → Disjoint (g i) (g j)) ∧
      (Finset.biUnion Finset.univ g = Finset.univ) ∧
      (∀ i : Fin k, (G.induce (g i)).maxDegree ≤ d i) := by
      -- proving that assumptions of thm 3 apply
        let f : Fin k → V → ℕ :=
          fun i v => d i + 1
        have hpos : ∀ (i : Fin k) (v : V), 1 ≤ f i v := by
          intro i v
          rw [Order.one_le_iff_pos]
          unfold f
          apply Nat.add_one_pos
        have hsum : ∀ v : V, G.degree v < ∑ i : Fin k, f i v := by
          intro v
          calc
            G.degree v ≤ G.maxDegree := by exact degree_le_maxDegree G v
            _ < G.maxDegree - k + k + 1 := by rw [Nat.lt_add_one_iff]; grw [← le_tsub_add]
            _ ≤ (∑ i : Fin k, d i) + k := by
              rw [add_assoc, add_comm k 1, ← add_assoc]
              gcongr
            _ = ∑ i : Fin k, (d i + 1) := by
              rw [Finset.sum_add_distrib, Nat.add_right_inj]
              simp
            _ = ∑ i : Fin k, f i v := by unfold f; rfl
        -- applying thm 3
        have hthm3: ∃ A : Fin k → Finset V,
          (∀ i j : Fin k, i ≠ j → Disjoint (A i) (A j)) ∧
          (Finset.univ.biUnion A = Finset.univ) ∧
          ∀ (i : Fin k) (v : V) (hv : v ∈ A i),
            (G.induce (A i : Set V)).degree ⟨v, hv⟩ < f i v := by
              exact exists_partition_with_vertex_degree_bounds G k hk f hpos hsum
        -- proving that A satisfies the goals:
        obtain ⟨g, ⟨hg1, hg2, hg3⟩⟩ := hthm3
        use g
        refine ⟨hg1, hg2, ?_⟩ -- Pairwise disjointness and Union
        -- Degree constraints:
        intro i
        specialize hg3 i
        by_cases hnonempty : Nonempty ↑ (g i)
        · have h : ∃ v, (induce (↑(g i)) G).maxDegree  = (induce (↑(g i)) G).degree v  := by
            apply SimpleGraph.exists_maximal_degree_vertex
          obtain ⟨v, hv⟩ := h
          calc
            (induce (↑(g i)) G).maxDegree = (induce (↑(g i)) G).degree v := by rw[hv]
            _ ≤ f i v - 1 := by
              apply Nat.le_sub_one_of_lt
              apply hg3
            _ = d i := by
              unfold f
              simp
        · push Not at hnonempty
          simp at hnonempty
          calc
            (induce (↑(g i)) G).maxDegree = 0 := by
              rw [hnonempty]
              simp only [SetLike.coe_sort_coe, maxDegree_of_subsingleton]
            _ ≤ d i := by norm_num
