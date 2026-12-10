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

**Statement.** Let `G` be a finite graph, `k ≥ 2`, and let `f 0, …, f (k-1) : V → ℕ` be
positive bounds with `deg v < f 0 v + ⋯ + f (k-1) v` for every vertex `v`. Then `V` splits
into `k` disjoint parts `A 0, …, A (k-1)` such that every `v ∈ A i` has fewer than `f i v`
neighbours inside `A i`.

**Formalization approach.**

* A part is a `Finset V`; the graph *inside* a part `S` is `G.induce S`, and the degree of `v`
  there equals `#(N(v) ∩ S)` (lemma `degree_in_part`).
* A partition into `k` parts is a function `Fin k → Finset V` that is pairwise disjoint and
  whose union is `univ`.

**Key idea (two parts).** For bounds `p, q` with `deg v < p v + q v`, consider

  `weight (A, B) = e(A) + e(B) + ∑_{v ∈ A} q v + ∑_{v ∈ B} p v`

(each vertex pays the bound of the part it is *not* in). Pick `A` minimising the weight of
`(A, V \ A)`. If `v ∈ A` had `a ≥ p v` neighbours in `A`, let `b` be its neighbours in `B`.
From `a + b = deg v < p v + q v` we get `b < q v`, and moving `v` to `B` changes the weight by
`(b - a) + (p v - q v) < 0`, contradicting minimality. The same argument works for `B`.

**Induction (k parts).** Write `k = n + 2`. Split with `p = f 0` and
`q = tailBound f = f 1 + ⋯ + f (n+1)`. The first part `A` is final. On the induced graph
`G[B]` every vertex now satisfies `deg < f 1 + ⋯ + f (n+1)`, so we partition `B` into the
remaining `n + 1` parts by induction, lift those parts from the subtype `B` back to `V`,
and put `A` in front with `Fin.cons`.

Two proofs follow:
1. `exists_partition_with_vertex_degree_bounds`: the argument factored into
   reusable lemmas in the namespace `Theorem3` (recommended for reading first).
   This is the version Theorem 2 uses.
2. `exists_partition_with_vertex_degree_bounds_long`: the same argument as one
   self-contained proof (Steps 1–8).
-/

/-! ### Shared definitions and lemmas for Theorem 3 -/

/-- The weight minimised in the two-part split:
`e(A) + e(B) + ∑_{v ∈ A} q v + ∑_{v ∈ B} p v`.
Here `p` is the bound for the first part `A` and `q` the bound for the second part `B`;
each vertex pays the bound of the part it does *not* belong to. -/
noncomputable def partitionWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p q : V → ℕ) (A B : Finset V) : ℕ :=
  (G.induce (A : Set V)).edgeFinset.card +
  (G.induce (B : Set V)).edgeFinset.card +
  ((∑ v ∈ A, q v) + (∑ v ∈ B, p v))

/-- The bound for the second part of the split: all bounds after index `0`, added up,
`tailBound f v = f 1 v + ⋯ + f (n+1) v`. -/
def tailBound {V : Type*} {n : ℕ}
    (f : Fin (n + 2) → V → ℕ) (v : V) : ℕ :=
  ∑ i : Fin (n + 1), f i.succ v

/-- The total bound at `v` is the first bound plus the tail bound. -/
lemma sum_eq_first_add_tail {V : Type*} {n : ℕ}
    (f : Fin (n + 2) → V → ℕ) (v : V) :
    (∑ i : Fin (n + 2), f i v) = f 0 v + tailBound f v := by
  unfold tailBound
  exact Fin.sum_univ_succ (fun i => f i v)

/-- A minimum-weight split of `S` exists. Choosing `A ⊆ S` determines both parts,
`A` and `S \ A`, so we minimise over `A` alone (a finite, nonempty search space). -/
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

/-- Lifting lemma used after the induction step: a vertex has the same degree in `C`
whether we view `C` inside the subtype `B` or, via the embedding `B ↪ V`, inside `V`. -/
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
  -- Restrict the neighbors of w to C. The image of C in V already lies in B.
  have neighbors :
      ((G.induce (B : Set V)).neighborFinset w ∩ C).map e =
        G.neighborFinset (w : V) ∩ C.map e := by
    rw [Finset.map_inter, neighborsInB, Finset.inter_assoc, Finset.inter_eq_right.mpr hCB]
  -- The degree counts these neighbors, and the embedding preserves their number.
  rw [degree_in_part, degree_in_part, ← neighbors, Finset.card_map]


/-! ### Theorem 3, proof 1: induction via reusable lemmas

The key argument, factored into four reusable lemmas (proof 2 below does the same
steps inline):

* `degree_lt_of_min_weight`: the exchange argument for **one** side of a minimum split
  (proof 2, Step 3).
* `exists_degree_split`: a minimum split satisfies **both** sides. The second side follows
  from the first by swapping the roles of `(A, p)` and `(Aᶜ, q)` (`partitionWeight_swap`),
  which replaces proof 2, Step 4.
* `IsDegreePartition`: the conclusion of Theorem 3 packaged as a predicate.
* `prepend_degree_part`: lift a partition of `G[Aᶜ]` to `V` and put `A` in front
  (proof 2, Steps 6–8).

The main theorem is then a plain induction on `m`, where `k = m + 1`. The base case `k = 1`
takes all of `V` as the only part, so no separate "one part left" case is needed.
-/

namespace Theorem3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Swapping the two parts together with their bounds leaves the weight unchanged. -/
lemma partitionWeight_swap (p q : V → ℕ) (A B : Finset V) :
    partitionWeight G p q A B = partitionWeight G q p B A := by
  unfold partitionWeight
  ac_rfl

/-- **Exchange argument.** If `A` minimises the weight of `(A, Aᶜ)`, every `v ∈ A` has fewer
than `p v` neighbours in `A`: otherwise moving `v` to `Aᶜ` would lower the weight. -/
lemma degree_lt_of_min_weight (p q : V → ℕ) (A : Finset V)
    (hsum : ∀ v, G.degree v < p v + q v)
    (hmin : ∀ C : Finset V, partitionWeight G p q A Aᶜ ≤ partitionWeight G p q C Cᶜ)
    (v : V) (hv : v ∈ A) : (G.induce (A : Set V)).degree ⟨v, hv⟩ < p v := by
  -- Let a and b count the neighbors of v in A and Aᶜ, respectively.
  let a := (G.neighborFinset v ∩ A).card
  let b := (G.neighborFinset v ∩ Aᶜ).card
  have total : a + b < p v + q v := calc
    a + b = G.degree v := by simp [a, b, ← Finset.sdiff_eq_inter_compl]
    _ < p v + q v := hsum v
  -- Moving v from A to Aᶜ: A loses a edges, and Aᶜ gains b edges.
  have hvB : v ∉ Aᶜ := by simp [hv]
  have lost := edges_after_removing_vertex G A v hv
  have gained := edges_after_removing_vertex G (insert v Aᶜ) v (Finset.mem_insert_self v _)
  rw [Finset.sdiff_singleton_eq_erase] at lost gained
  rw [Finset.erase_insert hvB] at gained
  simp only [degree_in_part, Finset.inter_insert_of_notMem (G.notMem_neighborFinset_self v)]
    at lost gained
  -- Minimality: the move cannot lower the weight. Cancel the common terms.
  have old_le_new : a + q v ≤ b + p v := by
    have weights := hmin (A.erase v)
    rw [Finset.compl_erase, partitionWeight, partitionWeight, Finset.sum_insert hvB,
      ← Finset.add_sum_erase A q hv, ← lost, ← gained] at weights
    dsimp only [a, b]
    omega
  rw [degree_in_part]
  change a < p v
  -- Suppose, for contradiction, that a ≥ p v. Then b < q v and the move lowers the weight.
  by_contra! hbad
  have smallB : b < q v := by omega
  have new_lt_old : b + p v < a + q v := by
    rw [Nat.add_comm a (q v)]
    exact add_lt_add_of_lt_of_le smallB hbad
  exact (not_lt_of_ge old_le_new) new_lt_old

/-- **Two-part split.** One minimum-weight split satisfies both bounds: apply the exchange
argument to `A` with `(p, q)`, and to `Aᶜ` with the roles swapped to `(q, p)`. -/
lemma exists_degree_split (p q : V → ℕ) (hsum : ∀ v, G.degree v < p v + q v) :
    ∃ A : Finset V,
      (∀ v (hv : v ∈ A), (G.induce (A : Set V)).degree ⟨v, hv⟩ < p v) ∧
      (∀ v (hv : v ∈ Aᶜ), (G.induce (Aᶜ : Finset V)).degree ⟨v, hv⟩ < q v) := by
  obtain ⟨A, _, hA⟩ := exists_min_partitionWeight G p q Finset.univ
  have hmin (C : Finset V) : partitionWeight G p q A Aᶜ ≤ partitionWeight G p q C Cᶜ :=
    hA C (by simp)
  refine ⟨A, degree_lt_of_min_weight G p q A hsum hmin, ?_⟩
  -- The second part: Aᶜ is a minimum split for the swapped bounds (q, p).
  apply degree_lt_of_min_weight G q p Aᶜ
  · intro v
    simpa only [Nat.add_comm (q v)] using hsum v
  · intro C
    simpa only [partitionWeight_swap G q p, compl_compl] using hmin Cᶜ

/-- The conclusion of Theorem 3 as a predicate: the parts `P i` are pairwise disjoint,
cover `V`, and each vertex satisfies the bound of its own part. -/
def IsDegreePartition {k : ℕ} (f : Fin k → V → ℕ) (P : Fin k → Finset V) : Prop :=
  Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = Finset.univ ∧
    ∀ i v (hv : v ∈ P i), (G.induce (P i : Set V)).degree ⟨v, hv⟩ < f i v

/-- **Induction step.** Given a good first part `A` and a good partition `C` of `G[Aᶜ]`
for the remaining bounds, lift the parts of `C` into `V` and put `A` in front. -/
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
  -- The lifted parts cover Aᶜ.
  have hcoverD : Finset.univ.biUnion D = Aᶜ := calc
    _ = (Finset.univ.biUnion C).map (.subtype (· ∈ Aᶜ)) := by
      simp only [D, Finset.map_eq_image, Finset.biUnion_image]
    _ = Aᶜ := by rw [hcoverC, Finset.univ_eq_attach, Finset.attach_map_val]
  refine ⟨Fin.cons A D, ?_, ?_, ?_⟩
  -- (a) Disjointness: A against each D i, and D i against D j via hdisC.
  · rw [pairwise_fin_succ_iff]
    refine ⟨fun i => (hAD i).symm, hAD, ?_⟩
    intro i j hij
    exact (Finset.disjoint_map _).mpr (hdisC hij)
  -- (b) Cover: A ∪ Aᶜ = V.
  · calc
      Finset.univ.biUnion (Fin.cons A D) = A ∪ Finset.univ.biUnion D := by
        ext v
        simp [Fin.exists_fin_succ]
      _ = Finset.univ := by rw [hcoverD, Finset.union_compl]
  -- (c) Degrees: hA at index 0; at index j.succ transfer the bound from C j to D j.
  · intro i
    refine Fin.cases hA ?_ i
    intro j v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact (degree_in_subpart G Aᶜ (C j) w hw).trans_lt (hdegC j w hw)

end Theorem3

/-- **Theorem 3, proof 1.** (Same statement as `exists_partition_with_vertex_degree_bounds_long`.)
Split off a first part with `Theorem3.exists_degree_split`, then induct on the number
of remaining parts and reassemble with `Theorem3.prepend_degree_part`. -/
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
  -- Write k = m + 1 and induct on m. (The case k = 1 is easy, so `hk` is not needed.)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  change ∃ P, Theorem3.IsDegreePartition G f P
  induction m generalizing V with
  | zero =>
    -- One part: take all of V. Its degree bound is exactly the hypothesis hsum.
    refine ⟨fun _ => Finset.univ, ?_, by simp, ?_⟩
    · intro i j hij
      omega
    · intro i v hv
      rw [degree_in_part, Finset.inter_univ, G.card_neighborFinset_eq_degree, Fin.eq_zero i]
      simpa using hsum v
  | succ n ih =>
    -- Split off A using the first bound and the sum of all remaining bounds.
    have hsplit (v : V) : G.degree v < f 0 v + tailBound f v := by
      simpa only [sum_eq_first_add_tail] using hsum v
    obtain ⟨A, hdegA, hdegB⟩ :=
      Theorem3.exists_degree_split G (f 0) (tailBound f) hsplit
    -- Apply the induction hypothesis to H = G[B] with the remaining bounds g.
    let B := Aᶜ
    let H := G.induce (B : Set V)
    let g (i : Fin (n + 1)) (v : B) := f i.succ v
    have hg (v : B) : H.degree v < ∑ i, g i v := hdegB v v.property
    obtain ⟨C, hC⟩ := ih H g (fun i v => hpos i.succ v) hg
    -- Put A in front of the parts of B.
    exact Theorem3.prepend_degree_part G f A hdegA C hC


/-! ### Theorem 3, proof 2: a self-contained proof

The same argument as proof 1 written out in one proof, without helper lemmas.

Outline:
1. Split the degree hypothesis into `f 0` and `tailBound f`.
2. Choose `A` minimising `partitionWeight`; let `B = V \ A`.
3. Every `v ∈ A` satisfies its bound (moving `v` from `A` to `B` would lower the weight).
4. Every `v ∈ B` satisfies `tailBound` (moving `v` from `B` to `A` would lower the weight).
5. Partition `G[B]` with the remaining `n + 1` bounds (recursive call, or one part if `n = 0`).
6. Lift those parts `C i ⊆ B` to parts `D i ⊆ V` and show they cover `B`.
7. Transfer the degree bounds from `C i` to `D i`.
8. Assemble the final partition `Fin.cons A D` and check disjointness, cover and degrees.
-/

/-- **Theorem 3, proof 2.** Partition the vertices into `k` parts so that each vertex `v`
in part `i` has fewer than `f i v` neighbors in that part. The proof splits off the first part by
minimizing `partitionWeight`, then partitions the remaining vertices recursively. -/
theorem exists_partition_with_vertex_degree_bounds_long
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
  -- Write k = n + 2 so that n + 1 indices remain after index 0.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n + 2 :=
    ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  subst k

  ------------------------------------------------------------------------------------------
  -- Step 1. Separate the first bound. The remaining bounds sum to `tailBound f`.
  ------------------------------------------------------------------------------------------
  have hsplit (v : V) : G.degree v < f 0 v + tailBound f v := by
    have h := hsum v
    rw [sum_eq_first_add_tail f v] at h
    exact h

  ------------------------------------------------------------------------------------------
  -- Step 2. Choose A minimizing the weight of the split (A, V \ A), with p = f 0 and
  -- q = tailBound f. Set B = V \ A.
  ------------------------------------------------------------------------------------------
  obtain ⟨A, hA, hmin⟩ :=
    exists_min_partitionWeight G (f 0) (tailBound f) (Finset.univ : Finset V)
  -- By minimality, the weight of (A, B) is at most the weight after removing v from A.
  have hmove (v : V) :=
    hmin (A \ {v}) (by simp)
  let B : Finset V := Finset.univ \ A
  -- Removing v from A makes the complementary part equal to B ∪ {v}.
  have hcompl_erase (v : V) :
      Finset.univ \ (A \ {v}) = insert v B := by
    ext x
    by_cases hx : x = v
    · rw [hx, Finset.mem_insert]
      simp [Finset.mem_sdiff, Finset.mem_univ]
    · simp [B, Finset.mem_sdiff, hx]

  ------------------------------------------------------------------------------------------
  -- Step 3. Degree bound in A: if v ∈ A violates its bound, moving it to B would
  -- strictly lower the weight, contradicting minimality.
  ------------------------------------------------------------------------------------------
  have hdegA (v : V) (hv : v ∈ A) :
      (G.induce (A : Set V)).degree ⟨v, hv⟩ < f 0 v := by
    -- Let a and b count the neighbors of v in A and B, respectively.
    let a := (G.neighborFinset v ∩ A).card
    let b := (G.neighborFinset v ∩ B).card
    -- Every neighbor of v is in exactly one of A and B.
    have count : a + b = G.degree v := by
      simp [a, b, B, ← Finset.inter_sdiff_assoc]
    -- Rewrite the total degree bound using a + b.
    have total := hsplit v
    rw [← count] at total
    -- Minimality: moving v from A to B cannot lower the weight.
    have old_le_new : a + tailBound f v ≤ f 0 v + b := by
      have hvB : v ∉ B := by simp [B, hv]
      -- A loses a edges, and B gains b edges.
      have lost := edges_after_removing_vertex G A v hv
      have gained := edges_after_removing_vertex G (insert v B) v
        (Finset.mem_insert_self v B)
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hvB] at gained
      simp only [degree_in_part,
        Finset.inter_insert_of_notMem (G.notMem_neighborFinset_self v)] at lost gained
      -- Compare the original split with the one obtained by moving v to B.
      have weights : partitionWeight G (f 0) (tailBound f) A B ≤
          partitionWeight G (f 0) (tailBound f) (A \ {v}) (insert v B) := by
        rw [← hcompl_erase v]
        exact hmove v
      -- Separate the contributions of v and cancel the common terms.
      unfold partitionWeight at weights
      rw [Finset.sum_insert hvB] at weights
      rw [← Finset.add_sum_erase A (tailBound f) hv, Finset.erase_eq A v] at weights
      rw [← lost, ← gained] at weights
      dsimp only [a, b]
      omega
    rw [degree_in_part G A v hv]
    change a < f 0 v
    -- Suppose, for contradiction, that v has at least f 0 v neighbors in A.
    by_contra! hbad
    -- Use f 0 v ≤ a in the bound on a + b.
    have step : f 0 v + b < f 0 v + tailBound f v := calc
      f 0 v + b ≤ a + b := Nat.add_le_add_right hbad b
      _ < f 0 v + tailBound f v := total
    -- Cancel f 0 v to get the strict bound in B.
    have smallB : b < tailBound f v := Nat.lt_of_add_lt_add_left step
    -- Moving v to B would strictly lower the weight, contradicting minimality.
    have new_lt_old : f 0 v + b < a + tailBound f v :=
      add_lt_add_of_le_of_lt hbad smallB
    exact (not_lt_of_ge old_le_new) new_lt_old

  ------------------------------------------------------------------------------------------
  -- Step 4. Degree bound in B: the same exchange argument, moving v from B to A.
  ------------------------------------------------------------------------------------------
  -- After moving v into A, the complementary part is B \ {v}.
  have hcompl_insert (v : V) :
    Finset.univ \ (insert v A) = B \ {v} := by
    ext x
    by_cases hx : x = v
    · simp [B, Finset.mem_sdiff, hx]
    · simp [B, Finset.mem_sdiff, hx]
  have hdegB (v : V) (hv : v ∈ B) :
      (G.induce (B : Set V)).degree ⟨v, hv⟩ < tailBound f v := by
    -- Let a and b count the neighbors of v in A and B, respectively.
    let a := (G.neighborFinset v ∩ A).card
    let b := (G.neighborFinset v ∩ B).card
    -- Every neighbor of v is in exactly one of A and B.
    have count : a + b = G.degree v := by
      simp [a, b, B, ← Finset.inter_sdiff_assoc]
    have total : a + b < f 0 v + tailBound f v := by
      rw [count]
      exact hsplit v
    -- Minimality: moving v from B to A cannot lower the weight.
    have weights : partitionWeight G (f 0) (tailBound f) A B ≤
        partitionWeight G (f 0) (tailBound f) (insert v A) (B \ {v}) := by
      rw [← hcompl_insert v]
      exact hmin (insert v A) (by simp)
    -- B loses the b edges from v to B, and A gains the a edges from v to A.
    have lost := edges_after_removing_vertex G B v hv
    have gained := edges_after_removing_vertex G (insert v A) v
      (Finset.mem_insert_self v A)
    -- Since v was outside A, erasing it from the enlarged part recovers A.
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hvA] at gained
    rw [degree_in_part] at lost gained
    rw [Finset.inter_insert_of_notMem (G.notMem_neighborFinset_self v)] at gained
    -- Cancel the unchanged terms to compare the old and new contributions of v.
    have old_le_new : b + f 0 v ≤ a + tailBound f v := by
      unfold partitionWeight at weights
      rw [Finset.sum_insert hvA] at weights
      rw [← Finset.add_sum_erase B (f 0) hv, Finset.erase_eq B v] at weights
      rw [← lost, ← gained] at weights
      dsimp only [a, b]
      omega
    rw [degree_in_part G B v hv]
    change b < tailBound f v
    -- Suppose, for contradiction, that v has at least tailBound f v neighbors in B.
    by_contra! hbad
    -- Use tailBound f v ≤ b in the bound on a + b.
    have step : a + tailBound f v < f 0 v + tailBound f v := by
      calc
        a + tailBound f v ≤ a + b := Nat.add_le_add_left hbad a
        _ < f 0 v + tailBound f v := total
    -- Cancel tailBound f v to get the strict bound in A.
    have smallA : a < f 0 v := Nat.lt_of_add_lt_add_right step
    -- Moving v to A would strictly lower the weight, contradicting minimality.
    have new_lt_old : a + tailBound f v < b + f 0 v := by
      rw [Nat.add_comm b (f 0 v)]
      exact add_lt_add_of_lt_of_le smallA hbad
    exact (not_lt_of_ge old_le_new) new_lt_old

  ------------------------------------------------------------------------------------------
  -- Step 5. Partition the induced graph H = G[B] using the remaining n + 1 bounds.
  ------------------------------------------------------------------------------------------
  let H := G.induce (B : Set V)
  -- Index i in B corresponds to index i.succ among the original bounds.
  let g (i : Fin (n + 1)) (v : B) : ℕ := f i.succ v
  -- The degree bound on B (Step 4) is exactly the hypothesis needed for H.
  have hg (v : B) : H.degree v < ∑ i : Fin (n + 1), g i v := by
    exact hdegB v v.property
  have rest : ∃ C : Fin (n + 1) → Finset B,
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      Finset.univ.biUnion C = Finset.univ ∧
      ∀ i (v : B) (hv : v ∈ C i),
        (H.induce (C i : Set B)).degree ⟨v, hv⟩ < g i v := by
    by_cases ht : 2 ≤ n + 1
    -- At least two parts remain: apply the theorem recursively to H with n + 1 parts.
    · apply exists_partition_with_vertex_degree_bounds_long H (n + 1) ht g
      · intro i v
        apply hpos
      · exact hg
    -- Exactly one part remains (n = 0): take all vertices of H as that part.
    · have hn : n = 0 := by omega
      subst n
      refine ⟨fun _ => (Finset.univ : Finset B), ?_, ?_, ?_⟩
      · intro i j hij
        omega
      · simp
      · intro i v hv
        rw [degree_in_part, Finset.inter_univ, H.card_neighborFinset_eq_degree, Fin.eq_zero i]
        have h := hg v
        simp at h
        exact h
  obtain ⟨C, hdisC, hcoverC, hdegC⟩ := rest

  ------------------------------------------------------------------------------------------
  -- Step 6. Lift each part C i ⊆ B to a finset D i ⊆ V, and show the D i cover B.
  ------------------------------------------------------------------------------------------
  let D (i : Fin (n + 1)) : Finset V :=
    (C i).map (.subtype (· ∈ B))
  have hsub (i : Fin (n + 1)) : D i ⊆ B := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
    exact w.property
  have hcoverD : Finset.univ.biUnion D = B := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      exact hsub i hi
    · intro hv
      -- Regard v as a vertex of H so that we can use hcoverC.
      let w : B := ⟨v, hv⟩
      have hw : w ∈ Finset.univ.biUnion C := by
        rw [hcoverC]
        exact Finset.mem_univ w
      obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hw
      -- The vertex w maps back to v, so the same index places v in D i.
      have hvi : v ∈ D i :=
        Finset.mem_map.mpr ⟨w, hwi, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, hvi⟩

  ------------------------------------------------------------------------------------------
  -- Step 7. Transfer the degree bound from C i (inside H) to D i (inside G).
  ------------------------------------------------------------------------------------------
  have hdegD (i : Fin (n + 1)) (v : V) (hv : v ∈ D i) :
      (G.induce (D i : Set V)).degree ⟨v, hv⟩ < f i.succ v := by
    -- Since D i is the image of C i, choose a vertex w ∈ C i that maps to v.
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    -- By definition, g i w is the original bound f i.succ (w : V).
    calc
      _ = (H.induce (C i : Set B)).degree ⟨w, hw⟩ := degree_in_subpart G B (C i) w hw
      _ < g i w := hdegC i w hw

  ------------------------------------------------------------------------------------------
  -- Step 8. Assemble the final partition: Fin.cons A D puts A at index 0 and D i at i.succ.
  ------------------------------------------------------------------------------------------
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  refine ⟨Fin.cons A D, ?_, ?_, ?_⟩
  -- (a) Disjointness. Each D j lies in B, hence is disjoint from A; two D's use hdisC.
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact hAB.mono_right (hsub j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hAB.mono_right (hsub i)).symm
      | succ j =>
        have hne : i ≠ j := by
          intro heq
          exact hij (congrArg Fin.succ heq)
        -- The embedding into V preserves the disjointness of C i and C j.
        exact (Finset.disjoint_map _).mpr (hdisC i j hne)
  -- (b) Cover. Separate A from the union, then use hcoverD to identify the rest with B.
  · calc
      Finset.univ.biUnion (Fin.cons A D) = A ∪ Finset.univ.biUnion D := by
        ext v
        simp [Fin.exists_fin_succ]
      _ = A ∪ B := by rw [hcoverD]
      _ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  -- (c) Degree bounds. Use hdegA at index 0 and hdegD at each successor index.
  · intro i
    cases i using Fin.cases with
    | zero => exact hdegA
    | succ i => exact hdegD i
termination_by k
decreasing_by omega
















#click_suggestions

open SimpleGraph

#check SimpleGraph.Subgraph

/-- Deleting a vertex from a subgraph removes exactly the edges at that vertex. -/
lemma SimpleGraph.Subgraph.ncard_edgeSet_eq_deleteVerts_add {V : Type*} [Finite V]
    {G : SimpleGraph V} (K : G.Subgraph) (v : V) :
    K.edgeSet.ncard = (K.deleteVerts {v}).edgeSet.ncard + (K.neighborSet v).ncard := by
  -- the edges of `K` are those of `K.deleteVerts {v}` together with the edges `s(v, u)` at `v`
  have hEq : K.edgeSet = (K.deleteVerts {v}).edgeSet ∪ (fun u => s(v, u)) '' K.neighborSet v := by
    ext e
    induction e with | _ a b
    have h₁ := @K.edge_vert
    have h₂ : ∀ a b, K.Adj a b → K.Adj b a := fun _ _ h => h.symm
    simp
    grind
  rw [hEq, Set.ncard_union_eq (Set.disjoint_left.mpr (by rintro e he ⟨u, -, rfl⟩; simp at he))
    (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ fun _ _ h => Sym2.congr_right.mp h]

/-- Joining with a singleton adds an isolated vertex. The new vertex has no incident edges. -/
lemma SimpleGraph.Subgraph.ncard_edgeSet_sup_singletonSubgraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (K : G.Subgraph) {v : V} (hv : v ∉ K.verts) :
    (K ⊔ G.singletonSubgraph v).edgeSet.ncard =
      K.edgeSet.ncard + ((K ⊔ G.singletonSubgraph v).neighborSet v).ncard := by
  have h₁ := @K.edge_vert
  have h₂ : ∀ a b, K.Adj a b → K.Adj b a := fun _ _ h => h.symm
  -- deleting `v` again gives back `K`, so this is the removal lemma read backwards
  have hK : (K ⊔ G.singletonSubgraph v).deleteVerts {v} = K :=
    Subgraph.ext (by ext a; simp; grind) (by ext a b; simp; grind)
  have := (K ⊔ G.singletonSubgraph v).ncard_edgeSet_eq_deleteVerts_add v
  rwa [hK] at this

/-- Inducing on the enlarged vertex set adds an edge for each neighbour of `v` in `K`. -/
lemma SimpleGraph.Subgraph.ncard_edgeSet_induce_insert {V : Type*} [Finite V]
    {G : SimpleGraph V} (K : G.Subgraph) (hK : K.IsInduced) {v : V} (hv : v ∉ K.verts) :
    let L := (⊤ : G.Subgraph).induce (insert v K.verts)
    L.edgeSet.ncard = K.edgeSet.ncard + (L.neighborSet v).ncard := by
  let L := (⊤ : G.Subgraph).induce (insert v K.verts)
  have hdel : L.deleteVerts {v} = K := by
    rw [← hK.induce_top_verts]
    apply Subgraph.ext
    · ext x
      by_cases hx : x = v <;> simp [L, Subgraph.deleteVerts, hx, hv]
    · funext x y
      apply propext
      simp only[L, Subgraph.induce_adj, Subgraph.induce_verts, Subgraph.top_adj, Set.mem_insert_iff]
      grind
  have h := L.ncard_edgeSet_eq_deleteVerts_add v
  rwa [hdel] at h

/-- The vertex classes are pairwise disjoint induced subgraphs covering `V`. -/
theorem Borodin {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (f : Fin k → V → ℕ) (hf : ∀ i v, 1 ≤ f i v)
    (hf' : ∀ v, G.degree v < ∑ i, f i v) :
    ∃ H : Fin k → G.Subgraph, (∀ i, (H i).IsInduced) ∧
      (⋃ i, (H i).verts) = Set.univ ∧ (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧
      (∀ i v, ((H i).neighborSet v).ncard < f i v) := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    let w (H₁ H₂ : G.Subgraph) : ℕ :=
      H₁.edgeSet.ncard + H₂.edgeSet.ncard +
        (∑ v ∈ H₁.verts.toFinset, f 1 v) + ∑ v ∈ H₂.verts.toFinset, f 0 v
    -- Empty parts are allowed, so the whole graph and the empty graph give a candidate.
    obtain ⟨⟨H₁, H₂⟩, ⟨hH, hH', hInd₁, hInd₂⟩, hmin⟩ :=
      exists_minimalFor_of_wellFoundedLT
        (fun H : G.Subgraph × G.Subgraph => Disjoint H.1 H.2 ∧
          H.1.verts ∪ H.2.verts = Set.univ ∧ H.1.IsInduced ∧ H.2.IsInduced)
        (fun H => w H.1 H.2)
        ⟨(⊤, ⊥), disjoint_bot_right, by simp, Subgraph.IsInduced.top, by
          intro x hx
          exact False.elim hx⟩
    replace hInd₁ : H₁.IsInduced := hInd₁
    replace hInd₂ : H₂.IsInduced := hInd₂
    replace hH : Disjoint H₁ H₂ := hH
    replace hH' : H₁.verts ∪ H₂.verts = Set.univ := hH'
    replace hmin : ∀ K₁ K₂, Disjoint K₁ K₂ → K₁.verts ∪ K₂.verts = Set.univ →
        K₁.IsInduced → K₂.IsInduced → w H₁ H₂ ≤ w K₁ K₂ :=
      fun K₁ K₂ hK hK' h₁ h₂ =>
        (le_total _ _).elim id (hmin (j := (K₁, K₂)) ⟨hK, hK', h₁, h₂⟩)
    let H : Fin 2 → G.Subgraph := fun i => if i = 0 then H₁ else H₂
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [H, hInd₁, hInd₂]
    · simpa [H, Set.ext_iff] using hH'
    · simp [H, hH, disjoint_comm]
    · intro i v
      by_contra! h
      -- Outside a part, the neighbour set is empty and the bound is positive.
      have hv : v ∈ (H i).verts := by
        by_contra hv
        have hN : (H i).neighborSet v = ∅ :=
          Set.eq_empty_of_forall_notMem fun u hu => hv ((H i).edge_vert hu)
        have := hf i v
        rw [hN, Set.ncard_empty] at h
        omega
      wlog hi : i = 0
      · obtain rfl : i = 1 := by fin_cases i <;> simp_all
        refine this k ![f 1, f 0] (fun j v => by fin_cases j <;> simp [hf])
          (fun v => by simpa [Fin.sum_univ_two, add_comm] using hf' v) H₂ H₁ hInd₂ hInd₁
          hH.symm (by rwa [Set.union_comm]) ?_ 0 v (by simpa [H] using h)
          (by simpa [H] using hv) rfl
        intro K₁ K₂ hK hK' h₁ h₂
        have hle := hmin K₂ K₁ hK.symm (by rwa [Set.union_comm]) h₂ h₁
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hle ⊢
        omega
      · let K₁ := H₁.deleteVerts {v}
        let K₂ := (⊤ : G.Subgraph).induce (insert v H₂.verts)
        have hv₂ : v ∉ H₂.verts := by
          intro hv₂
          exact Set.disjoint_left.mp (Subgraph.disjoint_verts_iff_disjoint.mpr hH)
            (by simpa [H, hi] using hv) hv₂
        have key₁ : H₁.edgeSet.ncard = K₁.edgeSet.ncard + (H₁.neighborSet v).ncard :=
          H₁.ncard_edgeSet_eq_deleteVerts_add v
        have key₂ : K₂.edgeSet.ncard = H₂.edgeSet.ncard + (K₂.neighborSet v).ncard :=
          H₂.ncard_edgeSet_induce_insert hInd₂ hv₂
        have key : w K₁ K₂ < w H₁ H₂ := by
          unfold w
          rw [key₁, key₂]
          -- TODO: Compare the two vertex sums using the strict degree hypothesis.
          sorry
        -- TODO: Apply minimality to the moved pair and contradict `key`.
        sorry
  | succ n hmn H =>
    -- Merge the last bound into the first so that the sum of the bounds is preserved.
    let g (i : Fin n) (v : V) := f i.castSucc v + if i.val = 0 then f (Fin.last n) v else 0
    specialize H g
    -- TODO: Use the induction hypothesis and split the class with the merged bound.
    sorry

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

#check Fin.tail
#check Disjoint


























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
