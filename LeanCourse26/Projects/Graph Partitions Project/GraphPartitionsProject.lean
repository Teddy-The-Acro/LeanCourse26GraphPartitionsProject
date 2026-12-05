module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin
namespace SimpleGraph

#click_suggestions


variable {V : Type*} {v w : V} {G : SimpleGraph V} {s t : Set V}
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
  sorry



/-Lemmas and definitions for Theorem 3-/

-- Count the edges inside A and B, then add f₂ over A and f₁ over B.
noncomputable def partitionWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f₁ f₂ : V → ℕ) (A B : Finset V) : ℕ := by
  refine (G.induce (A : Set V)).edgeFinset.card +
    (G.induce (B : Set V)).edgeFinset.card + ?_
  exact (∑ v ∈ A, f₂ v) + (∑ v ∈ B, f₁ v)
-- Combine all bounds after index 0 into a single bound for the second part.
def tailBound {V : Type*} {n : ℕ}
    (f : Fin (n + 2) → V → ℕ) (v : V) : ℕ :=
  ∑ i : Fin (n + 1), f i.succ v
-- Split the total bound at v into its first term and the sum of the remaining terms.
lemma sum_eq_first_add_tail {V : Type*} {n : ℕ}
    (f : Fin (n + 2) → V → ℕ) (v : V) :
    (∑ i : Fin (n + 2), f i v) = f 0 v + tailBound f v := by
    unfold tailBound
    exact Fin.sum_univ_succ (fun i => f i v)
-- Choosing A ⊆ S determines both parts, A and S \ A, so we minimize over A alone.
lemma exists_min_partitionWeight
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f₁ f₂ : V → ℕ) (S : Finset V) :
    ∃ A ∈ S.powerset, ∀ C ∈ S.powerset,
      partitionWeight G f₁ f₂ A (S \ A) ≤
      partitionWeight G f₁ f₂ C (S \ C) := by
  apply Finset.exists_min_image S.powerset
    (fun A => partitionWeight G f₁ f₂ A (S \ A))
  exact Finset.powerset_nonempty S

/- Theorem 3 (Main)-/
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
  -- Write k = n + 2 so that n + 1 indices remain after index 0.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n + 2 :=
    ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩

  subst k
  -- Rewrite the degree hypothesis using the two bounds f 0 and tailBound f.
  have hsplit (v : V) : G.degree v < f 0 v + tailBound f v := by
    have h := hsum v
    rw [sum_eq_first_add_tail f v] at h
    exact h
  -- Choose a partition of the whole vertex set with minimum weight for these two bounds.
  obtain ⟨A, hA, hmin⟩ :=
    exists_min_partitionWeight G (f 0) (tailBound f) (Finset.univ : Finset V)
  -- By minimality, the original weight is at most the weight after removing v from A.
  have hmove (v : V) :=
    hmin (A \ {v}) (by simp)

  let B : Finset V := Finset.univ \ A
  -- Removing v from A makes the complementary part equal to B ∪ {v}.
  have hBmove (v : V) :
      Finset.univ \ (A \ {v}) = insert v B := by
    ext x
    by_cases hx : x = v
    · rw [hx, Finset.mem_insert]
      simp [Finset.mem_sdiff, Finset.mem_univ]
    · simp [B, Finset.mem_sdiff, hx]
  -- Show that each v ∈ A has degree less than f 0 v in the graph induced by A.
  have hdegA (v : V) (hv : v ∈ A) :
      (G.induce (A : Set V)).degree ⟨v, hv⟩ < f 0 v := by
    have hweight := hmove v
    sorry
  sorry






























































/- Theorem 2 (corollary of Theorem 3)-/

theorem exists_partition_maxDegree_k
  {V : Type*} [Fintype V] [DecidableEq V] [CompleteLattice V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (k : ℕ) (hk: 2 ≤ k)
  (d : Fin k → ℕ) (hge : ∀ i : Fin k, d i > 0) (hsum : ∑ i : Fin k, d i ≥ G.maxDegree - k + 1) :
    ∃ g : Fin k → Finset V,
      (∀ i j : Fin k, i ≠ j → Disjoint (g i) (g j)) ∧
      (Finset.biUnion Finset.univ g = Finset.univ) ∧
      (∀ i : Fin k, (G.induce (g i)).maxDegree ≤ d i) := by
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
        sorry
