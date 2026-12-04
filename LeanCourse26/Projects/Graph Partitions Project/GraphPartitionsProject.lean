module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
namespace SimpleGraph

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


/- Theorem 3 -/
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
  sorry

/- Theorem 2 (corollary of Theorem 3)-/

theorem exists_partition_maxDegree_k
  {V : Type*} [Fintype V] [DecidableEq V] [CompleteLattice V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (k : ℕ) (hk: k ≥ 2)
  (f : Fin k → ℕ) (hge : ∀ i : Fin k, f i > 0) (hsum : ∑ i : Fin k, f i ≥ G.maxDegree - k + 1) :
    ∃ g : Fin k → Finset V ,
      ∀ i j : Fin k, Disjoint (g i) (g j) ∧
      Finset.biUnion Finset.univ g = Finset.univ ∧
      ∀ i : Fin k, (G.induce (g i)).maxDegree ≤ f i := by sorry
