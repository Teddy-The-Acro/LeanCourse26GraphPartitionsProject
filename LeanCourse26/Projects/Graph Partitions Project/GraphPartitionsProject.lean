module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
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
