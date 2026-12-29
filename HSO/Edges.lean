import HSO.Defs

/-! # The usual unordered-edge formula for the index -/

namespace HSO
noncomputable section
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The hyperbolic Sombor weight of an unordered pair of vertices. -/
def edgeWeight : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => wt (G.degree i) (G.degree j), by
    intro i j
    dsimp only [wt, F]
    rw [min_comm, add_comm]⟩

omit [DecidableEq V] in
@[simp] theorem edgeWeight_mk (i j : V) :
    edgeWeight G s(i,j) = wt (G.degree i) (G.degree j) := rfl

/-- Forgetting orientation identifies exactly two ordered adjacent pairs with
each edge, so the definition by ordered pairs agrees with the edge sum. -/
theorem index_eq_edge_sum :
    index G = ∑ e ∈ G.edgeFinset, edgeWeight G e := by
  let P := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  let forget (p : V × V) := s(p.1, p.2)
  have maps : ∀ p ∈ P, forget p ∈ G.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (mem_filter.mp hp).2)
  have hsum : (∑ p ∈ P, edgeWeight G (forget p)) =
      2 * ∑ e ∈ G.edgeFinset, edgeWeight G e := by
    rw [mul_sum, ← sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he
      have hij : G.Adj i j := by simpa using he
      have hne : (i,j) ≠ (j,i) := fun h => hij.ne (congrArg Prod.fst h)
      have fiber : P.filter (fun p => forget p = s(i,j)) = {(i,j), (j,i)} := by
        ext ⟨u,v⟩
        simp only [P, forget, mem_filter, mem_univ, true_and, Sym2.eq_iff,
          mem_insert, mem_singleton, Prod.mk.injEq]
        refine ⟨And.right, fun h => ⟨?_, h⟩⟩
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hij
        · exact hij.symm
      rw [fiber, sum_pair hne, two_mul]
      have hs : forget (j,i) = s(i,j) := Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
      rw [hs]
  dsimp [P, forget] at hsum
  rw [sum_filter, Fintype.sum_prod_type] at hsum
  unfold index
  rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  exact hsum

end
end HSO
