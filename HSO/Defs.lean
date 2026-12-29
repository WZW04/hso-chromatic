import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Irrational
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Contrapose
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Shared definitions for the hyperbolic Sombor extremal problem. -/
namespace HSO
noncomputable section

def F (N x : ℝ) : ℝ := Real.sqrt (N^2 + x^2)

def wt (x y : ℝ) : ℝ := F x y / min x y

def slope (N t : ℝ) : ℝ := (F N t / t - Real.sqrt 2) / (N-t)

/-- The part of the objective that varies with the common neighborhood
size, normalized by the number of vertices outside the clique. -/
def score (N t x : ℝ) : ℝ := slope N t * (x * (t+1-x)) + F N x

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A clique on C, all outside vertices adjacent to precisely R ⊆ C. -/
def model (C R : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x ∈ C ∧ y ∈ C) ∨ x ∈ R ∨ y ∈ R)
  symm := by
    intro x y h
    exact ⟨h.1.symm, h.2.imp And.symm Or.symm⟩
  loopless := by intro x h; exact h.1 rfl

instance modelDec (C R : Finset V) : DecidableRel (model C R).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ((x ∈ C ∧ y ∈ C) ∨ x ∈ R ∨ y ∈ R)))

/-- HSO as a sum over ordered adjacent pairs, divided by two.
Every undirected edge contributes exactly twice before the division. -/
def index (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ i : V, ∑ j : V, if G.Adj i j then wt (G.degree i) (G.degree j) else 0) / 2

end
end HSO
