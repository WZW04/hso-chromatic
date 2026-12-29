import HSO.Graph.Attain
import HSO.Bounds.Upper
import HSO.Optimization.Best
import HSO.Graph.Boundary
import HSO.Graph.Counterexample
import HSO.Graph.Edges

/-!
# Maximum hyperbolic Sombor index with prescribed order and chromatic number

The order is N + 1 and the chromatic number is t + 1. The main statement
is HSO.maximum. HSO.complete_case covers equality of the two parameters,
including the one-vertex graph. HSO.connected_two excludes one color
when a connected graph has more than one vertex.
-/

namespace HSO
noncomputable section
open Finset
open scoped Classical

/-- The candidate value written without the normalization used in the proof. -/
def value (N t r : ℕ) : ℝ :=
  Real.sqrt 2 * ((t:ℝ)+1) * t / 2 +
    (F N t / t - Real.sqrt 2) * ((r:ℝ) * ((t:ℝ)+1-r)) + ((N:ℝ)-t) * F N r

theorem value_eq {N t : ℕ} (hN : t < N) (r : ℕ) :
    value N t r = Real.sqrt 2 * ((t:ℝ)+1) * t / 2 + ((N:ℝ)-t) * score N t r := by
  have hn : (N:ℝ)-t ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN : (t:ℝ) < N)).ne'
  unfold value score slope
  rw [mul_add ((N:ℝ)-t), ← mul_assoc ((N:ℝ)-t), mul_div_cancel₀ _ hn]
  ring

variable {V : Type} [Fintype V] [DecidableEq V]

/-- There is a clique of size k, with a common attachment set of size r.
The model's adjacency relation specifies every pair of vertices. -/
def IsModel (G : SimpleGraph V) (k r : ℕ) : Prop :=
  ∃ C R : Finset V, C.card = k ∧ R ⊆ C ∧ R.card = r ∧ G = model C R

theorem IsModel.iso {k r : ℕ} {G H : SimpleGraph V}
    (hg : IsModel G k r) (hh : IsModel H k r) : Nonempty (SimpleGraph.Iso G H) := by
  obtain ⟨C,R,hc,hs,hr,rfl⟩ := hg
  obtain ⟨D,S,hd,hs',hr',rfl⟩ := hh
  exact model_iso hs hs' (hc.trans hd.symm) (hr.trans hr'.symm)

omit [DecidableEq V] in
private theorem index_congr {G H : SimpleGraph V} [d : DecidableRel G.Adj]
    [e : DecidableRel H.Adj] (h : G = H) : index G = index H := by
  subst H
  rw [Subsingleton.elim d e]

/-- Every admissible construction is connected and has the asserted
chromatic number and index, whether or not r is optimal. -/
theorem IsModel.valid {G : SimpleGraph V} [DecidableRel G.Adj] {N t r : ℕ}
    (hg : IsModel G (t+1) r) (hn : Fintype.card V = N+1)
    (ht : 0 < t) (hN : t < N) (hp : 1 ≤ r) (hr : r ≤ t) :
    G.Connected ∧ G.chromaticNumber = ↑(t+1 : ℕ) ∧ index G = value N t r := by
  obtain ⟨C,R,hc,hs,he,hg⟩ := hg
  obtain ⟨hcon,hchi⟩ := model_valid hs (by omega) (by omega)
  refine ⟨hg.symm ▸ hcon, by rw [hg, hchi, hc], ?_⟩
  rw [value_eq hN]
  exact (index_congr hg).trans (model_index hn ht hN hc hs he hp hr)

/-- Das and Ahmad, Problem 2, for 2 ≤ k < n.
There is a unique optimal integer r. An extremizer exists, the sharp
bound holds for every admissible graph, equality is characterized by
the construction, and any two extremizers are isomorphic. -/
theorem maximum {N t : ℕ} (hn : Fintype.card V = N+1) (ht : 0 < t) (hN : t < N) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ t → j ≠ r → value N t j < value N t r) ∧
      (∃ G : SimpleGraph V, G.Connected ∧ G.chromaticNumber = ↑(t+1 : ℕ) ∧
        index G = value N t r) ∧
      (∀ G : SimpleGraph V, G.Connected → G.chromaticNumber = ↑(t+1 : ℕ) →
        index G ≤ value N t r ∧ (index G = value N t r ↔ IsModel G (t+1) r)) ∧
      (∀ G H : SimpleGraph V, G.Connected → H.Connected →
        G.chromaticNumber = ↑(t+1 : ℕ) → H.chromaticNumber = ↑(t+1 : ℕ) →
        index G = value N t r → index H = value N t r → Nonempty (SimpleGraph.Iso G H)) := by
  obtain ⟨r,hp,hr,hbest⟩ := best ht hN
  have hbound (G : SimpleGraph V) (hχ : G.chromaticNumber = ↑(t+1 : ℕ)) :
      index G ≤ value N t r ∧ (index G = value N t r ↔ IsModel G (t+1) r) := by
    have hu := upper G hn ht hN hχ hbest
    rw [← value_eq hN] at hu
    exact ⟨hu.1, hu.2, fun hg => (hg.valid hn ht hN hp hr).2.2⟩
  refine ⟨r, hp, hr, ?_, ?_, fun G _ => hbound G, ?_⟩
  · intro j _ hj hne
    rw [value_eq hN, value_eq hN]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hbest j (by omega) hne)
      (sub_pos.mpr (by exact_mod_cast hN : (t:ℝ) < N))) _
  · obtain ⟨C,_,hc⟩ := exists_subset_card_eq
      (show t+1 ≤ (univ : Finset V).card by rw [card_univ]; omega)
    obtain ⟨R,hs,he⟩ := exists_subset_card_eq (show r ≤ C.card by omega)
    have hm : IsModel (model C R) (t+1) r := ⟨C,R,hc,hs,he,rfl⟩
    obtain ⟨G, hg⟩ : ∃ G : SimpleGraph V, IsModel G (t+1) r := ⟨model C R, hm⟩
    refine ⟨G, ?_⟩
    exact hg.valid hn ht hN hp hr
  · intro G H _ _ hg hh eg eh
    exact ((hbound G hg).2.mp eg).iso ((hbound H hh).2.mp eh)

/-- At k = n the complete graph is admissible and forced, and its
index is √2 times the number of unordered pairs, also for n = 1. -/
theorem complete_case {N : ℕ} (hn : Fintype.card V = N+1) :
    (⊤ : SimpleGraph V).Connected ∧
    (⊤ : SimpleGraph V).chromaticNumber = Fintype.card V ∧
    ∀ G : SimpleGraph V, G.chromaticNumber = Fintype.card V →
      G = ⊤ ∧ index G = Real.sqrt 2 * ((N:ℝ)+1) * N / 2 := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨top_valid.1, top_valid.2, ?_⟩
  intro G hχ
  have h := complete_of_chi G hχ
  exact ⟨h, (index_congr h).trans (top_index hn)⟩

end
end HSO
