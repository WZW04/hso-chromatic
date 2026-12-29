import HSO.Defs

/-! Ordered pairs and counts of neighbors in a vertex subset. -/
namespace HSO
noncomputable section
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def a (i j : V) : ℝ := if G.Adj i j then 1 else 0
def w (i j : V) : ℝ := a G i j * wt (G.degree i) (G.degree j)
def cnt (S : Finset V) (i : V) : ℝ := ∑ j ∈ S, a G i j
def miss (C : Finset V) (t : ℝ) (i : V) : ℝ := t - cnt G C i

omit [Fintype V] [DecidableEq V] in
theorem a_symm (i j : V) : a G i j = a G j i := by
  simp only [a, G.adj_comm (v := i)]
omit [DecidableEq V] in
theorem w_symm (i j : V) : w G i j = w G j i := by
  unfold w wt F
  rw [a_symm G i j, min_comm, add_comm]
omit [Fintype V] [DecidableEq V] in
theorem cnt_card (S : Finset V) (i : V) :
    cnt G S i = ((S.filter (G.Adj i)).card : ℝ) := by
  simp [cnt, a, ← sum_filter]
omit [Fintype V] [DecidableEq V] in
theorem cnt_nonneg (S : Finset V) (i : V) : 0 ≤ cnt G S i := by
  rw [cnt_card]; positivity
omit [Fintype V] [DecidableEq V] in
theorem cnt_le (S : Finset V) (i : V) : cnt G S i ≤ (S.card : ℝ) := by
  rw [cnt_card]
  exact_mod_cast card_filter_le _ _
theorem cnt_add (C : Finset V) (i : V) :
    cnt G C i + cnt G Cᶜ i = (G.degree i : ℝ) := by
  unfold cnt
  rw [sum_add_sum_compl]
  change cnt G univ i = _
  rw [cnt_card, ← G.card_neighborFinset_eq_degree]
  congr 2
  ext x
  simp
omit [Fintype V] in
theorem miss_nonneg {C : Finset V} {t : ℝ} (hc : (C.card : ℝ) = t+1)
    {i : V} (hi : i ∈ C) : 0 ≤ miss G C t i := by
  have he : cnt G C i = cnt G (C.erase i) i := by
    rw [cnt_card, cnt_card]
    have he' : C.filter (G.Adj i) = (C.erase i).filter (G.Adj i) := by
      ext j
      by_cases h : j = i
      · subst j; simp
      · simp [h]
    rw [he']
  have hd := cnt_le G (C.erase i) i
  have hcard : ((C.erase i).card : ℝ) + 1 = C.card := by
    exact_mod_cast card_erase_add_one hi
  unfold miss
  rw [he]
  linarith
end
end HSO
