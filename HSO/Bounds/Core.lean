import HSO.Bounds.Weights
import HSO.Bounds.Sums

/-! # Edges with both endpoints in the core

For each ordered pair of core vertices, count the exterior vertices adjacent
to the first but not the second. Reversing the pair accounts for the other
direction. This reduces the degree-difference estimate to a double count.
-/

namespace HSO
noncomputable section
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def separates (C : Finset V) (i j : V) : ℝ :=
  ∑ v ∈ Cᶜ, a G v i * (1 - a G v j)

private lemma sep_nonneg (C : Finset V) (i j : V) :
    0 ≤ separates G C i j := by
  apply sum_nonneg
  intro v _
  unfold a
  split_ifs <;> norm_num

private lemma exterior_diff (C : Finset V) (i j : V) :
    cnt G Cᶜ i - cnt G Cᶜ j ≤ separates G C i j := by
  unfold cnt separates
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  rw [a_symm G i v, a_symm G j v]
  unfold a
  split_ifs <;> norm_num

private lemma sep_total {C : Finset V} {t : ℝ} (hc : (C.card : ℝ) = t+1) :
    (∑ i ∈ C, ∑ j ∈ C, separates G C i j) =
      ∑ v ∈ Cᶜ, cnt G C v * (t+1-cnt G C v) := by
  calc
    _ = ∑ i ∈ C, ∑ v ∈ Cᶜ, ∑ j ∈ C, a G v i * (1 - a G v j) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_const,
        nsmul_eq_mul, mul_one, hc, cnt]

private def charge (C : Finset V) (t : ℝ) (i j : V) : ℝ :=
  a G i j * miss G C t i + separates G C i j

private lemma charge_total {C : Finset V} {t : ℝ} (hc : (C.card : ℝ) = t+1) :
    (∑ i ∈ C, ∑ j ∈ C, charge G C t i j) ≤
      t * (∑ i ∈ C, miss G C t i) + ∑ v ∈ Cᶜ, cnt G C v * (t+1-cnt G C v) := by
  unfold charge
  simp only [sum_add_distrib]
  rw [sep_total G hc, mul_sum]
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro i hi
  rw [← sum_mul]
  have hm := miss_nonneg G hc hi
  exact mul_le_mul_of_nonneg_right (sub_nonneg.mp hm) hm

private lemma degree_diff {C : Finset V} {t : ℝ} (hc : (C.card : ℝ) = t+1)
    {i j : V} (hi : i ∈ C) (hij : G.Adj i j) :
    (G.degree i : ℝ) - G.degree j ≤ charge G C t i j + charge G C t j i := by
  have hmi := miss_nonneg G hc hi
  have hai : a G i j = 1 := if_pos hij
  have haj : a G j i = 1 := if_pos hij.symm
  simp only [charge, hai, haj, one_mul]
  unfold miss at hmi ⊢
  linarith only [hmi, cnt_add G C i, cnt_add G C j, exterior_diff G C i j, sep_nonneg G C j i]

private lemma pair_bound {C : Finset V} {N t : ℝ} (hc : (C.card : ℝ) = t+1)
    (ht : 0 < t) (hN : t < N) (hs : 0 ≤ slope N t)
    (hlo : ∀ i ∈ C, t ≤ (G.degree i : ℝ)) (hhi : ∀ i : V, (G.degree i : ℝ) ≤ N)
    {i j : V} (hi : i ∈ C) (hj : j ∈ C) :
    w G i j ≤ Real.sqrt 2 * a G i j +
      slope N t * (charge G C t i j + charge G C t j i) := by
  by_cases hij : G.Adj i j
  · have hai : a G i j = 1 := if_pos hij
    rw [w, hai, one_mul, mul_one]
    apply (wt_core ht hN (hlo i hi) (hlo j hj) (hhi i) (hhi j)).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hs
    rw [abs_sub_le_iff]
    exact ⟨degree_diff G hc hi hij, by rw [add_comm]; exact degree_diff G hc hj hij.symm⟩
  · have hai : a G i j = 0 := if_neg hij
    have haj : a G j i = 0 := if_neg (fun h => hij h.symm)
    simp only [w, charge, hai, haj, mul_zero, zero_mul, zero_add]
    exact mul_nonneg hs (add_nonneg (sep_nonneg G C i j) (sep_nonneg G C j i))

/-- The total weight of the ordered adjacent pairs inside the core. -/
theorem core_bound (C : Finset V) {N t : ℝ} (hc : (C.card : ℝ) = t+1)
    (ht : 0 < t) (hN : t < N)
    (hlo : ∀ i ∈ C, t ≤ (G.degree i : ℝ)) (hhi : ∀ i : V, (G.degree i : ℝ) ≤ N) :
    (∑ i ∈ C, ∑ j ∈ C, w G i j) ≤
      Real.sqrt 2 * ((t+1)*t - ∑ i ∈ C, miss G C t i) +
      slope N t * (2*t*(∑ i ∈ C, miss G C t i) +
        2*(∑ v ∈ Cᶜ, cnt G C v * (t+1-cnt G C v))) := by
  have hs : 0 ≤ slope N t :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) (slope_lo ht hN).le) ht
  have ha : (∑ i ∈ C, ∑ j ∈ C, a G i j) =
      (t+1)*t - ∑ i ∈ C, miss G C t i := by
    change (∑ i ∈ C, cnt G C i) = _
    unfold miss
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
    ring
  have swap : (∑ i ∈ C, ∑ j ∈ C, charge G C t j i) =
      ∑ i ∈ C, ∑ j ∈ C, charge G C t i j := sum_comm
  calc
    _ ≤ ∑ i ∈ C, ∑ j ∈ C, (Real.sqrt 2 * a G i j +
        slope N t * (charge G C t i j + charge G C t j i)) :=
      sum_le_sum (fun _ hi => sum_le_sum (fun _ hj => pair_bound G hc ht hN hs hlo hhi hi hj))
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, ha, swap]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hs
      linarith only [charge_total G hc]

end
end HSO
