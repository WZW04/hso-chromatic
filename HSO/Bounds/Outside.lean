import HSO.Bounds.Sums
import HSO.Bounds.Weights

/-! Sum estimates for the edges with an endpoint outside the high-degree set. -/
namespace HSO
noncomputable section
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem split_index (C : Finset V) :
    2 * index G = (∑ i ∈ C, ∑ j ∈ C, w G i j) +
      2 * (∑ v ∈ Cᶜ, ∑ i ∈ C, w G v i) + (∑ v ∈ Cᶜ, ∑ u ∈ Cᶜ, w G v u) := by
  have hw : 2 * index G = ∑ i : V, ∑ j : V, w G i j := by
    unfold index
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simp [w, a, ite_mul]
  have htr : (∑ i ∈ C, ∑ j ∈ Cᶜ, w G i j) = ∑ j ∈ Cᶜ, ∑ i ∈ C, w G j i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => w_symm G i j
  rw [hw, ← sum_add_sum_compl C]
  have hrow (i : V) : (∑ j : V, w G i j) = (∑ j ∈ C, w G i j) +
      ∑ j ∈ Cᶜ, w G i j := (sum_add_sum_compl _ _).symm
  simp_rw [hrow, sum_add_distrib]
  rw [htr]
  ring

omit [DecidableEq V] in
private theorem deg_pos {i j : V} (h : G.Adj i j) : 0 < (G.degree i : ℝ) := by
  exact_mod_cast (G.degree_pos_iff_exists_adj i).2 ⟨j,h⟩

omit [DecidableEq V] [Fintype V] in
private theorem sum_left (S T : Finset V) (p : V → ℝ) :
    (∑ i ∈ S, ∑ j ∈ T, a G i j * p i) = ∑ i ∈ S, cnt G T i * p i := by
  simp only [cnt, sum_mul]

omit [DecidableEq V] [Fintype V] in
private theorem sum_right (S T : Finset V) (p : V → ℝ) :
    (∑ i ∈ S, ∑ j ∈ T, a G i j * p j) = ∑ j ∈ T, cnt G S j * p j := by
  rw [sum_comm, ← sum_left]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [a_symm G i j]

theorem half_sqrt : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  rw [eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-- Cross edges and low-low edges combined. No connectivity assumption
is needed, since a vertex of degree zero contributes nothing. -/
theorem outside (C : Finset V) {N : ℝ} (hhi : ∀ i : V, (G.degree i : ℝ) ≤ N)
    (hord : ∀ i ∈ C, ∀ v ∈ Cᶜ, (G.degree v : ℝ) ≤ G.degree i) :
    index G ≤ (∑ i ∈ C, ∑ j ∈ C, w G i j) / 2 +
      (∑ v ∈ Cᶜ, (F N (G.degree v) - ((G.degree v : ℝ) - cnt G C v) / Real.sqrt 2)) -
      ∑ i ∈ C, cnt G Cᶜ i * ((N - G.degree i) / (Real.sqrt 2 * N)) := by
  let p (v : V) := F N (G.degree v) / G.degree v
  let b (i : V) := (N - G.degree i) / (Real.sqrt 2 * N)
  have cross : (∑ v ∈ Cᶜ, ∑ i ∈ C, w G v i) ≤
      ∑ v ∈ Cᶜ, ∑ i ∈ C, (a G v i * p v - a G v i * b i) := by
    refine sum_le_sum fun v hv => sum_le_sum fun i hi => ?_
    by_cases ha : G.Adj v i
    · simp only [w, a, if_pos ha, one_mul]
      exact wt_cross (deg_pos G ha) (hord i hi v hv) (hhi i)
    · simp [w, a, ha]
  simp only [sum_sub_distrib] at cross
  rw [sum_left, sum_right] at cross
  have low : (∑ v ∈ Cᶜ, ∑ u ∈ Cᶜ, w G v u) ≤
      ∑ v ∈ Cᶜ, ∑ u ∈ Cᶜ, (a G v u * p v + a G v u * p u - a G v u * Real.sqrt 2) := by
    refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
    by_cases ha : G.Adj v u
    · simp only [w, a, if_pos ha, one_mul]
      exact wt_low (deg_pos G ha) (deg_pos G ha.symm) (hhi v) (hhi u)
    · simp [w, a, ha]
  simp only [sum_sub_distrib, sum_add_distrib] at low
  rw [sum_left, sum_right, sum_left G _ _ (fun _ => Real.sqrt 2)] at low
  have comb : (∑ v ∈ Cᶜ, cnt G C v * p v) + (∑ v ∈ Cᶜ, cnt G Cᶜ v * p v) -
      (∑ v ∈ Cᶜ, cnt G Cᶜ v * Real.sqrt 2) / 2 ≤
      ∑ v ∈ Cᶜ, (F N (G.degree v) - ((G.degree v : ℝ) - cnt G C v) / Real.sqrt 2) := by
    rw [← sum_add_distrib, div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    have hp : (G.degree v : ℝ) * p v ≤ F N (G.degree v) := by
      by_cases hz : (G.degree v : ℝ) = 0
      · rw [hz, zero_mul]; exact Real.sqrt_nonneg _
      · exact le_of_eq (mul_div_cancel₀ _ hz)
    have hsub : cnt G Cᶜ v * Real.sqrt 2 / 2 =
        ((G.degree v : ℝ) - cnt G C v) / Real.sqrt 2 := by
      rw [mul_div_assoc, half_sqrt, ← cnt_add G C v]
      ring
    rw [← div_eq_mul_inv, hsub, ← add_mul, cnt_add]
    exact sub_le_sub hp le_rfl
  dsimp [b] at cross
  linarith only [split_index G C, cross, low, comb]

end
end HSO
