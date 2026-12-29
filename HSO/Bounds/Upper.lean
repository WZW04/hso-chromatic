import HSO.Bounds.Core
import HSO.Bounds.Outside
import HSO.Bounds.Equality
import HSO.Graph.Coloring

/-! The upper bound and all of its equality conditions. -/
namespace HSO
noncomputable section
open Finset

/-- The cross-edge penalty exceeds the credit for missing core edges
unless there are none. In the equality case an individual core vertex
sees all exterior vertices or none. -/
private theorem penalty {N t m e d : ℝ} (ht : 0 < t) (hN : t < N)
    (hm : 0 ≤ m) (he : m ≤ e) (hu : e ≤ N-t) (hd : d = t+e-m) :
    (t * slope N t - Real.sqrt 2 / 2) * m ≤ e * ((N-d) / (Real.sqrt 2 * N)) ∧
    ((t * slope N t - Real.sqrt 2 / 2) * m = e * ((N-d) / (Real.sqrt 2 * N)) →
      m = 0 ∧ (e = 0 ∨ e = N-t)) := by
  have hp := ht.trans hN
  have hp' : 0 < Real.sqrt 2 * N := by positivity
  have hlo : t * slope N t - Real.sqrt 2 / 2 < (N-t) / (Real.sqrt 2 * N) := by
    rw [half_sqrt]
    linarith only [slope_hi ht hN]
  have hid : e * ((N-d) / (Real.sqrt 2 * N)) =
      (N-t) / (Real.sqrt 2 * N) * m + (e-m) * (N-t-e) / (Real.sqrt 2 * N) := by
    rw [hd]; ring
  have hnn := div_nonneg (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu)) hp'.le
  rw [hid]
  refine ⟨(mul_le_mul_of_nonneg_right hlo.le hm).trans (le_add_of_nonneg_right hnn), ?_⟩
  intro h
  have hm0 : m = 0 := by
    by_contra hm0
    linarith only [mul_lt_mul_of_pos_right hlo (lt_of_le_of_ne hm (Ne.symm hm0)), h, hnn]
  refine ⟨hm0, ?_⟩
  rw [hm0, mul_zero, mul_zero, zero_add, sub_zero] at h
  have hz : e * (N-t-e) = 0 := (div_eq_zero_iff.mp h.symm).resolve_right hp'.ne'
  exact (mul_eq_zero.mp hz).imp_right fun q => (sub_eq_zero.mp q).symm

/-- The loss from a low-low edge is strict. The discrete maximum then
pins down the exact number of neighbors in the core. -/
private theorem contribution {N t r c d : ℝ}
    (hc : 0 ≤ c) (hl : c ≤ d) (hu : d ≤ N)
    (hbest : c ≠ r → score N t c < score N t r) :
    slope N t * (c * (t+1-c)) + (F N d - (d-c) / Real.sqrt 2) ≤ score N t r ∧
    (slope N t * (c * (t+1-c)) + (F N d - (d-c) / Real.sqrt 2) = score N t r →
      d = c ∧ c = r) := by
  have hmax : score N t c ≤ score N t r := by
    by_cases h : c = r
    · rw [h]
    · exact (hbest h).le
  rcases hl.eq_or_lt with h | h
  · subst d
    rw [sub_self, zero_div, sub_zero]
    exact ⟨hmax, fun h' => ⟨rfl, Classical.byContradiction fun q => (hbest q).ne h'⟩⟩
  · have hs : slope N t * (c * (t+1-c)) + (F N d - (d-c) / Real.sqrt 2) < score N t r := by
      apply lt_of_lt_of_le _ hmax
      unfold score
      linarith only [F_strict hc h hu]
    exact ⟨hs.le, fun h' => (hs.ne h').elim⟩

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Combine the two edge sums before maximizing over the exterior degrees. -/
private theorem collect (C : Finset V) {N t : ℝ} (hc : (C.card : ℝ) = t+1)
    (ht : 0<t) (hN : t<N) (hlo : ∀ i ∈ C, t ≤ (G.degree i : ℝ))
    (hhi : ∀ i : V, (G.degree i : ℝ) ≤ N)
    (hord : ∀ i ∈ C, ∀ v ∈ Cᶜ, (G.degree v : ℝ) ≤ G.degree i) :
    index G ≤ Real.sqrt 2 * (t+1) * t / 2 +
      (∑ v ∈ Cᶜ, (slope N t * (cnt G C v * (t+1-cnt G C v)) +
        (F N (G.degree v) - ((G.degree v : ℝ) - cnt G C v) / Real.sqrt 2))) +
      (∑ i ∈ C, (t * slope N t - Real.sqrt 2 / 2) * miss G C t i) -
      ∑ i ∈ C, cnt G Cᶜ i * ((N - G.degree i) / (Real.sqrt 2 * N)) := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [core_bound G C hc ht hN hlo hhi, outside G C hhi hord]

/-- An extremizer has a clique of the prescribed size and the same
neighborhood for every vertex off that clique. -/
theorem upper {N t r : ℕ} (hn : Fintype.card V = N+1)
    (ht : 0<t) (hN : t<N) (hχ : G.chromaticNumber = ↑(t+1 : ℕ))
    (hbest : ∀ j : ℕ, j ≤ t+1 → j ≠ r → score N t j < score N t r) :
    index G ≤ Real.sqrt 2 * ((t:ℝ)+1) * t / 2 + ((N:ℝ)-t)*score N t r ∧
    (index G = Real.sqrt 2 * ((t:ℝ)+1) * t / 2 + ((N:ℝ)-t)*score N t r →
      ∃ C R : Finset V, C.card = t+1 ∧ R ⊆ C ∧ R.card = r ∧ G = model C R) := by
  obtain ⟨C,hc,hh⟩ := high G (by omega : 2 ≤ t+1) hχ
  have hc' : (C.card : ℝ) = (t:ℝ)+1 := by exact_mod_cast hc
  have hl : (Cᶜ.card : ℝ) = (N:ℝ)-t := by
    have hx : (Cᶜ.card : ℝ) + (C.card : ℝ) = (N:ℝ)+1 := by
      exact_mod_cast (card_compl_add_card C).trans hn
    linarith
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hN' : (t:ℝ) < N := by exact_mod_cast hN
  have hlo (i) (hi : i ∈ C) : (t:ℝ) ≤ G.degree i := by
    exact_mod_cast (show t ≤ G.degree i by simpa using (hh i hi).1)
  have hhi (i : V) : (G.degree i : ℝ) ≤ N := by
    have hi := G.degree_lt_card_verts i
    exact_mod_cast (show G.degree i ≤ N by omega)
  have hord (i) (hi : i ∈ C) (v) (hv : v ∈ Cᶜ) : (G.degree v : ℝ) ≤ G.degree i := by
    exact_mod_cast (hh i hi).2 v (mem_compl.mp hv)
  have hcol := collect G C hc' ht' hN' hlo hhi hord
  have hpen (i) (hi : i ∈ C) := penalty (m := miss G C t i) (e := cnt G Cᶜ i)
    (d := G.degree i) ht' hN' (miss_nonneg G hc' hi)
    (by unfold miss; linarith only [hlo i hi, cnt_add G C i])
    ((cnt_le G Cᶜ i).trans_eq hl)
    (by unfold miss; linarith only [cnt_add G C i])
  have hct (v : V) := contribution (N := N) (t := t) (r := r)
    (cnt_nonneg G C v) (by linarith only [cnt_add G C v, cnt_nonneg G Cᶜ v]) (hhi v)
    (by
      rw [cnt_card]
      intro hne
      exact hbest _ ((card_filter_le _ _).trans_eq hc) (fun e => hne (congrArg Nat.cast e)))
  have hp := sum_le_sum (s := C) fun i hi => (hpen i hi).1
  have hq := sum_le_sum (s := Cᶜ) fun v _ => (hct v).1
  have hsum : (∑ _v ∈ Cᶜ, score N t r) = ((N:ℝ)-t)*score N t r := by
    rw [sum_const, nsmul_eq_mul, hl]
  constructor
  · linarith only [hcol, hp, hq, hsum]
  intro heq
  have ep := (sum_eq_sum_iff_of_le (s := C) fun i hi => (hpen i hi).1).mp
    (by linarith only [hcol, hp, hq, hsum, heq])
  have eq := (sum_eq_sum_iff_of_le (s := Cᶜ) fun v _ => (hct v).1).mp
    (by linarith only [hcol, hp, hq, hsum, heq])
  have hsat := saturated G C (r := r) hc' hl (sub_pos.mpr hN')
    (fun i hi => ((hpen i hi).2 (ep i hi)).1) (fun i hi => ((hpen i hi).2 (ep i hi)).2)
    (fun v hv => ((hct v).2 (eq v hv)).1) (fun v hv => ((hct v).2 (eq v hv)).2)
  obtain ⟨R,hs,hr,hg⟩ := hsat
  exact ⟨C,R,hc,hs,hr,hg⟩
end
end HSO
