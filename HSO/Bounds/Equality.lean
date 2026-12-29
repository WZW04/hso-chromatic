import HSO.Bounds.Sums

/-! # Recovering the extremal graph from equality in the estimates -/

namespace HSO

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma adj_of_count_full (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : V} {S : Finset V} (hj : j ∈ S) (h : cnt G S i = (S.card : ℝ)) :
    G.Adj i j := by
  rw [cnt_card] at h
  have he : S.filter (G.Adj i) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by exact_mod_cast h.ge)
  exact (mem_filter.mp (he.symm ▸ hj : j ∈ S.filter (G.Adj i))).2

omit [Fintype V] [DecidableEq V] in
private lemma not_adj_of_count_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : V} {S : Finset V} (hj : j ∈ S) (h : cnt G S i = 0) :
    ¬ G.Adj i j := by
  intro hij
  have hp : 0 < (S.filter (G.Adj i)).card := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hij⟩⟩
  rw [cnt_card] at h
  exact (ne_of_gt (show 0 < ((S.filter (G.Adj i)).card : ℝ) by exact_mod_cast hp)) h

/-- No missing edges give a clique, zero exterior degrees give an independent
set, and each clique vertex sees all or none of that set. Read the hubs from
the neighbors of any one exterior vertex. -/
theorem saturated (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    {t h : ℝ} {r : ℕ} (hc : (C.card : ℝ) = t + 1) (hl : (Cᶜ.card : ℝ) = h)
    (hp : 0 < h) (hm : ∀ i ∈ C, miss G C t i = 0)
    (he : ∀ i ∈ C, cnt G Cᶜ i = 0 ∨ cnt G Cᶜ i = h)
    (hd : ∀ v ∈ Cᶜ, (G.degree v : ℝ) = cnt G C v)
    (hr : ∀ v ∈ Cᶜ, cnt G C v = (r : ℝ)) :
    ∃ R : Finset V, R ⊆ C ∧ R.card = r ∧ G = model C R := by
  have hcard : 0 < Cᶜ.card := by
    exact_mod_cast (show 0 < (Cᶜ.card : ℝ) by linarith)
  obtain ⟨u, hu⟩ := card_pos.mp hcard
  let R := C.filter (G.Adj u)
  have hsub : R ⊆ C := filter_subset _ _
  have hsize : R.card = r := by
    have h := hr u hu
    rw [cnt_card] at h
    exact_mod_cast h
  have clique {i j : V} (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) : G.Adj i j := by
    have hsubset : C.filter (G.Adj i) ⊆ C.erase i := by
      intro v hv
      obtain ⟨hvC, hiv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨hiv.ne.symm, hvC⟩
    have hcard' : ((C.erase i).card : ℝ) + 1 = C.card := by
      exact_mod_cast card_erase_add_one hi
    have hzero := hm i hi
    rw [miss, cnt_card] at hzero
    have hle : (C.erase i).card ≤ (C.filter (G.Adj i)).card := by
      exact_mod_cast (show ((C.erase i).card : ℝ) ≤ (C.filter (G.Adj i)).card by
        linarith only [hc, hzero, hcard'])
    have heq := eq_of_subset_of_card_le hsubset hle
    have hj' : j ∈ C.filter (G.Adj i) := by
      rw [heq]
      exact mem_erase.mpr ⟨hne.symm, hj⟩
    exact (mem_filter.mp hj').2
  have cross {i v : V} (hi : i ∈ C) (hv : v ∈ Cᶜ) : G.Adj i v ↔ i ∈ R := by
    rcases he i hi with h | h
    · have hu' := not_adj_of_count_zero G hu h
      have hv' := not_adj_of_count_zero G hv h
      exact ⟨fun h' => (hv' h').elim, fun hi' => (hu' (mem_filter.mp hi').2.symm).elim⟩
    · have hfull := h.trans hl.symm
      exact ⟨fun _ => mem_filter.mpr ⟨hi, (adj_of_count_full G hu hfull).symm⟩,
        fun _ => adj_of_count_full G hv hfull⟩
  have indep {u v : V} (hu : u ∈ Cᶜ) (hv : v ∈ Cᶜ) : ¬ G.Adj u v := by
    apply not_adj_of_count_zero G hv
    linarith only [cnt_add G C u, hd u hu]
  refine ⟨R, hsub, hsize, ?_⟩
  ext i j
  change G.Adj i j ↔ i ≠ j ∧ ((i ∈ C ∧ j ∈ C) ∨ i ∈ R ∨ j ∈ R)
  constructor
  · intro hij
    refine ⟨hij.ne, ?_⟩
    by_cases hi : i ∈ C
    · by_cases hj : j ∈ C
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr (Or.inl ((cross hi (mem_compl.mpr hj)).mp hij))
    · by_cases hj : j ∈ C
      · exact Or.inr (Or.inr ((cross hj (mem_compl.mpr hi)).mp hij.symm))
      · exact (indep (mem_compl.mpr hi) (mem_compl.mpr hj) hij).elim
  · rintro ⟨hne, ⟨hi, hj⟩ | hi | hj⟩
    · exact clique hi hj hne
    · by_cases hj : j ∈ C
      · exact clique (hsub hi) hj hne
      · exact (cross (hsub hi) (mem_compl.mpr hj)).mpr hi
    · by_cases hi : i ∈ C
      · exact clique hi (hsub hj) hne
      · exact ((cross (hsub hj) (mem_compl.mpr hi)).mpr hj).symm

end HSO
