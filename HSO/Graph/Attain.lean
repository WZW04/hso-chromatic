import HSO.Graph.Coloring

/-!
# Attainment by the clique-and-hubs model

Split the ordered edge sum into blocks. The only off-diagonal blocks
with edges are the two complete bipartite blocks incident with the hubs.
-/

namespace HSO

noncomputable section

open Finset SimpleGraph

private lemma equal_weight {x : ℝ} (hx : 0 < x) : wt x x = Real.sqrt 2 := by
  rw [wt, min_self, F, show x ^ 2 + x ^ 2 = 2 * x ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hx.le,
    mul_div_cancel_right₀ _ hx.ne']

variable {V : Type} [Fintype V] [DecidableEq V]

private def block (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, if G.Adj i j then wt (G.degree i) (G.degree j) else 0

omit [DecidableEq V] in
private lemma block_swap (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    block G A B = block G B A := by
  unfold block
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  by_cases h : G.Adj i j
  · rw [if_pos h, if_pos h.symm, wt, wt, F, F, add_comm, min_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

private lemma block_cut (G : SimpleGraph V) [DecidableRel G.Adj] {A T : Finset V}
    (h : A ⊆ T) (B : Finset V) :
    block G T B = block G A B + block G (T \ A) B := by
  unfold block
  rw [add_comm, sum_sdiff h]

private lemma block_square (G : SimpleGraph V) [DecidableRel G.Adj] {A T : Finset V}
    (h : A ⊆ T) :
    block G T T = block G A A + block G (T \ A) (T \ A) + 2 * block G A (T \ A) := by
  rw [block_cut G h T, block_swap G A T, block_swap G (T \ A) T,
      block_cut G h A, block_cut G h (T \ A), block_swap G (T \ A) A]
  ring

omit [DecidableEq V] in
private lemma block_uniform (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    {x y : ℕ} (ha : ∀ i ∈ A, G.degree i = x) (hb : ∀ j ∈ B, G.degree j = y)
    (hadj : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j) :
    block G A B = (A.card : ℝ) * B.card * wt x y := by
  calc
    block G A B = ∑ _i ∈ A, ∑ _j ∈ B, wt x y := by
      refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
      rw [if_pos (hadj i hi j hj), ha i hi, hb j hj]
    _ = _ := by rw [mul_assoc]; simp only [sum_const, nsmul_eq_mul]

omit [DecidableEq V] in
private lemma block_zero (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (h : ∀ i ∈ A, ∀ j ∈ B, ¬G.Adj i j) : block G A B = 0 :=
  sum_eq_zero (fun i hi => sum_eq_zero (fun j hj => if_neg (h i hi j hj)))

private lemma block_clique (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    {x : ℕ} (ha : ∀ i ∈ A, G.degree i = x)
    (hadj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → G.Adj i j) :
    block G A A = (A.card : ℝ) * (A.card - 1 : ℝ) * wt x x := by
  calc
    block G A A = ∑ _i ∈ A, (A.card - 1 : ℝ) * wt x x := by
      unfold block
      refine sum_congr rfl (fun i hi => ?_)
      rw [← add_sum_erase A _ hi, if_neg (G.loopless i), zero_add]
      have hp : 1 ≤ A.card := card_pos.mpr ⟨i, hi⟩
      calc
        _ = ∑ _j ∈ A.erase i, wt x x := by
          refine sum_congr rfl (fun j hj => ?_)
          obtain ⟨hne, hj'⟩ := mem_erase.mp hj
          rw [if_pos (hadj i hi j hj' hne.symm), ha i hi, ha j hj']
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub hp, Nat.cast_one]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- The formula also holds for the one-vertex graph, whose sole degree is zero. -/
theorem top_index {N : ℕ} (hn : Fintype.card V = N + 1) :
    index (⊤ : SimpleGraph V) = Real.sqrt 2 * ((N : ℝ) + 1) * N / 2 := by
  have hdeg (i : V) (_ : i ∈ (univ : Finset V)) : (⊤ : SimpleGraph V).degree i = N := by
    rw [complete_graph_degree, hn, Nat.add_sub_cancel]
  change block (⊤ : SimpleGraph V) univ univ / 2 = _
  rw [block_clique _ hdeg (fun _ _ _ _ h => h), card_univ, hn, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right]
  by_cases h : N = 0
  · simp [h]
  · rw [equal_weight (by exact_mod_cast Nat.pos_of_ne_zero h : 0 < (N : ℝ))]
    ring

private lemma degree_hub {C R : Finset V} {N : ℕ}
    (hn : Fintype.card V = N + 1) (i : V) (hi : i ∈ R) :
    (model C R).degree i = N := by
  have neigh : (model C R).neighborFinset i = univ.erase i := by
    ext j
    simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inr (Or.inl hi)⟩⟩
  rw [← card_neighborFinset_eq_degree, neigh, card_erase_of_mem (mem_univ i), card_univ, hn,
    Nat.add_sub_cancel]

private lemma degree_core {C R : Finset V} {t : ℕ}
    (hc : C.card = t + 1) (hs : R ⊆ C) (i : V) (hi : i ∈ C \ R) :
    (model C R).degree i = t := by
  obtain ⟨hic, hir⟩ := mem_sdiff.mp hi
  have neigh : (model C R).neighborFinset i = C.erase i := by
    ext j
    rw [mem_neighborFinset, mem_erase]
    constructor
    · rintro ⟨hne, ⟨_, hj⟩ | hi' | hj⟩
      · exact ⟨hne.symm, hj⟩
      · exact (hir hi').elim
      · exact ⟨hne.symm, hs hj⟩
    · rintro ⟨hne, hj⟩
      exact ⟨hne.symm, Or.inl ⟨hic, hj⟩⟩
  rw [← card_neighborFinset_eq_degree, neigh, card_erase_of_mem hic, hc, Nat.add_sub_cancel]

private lemma degree_exterior {C R : Finset V} {r : ℕ}
    (hs : R ⊆ C) (hr : R.card = r) (i : V) (hi : i ∈ univ \ C) :
    (model C R).degree i = r := by
  have hni := (mem_sdiff.mp hi).2
  have neigh : (model C R).neighborFinset i = R := by
    ext j
    rw [mem_neighborFinset]
    constructor
    · rintro ⟨_, ⟨hi', _⟩ | hi' | hj⟩
      · exact (hni hi').elim
      · exact (hni (hs hi')).elim
      · exact hj
    · intro hj
      exact ⟨fun he => hni (he.symm ▸ hs hj), Or.inr (Or.inr hj)⟩
  rw [← card_neighborFinset_eq_degree, neigh, hr]

private lemma block_formula {C R : Finset V} {N t r : ℕ}
    (hn : Fintype.card V = N + 1) (hc : C.card = t + 1)
    (hs : R ⊆ C) (hr : R.card = r) :
    index (model C R) =
    ((R.card : ℝ) * (R.card - 1 : ℝ) * wt N N +
      ((C \ R).card : ℝ) * ((C \ R).card - 1 : ℝ) * wt t t +
      2 * (R.card * ((C \ R).card : ℝ) * wt N t) +
      2 * (R.card * ((univ \ C).card : ℝ) * wt N r)) / 2 := by
  have hr' := degree_hub (C := C) (R := R) hn
  have hb := degree_core hc hs
  have hl := degree_exterior hs hr
  have rr := block_clique _ hr' (fun _ hi _ _ ne => ⟨ne, Or.inr (Or.inl hi)⟩)
  have bb := block_clique _ hb (fun _ hi _ hj ne =>
    ⟨ne, Or.inl ⟨(mem_sdiff.mp hi).1, (mem_sdiff.mp hj).1⟩⟩)
  have rb := block_uniform _ hr' hb (by
    intro i hi j hj
    exact ⟨fun e => (mem_sdiff.mp hj).2 (e ▸ hi), Or.inr (Or.inl hi)⟩)
  have rl := block_uniform _ hr' hl (by
    intro i hi j hj
    exact ⟨fun e => (mem_sdiff.mp hj).2 (e ▸ hs hi), Or.inr (Or.inl hi)⟩)
  have bl : block (model C R) (C \ R) (univ \ C) = 0 := by
    apply block_zero
    intro i hi j hj hij
    rcases hij.2 with h | h | h
    · exact (mem_sdiff.mp hj).2 h.2
    · exact (mem_sdiff.mp hi).2 h
    · exact (mem_sdiff.mp hj).2 (hs h)
  have ll : block (model C R) (univ \ C) (univ \ C) = 0 := by
    apply block_zero
    intro i hi j hj hij
    rcases hij.2 with h | h | h
    · exact (mem_sdiff.mp hi).2 h.1
    · exact (mem_sdiff.mp hi).2 (hs h)
    · exact (mem_sdiff.mp hj).2 (hs h)
  change block (model C R) univ univ / 2 = _
  rw [block_square _ (subset_univ C), block_square _ hs, block_cut _ hs (univ \ C),
    rr, bb, rb, rl, bl, ll, add_zero, add_zero]

/-- The model attains the proposed bound at the prescribed number of hubs. -/
theorem model_index {C R : Finset V} {N t r : ℕ}
    (hn : Fintype.card V = N + 1) (ht : 0 < t) (hN : t < N) (hc : C.card = t + 1)
    (hs : R ⊆ C) (hr : R.card = r) (hp : 0 < r) (hle : r ≤ t) :
    index (model C R) =
      Real.sqrt 2 * ((t : ℝ) + 1) * t / 2 + ((N : ℝ) - t) * score N t r := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hp' : 0 < (r : ℝ) := by exact_mod_cast hp
  have hN' : (t : ℝ) < N := by exact_mod_cast hN
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hle
  have hcard : ((C \ R).card : ℝ) = (t : ℝ) + 1 - r := by
    rw [card_sdiff hs, hc, hr, Nat.cast_sub (by omega : r ≤ t + 1), Nat.cast_add, Nat.cast_one]
  have hout : ((univ \ C).card : ℝ) = (N : ℝ) - t := by
    rw [card_sdiff (subset_univ C), card_univ, hn, hc, Nat.add_sub_add_right,
      Nat.cast_sub hN.le]
  rw [block_formula hn hc hs hr, hcard, hout, hr, equal_weight (ht'.trans hN'),
    equal_weight ht', wt, min_eq_right hN'.le, wt, min_eq_right (hr'.trans hN'.le)]
  unfold score slope
  have hg := sub_pos.mpr hN'
  field_simp
  ring

end
end HSO
