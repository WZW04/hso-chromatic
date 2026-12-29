import HSO.Graph.Coloring

/-! # Boundary cases for connected graphs -/

namespace HSO

open SimpleGraph

variable {V : Type} [Fintype V]

/-- In the case of as many colors as vertices, the complete graph is admissible. -/
theorem top_valid [Nonempty V] :
    (⊤ : SimpleGraph V).Connected ∧ (⊤ : SimpleGraph V).chromaticNumber = Fintype.card V :=
  ⟨top_connected, chromaticNumber_top⟩

/-- A connected graph needing fewer colors than vertices needs at least two.
A connected graph colorable with just one color can have only one vertex. -/
theorem connected_two (G : SimpleGraph V) {k : ℕ} (hg : G.Connected)
    (hχ : G.chromaticNumber = k) (hlt : k < Fintype.card V) : 2 ≤ k := by
  letI : Nonempty V := hg.nonempty
  have hk0 := chromaticNumber_pos G.colorable_of_fintype
  rw [hχ] at hk0
  have hk : 0 < k := by exact_mod_cast hk0
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! h
  have heq : k = 1 := by omega
  subst k
  obtain ⟨f⟩ := chromaticNumber_le_iff_colorable.mp hχ.le
  have hempty : G = ⊥ := by
    apply le_antisymm _ bot_le
    intro i j hij
    exact (f.valid hij (Subsingleton.elim _ _)).elim
  exact bot_not_connected (hempty ▸ hg : (⊥ : SimpleGraph V).Connected)

end HSO
