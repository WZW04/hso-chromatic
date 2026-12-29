import HSO.Defs

/-!
# The graph-theoretic ingredients of the HSO extremal theorem

An optimal coloring has a vertex of degree at least k-1 in each color class.
Selecting the k largest degrees therefore gives the required core. We also
verify the connectedness, chromatic number and isomorphism type of the model.
-/

namespace HSO

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- If an entire color class had smaller degrees, its vertices could independently
choose other colors unused by their neighbors. -/
private theorem high_for_color (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (surj : ∀ D : G.Coloring (Fin k), Function.Surjective D)
    (f : G.Coloring (Fin k)) (i : Fin k) :
    ∃ v, f v = i ∧ k - 1 ≤ G.degree v := by
  by_contra! low
  have available (v : V) : ∃ j : Fin k, j ≠ i ∧ (f v ≠ i → j = f v) ∧
      ∀ w, G.Adj v w → f w ≠ j := by
    by_cases hv : f v = i
    · have hcard : ((G.neighborFinset v).image f).card <
          ((univ : Finset (Fin k)).erase i).card := by
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt card_image_le (low v hv)
      obtain ⟨j, hj, hmiss⟩ := exists_mem_not_mem_of_card_lt_card hcard
      refine ⟨j, (mem_erase.mp hj).1, fun h => (h hv).elim, ?_⟩
      intro w hvw he
      exact hmiss (mem_image.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw, he⟩)
    · exact ⟨f v, hv, fun _ => rfl, fun _ h => (f.valid h).symm⟩
  let g (v : V) := Classical.choose (available v)
  have hg (v : V) : g v ≠ i ∧ (f v ≠ i → g v = f v) ∧
      ∀ w, G.Adj v w → f w ≠ g v := Classical.choose_spec (available v)
  have proper : ∀ {x y}, G.Adj x y → g x ≠ g y := by
    intro x y hxy
    by_cases hx : f x = i
    · have hy : f y ≠ i := fun he => f.valid hxy (hx.trans he.symm)
      rw [(hg y).2.1 hy]
      exact ((hg x).2.2 y hxy).symm
    · rw [(hg x).2.1 hx]
      exact (hg y).2.2 x hxy.symm
  obtain ⟨v, hv⟩ := surj (Coloring.mk g proper) i
  exact (hg v).1 hv

/-- Select the k highest-degree vertices, with ties broken arbitrarily. -/
theorem high (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hχ : G.chromaticNumber = k) :
    ∃ C : Finset V, C.card = k ∧
      ∀ i ∈ C, k - 1 ≤ G.degree i ∧ ∀ j ∉ C, G.degree j ≤ G.degree i := by
  have hn : k ≤ (univ : Finset V).card := by
    have h := G.colorable_of_fintype.chromaticNumber_le
    rw [hχ, Nat.cast_le] at h
    simpa only [card_univ] using h
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hn
  obtain ⟨C, hC, hmax⟩ := (powersetCard k (univ : Finset V)).exists_max_image
    (fun s => ∑ v ∈ s, G.degree v) ⟨T, mem_powersetCard.mpr ⟨hT, ht⟩⟩
  have hc := (mem_powersetCard.mp hC).2
  have top (i : V) (hi : i ∈ C) (j : V) (hj : j ∉ C) : G.degree j ≤ G.degree i := by
    have hje : j ∉ C.erase i := fun h => hj (mem_erase.mp h).2
    have hswap : insert j (C.erase i) ∈ powersetCard k (univ : Finset V) := by
      refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [card_insert_of_not_mem hje, card_erase_add_one hi, hc]
    have hsum := hmax _ hswap
    rw [sum_insert hje, ← add_sum_erase C (fun v => G.degree v) hi] at hsum
    exact Nat.le_of_add_le_add_right hsum
  refine ⟨C, hc, fun i hi => ⟨?_, top i hi⟩⟩
  obtain ⟨f⟩ := chromaticNumber_le_iff_colorable.mp hχ.le
  have hsurj : ∀ D : G.Coloring (Fin k), Function.Surjective D :=
    le_chromaticNumber_iff_forall_surjective.mp hχ.ge
  have hcard : ((C.erase i).image f).card < (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    apply lt_of_le_of_lt card_image_le
    rw [card_erase_of_mem hi, hc]
    omega
  obtain ⟨d, _, hd⟩ := exists_mem_not_mem_of_card_lt_card hcard
  obtain ⟨v, hv, hdv⟩ := high_for_color G hsurj f d
  by_cases h : v ∈ C
  · have he : v = i := by
      refine Classical.byContradiction (fun hne => ?_)
      exact hd (mem_image.mpr ⟨v, mem_erase.mpr ⟨hne, h⟩, hv⟩)
    exact he ▸ hdv
  · exact hdv.trans (top i hi v h)

/-- A nonedge would allow two vertices to share a color. -/
theorem complete_of_chi (G : SimpleGraph V) (hχ : G.chromaticNumber = Fintype.card V) :
    G = ⊤ := by
  apply le_antisymm le_top
  intro x y hxy
  have hne : x ≠ y := hxy
  by_contra h
  let f (v : V) := if v = x then y else v
  have proper : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v huv
    by_cases hu : u = x
    · subst u
      have hv : v ≠ x := huv.ne.symm
      have hnv : y ≠ v := fun he => h (he.symm ▸ huv)
      simpa only [f, if_pos rfl, if_neg hv] using hnv
    · by_cases hv : v = x
      · subst v
        have hnu : u ≠ y := fun he => h (he ▸ huv.symm)
        simpa only [f, if_pos rfl, if_neg hu] using hnu
      · simpa only [f, if_neg hu, if_neg hv] using huv.ne
  obtain ⟨v, hv⟩ := card_le_chromaticNumber_iff_forall_surjective.mp hχ.ge
    (Coloring.mk f proper) x
  change (if v = x then y else v) = x at hv
  split at hv
  · exact hne hv.symm
  · exact ‹v ≠ x› hv

omit [Fintype V] in
/-- All vertices see a common hub. The clique is a lower bound on the number
of colors, and all exterior vertices can reuse one non-hub color. -/
theorem model_valid {C R : Finset V} (hs : R ⊆ C) (hp : 0 < R.card)
    (hlt : R.card < C.card) :
    (model C R).Connected ∧ (model C R).chromaticNumber = C.card := by
  constructor
  · obtain ⟨v, hv⟩ := card_pos.mp hp
    refine (connected_iff_exists_forall_reachable _).mpr ⟨v, fun w => ?_⟩
    by_cases he : v = w
    · subst w
      exact Reachable.rfl
    · exact Adj.reachable (show (model C R).Adj v w from ⟨he, Or.inr (Or.inl hv)⟩)
  · have clique : (model C R).IsClique (C : Set V) :=
      fun _ hx _ hy hne => ⟨hne, Or.inl ⟨hx, hy⟩⟩
    apply le_antisymm _ clique.card_le_chromaticNumber
    obtain ⟨z, hz, hnz⟩ := exists_mem_not_mem_of_card_lt_card hlt
    let color (v : V) : ↥C := if hv : v ∈ C then ⟨v, hv⟩ else ⟨z, hz⟩
    have same {x y : V} (hx : x ∈ R) (he : color x = color y) : x = y := by
      have h := congrArg Subtype.val he
      by_cases hy : y ∈ C
      · simpa only [color, dif_pos (hs hx), dif_pos hy] using h
      · have hxz : x = z := by simpa only [color, dif_pos (hs hx), dif_neg hy] using h
        exact (hnz (hxz ▸ hx)).elim
    have proper : ∀ {x y}, (model C R).Adj x y → color x ≠ color y := by
      intro x y hxy he
      rcases hxy with ⟨hne, ⟨hx, hy⟩ | hx | hy⟩
      · exact hne (by simpa only [color, dif_pos hx, dif_pos hy] using congrArg Subtype.val he)
      · exact hne (same hx he)
      · exact hne (same hy he.symm).symm
    have f : (model C R).Coloring ↥C := Coloring.mk color proper
    simpa only [Fintype.card_coe] using f.colorable.chromaticNumber_le

/-- Matching the hubs, other clique vertices, and exterior vertices separately
transports the model across any two choices with the same parameters. -/
theorem model_iso {C R D S : Finset V} (hs : R ⊆ C) (hs' : S ⊆ D)
    (hc : C.card = D.card) (hr : R.card = S.card) :
    Nonempty (SimpleGraph.Iso (model C R) (model D S)) := by
  let a := Finset.equivOfCardEq hr
  let b : ↥(C \ R) ≃ ↥(D \ S) := Finset.equivOfCardEq (by
    rw [card_sdiff hs, card_sdiff hs', hc, hr])
  let c : ↥(univ \ C) ≃ ↥(univ \ D) := Finset.equivOfCardEq (by
    rw [card_sdiff (subset_univ C), card_sdiff (subset_univ D), hc])
  let f (x : V) : V :=
    if hx : x ∈ R then a ⟨x, hx⟩
    else if hx' : x ∈ C then b ⟨x, mem_sdiff.mpr ⟨hx', hx⟩⟩
    else c ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx'⟩⟩
  have maps (x : V) : (f x ∈ S ↔ x ∈ R) ∧ (f x ∈ D ↔ x ∈ C) := by
    by_cases hx : x ∈ R
    · have ha : f x ∈ S := by
        simp only [f, dif_pos hx]
        exact (a _).property
      simp [ha, hs' ha, hx, hs hx]
    by_cases hx' : x ∈ C
    · have hb : f x ∈ D \ S := by
        simp only [f, dif_neg hx, dif_pos hx']
        exact (b _).property
      obtain ⟨hd, hn⟩ := mem_sdiff.mp hb
      simp [hd, hn, hx, hx']
    · have hc' : f x ∈ univ \ D := by
        simp only [f, dif_neg hx, dif_neg hx']
        exact (c _).property
      have hnd := (mem_sdiff.mp hc').2
      have hns : f x ∉ S := fun h => hnd (hs' h)
      simp [hnd, hns, hx, hx']
  have inj : Function.Injective f := by
    intro x y he
    have hr' : x ∈ R ↔ y ∈ R := by rw [← (maps x).1, ← (maps y).1, he]
    have hc' : x ∈ C ↔ y ∈ C := by rw [← (maps x).2, ← (maps y).2, he]
    by_cases hx : x ∈ R
    · have hy := hr'.mp hx
      have eq : (⟨x, hx⟩ : ↥R) = ⟨y, hy⟩ := by
        apply a.injective
        apply Subtype.ext
        simpa only [f, dif_pos hx, dif_pos hy] using he
      exact congrArg Subtype.val eq
    have hy := mt hr'.mpr hx
    by_cases hx' : x ∈ C
    · have hy' := hc'.mp hx'
      have eq : (⟨x, mem_sdiff.mpr ⟨hx', hx⟩⟩ : ↥(C \ R)) =
          ⟨y, mem_sdiff.mpr ⟨hy', hy⟩⟩ := by
        apply b.injective
        apply Subtype.ext
        simpa only [f, dif_neg hx, dif_neg hy, dif_pos hx', dif_pos hy'] using he
      exact congrArg Subtype.val eq
    · have hy' := mt hc'.mpr hx'
      have eq : (⟨x, mem_sdiff.mpr ⟨mem_univ x, hx'⟩⟩ : ↥(univ \ C)) =
          ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy'⟩⟩ := by
        apply c.injective
        apply Subtype.ext
        simpa only [f, dif_neg hx, dif_neg hy, dif_neg hx', dif_neg hy'] using he
      exact congrArg Subtype.val eq
  refine ⟨{ toEquiv := Equiv.ofBijective f inj.bijective_of_finite, map_rel_iff' := ?_ }⟩
  intro x y
  change (f x ≠ f y ∧ ((f x ∈ D ∧ f y ∈ D) ∨ f x ∈ S ∨ f y ∈ S)) ↔
    (x ≠ y ∧ ((x ∈ C ∧ y ∈ C) ∨ x ∈ R ∨ y ∈ R))
  simp only [ne_eq, inj.eq_iff, (maps x).1, (maps x).2, (maps y).1, (maps y).2]

end HSO
