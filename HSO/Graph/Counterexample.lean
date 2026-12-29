import HSO.Graph.Attain

/-! # Four extra edges can decrease HSO at fixed chromatic number -/

namespace HSO

open SimpleGraph

private lemma score_comparison : score 8 4 4 < score 8 4 3 := by
  have h₂ : Real.sqrt 2 < 1415 / 1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h₈₀ : Real.sqrt 80 < 8945 / 1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 80)]
  have h₇₃ : 8544 / 1000 < Real.sqrt 73 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73), Real.sqrt_nonneg 73]
  unfold score slope F
  norm_num
  linarith only [h₂, h₈₀, h₇₃]

/-- Adding a fourth common neighbor of the exterior vertices leaves the
chromatic number unchanged and strictly decreases the hyperbolic Sombor index. -/
theorem counterexample_nine :
    ∃ C R S : Finset (Fin 9), C.card = 5 ∧ R ⊆ S ∧ S ⊆ C ∧ R.card = 3 ∧ S.card = 4 ∧
      (model C R).Connected ∧ (model C S).Connected ∧
      (model C R).chromaticNumber = 5 ∧ (model C S).chromaticNumber = 5 ∧
      model C R < model C S ∧ index (model C S) < index (model C R) := by
  let C : Finset (Fin 9) := {0, 1, 2, 3, 4}
  let R : Finset (Fin 9) := {0, 1, 2}
  let S : Finset (Fin 9) := {0, 1, 2, 3}
  have hc : C.card = 5 := by decide
  have hr : R.card = 3 := by decide
  have hs : S.card = 4 := by decide
  have hrs : R ⊆ S := by decide
  have hsc : S ⊆ C := by decide
  have hrc : R ⊆ C := hrs.trans hsc
  obtain ⟨cr, kr⟩ := model_valid hrc (by omega) (by omega)
  obtain ⟨cs, ks⟩ := model_valid hsc (by omega) (by omega)
  refine ⟨C, R, S, hc, hrs, hsc, hr, hs, cr, cs, ?_, ?_, ?_, ?_⟩
  · simpa [hc] using kr
  · simpa [hc] using ks
  · constructor
    · intro i j h
      exact ⟨h.1, h.2.imp_right (Or.imp (fun hx => hrs hx) (fun hx => hrs hx))⟩
    · intro h
      have he : (model C S).Adj 3 5 := by decide
      exact (by decide : ¬(model C R).Adj 3 5) (h 3 5 he)
  · have hn : Fintype.card (Fin 9) = 8 + 1 := by decide
    rw [model_index (t := 4) hn (by decide) (by decide) hc hsc hs (by decide) (by decide),
        model_index (t := 4) hn (by decide) (by decide) hc hrc hr (by decide) (by decide)]
    push_cast
    linarith only [score_comparison]

end HSO
