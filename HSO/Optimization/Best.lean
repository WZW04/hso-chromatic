import HSO.Bounds.Weights
import HSO.Optimization.Unique

/-! # Extending the strict optimum to both endpoints -/

namespace HSO

/-- Even allowing an outside vertex to see none or all of the core,
the unique highest score occurs at a legal model size. -/
theorem best {N t : ℕ} (ht : 0 < t) (hN : t < N) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧ ∀ j : ℕ, j ≤ t + 1 → j ≠ r →
      score N t j < score N t r := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN' : (t : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hlo := slope_lo ht' (show (t : ℝ) < N by linarith)
  obtain ⟨r, hr, hrt, hmax⟩ := unique_best ht hN hlo
  have hle (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ t) : score N t i ≤ score N t r := by
    by_cases h : i = r
    · rw [h]
    · exact (hmax i hi hi' h).le
  refine ⟨r, hr, hrt, ?_⟩
  intro j hj hjr
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · apply lt_of_lt_of_le _ (hle 1 le_rfl ht)
    have hF : F N 0 < F N 1 := by
      apply Real.sqrt_lt_sqrt (by positivity)
      linarith
    push_cast
    unfold score
    linarith only [hF, hlo, show 0 < 1 / Real.sqrt 2 by positivity]
  · by_cases h : j ≤ t
    · exact hmax j hj' h hjr
    · have heq : j = t + 1 := by omega
      apply lt_of_lt_of_le _ (hle t ht le_rfl)
      have hF := F_strict ht'.le (show (t : ℝ) < t + 1 by linarith) hN'
      rw [heq]
      push_cast
      unfold score
      rw [show ((t : ℝ) + 1 - t) = 1 by ring] at hF
      linarith only [hlo, hF]

end HSO
