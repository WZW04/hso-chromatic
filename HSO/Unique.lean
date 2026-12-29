import HSO.Defs
import Mathlib.Data.Finset.Max

/-! # Uniqueness of the maximizing integer

The first differences decrease strictly by a squared-norm estimate.
An irrationality argument rules out a zero first difference at an
interior step. The score is normalized by the positive factor N − t.
-/

noncomputable section

namespace HSO

private lemma norm_sq (N x : ℝ) : (F N x) ^ 2 = N ^ 2 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma root2_sq_eq : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- The product of the two squared norms falls strictly between
the squares of B = N² + r(r+1) and B+1. -/
private lemma nonsquare_norm_product (N r : ℕ) (hN : 0 < N) :
    ¬ IsSquare ((N ^ 2 + (r + 1) ^ 2) * (N ^ 2 + r ^ 2)) := by
  let B := N ^ 2 + r * (r + 1)
  have hid : (N ^ 2 + (r + 1) ^ 2) * (N ^ 2 + r ^ 2) = B ^ 2 + N ^ 2 := by
    dsimp [B]
    ring
  have hlt : B ^ 2 + N ^ 2 < (B + 1) ^ 2 := by
    have hle : N ^ 2 ≤ B := Nat.le_add_right _ _
    nlinarith only [hle]
  rw [hid]
  rintro ⟨u, hu⟩
  rcases Nat.lt_or_ge B u with h | h
  · have hu' := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
    exact (not_le_of_gt hlt) (by rw [hu, sq]; exact hu')
  · have hu' := Nat.mul_le_mul h h
    have hlt' : B ^ 2 < B ^ 2 + N ^ 2 := Nat.lt_add_of_pos_right (by positivity)
    exact (not_le_of_gt hlt') (by rw [hu, sq]; exact hu')

private lemma adjacent_irrational (N r : ℕ) (hN : 0 < N) :
    Irrational (F N ((r : ℝ) + 1) * F N r) := by
  have h := irrational_sqrt_natCast_iff.mpr (nonsquare_norm_product N r hN)
  push_cast at h
  unfold F
  rw [← Real.sqrt_mul (by positivity)]
  exact h

/-- If A+B=C+D with rational squares, then b = AC−BD is rational.
If b is nonzero, so is the denominator in 2 AC = (b²+(AC)²−(BD)²)/b. -/
private lemma exclude_radical_equality {A B C D : ℝ} {x y z w : ℚ}
    (ha : A ^ 2 = (x : ℝ)) (hb : B ^ 2 = (y : ℝ))
    (hc : C ^ 2 = (z : ℝ)) (hd : D ^ 2 = (w : ℝ))
    (hpos : 0 < A + B) (hlt : B < C) (hirr : Irrational (A * C)) :
    A + B ≠ C + D := by
  intro heq
  let b : ℚ := (x + z - y - w) / 2
  have hb' : (b : ℝ) = A * C - B * D := by
    dsimp [b]
    push_cast
    rw [← ha, ← hb, ← hc, ← hd, show D = A + B - C by linarith]
    ring
  have hpos' : 0 < (b : ℝ) := by
    rw [hb', show D = A + B - C by linarith,
      show A * C - B * (A + B - C) = (A + B) * (C - B) by ring]
    exact mul_pos hpos (sub_pos.mpr hlt)
  apply hirr.ne_rat ((b ^ 2 + x * z - y * w) / (2 * b))
  push_cast
  apply (eq_div_iff (by positivity : (2 : ℝ) * b ≠ 0)).2
  rw [hb', ← ha, ← hb, ← hc, ← hd]
  ring

private lemma half_lt_scaled {N t : ℝ} (hlo : 1 / Real.sqrt 2 < t * slope N t) :
    1 / 2 < t * slope N t := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr' : Real.sqrt 2 < 2 := by nlinarith [root2_sq_eq]
  exact lt_trans (one_div_lt_one_div_of_lt hr hr') hlo

/-- Two consecutive legal choices never give the same score. -/
theorem score_adjacent_ne {N t r : ℕ} (ht : 0 < t) (hN : t < N)
    (hlo : 1 / Real.sqrt 2 < (t : ℝ) * slope N t) (hr : r < t) :
    score N t (r + 1 : ℕ) ≠ score N t r := by
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have hNr : (t : ℝ) < N := by exact_mod_cast hN
  have hrt : (r : ℝ) < t := by exact_mod_cast hr
  have hs : 0 < slope N t := by
    by_contra! h
    linarith [half_lt_scaled hlo, mul_nonpos_of_nonneg_of_nonpos htr.le h]
  have hnm : 1 ≤ (N : ℝ) - t := by
    have h' : (t : ℝ) + 1 ≤ N := by exact_mod_cast hN
    linarith
  have hdif : F N r < F N ((r : ℝ) + 1) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  intro h
  push_cast at h
  unfold score at h
  have hstep : F N ((r : ℝ) + 1) - F N r = (2 * (r : ℝ) - t) * slope N t := by
    linarith only [h]
  have hj : 0 < 2 * (r : ℝ) - t := by
    by_contra! h'
    linarith only [hdif, hstep, mul_nonpos_of_nonpos_of_nonneg h' hs.le]
  have hlt : (2 * (r : ℝ) - t) * Real.sqrt 2 < ((N : ℝ) - t) * F N r := by
    have hF : 0 ≤ F N r := Real.sqrt_nonneg _
    calc
      _ ≤ (r : ℝ) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ < F N r := by
        apply lt_of_le_of_lt (le_abs_self _)
        apply abs_lt_of_sq_lt_sq _ hF
        rw [mul_pow, root2_sq_eq, norm_sq]
        nlinarith [show (r : ℝ) < N from hrt.trans hNr]
      _ ≤ _ := le_mul_of_one_le_left hF hnm
  have hirr : Irrational ((((N : ℝ) - t) * F N (r + 1)) * (((N : ℝ) - t) * F N r)) := by
    have hir := (adjacent_irrational N r (lt_trans ht hN)).natCast_mul
      (show (N - t) ^ 2 ≠ 0 from pow_ne_zero _ (Nat.sub_pos_of_lt hN).ne')
    rw [Nat.cast_pow, Nat.cast_sub hN.le] at hir
    rw [show (((N : ℝ) - t) * F N (r + 1)) * (((N : ℝ) - t) * F N r) =
      ((N : ℝ) - t) ^ 2 * (F N (r + 1) * F N r) by ring]
    exact hir
  let A : ℝ := ((N : ℝ) - t) * F N (r + 1)
  let B : ℝ := (2 * (r : ℝ) - t) * Real.sqrt 2
  let C : ℝ := ((N : ℝ) - t) * F N r
  let D : ℝ := (2 * (r : ℝ) - t) * (F N t / t)
  let x : ℚ := ((N : ℚ) - t) ^ 2 * ((N : ℚ) ^ 2 + ((r : ℚ) + 1) ^ 2)
  let y : ℚ := (2 * (r : ℚ) - t) ^ 2 * 2
  let z : ℚ := ((N : ℚ) - t) ^ 2 * ((N : ℚ) ^ 2 + (r : ℚ) ^ 2)
  let w : ℚ := (2 * (r : ℚ) - t) ^ 2 * (((N : ℚ) ^ 2 + (t : ℚ) ^ 2) / (t : ℚ) ^ 2)
  have ha : A ^ 2 = (x : ℝ) := by
    dsimp [A, x]
    rw [mul_pow, norm_sq]
    push_cast
    rfl
  have hb : B ^ 2 = (y : ℝ) := by
    dsimp [B, y]
    rw [mul_pow, root2_sq_eq]
    push_cast
    rfl
  have hc : C ^ 2 = (z : ℝ) := by
    dsimp [C, z]
    rw [mul_pow, norm_sq]
    push_cast
    rfl
  have hd : D ^ 2 = (w : ℝ) := by
    dsimp [D, w]
    rw [mul_pow, div_pow, norm_sq]
    push_cast
    rfl
  have hpos : 0 < A + B := by
    dsimp [A, B]
    have hNt := sub_pos.mpr hNr
    unfold F
    positivity
  apply exclude_radical_equality ha hb hc hd hpos hlt hirr
  dsimp [A, B, C, D]
  unfold slope at hstep
  rw [← mul_div_assoc, eq_div_iff (sub_pos.mpr hNr).ne'] at hstep
  linarith only [hstep]

/-- Algebraic discrete curvature estimate. The two slacks are
squares of successive differences of F. -/
private lemma norm_curvature (N x : ℝ) :
    F N (x + 1) * ((F N (x + 2) - F N (x + 1)) - (F N (x + 1) - F N x)) ≤ 1 := by
  linarith only [sq_nonneg (F N (x + 2) - F N (x + 1)),
    sq_nonneg (F N (x + 1) - F N x),
    norm_sq N (x + 2), norm_sq N (x + 1), norm_sq N x]

theorem score_differences_strictAnti {N t : ℕ} (ht : 0 < t) (hN : t < N)
    (hlo : 1 / Real.sqrt 2 < (t : ℝ) * slope N t) :
    StrictAnti (fun i : ℕ => score N t (i + 1 : ℕ) - score N t i) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN' : (t : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < slope N t := by
    by_contra! h
    linarith [half_lt_scaled hlo, mul_nonpos_of_nonneg_of_nonpos ht'.le h]
  apply strictAnti_nat_of_succ_lt
  intro i
  have htf : (t : ℝ) ≤ F N (i + 1) := by
    apply le_of_sq_le_sq _ (show 0 ≤ F N (i + 1) from Real.sqrt_nonneg _)
    rw [norm_sq]
    nlinarith [sq_nonneg ((i : ℝ) + 1)]
  have hmul : 1 < F N (i + 1) * (2 * slope N t) := by
    linarith only [half_lt_scaled hlo, mul_le_mul_of_nonneg_right htf hs.le]
  have hcurv := lt_of_le_of_lt (norm_curvature N i) hmul
  have hcurv' := lt_of_mul_lt_mul_left hcurv (ht'.le.trans htf)
  push_cast
  unfold score
  rw [show ((i : ℝ) + 1 + 1) = (i : ℝ) + 2 by ring]
  linarith only [hcurv']

/-- A function with strictly decreasing first differences cannot
have two separated maximizers. Excluding adjacent ties suffices. -/
private lemma separated_maxima {f : ℕ → ℝ} {a b t : ℕ}
    (hd : StrictAnti (fun i : ℕ => f (i + 1) - f i))
    (hne : ∀ i : ℕ, i < t → f (i + 1) ≠ f i)
    (ha : 1 ≤ a) (hb : b ≤ t) (hab : a < b)
    (hmaxa : ∀ j, 1 ≤ j → j ≤ t → f j ≤ f a)
    (hmaxb : ∀ j, 1 ≤ j → j ≤ t → f j ≤ f b) : False := by
  have hnext : f (a + 1) < f a :=
    lt_of_le_of_ne (hmaxa (a + 1) (by omega) (by omega)) (hne a (by omega))
  have hprev := hmaxb (b - 1) (by omega) (by omega)
  have hdiff : f (b - 1 + 1) - f (b - 1) ≤ f (a + 1) - f a :=
    hd.antitone (show a ≤ b - 1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hdiff
  linarith only [hprev, hnext, hdiff]

/-- Exactly one legal choice has the highest score. -/
theorem unique_best {N t : ℕ} (ht : 0 < t) (hN : t < N)
    (hlo : 1 / Real.sqrt 2 < (t : ℝ) * slope N t) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧ ∀ j : ℕ, 1 ≤ j → j ≤ t → j ≠ r →
      score N t j < score N t r := by
  let f : ℕ → ℝ := fun i => score N t i
  have hd := score_differences_strictAnti ht hN hlo
  have hne : ∀ i : ℕ, i < t → f (i + 1) ≠ f i :=
    fun _ hi => score_adjacent_ne ht hN hlo hi
  have hI : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 t) f hI
  obtain ⟨hr1, hrt⟩ := Finset.mem_Icc.mp hr
  have hmaxr : ∀ i, 1 ≤ i → i ≤ t → f i ≤ f r :=
    fun _ hi hi' => hmax _ (Finset.mem_Icc.mpr ⟨hi, hi'⟩)
  refine ⟨r, hr1, hrt, ?_⟩
  intro j hj1 hjt hjr
  refine lt_of_le_of_ne (hmaxr j hj1 hjt) ?_
  intro heq
  change f j = f r at heq
  have hmaxj : ∀ i, 1 ≤ i → i ≤ t → f i ≤ f j := by
    rw [heq]
    exact hmaxr
  rcases lt_or_gt_of_ne hjr with hj | hj
  · exact separated_maxima (f := f) hd hne hj1 hrt hj hmaxj hmaxr
  · exact separated_maxima (f := f) hd hne hr1 hjt hj hmaxr hmaxj

end HSO

end
