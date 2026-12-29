import HSO.Defs

/-! # Algebraic estimates for the hyperbolic Sombor index

The chord bound and both slope bounds follow from differences of squares.
In particular, no differentiability assumption at an endpoint is needed.
-/

namespace HSO

noncomputable section

private lemma root2_pos : 0 < Real.sqrt 2 := by positivity

private lemma root2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma mul_gap (a b : ℝ) : (a - b) * (a + b) = a^2 - b^2 := by ring

private lemma hyp_sq (x y : ℝ) : F x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma hyp_nonneg (x y : ℝ) : 0 ≤ F x y := Real.sqrt_nonneg _

private lemma hyp_pos {x : ℝ} (hx : 0 < x) (y : ℝ) : 0 < F x y := by
  unfold F
  positivity

private lemma hyp_low {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt 2 * x ≤ F y x := by
  apply le_of_sq_le_sq _ (hyp_nonneg y x)
  rw [mul_pow, root2_sq, hyp_sq]
  nlinarith

private lemma hyp_high {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    F y x ≤ Real.sqrt 2 * y := by
  apply le_of_sq_le_sq _ (mul_nonneg root2_pos.le (hx.trans hxy))
  rw [mul_pow, root2_sq, hyp_sq]
  nlinarith

private lemma hyp_low_strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Real.sqrt 2 * x < F y x := by
  apply lt_of_le_of_lt (le_abs_self _)
  apply abs_lt_of_sq_lt_sq _ (hyp_nonneg y x)
  rw [mul_pow, root2_sq, hyp_sq]
  nlinarith

private lemma hyp_gap {t N : ℝ} (htN : t < N) :
    N + t < Real.sqrt 2 * F N t := by
  apply lt_of_le_of_lt (le_abs_self _)
  apply abs_lt_of_sq_lt_sq _ (mul_nonneg root2_pos.le (hyp_nonneg N t))
  rw [mul_pow, root2_sq, hyp_sq]
  nlinarith [sq_pos_of_pos (sub_pos.mpr htN)]

/-- The graph of the norm along a horizontal segment is below its chord. -/
private lemma hyp_chord {t N a : ℝ} (ht : 0 < t) (htN : t < N)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    F (t + (N - t) * a) t ≤ (1 - a) * (Real.sqrt 2 * t) + a * F N t := by
  have hn := sub_nonneg.mpr ha'
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hn (mul_nonneg root2_pos.le ht.le))
    (mul_nonneg ha (hyp_nonneg _ _)))
  rw [hyp_sq, ← sub_nonneg]
  calc
    0 ≤ 2 * t * (Real.sqrt 2 * F N t - (N + t)) * a * (1 - a) := by
      have hd := sub_nonneg.mpr (hyp_gap htN).le
      positivity
    _ = _ := by
      linear_combination -(1 - a)^2 * t^2 * root2_sq - a^2 * hyp_sq N t

variable {N t x y : ℝ}

/-- The exact amount by which the normalized slope exceeds the diagonal slope. -/
private lemma slope_gap (ht : 0 < t) (hN : t < N) :
    t * slope N t - 1 / Real.sqrt 2 =
      (Real.sqrt 2 * F N t - (N + t)) / (Real.sqrt 2 * (N - t)) := by
  have hh := sub_pos.mpr hN
  have hs := root2_pos
  unfold slope
  rw [← mul_div_assoc, mul_sub, mul_div_cancel₀ _ ht.ne',
    div_sub_div _ _ hh.ne' hs.ne', mul_comm (N-t) (Real.sqrt 2)]
  congr 1
  linear_combination -t * root2_sq

theorem slope_lo (ht : 0 < t) (hN : t < N) :
    1 / Real.sqrt 2 < t * slope N t := by
  rw [← sub_pos, slope_gap ht hN]
  exact div_pos (sub_pos.mpr (hyp_gap hN)) (mul_pos root2_pos (sub_pos.mpr hN))

theorem slope_hi (ht : 0 < t) (hN : t < N) :
    t * slope N t < 1 / Real.sqrt 2 + (N - t) / (Real.sqrt 2 * N) := by
  have hn := ht.trans hN
  have hh := sub_pos.mpr hN
  have hs := root2_pos
  have hd := sub_pos.mpr (hyp_gap hN)
  rw [← sub_lt_iff_lt_add', slope_gap ht hN,
    div_lt_div_iff₀ (mul_pos hs hh) (mul_pos hs hn)]
  have hdiff : (Real.sqrt 2 * F N t - (N + t)) * N < (N - t)^2 := by
    calc
      _ < (Real.sqrt 2 * F N t - (N + t)) *
          (Real.sqrt 2 * F N t + (N + t)) := by
        apply mul_lt_mul_of_pos_left _ hd
        linarith [mul_pos hs (hyp_pos hn t)]
      _ = (N - t)^2 := by
        rw [mul_gap, mul_pow, root2_sq, hyp_sq]
        ring
  nlinarith only [mul_lt_mul_of_pos_left hdiff hs]

private lemma hyp_flip (x y : ℝ) : F x y = F y x := by
  unfold F
  rw [add_comm]

private lemma wt_flip (x y : ℝ) : wt x y = wt y x := by
  unfold wt
  rw [hyp_flip x y, min_comm]

private lemma wt_core_ordered (ht : 0 < t) (hN : t < N) (hx : t ≤ x)
    (hxy : x ≤ y) (hy : y ≤ N) :
    wt x y ≤ Real.sqrt 2 + slope N t * |x-y| := by
  have hxp := ht.trans_le hx
  have hh := sub_pos.mpr hN
  have hd := sub_nonneg.mpr hxy
  have hratio : y * t ≤ (t + (y - x)) * x := by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hx)]
  have hstart : F y x * t ≤ F (t + (y - x)) t * x := by
    apply le_of_sq_le_sq _ (mul_nonneg (hyp_nonneg _ _) hxp.le)
    rw [mul_pow, mul_pow, hyp_sq, hyp_sq]
    have hs := pow_le_pow_left₀ (mul_nonneg (hxp.le.trans hxy) ht.le) hratio 2
    nlinarith only [hs]
  have ha : 0 ≤ (y-x) / (N-t) := div_nonneg hd hh.le
  have ha' : (y-x) / (N-t) ≤ 1 := (div_le_one hh).2 (by linarith)
  have hchord := hyp_chord ht hN ha ha'
  rw [mul_div_cancel₀ _ hh.ne'] at hchord
  rw [abs_sub_comm, abs_of_nonneg hd]
  calc
    wt x y = F y x / x := by rw [wt, min_eq_left hxy, hyp_flip x y]
    _ ≤ F (t + (y - x)) t / t := (div_le_div_iff₀ hxp ht).2 hstart
    _ ≤ ((1 - (y-x)/(N-t)) * (Real.sqrt 2 * t) + (y-x)/(N-t) * F N t) / t :=
      div_le_div_of_nonneg_right hchord ht.le
    _ = _ := by
      unfold slope
      field_simp
      ring

theorem wt_core (ht : 0 < t) (hN : t < N) (hx : t ≤ x) (hy : t ≤ y)
    (hX : x ≤ N) (hY : y ≤ N) :
    wt x y ≤ Real.sqrt 2 + slope N t * |x-y| := by
  rcases le_total x y with hxy | hyx
  · exact wt_core_ordered ht hN hx hxy hY
  · rw [wt_flip, abs_sub_comm]
    exact wt_core_ordered ht hN hy hyx hX

/-- Beyond the diagonal the increase in the norm is at least the increment
divided by the square root of two. -/
private lemma hyp_outer (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ N) :
    (N - y) / Real.sqrt 2 ≤ F N x - F y x := by
  have hsum : F N x + F y x ≤ Real.sqrt 2 * (N + y) := by
    rw [mul_add]
    exact add_le_add (hyp_high hx.le (hxy.trans hy)) (hyp_high hx.le hxy)
  have hp := add_pos (hyp_pos ((hx.trans_le hxy).trans_le hy) x)
    (hyp_pos (hx.trans_le hxy) x)
  have hs := root2_pos
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ (N - y) * (Real.sqrt 2 * (N + y)) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hy)
    _ = _ := by
      rw [mul_right_comm (F N x - F y x), mul_gap, hyp_sq, hyp_sq]
      ring

theorem wt_cross (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ N) :
    wt x y ≤ F N x / x - (N-y) / (Real.sqrt 2 * N) := by
  have hN := hxy.trans hy
  have hs := root2_pos
  rw [wt, min_eq_left hxy, hyp_flip x y, le_sub_comm, ← sub_div]
  calc
    (N-y) / (Real.sqrt 2 * N) ≤ (N-y) / (Real.sqrt 2 * x) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hy) (mul_pos hs hx)
        (mul_le_mul_of_nonneg_left hN hs.le)
    _ = (N-y) / Real.sqrt 2 / x := div_mul_eq_div_div _ _ _
    _ ≤ (F N x - F y x) / x := div_le_div_of_nonneg_right (hyp_outer hx hxy hy) hx.le

private lemma wt_low_ordered (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ N) :
    wt x y ≤ F N x / x + F N y / y - Real.sqrt 2 := by
  have hyp := hx.trans_le hxy
  have hN := hyp.trans_le hy
  have h1 := wt_cross hx hxy hy
  have h2 : Real.sqrt 2 ≤ F N y / y := (le_div_iff₀ hyp).2 (hyp_low hyp.le hy)
  have h3 := div_nonneg (sub_nonneg.mpr hy) (mul_pos root2_pos hN).le
  linarith

theorem wt_low (hx : 0 < x) (hy : 0 < y) (hX : x ≤ N) (hY : y ≤ N) :
    wt x y ≤ F N x / x + F N y / y - Real.sqrt 2 := by
  rcases le_total x y with hxy | hyx
  · exact wt_low_ordered hx hxy hY
  · rw [wt_flip, add_comm]
    exact wt_low_ordered hy hyx hX

/-- Below the diagonal, the corresponding slope bound is strict. -/
theorem F_strict (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ N) :
    F N y < F N x + (y-x) / Real.sqrt 2 := by
  have hp := add_nonneg (hyp_nonneg N y) (hyp_nonneg N x)
  have hs := root2_pos
  have hsum : Real.sqrt 2 * (y+x) < F N y + F N x := by
    rw [mul_add]
    exact add_lt_add_of_le_of_lt (hyp_low (hx.trans hxy.le) hy)
      (hyp_low_strict hx (hxy.trans_le hy))
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hs]
  apply lt_of_mul_lt_mul_right _ hp
  calc
    _ = (y-x) * (Real.sqrt 2 * (y+x)) := by
      rw [mul_right_comm (F N y - F N x), mul_gap, hyp_sq, hyp_sq]
      ring
    _ < _ := mul_lt_mul_of_pos_left hsum (sub_pos.mpr hxy)

end

end HSO
