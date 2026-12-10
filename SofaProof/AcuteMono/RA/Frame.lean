import SofaProof.FiveSofa.Frame

/-!
# The moving frame at angles up to the right angle

The lemmas of the section `Acute` of `FiveSofa/Frame.lean`, for `0 < θ ≤ π / 2` instead of
`0 < θ < π / 2`.  At `θ = π / 2` the wall `u_α(0)` is horizontal and `u_β(θ)` is vertical, so the
cosines `cos (θ - t)` and `cos t` vanish at the ends of `[0, θ]`; the lemmas that need them
positive take the positivity as a hypothesis.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set MeasureTheory

section General

variable {θ : ℝ} {f : ℝ → ℝ}

section Acute

variable (h0 : 0 < θ) (h1 : θ ≤ π / 2)
include h0 h1

theorem sin_pos' : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])

theorem cos_nonneg' : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩

theorem cos_nonneg_of_mem' {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ cos t :=
  cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩

theorem cos_sub_nonneg_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ cos (θ - t) :=
  cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, pi_pos], by linarith [ht.1]⟩

theorem cos_pos_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) (ht' : t < θ) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith⟩

theorem cos_sub_pos_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) (ht' : 0 < t) : 0 < cos (θ - t) :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.2, pi_pos], by linarith⟩

theorem sin_nonneg_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ sin t :=
  sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])

theorem sin_sub_nonneg_of_mem {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ sin (θ - t) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos])

/-- Moving a point up never moves it into a wedge. -/
theorem not_inWedge_up {t x y h : ℝ} (ht : t ∈ Icc 0 θ) (hh : 0 ≤ h)
    (hw : ¬ InWedge θ f t x y) : ¬ InWedge θ f t x (y + h) := by
  rintro ⟨ha, hb⟩
  apply hw
  have h2 := cos_sub_nonneg_of_mem h0 h1 ht
  have h3 := cos_nonneg_of_mem' h0 h1 ht
  have e1 := aval_sub θ f t x (y + h) x y
  have e2 := bval_sub θ f t x (y + h) x y
  constructor <;> nlinarith [mul_nonneg hh h2, mul_nonneg hh h3]

/-- Moving a point of the cap down, above the floor, keeps it in the cap. -/
theorem inCap_down {x y y' : ℝ} (hy' : 0 ≤ y') (hyy : y' ≤ y) (hc : InCap θ f x y) :
    InCap θ f x y' := by
  obtain ⟨-, hy1, hw⟩ := hc
  refine ⟨hy', hyy.trans hy1, fun t ht => ⟨?_, ?_⟩⟩
  · have := (hw t ht).1
    have e := aval_sub θ f t x y' x y
    nlinarith [mul_nonneg (sub_nonneg.mpr hyy) (cos_sub_nonneg_of_mem h0 h1 ht)]
  · have := (hw t ht).2
    have e := bval_sub θ f t x y' x y
    nlinarith [mul_nonneg (sub_nonneg.mpr hyy) (cos_nonneg_of_mem' h0 h1 ht)]

theorem aval_le_aval {t x y x' y' : ℝ} (ht : t ∈ Icc 0 θ) (hx : x ≤ x') (hy : y ≤ y') :
    aval θ f t x y ≤ aval θ f t x' y' := by
  have e := aval_sub θ f t x' y' x y
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sin_sub_nonneg_of_mem h0 h1 ht),
    mul_nonneg (sub_nonneg.mpr hy) (cos_sub_nonneg_of_mem h0 h1 ht)]

theorem bval_le_bval {t x y x' y' : ℝ} (ht : t ∈ Icc 0 θ) (hx : x' ≤ x) (hy : y ≤ y') :
    bval θ f t x y ≤ bval θ f t x' y' := by
  have e := bval_sub θ f t x' y' x y
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sin_nonneg_of_mem h0 h1 ht),
    mul_nonneg (sub_nonneg.mpr hy) (cos_nonneg_of_mem' h0 h1 ht)]

/-- A point directly below the apex `q(t)` lies in the open wedge. -/
theorem inWedge_below_Q {t y : ℝ} (ht : t ∈ Icc 0 θ) (ht0 : 0 < t) (ht1 : t < θ)
    (hy : y < Q2 θ f t) :
    InWedge θ f t (Q1 θ f t) y := by
  have hs := (sin_pos' h0 h1).ne'
  have e1 := aval_sub θ f t (Q1 θ f t) y (Q1 θ f t) (Q2 θ f t)
  have e2 := bval_sub θ f t (Q1 θ f t) y (Q1 θ f t) (Q2 θ f t)
  rw [aval_Q_self hs] at e1
  rw [bval_Q_self] at e2
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_sub_pos_of_mem h0 h1 ht ht0)]
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_pos_of_mem h0 h1 ht ht1)]

/-- A point directly below `E_D(t)` lies in the open wedge at `t` when `g(t) > τ`. -/
theorem inWedge_below_ED {t y : ℝ} (ht : t ∈ Icc 0 θ) (ht1 : t < θ) (hg : tan (θ / 2) < f (θ - t))
    (hy : y < ED2 θ f t) : InWedge θ f t (ED1 θ f t) y := by
  have hs := sin_pos' h0 h1
  have e1 := aval_sub θ f t (ED1 θ f t) y (ED1 θ f t) (ED2 θ f t)
  have e2 := bval_sub θ f t (ED1 θ f t) y (ED1 θ f t) (ED2 θ f t)
  rw [aval_ED_self hs.ne'] at e1
  rw [bval_ED_self] at e2
  constructor
  · nlinarith [mul_nonneg (sub_pos.mpr hy).le (cos_sub_nonneg_of_mem h0 h1 ht),
      mul_pos (sub_pos.mpr hg) hs]
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_pos_of_mem h0 h1 ht ht1)]

/-- A point directly below `E_B(t)` lies in the open wedge at `t` when `f(t) > τ`. -/
theorem inWedge_below_EB {t y : ℝ} (ht : t ∈ Icc 0 θ) (ht0 : 0 < t) (hg : tan (θ / 2) < f t)
    (hy : y < EB2 θ f t) : InWedge θ f t (EB1 θ f t) y := by
  have hs := sin_pos' h0 h1
  have e1 := aval_sub θ f t (EB1 θ f t) y (EB1 θ f t) (EB2 θ f t)
  have e2 := bval_sub θ f t (EB1 θ f t) y (EB1 θ f t) (EB2 θ f t)
  rw [aval_EB_self] at e1
  rw [bval_EB_self hs.ne'] at e2
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hy) (cos_sub_pos_of_mem h0 h1 ht ht0)]
  · nlinarith [mul_nonneg (sub_pos.mpr hy).le (cos_nonneg_of_mem' h0 h1 ht),
      mul_pos (sub_pos.mpr hg) hs]

/-- **A wall normal between the two wall normals separates the wedge from its apex**: for
`t ≤ t' ≤ θ`, `u_α(t')` is a positive combination of `u_α(t)` and `u_β(t)`, so every point
of the open wedge at `t` has smaller projection on `u_α(t')` than the apex `q(t)`. -/
theorem inWedge_sep {t t' x y : ℝ} (ht : t ∈ Icc 0 θ) (ht' : t' ∈ Icc t θ)
    (hw : InWedge θ f t x y) :
    (x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t') < 0 := by
  have hs := sin_pos' h0 h1
  obtain ⟨ha, hb⟩ := hw
  have e1 := aval_sub θ f t x y (Q1 θ f t) (Q2 θ f t)
  have e2 := bval_sub θ f t x y (Q1 θ f t) (Q2 θ f t)
  rw [aval_Q_self hs.ne'] at e1
  rw [bval_Q_self] at e2
  set A := (x - Q1 θ f t) * sin (θ - t) + (y - Q2 θ f t) * cos (θ - t)
  set B := -((x - Q1 θ f t) * sin t) + (y - Q2 θ f t) * cos t
  have hA : A < 0 := by linarith
  have hB : B < 0 := by linarith
  have key : sin θ * ((x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t')) =
      sin (θ - t' + t) * A + sin (t' - t) * B := by
    have i1 := trig_sep₁ θ (θ - t') (t' - t)
    have i2 := trig_sep₂ θ (θ - t') (t' - t)
    rw [show θ - (t' - t) = θ - t' + t by ring, show θ - t' + (t' - t) = θ - t by ring,
      show θ - (θ - t) = t by ring] at i1 i2
    simp only [A, B]
    linear_combination (-(x - Q1 θ f t)) * i1 - (y - Q2 θ f t) * i2
  have hl : 0 ≤ sin (θ - t' + t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht'.2, ht.1]) (by linarith [ht'.1, ht.2, pi_pos])
  rcases eq_or_lt_of_le ht'.1 with e | e
  · rw [← e]; exact hA
  · have hm : 0 < sin (t' - t) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht'.2, ht.1, pi_pos])
    have : sin θ * ((x - Q1 θ f t) * sin (θ - t') + (y - Q2 θ f t) * cos (θ - t')) < 0 := by
      rw [key]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hA.le, mul_neg_of_pos_of_neg hm hB]
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hs.le hc]

end Acute
end General

end RA

end FiveSofa

end AngledSofa
