import SofaProof.Paper.Ch13_L1324

/-!
# Lemma 13.2.5 (Wedge identities) for an arbitrary arm-length function

With `A_p(t) = (p - q(t)) · u_α(t)` and `B_p(t) = (p - q(t)) · u_β(t)`: since `w · u_α = w · u_β = 1`,
these are `aval + 1` and `bval + 1` in the frame of `FiveSofa/Frame.lean`.  For all
`t, x ∈ [0, θ]`,

* `B_{E_D(x)}(t) = ∫_t^x (1 - ρ_β(r)) sin (r - t) dr`,
  `B_{q(x)}(t) = B_{E_D(x)}(t) + s G(x) sin (x - t)`,
* `A_{E_B(x)}(t) = ∫_x^t (1 - ρ_α(r)) sin (t - r) dr`,
  `A_{q(x)}(t) = A_{E_B(x)}(t) + s F(x) sin (t - x)`.

The arm length `f` is continuous, with a derivative `f'` off a countable set of breaks in
`(0, θ)`, and `f'` is integrable on `[0, θ]`.  This covers the continuous, piecewise
real-analytic arm lengths of Definition 13.2.3.  The radii are
`ρ_α = -f' + (g + c f)/s` and `ρ_β = g' + (f + c g)/s`, with `g' = -f'(θ - ·)`.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set MeasureTheory FiveSofa

variable {θ : ℝ} {f f' : ℝ → ℝ}

/-- The radius `ρ_α = -f' + (g + c f)/s`. -/
def rhoAlpha (θ : ℝ) (f f' : ℝ → ℝ) (r : ℝ) : ℝ := -f' r + (f (θ - r) + cos θ * f r) / sin θ

/-- The radius `ρ_β = g' + (f + c g)/s`, `g' = -f'(θ - ·)`. -/
def rhoBeta (θ : ℝ) (f f' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -f' (θ - r) + (f r + cos θ * f (θ - r)) / sin θ

theorem rhoBeta_eq_rhoAlpha (θ : ℝ) (f f' : ℝ → ℝ) (r : ℝ) :
    rhoBeta θ f f' r = rhoAlpha θ f f' (θ - r) := by
  simp [rhoBeta, rhoAlpha, sub_sub_cancel]

variable (hθ : 0 < θ) (hs : sin θ ≠ 0) (hf : Continuous f) {S : Set ℝ} (hS : S.Countable)
  (hd : ∀ r ∈ Ioo 0 θ \ S, HasDerivAt f (f' r) r) (hi : IntervalIntegrable f' volume 0 θ)
include hθ hs hf hS hd hi

omit hθ hs hf hd hi in
/-- The breaks of `f` together with their mirror images. -/
theorem countable_breaks : (S ∪ (fun r => θ - r) '' S).Countable := hS.union (hS.image _)

omit hθ hs hf hS hi in
/-- Off the breaks and their mirror images, both `f` and `g = f(θ - ·)` are differentiable. -/
theorem hasDerivAt_pair {r : ℝ} (hr : r ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S)) :
    HasDerivAt f (f' r) r ∧ HasDerivAt (fun t => f (θ - t)) (-f' (θ - r)) r := by
  obtain ⟨hr, hn⟩ := hr
  refine ⟨hd r ⟨hr, fun h => hn (Or.inl h)⟩, ?_⟩
  have h1 : θ - r ∈ Ioo 0 θ \ S :=
    ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, fun h => hn (Or.inr ⟨θ - r, h, by ring⟩)⟩
  exact (hd _ h1).comp_const_sub θ r

omit hθ hs hf hS hd in
theorem intervalIntegrable_f'_sub : IntervalIntegrable (fun r => f' (θ - r)) volume 0 θ := by
  have := hi.comp_sub_left θ
  simp only [sub_zero, sub_self] at this
  exact this.symm

omit hs hf hS hd hi in
theorem intervalIntegrable_sub {t x : ℝ} (ht : t ∈ Icc 0 θ) (hx : x ∈ Icc 0 θ) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 θ) : IntervalIntegrable k volume t x :=
  hk.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hθ.le]; exact ht)
    (by rw [uIcc_of_le hθ.le]; exact hx))

/-- **Lemma 13.2.5**, first identity: `B_{E_D(x)}(t) = ∫_t^x (1 - ρ_β(r)) sin (r - t) dr`. -/
theorem lemma_13_2_5_BED {t x : ℝ} (ht : t ∈ Icc 0 θ) (hx : x ∈ Icc 0 θ) :
    bval θ f t (ED1 θ f x) (ED2 θ f x) + 1 =
      ∫ r in t..x, (1 - rhoBeta θ f f' r) * sin (r - t) := by
  set φ : ℝ → ℝ := fun r => -(ED1 θ f r * sin t) + ED2 θ f r * cos t
  have hφc : Continuous φ := by
    have := continuous_ED1 (θ := θ) hf; have := continuous_ED2 (θ := θ) hf
    simp only [φ]; fun_prop
  have hint : IntervalIntegrable (fun r => (1 - rhoBeta θ f f' r) * sin (r - t)) volume t x := by
    have h0 : IntervalIntegrable (fun r => (1 - rhoBeta θ f f' r) * sin (r - t)) volume 0 θ := by
      have hg := intervalIntegrable_f'_sub hi
      have hc : Continuous fun r => (1 - (f r + cos θ * f (θ - r)) / sin θ) * sin (r - t) := by
        fun_prop
      have := (hc.intervalIntegrable 0 θ).add (hg.mul_continuousOn
        (g := fun r => sin (r - t)) (by fun_prop))
      refine this.congr fun r _ => ?_
      simp only [rhoBeta]; ring
    exact intervalIntegrable_sub hθ ht hx h0
  have hftc := integral_eq_of_hasDerivAt_off_countable φ
    (fun r => (1 - rhoBeta θ f f' r) * sin (r - t)) (countable_breaks (θ := θ) hS)
    hφc.continuousOn (fun r hr => ?_) hint
  · rw [hftc]
    have e1 := bval_ED_self θ f t
    simp only [φ, bval] at e1 ⊢
    linarith
  · have hr' : r ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S) := by
      refine ⟨⟨?_, ?_⟩, hr.2⟩
      · have := hr.1.1; have := min_le_left t x; have := min_le_right t x
        rcases le_total t x with h | h
        · rw [min_eq_left h] at *; linarith [ht.1]
        · rw [min_eq_right h] at *; linarith [hx.1]
      · have := hr.1.2
        rcases le_total t x with h | h
        · rw [max_eq_right h] at this; linarith [hx.2]
        · rw [max_eq_left h] at this; linarith [ht.2]
    obtain ⟨hfa, hgb⟩ := hasDerivAt_pair hd hr'
    obtain ⟨-, -, h1, h2⟩ := (lemma_13_2_4_c hs hf).2.2 hfa hgb
    have := (h1.mul_const (sin t)).neg.add (h2.mul_const (cos t))
    refine this.congr_deriv ?_
    simp only [rhoBeta, sin_sub]; ring

omit hθ hS hd hi in
/-- **Lemma 13.2.5**, second identity: `B_{q(x)}(t) = B_{E_D(x)}(t) + s G(x) sin (x - t)`. -/
theorem lemma_13_2_5_Bq (t x : ℝ) :
    bval θ f t (Q1 θ f x) (Q2 θ f x) + 1 =
      (bval θ f t (ED1 θ f x) (ED2 θ f x) + 1) + sin θ * Ga θ f x * sin (x - t) := by
  obtain ⟨e1, e2⟩ := (lemma_13_2_4_c hs hf).2.1 x
  rw [bval_sub θ f t (Q1 θ f x) (Q2 θ f x) (ED1 θ f x) (ED2 θ f x), e1, e2, sin_sub]
  ring

/-- **Lemma 13.2.5**, third identity: `A_{E_B(x)}(t) = ∫_x^t (1 - ρ_α(r)) sin (t - r) dr`. -/
theorem lemma_13_2_5_AEB {t x : ℝ} (ht : t ∈ Icc 0 θ) (hx : x ∈ Icc 0 θ) :
    aval θ f t (EB1 θ f x) (EB2 θ f x) + 1 =
      ∫ r in x..t, (1 - rhoAlpha θ f f' r) * sin (t - r) := by
  set φ : ℝ → ℝ := fun r => EB1 θ f r * sin (θ - t) + EB2 θ f r * cos (θ - t)
  have hφc : Continuous φ := by
    have := continuous_EB1 (θ := θ) hf; have := continuous_EB2 (θ := θ) hf
    simp only [φ]; fun_prop
  have hint : IntervalIntegrable (fun r => (1 - rhoAlpha θ f f' r) * sin (t - r)) volume x t := by
    have h0 : IntervalIntegrable (fun r => (1 - rhoAlpha θ f f' r) * sin (t - r)) volume 0 θ := by
      have hc : Continuous fun r => (1 - (f (θ - r) + cos θ * f r) / sin θ) * sin (t - r) := by
        fun_prop
      have := (hc.intervalIntegrable 0 θ).add (hi.mul_continuousOn
        (g := fun r => sin (t - r)) (by fun_prop))
      refine this.congr fun r _ => ?_
      simp only [rhoAlpha]; ring
    exact intervalIntegrable_sub hθ hx ht h0
  have hftc := integral_eq_of_hasDerivAt_off_countable φ
    (fun r => -((1 - rhoAlpha θ f f' r) * sin (t - r))) (countable_breaks (θ := θ) hS)
    hφc.continuousOn (fun r hr => ?_) hint.neg
  · rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg] at hftc
    rw [hftc]
    have e1 := aval_EB_self θ f t
    simp only [φ, aval] at e1 ⊢
    linarith
  · have hr' : r ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S) := by
      refine ⟨⟨?_, ?_⟩, hr.2⟩
      · have := hr.1.1
        rcases le_total x t with h | h
        · rw [min_eq_left h] at this; linarith [hx.1]
        · rw [min_eq_right h] at this; linarith [ht.1]
      · have := hr.1.2
        rcases le_total x t with h | h
        · rw [max_eq_right h] at this; linarith [ht.2]
        · rw [max_eq_left h] at this; linarith [hx.2]
    obtain ⟨hfa, hgb⟩ := hasDerivAt_pair hd hr'
    obtain ⟨h1, h2, -, -⟩ := (lemma_13_2_4_c hs hf).2.2 hfa hgb
    have := (h1.mul_const (sin (θ - t))).add (h2.mul_const (cos (θ - t)))
    refine this.congr_deriv ?_
    have e : sin (t - r) = -(cos (r - θ) * sin (θ - t) + sin (r - θ) * cos (θ - t)) := by
      have h1 : sin (t - r) = -sin ((θ - t) + (r - θ)) := by rw [← sin_neg]; ring_nf
      rw [h1, sin_add]; ring
    rw [e]
    simp only [rhoAlpha]; ring

omit hθ hS hd hi in
/-- **Lemma 13.2.5**, fourth identity: `A_{q(x)}(t) = A_{E_B(x)}(t) + s F(x) sin (t - x)`. -/
theorem lemma_13_2_5_Aq (t x : ℝ) :
    aval θ f t (Q1 θ f x) (Q2 θ f x) + 1 =
      (aval θ f t (EB1 θ f x) (EB2 θ f x) + 1) + sin θ * Fa θ f x * sin (t - x) := by
  obtain ⟨e1, e2⟩ := (lemma_13_2_4_c hs hf).1 x
  rw [show sin (t - x) = sin ((θ - x) - (θ - t)) by ring_nf, sin_sub (θ - x) (θ - t)]
  simp only [aval, e1, e2]
  ring

end Ch13

end AngledSofa
