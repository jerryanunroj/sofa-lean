import SofaProof.Acute.Setup

/-!
# Lemma 8.5.1: projection onto a moving wall

**Lemma 8.5.1 (Projection onto a moving wall).** Let `0 < θ < π` and `0 ≤ t ≤ a < b ≤ θ`. Let
`q` be continuous on `[a, b]` and differentiable on `(a, b)`. Suppose that on `(a, b)` the
velocity of `q` is a positive multiple of `G v_α + F v_β`, with `F, G > 0` and `F/G`
nondecreasing. The minimum of `q(x) · u_β(t)` on `[a, b]` occurs only at the ends.

Here `α(x) = π/2 − θ + x` and `β(x) = π/2 + x` (`Acute.al`, `Acute.be`), `u_φ = (cos φ, sin φ)`
and `v_φ = (−sin φ, cos φ)` (`Sofa.u`, `Sofa.v`). The hypotheses are taken exactly as printed:
`q : ℝ → ℝ²` is continuous on `[a, b]`; at every `x ∈ (a, b)` it has a derivative of the form
`μ (G(x) v_α(x) + F(x) v_β(x))` with `μ > 0`; `F, G > 0` on `(a, b)` and `F/G` is monotone
(nondecreasing) on `(a, b)`. No hypothesis is imposed on `F, G` outside `(a, b)`.

The conclusion is stated in two equivalent forms: every interior value is strictly larger than
the smaller endpoint value (`lemma851`), and every minimizer on `[a, b]` is an endpoint
(`lemma851_isMinOn`).

## Proof (as printed)

For `a < x < b` the derivative of `x ↦ q(x) · u_β(t)` is `μ (G sin(θ − x + t) − F sin(x − t))`.
Since `0 < x − t < π`, its sign is that of `sin(θ − x + t)/sin(x − t) − F/G = s cot(x − t) − c −
F/G`, which is strictly decreasing. So the projection increases and then decreases, and the only
possible interior turning point is a maximum.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- `v_α(x) · u_β(t) = sin(θ − (x − t))`. -/
theorem lemma851_inner_v_al (θ x t : ℝ) : ⟪v (al θ x), u (be t)⟫ = sin (θ - (x - t)) := by
  rw [inner_v_u_eq_sin]; congr 1; simp only [al, be]; ring

/-- `v_β(x) · u_β(t) = −sin(x − t)`. -/
theorem lemma851_inner_v_be (x t : ℝ) : ⟪v (be x), u (be t)⟫ = -sin (x - t) := by
  rw [inner_v_u_eq_sin, ← sin_neg]; congr 1; simp only [be]; ring

/-- The ratio `sin(θ − y)/sin y` is strictly decreasing on `(0, π)` (it equals `s cot y − c`). -/
theorem lemma851_ratio_lt {θ y₁ y₂ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) (h₁ : 0 < y₁) (h₁₂ : y₁ < y₂)
    (h₂ : y₂ < π) : sin (θ - y₂) / sin y₂ < sin (θ - y₁) / sin y₁ := by
  have s₁ : 0 < sin y₁ := sin_pos_of_pos_of_lt_pi h₁ (by linarith)
  have s₂ : 0 < sin y₂ := sin_pos_of_pos_of_lt_pi (by linarith) h₂
  have sθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ hθπ
  have s₂₁ : 0 < sin (y₂ - y₁) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_lt_div_iff₀ s₂ s₁]
  have e : sin (θ - y₁) * sin y₂ - sin (θ - y₂) * sin y₁ = sin θ * sin (y₂ - y₁) := by
    simp only [sin_sub]; ring
  nlinarith [mul_pos sθ s₂₁]

/-- **Lemma 8.5.1** (Projection onto a moving wall). Every interior value of
`x ↦ q(x) · u_β(t)` on `[a, b]` exceeds the smaller of the two endpoint values. -/
theorem lemma851 {θ t a b : ℝ} (hθ : 0 < θ) (hθπ : θ < π) (ht : 0 ≤ t) (hta : t ≤ a)
    (hab : a < b) (hbθ : b ≤ θ) {q : ℝ → ℝ²} {F G : ℝ → ℝ} (hq : ContinuousOn q (Icc a b))
    (hvel : ∀ x ∈ Ioo a b, ∃ μ : ℝ, 0 < μ ∧
      HasDerivAt q (μ • (G x • v (al θ x) + F x • v (be x))) x)
    (hF : ∀ x ∈ Ioo a b, 0 < F x) (hG : ∀ x ∈ Ioo a b, 0 < G x)
    (hFG : MonotoneOn (fun x => F x / G x) (Ioo a b)) :
    ∀ x ∈ Ioo a b, min ⟪q a, u (be t)⟫ ⟪q b, u (be t)⟫ < ⟪q x, u (be t)⟫ := by
  set w := u (be t)
  set h : ℝ → ℝ := fun x => ⟪q x, w⟫ with hh
  -- the sign function `g = sin(θ − (x − t))/sin(x − t) − F/G`
  set g : ℝ → ℝ := fun x => sin (θ - (x - t)) / sin (x - t) - F x / G x with hg
  have hpos : ∀ y ∈ Ioo a b, 0 < sin (y - t) := fun y hy =>
    sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  -- the derivative of the projection and its sign
  have hderiv : ∀ y ∈ Ioo a b, ∃ μ : ℝ, 0 < μ ∧
      HasDerivAt h (μ * (G y * sin (y - t)) * g y) y := by
    intro y hy
    obtain ⟨μ, hμ, hd⟩ := hvel y hy
    refine ⟨μ, hμ, ?_⟩
    have := hd.inner ℝ (hasDerivAt_const y w)
    simp only [inner_zero_right, zero_add] at this
    refine this.congr_deriv ?_
    rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left, lemma851_inner_v_al,
      lemma851_inner_v_be]
    simp only [hg, RCLike.conj_to_real]
    have := (hpos y hy).ne'
    have := (hG y hy).ne'
    field_simp
    ring
  have hcont : ContinuousOn h (Icc a b) := hq.inner continuousOn_const
  -- `g > 0` propagates to the left, `g ≤ 0` propagates (strictly) to the right
  have hleft : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, y ≤ x → 0 < g x → 0 < g y := by
    intro x hx y hy hyx hgx
    have h1 : sin (θ - (x - t)) / sin (x - t) ≤ sin (θ - (y - t)) / sin (y - t) := by
      rcases hyx.lt_or_eq with hlt | heq
      · exact (lemma851_ratio_lt hθ hθπ (by linarith [hy.1]) (by linarith)
          (by linarith [hx.2])).le
      · rw [heq]
    have h2 := hFG hy hx hyx
    simp only [hg] at hgx ⊢
    linarith
  have hright : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → g x ≤ 0 → g y < 0 := by
    intro x hx y hy hxy hgx
    have h1 := lemma851_ratio_lt hθ hθπ (by linarith [hx.1]) (by linarith : x - t < y - t)
      (by linarith [hy.2])
    have h2 := hFG hx hy hxy.le
    simp only [hg] at hgx ⊢
    linarith
  intro x hx
  by_cases hgx : 0 < g x
  · -- the projection increases strictly on `[a, x]`
    have hmono : StrictMonoOn h (Icc a x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a x)
        (hcont.mono (Icc_subset_Icc le_rfl hx.2.le)) fun y hy => ?_
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo a b := ⟨hy.1, hy.2.trans hx.2⟩
      obtain ⟨μ, hμ, hd⟩ := hderiv y hy'
      rw [hd.deriv]
      exact mul_pos (mul_pos hμ (mul_pos (hG y hy') (hpos y hy')))
        (hleft x hx y hy' hy.2.le hgx)
    have := hmono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
    exact min_lt_of_left_lt this
  · -- the projection decreases strictly on `[x, b]`
    push Not at hgx
    have hanti : StrictAntiOn h (Icc x b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x b)
        (hcont.mono (Icc_subset_Icc hx.1.le le_rfl)) fun y hy => ?_
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2⟩
      obtain ⟨μ, hμ, hd⟩ := hderiv y hy'
      rw [hd.deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hμ (mul_pos (hG y hy') (hpos y hy')))
        (hright x hx y hy' hy.1 hgx)
    have := hanti ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2
    exact min_lt_of_right_lt this

/-- **Lemma 8.5.1**, minimizer form: the minimum of `q(x) · u_β(t)` on `[a, b]` occurs only at the
ends. -/
theorem lemma851_isMinOn {θ t a b : ℝ} (hθ : 0 < θ) (hθπ : θ < π) (ht : 0 ≤ t) (hta : t ≤ a)
    (hab : a < b) (hbθ : b ≤ θ) {q : ℝ → ℝ²} {F G : ℝ → ℝ} (hq : ContinuousOn q (Icc a b))
    (hvel : ∀ x ∈ Ioo a b, ∃ μ : ℝ, 0 < μ ∧
      HasDerivAt q (μ • (G x • v (al θ x) + F x • v (be x))) x)
    (hF : ∀ x ∈ Ioo a b, 0 < F x) (hG : ∀ x ∈ Ioo a b, 0 < G x)
    (hFG : MonotoneOn (fun x => F x / G x) (Ioo a b)) {x : ℝ} (hx : x ∈ Icc a b)
    (hmin : IsMinOn (fun y => ⟪q y, u (be t)⟫) (Icc a b) x) : x = a ∨ x = b := by
  by_contra hne
  push Not at hne
  have hx' : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2 hne.2⟩
  have h := lemma851 hθ hθπ ht hta hab hbθ hq hvel hF hG hFG x hx'
  have ha := hmin (left_mem_Icc.2 hab.le)
  have hb := hmin (right_mem_Icc.2 hab.le)
  simp only [mem_ofPred_eq] at ha hb
  rcases min_choice ⟪q a, u (be t)⟫ ⟪q b, u (be t)⟫ with e | e <;> rw [e] at h <;> linarith

end AngledSofa.Paper
