import SofaProof.Acute.P723Geom
import SofaProof.Acute.Arms
import Sofa.NicheBound

/-!
# Proposition 7.2.3: the interval lengths through the arms (Lemma 7.2.1)

The three intervals of `P723Geom.lean` have endpoints written through support values. Here we
compare them with the arm lengths `g^±(t)` and the side length `σ = σ_K({α(t)})`, as in
Lemma 7.2.1 of the paper:

* `mu0_sub_muR_le`: the next inner `β`-wall protects at most
  `ℓ⁺ = (1 − cos δ + sin δ (τ − g⁺(t))) / sin(θ + δ)`;
* `mu0_sub_muL_le`: the preceding one protects at most
  `ℓ⁻ = (1 − cos δ + sin δ (g⁻(t) − τ)) / sin(θ − δ)`;
* `muSB_sub_muSA_le`: the two neighboring inner `α`-walls leave an interval of length at most
  `2 tan(δ/2) − σ`.

Here `τ = tan(θ/2)`. The paper obtains equalities from the polygon structure (each neighboring
outer line passes through an endpoint of the present face); only the inequalities are needed,
and they hold for every compact convex body: the endpoints `c^±_β(t)`, `c^±_α(t)` of the faces
lie in `K`, hence below the neighboring supporting lines (sofa-formal's `edgeMax_le`,
`le_edgeMin`).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa
open scoped RealInnerProductSpace

namespace P723

variable {θ : ℝ} {K : Set ℝ²} {t δ : ℝ}

/-- `μ₀ cos θ − (h(α(t)) − 1) sin θ = τ + y_K(t) · v_β(t)` (the tangential coordinate of the
inner corner along `v_β`, Lemma 2.4.2). -/
theorem mu0_identity (hθ : 0 < sin θ) (h : ℝ → ℝ) :
    mu0 θ h t * cos θ - (h (al θ t) - 1) * sin θ =
      (1 - cos θ) / sin θ + (h (be t) * cos θ - h (al θ t)) / sin θ := by
  rw [mu0]
  have := hθ.ne'
  field_simp
  linear_combination (-(h (al θ t) - 1)) * sin_sq_add_cos_sq θ

theorem mu0_mul (hθ : 0 < sin θ) (h : ℝ → ℝ) :
    mu0 θ h t * sin θ = h (be t) - 1 - (h (al θ t) - 1) * cos θ := by
  rw [mu0]; field_simp

theorem armGp_eq' (hθ : 0 < sin θ) (K : Set ℝ²) (t : ℝ) :
    armGp θ K t = edgeMax K (be t) -
      (supportFn K (be t) * cos θ - supportFn K (al θ t)) / sin θ := by
  rw [armGp_eq, inner_outerC_v_be hθ.ne']

theorem armGm_eq' (hθ : 0 < sin θ) (K : Set ℝ²) (t : ℝ) :
    armGm θ K t = edgeMin K (be t) -
      (supportFn K (be t) * cos θ - supportFn K (al θ t)) / sin θ := by
  rw [armGm, inner_sub_left, inner_vtxM_v, inner_outerC_v_be hθ.ne']

theorem tan_half_eq' (hθ : 0 < sin θ) : tan (θ / 2) = (1 - cos θ) / sin θ :=
  tan_half_eq_of_sin_ne_zero hθ.ne'

section Arms

variable (hK : IsCompact K) (hne : K.Nonempty) (hθ : 0 < sin θ) (hsd : 0 < sin δ)
include hK hne hθ hsd

/-- **Lemma 7.2.1** for the next inner `β`-wall: `μ₀ − μ_R ≤ ℓ⁺`. -/
theorem mu0_sub_muR_le (hsp : 0 < sin (θ + δ)) :
    mu0 θ (supportFn K) t - muR θ (supportFn K) t δ ≤
      (1 - cos δ + sin δ * (tan (θ / 2) - armGp θ K t)) / sin (θ + δ) := by
  set h := supportFn K
  have hE := edgeMax_le hK hne (be t) δ hsd
  rw [← be_add, le_div_iff₀ hsd] at hE
  have e1 := mu0_mul (t := t) hθ h
  have e2 : muR θ h t δ * sin (θ + δ) = h (be (t + δ)) - 1 - (h (al θ t) - 1) * cos (θ + δ) := by
    rw [muR]; field_simp
  have e3 := mu0_identity (t := t) hθ h
  rw [le_div_iff₀ hsp, armGp_eq' hθ, tan_half_eq' hθ]
  rw [sin_add, cos_add] at e2
  rw [sin_add]
  have key : (mu0 θ h t - muR θ h t δ) * (sin θ * cos δ + cos θ * sin δ) =
      (h (be t) - 1) * cos δ + 1 - h (be (t + δ)) +
        sin δ * (mu0 θ h t * cos θ - (h (al θ t) - 1) * sin θ) := by
    linear_combination cos δ * e1 - e2
  rw [key, e3]
  nlinarith

/-- **Lemma 7.2.1** for the preceding inner `β`-wall: `μ₀ − μ_L ≤ ℓ⁻`. -/
theorem mu0_sub_muL_le (hsm : 0 < sin (θ - δ)) :
    mu0 θ (supportFn K) t - muL θ (supportFn K) t δ ≤
      (1 - cos δ + sin δ * (armGm θ K t - tan (θ / 2))) / sin (θ - δ) := by
  set h := supportFn K
  have hE := le_edgeMin hK hne (be t) δ hsd
  rw [show be t - δ = be (t - δ) by simp only [be]; ring, div_le_iff₀ hsd] at hE
  have e1 := mu0_mul (t := t) hθ h
  have e2 : muL θ h t δ * sin (θ - δ) = h (be (t - δ)) - 1 - (h (al θ t) - 1) * cos (θ - δ) := by
    rw [muL]; field_simp
  have e3 := mu0_identity (t := t) hθ h
  rw [le_div_iff₀ hsm, armGm_eq' hθ, tan_half_eq' hθ]
  rw [sin_sub, cos_sub] at e2
  rw [sin_sub]
  have key : (mu0 θ h t - muL θ h t δ) * (sin θ * cos δ - cos θ * sin δ) =
      (h (be t) - 1) * cos δ + 1 - h (be (t - δ)) -
        sin δ * (mu0 θ h t * cos θ - (h (al θ t) - 1) * sin θ) := by
    linear_combination cos δ * e1 - e2
  rw [key, e3]
  nlinarith

omit hθ in
/-- **Lemma 7.2.2**: the interval between the two neighboring inner `α`-walls has length at most
`2 tan(δ/2) − σ_K({α(t)})`. -/
theorem muSB_sub_muSA_le :
    muSB θ (supportFn K) t δ - muSA θ (supportFn K) t δ ≤
      2 * ((1 - cos δ) / sin δ) - edgeLength K (al θ t) := by
  set h := supportFn K
  have hE1 := edgeMax_le hK hne (al θ t) δ hsd
  have hE2 := le_edgeMin hK hne (al θ t) δ hsd
  rw [← al_add] at hE1
  rw [show al θ t - δ = al θ (t - δ) by simp only [al]; ring] at hE2
  rw [edgeLength, muSB, muSA]
  have : (h (al θ (t + δ)) - h (al θ t) * cos δ) / sin δ -
      (h (al θ t) * cos δ - h (al θ (t - δ))) / sin δ +
      (((h (al θ t) - 1) * cos δ - (h (al θ (t - δ)) - 1)) / sin δ -
        (h (al θ (t + δ)) - 1 - (h (al θ t) - 1) * cos δ) / sin δ) =
      2 * ((1 - cos δ) / sin δ) := by
    field_simp; ring
  linarith

end Arms

end P723

end AngledSofa.Acute
