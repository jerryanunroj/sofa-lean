import SofaProof.Paper.Ch14_R1431
import SofaProof.Paper.Ch14_T1413

/-!
# Remark 14.3.1: the teardrop as `θ → π`

Remark 14.3.1 (Shape) ends: "As `θ → π` the teardrop becomes a long, thin, pointed body of
length `≍ 1/γ`. Its back is the inner-corner path and its front tip has angle `2γ`." Here
`γ = π − θ`. The part at `θ = π/2` and the sinusoidal radii are in `Paper/Ch14_R1431.lean`.

This sentence is descriptive. We prove the following precise statements, which hold for every
`θ ∈ [π/2, π)` (the structure `Teardrop.Angle`), with explicit constants, and so in particular
as `θ → π`. The teardrop `T_θ` (`teardrop θ`) has its tip at the origin and lies to its left.

* **Pointed, tip angle `2γ`.** `mem_wedge`: every `z ∈ T_θ` satisfies
  `s z₁ ≤ c z₂` and `s z₁ ≤ −c z₂` (`s = sin θ`, `c = cos θ`), i.e. `T_θ` lies in the closed
  wedge with apex `0` bounded by the rays in the directions `(cos θ, sin θ)` and
  `(cos θ, −sin θ)`; equivalently `|z₂| ≤ tan γ · (−z₁)` for `θ > π/2`. `tangent_A`,
  `tangent_C`: these directions are the tangents at the tip of the arc `A` (`A'(0) = ϱ_A(0)
  (cos θ, sin θ)`) and of the arc `C` traversed backward from the tip (`C'(γ) = ϱ_A(0)
  (−cos θ, sin θ)`), with `ϱ_A(0) > 0`. `tip_angle`: the angle between the two rays is `2γ`.
* **Length `≍ 1/γ`, thin.** `extent_ge`, `inv_gamma_le`: `T_θ` contains the tip `0` and
  `q(0) = (−(2 − c)/(2s), 1/2)`, whose abscissae differ by `(2 − c)/(2s) ≥ 1/γ`.
  `extent_le`, `le_three_pi_div`: any two points of `T_θ` have abscissae differing by at most
  `(2 − c)/s ≤ 3π/(2γ)` (the leftmost point of `q` is at abscissa `≥ 2 q₀ₓ`, `two_q0x_le_qx`).
  Together: the horizontal extent of `T_θ` lies in `[1/γ, 3π/(2γ)]`, while `T_θ` lies in the
  strip `|y| ≤ 1/2` (`Teardrop.Angle.mem_strip`).
* **The back is the inner-corner path.** `back`: for each `z ∈ T_θ` there is `t ∈ [0, γ]` with
  `q₂(t) = z₂` and `q₁(t) ≤ z₁`, so every horizontal slice of `T_θ` begins on `q` (and `q ⊂ T_θ`
  by definition).
* **Area.** `(π − θ) T(θ) → T∞` (Theorem 14.1.3, `T1413.tendsto_gamma_mul_Tarea`), so the area
  is also `≍ 1/γ`; `tendsto_inv_gamma`: `1/γ → ∞`.

`remark1431_limit` collects these statements.

Departures: "`≍ 1/γ`" is read as two-sided bounds of the horizontal extent with the explicit
constants `1` and `3π/2`; "front tip has angle `2γ`" is read as the wedge containment together
with the two boundary tangents at the tip and the angle between them.
-/

noncomputable section

namespace AngledSofa.Paper.R1431B

open Real Set Filter Topology MeasureTheory Teardrop

variable {θ : ℝ}

theorem eta (z : ℝ²) : z = !₂[z 0, z 1] := by ext i; fin_cases i <;> simp

theorem mem_wedge (h : Angle θ) {z : ℝ²} (hz : z ∈ teardrop θ) :
    sin θ * z 0 ≤ cos θ * z 1 ∧ sin θ * z 0 ≤ -(cos θ * z 1) := by
  have h1 := (mem_fits.1 (h.teardrop_subset_fits h.zero_mem_Icc hz)).1
  have h2 := (mem_fits.1 (h.teardrop_subset_fits h.gamma_mem_Icc hz)).2.1
  have e1 := h.W1_A_self 0
  have e2 := h.W2_C_self (π - θ)
  rw [Ax_zero, Ay_zero] at e1
  rw [Cx_end, Cy_end] at e2
  unfold W1 at h1 e1
  unfold W2 at h2 e2
  rw [add_zero] at h1 e1
  rw [h.sin_gamma, h.cos_gamma] at h2 e2
  constructor <;> nlinarith

theorem abs_y_le (h : Angle θ) {z : ℝ²} (hz : z ∈ teardrop θ) :
    -cos θ * |z 1| ≤ -(sin θ * z 0) := by
  obtain ⟨a, b⟩ := mem_wedge h hz
  rcases abs_cases (z 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

theorem x_nonpos (h : Angle θ) {z : ℝ²} (hz : z ∈ teardrop θ) : z 0 ≤ 0 := by
  obtain ⟨a, b⟩ := mem_wedge h hz
  have := h.sin_pos
  nlinarith

theorem Ax_nonpos (h : Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : Ax θ t ≤ 0 := by
  unfold Ax
  have hc : Continuous fun x => ρA θ x * cos (θ + x) := (continuous_ρA θ).mul (by fun_prop)
  have := intervalIntegral.integral_mono_on (μ := volume) ht.1 (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (g := fun _ => (0 : ℝ)) fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos (h.ρA_pos hx.1 (hx.2.trans ht.2)).le
      (h.cos_theta_add_nonpos ⟨hx.1, hx.2.trans ht.2⟩)
  simpa using this

theorem Cx_nonpos (h : Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : Cx θ t ≤ 0 := by
  unfold Cx
  rw [neg_nonpos]
  refine intervalIntegral.integral_nonneg ht.2 fun x hx => ?_
  exact mul_nonneg (h.ρC_pos (ht.1.trans hx.1) hx.2).le (h.cos_nonneg' ⟨ht.1.trans hx.1, hx.2⟩)

theorem two_q0x_le_qx (h : Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : 2 * q0x θ ≤ qx θ t := by
  have a := Ax_nonpos h ht
  have c := Cx_nonpos h ht
  have c0 := h.Cx_zero
  have := h.ρA_zero_pos
  have := h.sin_pos
  have : 0 ≤ sin θ * ρA θ 0 := by positivity
  unfold qx
  linarith

theorem x_ge (h : Angle θ) {z : ℝ²} (hz : z ∈ teardrop θ) : 2 * q0x θ ≤ z 0 := by
  have hz' : !₂[z 0, z 1] ∈ teardrop θ := by rwa [← eta z]
  have h1 := h.xL_le hz'
  obtain ⟨hu, -⟩ := h.uq_spec (h.mem_strip hz')
  have h2 := two_q0x_le_qx h hu
  rw [xL] at h1
  linarith


theorem q0_mem (h : Angle θ) : !₂[q0x θ, 1 / 2] ∈ teardrop θ := by
  have := h.q_mem_teardrop h.zero_mem_Icc
  rwa [qx_zero, qy_zero] at this

theorem extent_le (h : Angle θ) {z w : ℝ²} (hz : z ∈ teardrop θ) (hw : w ∈ teardrop θ) :
    w 0 - z 0 ≤ (2 - cos θ) / sin θ := by
  have a := x_ge h hz
  have b := x_nonpos h hw
  have e : 2 * q0x θ = -((2 - cos θ) / sin θ) := by
    unfold q0x; field_simp [h.sin_ne]
  linarith

theorem extent_ge (h : Angle θ) : ∃ z ∈ teardrop θ, ∃ w ∈ teardrop θ,
    w 0 - z 0 = (2 - cos θ) / (2 * sin θ) := by
  refine ⟨_, q0_mem h, 0, zero_mem_teardrop h.gamma_pos.le, ?_⟩
  simp only [q0x]
  simp
  ring

theorem inv_gamma_le (h : Angle θ) : 1 / (π - θ) ≤ (2 - cos θ) / (2 * sin θ) := by
  have hs := h.sin_pos
  have hγ := h.gamma_pos
  have h1 : sin θ ≤ π - θ := by rw [← h.sin_gamma]; exact sin_le hγ.le
  have hc := h.cos_nonpos
  rw [div_le_div_iff₀ hγ (by positivity)]
  nlinarith

theorem le_three_pi_div (h : Angle θ) : (2 - cos θ) / sin θ ≤ 3 * π / (2 * (π - θ)) := by
  have hs := h.sin_pos
  have hγ := h.gamma_pos
  have h1 : 2 / π * (π - θ) ≤ sin θ := by
    rw [← h.sin_gamma]; exact mul_le_sin hγ.le h.gamma_le
  have hc : -1 ≤ cos θ := neg_one_le_cos θ
  have hpi := pi_pos
  rw [div_le_div_iff₀ hs (by positivity)]
  have : 2 * (π - θ) ≤ π * sin θ := by
    have := mul_le_mul_of_nonneg_left h1 hpi.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hpi.ne'] at this
  nlinarith

theorem back (h : Angle θ) {z : ℝ²} (hz : z ∈ teardrop θ) :
    ∃ t ∈ Icc 0 (π - θ), qy θ t = z 1 ∧ qx θ t ≤ z 0 := by
  have hz' : !₂[z 0, z 1] ∈ teardrop θ := by rwa [← eta z]
  obtain ⟨hu, hq⟩ := h.uq_spec (h.mem_strip hz')
  exact ⟨_, hu, hq, h.xL_le hz'⟩

theorem hasDerivAt_pair {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (fun s => (!₂[x s, y s] : ℝ²)) (!₂[x', y']) t := by
  have := (hx.smul_const (!₂[1, 0] : ℝ²)).add (hy.smul_const (!₂[0, 1] : ℝ²))
  have hfun : (fun s => (!₂[x s, y s] : ℝ²)) =
      (fun s => x s • (!₂[1, 0] : ℝ²)) + fun s => y s • (!₂[0, 1] : ℝ²) := by
    funext s; ext i; fin_cases i <;> simp
  have hval : (!₂[x', y'] : ℝ²) = x' • (!₂[1, 0] : ℝ²) + y' • (!₂[0, 1] : ℝ²) := by
    ext i; fin_cases i <;> simp
  rw [hfun, hval]; exact this

theorem tangent_A (θ : ℝ) : HasDerivAt (A θ) (ρA θ 0 • !₂[cos θ, sin θ]) 0 := by
  have e : A θ = fun t => !₂[Ax θ t, Ay θ t] := funext (A_eq θ)
  have v : ρA θ 0 • (!₂[cos θ, sin θ] : ℝ²) = !₂[ρA θ 0 * cos (θ + 0), ρA θ 0 * sin (θ + 0)] := by
    ext i; fin_cases i <;> simp
  rw [e, v]
  exact hasDerivAt_pair (hasDerivAt_Ax θ 0) (hasDerivAt_Ay θ 0)

theorem tangent_C (h : Angle θ) : HasDerivAt (C θ) (ρA θ 0 • !₂[-cos θ, sin θ]) (π - θ) := by
  have e : C θ = fun t => !₂[Cx θ t, Cy θ t] := funext (C_eq θ)
  have v : ρA θ 0 • (!₂[-cos θ, sin θ] : ℝ²) =
      !₂[ρC θ (π - θ) * cos (π - θ), ρC θ (π - θ) * sin (π - θ)] := by
    rw [ρC_end, h.cos_gamma, h.sin_gamma]
    ext i; fin_cases i <;> simp
  rw [e, v]
  exact hasDerivAt_pair (hasDerivAt_Cx θ _) (hasDerivAt_Cy θ _)

theorem tip_angle (h : Angle θ) :
    InnerProductGeometry.angle (!₂[cos θ, sin θ] : ℝ²) (!₂[cos θ, -sin θ]) = 2 * (π - θ) := by
  have hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖(!₂[a, b] : ℝ²)‖ = 1 := fun a b hab => by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, hab]
  have hi : inner ℝ (!₂[cos θ, sin θ] : ℝ²) (!₂[cos θ, -sin θ]) = cos (2 * (π - θ)) := by
    simp [Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [show 2 * (π - θ) = 2 * π - 2 * θ by ring, cos_sub, cos_two_pi, sin_two_pi, cos_two_mul]
    linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ
  rw [InnerProductGeometry.angle, hi, hn _ _ (cos_sq_add_sin_sq θ),
    hn _ _ (by rw [neg_sq]; exact cos_sq_add_sin_sq θ), mul_one, div_one,
    arccos_cos (by linarith [h.gamma_pos]) (by linarith [h.gamma_le])]

theorem tendsto_inv_gamma : Tendsto (fun θ => 1 / (π - θ)) (𝓝[<] π) atTop := by
  have h : Tendsto (fun θ => π - θ) (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun θ => π - θ) (𝓝 π) (𝓝 (π - π)) :=
        (continuous_const.sub continuous_id).tendsto π
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < π)
      show 0 < π - θ
      linarith
  exact (tendsto_inv_nhdsGT_zero.comp h).congr fun θ => by simp [one_div]

/-- **Remark 14.3.1, the behavior as `θ → π`**, in precise form (see the module docstring). For
`π/2 ≤ θ < π`, with `γ = π − θ`:
1. (pointed, tip angle `2γ`) the teardrop lies in the wedge with apex at its tip `0` bounded by
   the rays in the directions `(cos θ, ± sin θ)`; these are the tangent directions at the tip of
   the arc `A` and of the reversed arc `C`, and the angle between them is `2γ`;
2. (length `≍ 1/γ`, thin) it contains two points whose abscissae differ by at least `1/γ`, any
   two of its points have abscissae differing by at most `3π/(2γ)`, and it lies in the strip
   `|y| ≤ 1/2`;
3. (the back is the inner-corner path) every horizontal slice starts on `q`: each point `z` has a
   point `q(t)` at the same height with `q₁(t) ≤ z₁`;
4. (area) `(π − θ) T(θ) → T∞` as `θ → π⁻` (Theorem 14.1.3), and `1/γ → ∞`. -/
theorem remark1431_limit :
    (∀ θ, Angle θ →
      (∀ z ∈ teardrop θ, sin θ * z 0 ≤ cos θ * z 1 ∧ sin θ * z 0 ≤ -(cos θ * z 1)) ∧
      HasDerivAt (A θ) (ρA θ 0 • !₂[cos θ, sin θ]) 0 ∧
      HasDerivAt (C θ) (ρA θ 0 • !₂[-cos θ, sin θ]) (π - θ) ∧ 0 < ρA θ 0 ∧
      InnerProductGeometry.angle (!₂[cos θ, sin θ] : ℝ²) (!₂[cos θ, -sin θ]) = 2 * (π - θ) ∧
      (∃ z ∈ teardrop θ, ∃ w ∈ teardrop θ, 1 / (π - θ) ≤ w 0 - z 0) ∧
      (∀ z ∈ teardrop θ, ∀ w ∈ teardrop θ, w 0 - z 0 ≤ 3 * π / (2 * (π - θ))) ∧
      (∀ z ∈ teardrop θ, |z 1| ≤ 1 / 2) ∧
      (∀ z ∈ teardrop θ, ∃ t ∈ Icc 0 (π - θ), qy θ t = z 1 ∧ qx θ t ≤ z 0)) ∧
    Tendsto (fun θ => (π - θ) * Tarea θ) (𝓝[<] π) (𝓝 T1413.Tinf) ∧
    Tendsto (fun θ => 1 / (π - θ)) (𝓝[<] π) atTop := by
  refine ⟨fun θ h => ⟨fun z hz => mem_wedge h hz, tangent_A θ, tangent_C h, h.ρA_zero_pos,
    tip_angle h, ?_, fun z hz w hw => (extent_le h hz hw).trans (le_three_pi_div h),
    fun z hz => ?_, fun z hz => back h hz⟩, T1413.tendsto_gamma_mul_Tarea, tendsto_inv_gamma⟩
  · obtain ⟨z, hz, w, hw, e⟩ := extent_ge h
    exact ⟨z, hz, w, hw, e ▸ inv_gamma_le h⟩
  · have hz' : !₂[z 0, z 1] ∈ teardrop θ := by rwa [← eta z]
    exact abs_le.2 (by have := h.mem_strip hz'; constructor <;> linarith [this.1, this.2])

end AngledSofa.Paper.R1431B
