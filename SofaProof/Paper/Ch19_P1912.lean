import SofaProof.Obtuse.PatternI.S1959Walls
import SofaProof.Acute.SupportArea

/-!
# Proposition 19.1.2: the top line

For a cap `K` and `0 < t < θ`, let `R_y(t)`, `L_y(t)` be the abscissae where the two inner walls
at time `t` meet the line of height `y` (`abscR`, `abscL`). The inner `α`-wall is the line
`z · u_α(t) = a(t) − 1` and the inner `β`-wall is `z · u_β(t) = b(t) − 1`, where
`a = h_K ∘ α`, `b = h_K ∘ β`. Hence
`R_y = (a − 1 − y cos T)/sin T` and `L_y = (y cos t − b + 1)/sin t`, with `T = θ − t`
(`abscR_spec`, `abscL_spec`). Proposition 19.1.2 states:

* `R_y` and `L_y` are locally absolutely continuous (`abscR_absolutelyContinuous`,
  `abscL_absolutelyContinuous`).
* With contact heights `h_α, h_β ∈ [0, 1]`:
  `R_y' = (h_α − cos T − y)/sin² T`, `L_y' = (h_β − cos t − y)/sin² t` and
  `R_y − L_y = s(q₂ − y)/(sin t sin T)` (`abscR_sub_abscL`).
* The derivative formulas hold wherever the respective support is differentiable
  (`prop1912_derivR`, `prop1912_derivL`), in particular almost everywhere (`prop1912_ae`). The
  contact height `h_α = a' sin T + a cos T` is the height of every contact point of the
  `α`-wall. We also prove the one-sided formulas at every `t`, with the end vertices of the
  edge as contact points (`prop1912_oneSided`).
* If `π/2 < θ < π − arcsin((√5 − 1)/2)`, then `(R₁ − L₁)' ≥ s/c² − 1 > 0` almost everywhere on
  `(0, θ − π/2]`. Hence `q₂(θ − π/2) ≤ 1` implies `q₂ < 1` on `(0, θ − π/2)`, and
  `q₂(π/2) ≤ 1` implies `q₂ < 1` on `(π/2, θ)` (`prop1912_top`).

Here `q₂(t) = cornerH θ K t` is the height of the inner corner `innerC θ K t`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P1912

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- `R_y(t)`: the abscissa where the inner `α`-wall at time `t` meets the height `y`. -/
def abscR (θ : ℝ) (K : Set ℝ²) (y t : ℝ) : ℝ :=
  (supportFn K (al θ t) - 1 - y * cos (θ - t)) / sin (θ - t)

/-- `L_y(t)`: the abscissa where the inner `β`-wall at time `t` meets the height `y`. -/
def abscL (K : Set ℝ²) (y t : ℝ) : ℝ := (y * cos t - supportFn K (be t) + 1) / sin t

/-! ## Coordinates -/

theorem inner_u_coords (p : ℝ²) (ψ : ℝ) : ⟪p, u ψ⟫ = p 0 * cos ψ + p 1 * sin ψ := by
  simp [u, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem inner_v_coords (p : ℝ²) (ψ : ℝ) : ⟪p, v ψ⟫ = -(p 0 * sin ψ) + p 1 * cos ψ := by
  simp [v, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem cos_al' (θ t : ℝ) : cos (al θ t) = sin (θ - t) := by
  unfold al; rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub]

theorem sin_al' (θ t : ℝ) : sin (al θ t) = cos (θ - t) := by
  unfold al; rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]

theorem cos_be' (t : ℝ) : cos (be t) = -sin t := by unfold be; rw [cos_add_pi_div_two]

theorem sin_be' (t : ℝ) : sin (be t) = cos t := by unfold be; rw [sin_add_pi_div_two]

theorem vtxM_height (K : Set ℝ²) (ψ : ℝ) :
    vtxM K ψ 1 = supportFn K ψ * sin ψ + edgeMin K ψ * cos ψ := by
  simp [vtxM, u, v]

theorem vtxP_height (K : Set ℝ²) (ψ : ℝ) :
    vtxP K ψ 1 = supportFn K ψ * sin ψ + edgeMax K ψ * cos ψ := by
  simp [vtxP, u, v]

theorem inner_vtxM_u' (K : Set ℝ²) (ψ : ℝ) : ⟪vtxM K ψ, u ψ⟫ = supportFn K ψ := by
  rw [inner_u_coords]
  simp only [vtxM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination supportFn K ψ * sin_sq_add_cos_sq ψ

/-- The height of a point of a cap lies in `[0, 1]`. -/
theorem height_mem (hK : IsCapI θ K) {z : ℝ²} (hz : z ∈ K) : 0 ≤ z 1 ∧ z 1 ≤ 1 :=
  hK.subset hz

/-! ## The two walls at the height `y` -/

/-- `R_y(t)` is the abscissa where the inner `α`-wall `z · u_α = a − 1` meets the height `y`. -/
theorem abscR_spec {t : ℝ} (hT : sin (θ - t) ≠ 0) (x y : ℝ) :
    ⟪(!₂[x, y] : ℝ²), u (al θ t)⟫ = supportFn K (al θ t) - 1 ↔ x = abscR θ K y t := by
  rw [inner_u_coords, cos_al', sin_al', abscR, eq_div_iff hT]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-- `L_y(t)` is the abscissa where the inner `β`-wall `z · u_β = b − 1` meets the height `y`. -/
theorem abscL_spec {t : ℝ} (ht : sin t ≠ 0) (x y : ℝ) :
    ⟪(!₂[x, y] : ℝ²), u (be t)⟫ = supportFn K (be t) - 1 ↔ x = abscL K y t := by
  rw [inner_u_coords, cos_be', sin_be', abscL, eq_div_iff ht]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-! ## Derivatives -/

/-- The quotient rule for `R_y`, for any one-sided or two-sided derivative `a'` of `a`. -/
theorem hasDerivWithinAt_abscR {s : Set ℝ} {t a' : ℝ}
    (hA : HasDerivWithinAt (fun t => supportFn K (al θ t)) a' s t) (hT : sin (θ - t) ≠ 0)
    (y : ℝ) :
    HasDerivWithinAt (abscR θ K y)
      ((a' * sin (θ - t) + supportFn K (al θ t) * cos (θ - t) - cos (θ - t) - y) /
        sin (θ - t) ^ 2) s t := by
  have hc : HasDerivAt (fun t => cos (θ - t)) (sin (θ - t)) t :=
    ((hasDerivAt_cos (θ - t)).comp t ((hasDerivAt_id' t).const_sub θ)).congr_deriv (by ring)
  have hsn : HasDerivAt (fun t => sin (θ - t)) (-cos (θ - t)) t :=
    ((hasDerivAt_sin (θ - t)).comp t ((hasDerivAt_id' t).const_sub θ)).congr_deriv (by ring)
  have hN := (hA.sub_const 1).sub (hc.hasDerivWithinAt.const_mul y)
  have := hN.div hsn.hasDerivWithinAt hT
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_left_inj' (pow_ne_zero 2 hT)]
  linear_combination (-y) * sin_sq_add_cos_sq (θ - t)

/-- The quotient rule for `L_y`. -/
theorem hasDerivWithinAt_abscL {s : Set ℝ} {t b' : ℝ}
    (hB : HasDerivWithinAt (fun t => supportFn K (be t)) b' s t) (ht : sin t ≠ 0) (y : ℝ) :
    HasDerivWithinAt (abscL K y)
      ((supportFn K (be t) * cos t - b' * sin t - cos t - y) / sin t ^ 2) s t := by
  have hN := (((hasDerivAt_cos t).hasDerivWithinAt.const_mul y).sub hB).add_const 1
  have := hN.div (hasDerivAt_sin t).hasDerivWithinAt ht
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_left_inj' (pow_ne_zero 2 ht)]
  linear_combination (-y) * sin_sq_add_cos_sq t

theorem hasDerivAt_al (θ t : ℝ) : HasDerivAt (al θ) 1 t := by
  exact (hasDerivAt_id' t).add_const (π / 2 - θ)

theorem hasDerivAt_be (t : ℝ) : HasDerivAt be 1 t := by
  exact (hasDerivAt_id' t).add_const (π / 2)

theorem hasDerivWithinAt_a_Iio (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    HasDerivWithinAt (fun t => supportFn K (al θ t)) (edgeMin K (al θ t)) (Iio t) t := by
  have : HasDerivWithinAt (fun t => supportFn K (al θ t)) (edgeMin K (al θ t) * 1) (Iio t) t :=
    (hasDerivWithinAt_supportFn_Iio hK hne (al θ t)).comp t
      (hasDerivAt_al θ t).hasDerivWithinAt
      (fun w hw => by simp only [mem_Iio] at hw ⊢; unfold al; linarith)
  rwa [mul_one] at this

theorem hasDerivWithinAt_a_Ioi (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    HasDerivWithinAt (fun t => supportFn K (al θ t)) (edgeMax K (al θ t)) (Ioi t) t := by
  have : HasDerivWithinAt (fun t => supportFn K (al θ t)) (edgeMax K (al θ t) * 1) (Ioi t) t :=
    (hasDerivWithinAt_supportFn_Ioi hK hne (al θ t)).comp t
      (hasDerivAt_al θ t).hasDerivWithinAt
      (fun w hw => by simp only [mem_Ioi] at hw ⊢; unfold al; linarith)
  rwa [mul_one] at this

theorem hasDerivWithinAt_b_Iio (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    HasDerivWithinAt (fun t => supportFn K (be t)) (edgeMin K (be t)) (Iio t) t := by
  have : HasDerivWithinAt (fun t => supportFn K (be t)) (edgeMin K (be t) * 1) (Iio t) t :=
    (hasDerivWithinAt_supportFn_Iio hK hne (be t)).comp t
      (hasDerivAt_be t).hasDerivWithinAt
      (fun w hw => by simp only [mem_Iio] at hw ⊢; unfold be; linarith)
  rwa [mul_one] at this

theorem hasDerivWithinAt_b_Ioi (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    HasDerivWithinAt (fun t => supportFn K (be t)) (edgeMax K (be t)) (Ioi t) t := by
  have : HasDerivWithinAt (fun t => supportFn K (be t)) (edgeMax K (be t) * 1) (Ioi t) t :=
    (hasDerivWithinAt_supportFn_Ioi hK hne (be t)).comp t
      (hasDerivAt_be t).hasDerivWithinAt
      (fun w hw => by simp only [mem_Ioi] at hw ⊢; unfold be; linarith)
  rwa [mul_one] at this

/-- **Proposition 19.1.2**, the one-sided derivative formulas at every `t ∈ (0, θ)`. The
contact heights are the heights of the end vertices `v^∓` of the supporting edges, so they
lie in `[0, 1]`. -/
theorem prop1912_oneSided (hK : IsCapI θ K) {t : ℝ} (h0 : 0 < t) (h1 : t < θ) (hθ : θ < π)
    (y : ℝ) :
    HasDerivWithinAt (abscR θ K y)
        ((vtxM K (al θ t) 1 - cos (θ - t) - y) / sin (θ - t) ^ 2) (Iio t) t ∧
      HasDerivWithinAt (abscR θ K y)
        ((vtxP K (al θ t) 1 - cos (θ - t) - y) / sin (θ - t) ^ 2) (Ioi t) t ∧
      HasDerivWithinAt (abscL K y) ((vtxM K (be t) 1 - cos t - y) / sin t ^ 2) (Iio t) t ∧
      HasDerivWithinAt (abscL K y) ((vtxP K (be t) 1 - cos t - y) / sin t ^ 2) (Ioi t) t ∧
      vtxM K (al θ t) 1 ∈ Icc 0 1 ∧ vtxP K (al θ t) 1 ∈ Icc 0 1 ∧
      vtxM K (be t) 1 ∈ Icc 0 1 ∧ vtxP K (be t) 1 ∈ Icc 0 1 := by
  have hc := hK.isCompact
  have hne := hK.nonempty
  have hT : sin (θ - t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have ht : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  refine ⟨?_, ?_, ?_, ?_, height_mem hK (vtxM_mem hc hne _), height_mem hK (vtxP_mem hc hne _),
    height_mem hK (vtxM_mem hc hne _), height_mem hK (vtxP_mem hc hne _)⟩
  · have := hasDerivWithinAt_abscR (hasDerivWithinAt_a_Iio hc hne t) hT y
    rwa [vtxM_height, sin_al', cos_al', show edgeMin K (al θ t) * sin (θ - t) +
      supportFn K (al θ t) * cos (θ - t) = supportFn K (al θ t) * cos (θ - t) +
      edgeMin K (al θ t) * sin (θ - t) by ring] at *
  · have := hasDerivWithinAt_abscR (hasDerivWithinAt_a_Ioi hc hne t) hT y
    rwa [vtxP_height, sin_al', cos_al', show edgeMax K (al θ t) * sin (θ - t) +
      supportFn K (al θ t) * cos (θ - t) = supportFn K (al θ t) * cos (θ - t) +
      edgeMax K (al θ t) * sin (θ - t) by ring] at *
  · have := hasDerivWithinAt_abscL (hasDerivWithinAt_b_Iio hc hne t) ht y
    rw [vtxM_height, sin_be', cos_be']
    convert this using 2; ring
  · have := hasDerivWithinAt_abscL (hasDerivWithinAt_b_Ioi hc hne t) ht y
    rw [vtxP_height, sin_be', cos_be']
    convert this using 2; ring

/-- The derivative of a support function at a direction where it is differentiable is
`z · v` for every contact point `z` (Fermat). -/
theorem deriv_eq_inner_v_of_contact (hK : IsCompact K) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f 1 t) (ha : HasDerivAt (fun t => supportFn K (f t)) f' t)
    {z : ℝ²} (hz : z ∈ K) (hcon : ⟪z, u (f t)⟫ = supportFn K (f t)) : ⟪z, v (f t)⟫ = f' := by
  have hg : HasDerivAt (fun s => ⟪z, u (f s)⟫ - supportFn K (f s)) (⟪z, v (f t)⟫ * 1 - f') t :=
    ((hasDerivAt_inner_u z (f t)).comp t hf).sub ha
  have hmax : IsLocalMax (fun s => ⟪z, u (f s)⟫ - supportFn K (f s)) t := by
    refine Filter.Eventually.of_forall fun s => ?_
    have := le_supportFn hK hz (f s)
    simp only [hcon, sub_self]
    linarith
  have := hmax.hasDerivAt_eq_zero hg
  linarith

/-- **Proposition 19.1.2**, the derivative of `R_y` wherever `a` is differentiable. The contact
height `h_α = a' sin T + a cos T` is the height of every contact point of the `α`-wall, and lies
in `[0, 1]`. -/
theorem prop1912_derivR (hK : IsCapI θ K) {t a' : ℝ} (h0 : 0 < t) (h1 : t < θ) (hθ : θ < π)
    (ha : HasDerivAt (fun t => supportFn K (al θ t)) a' t) (y : ℝ) :
    HasDerivAt (abscR θ K y)
        ((a' * sin (θ - t) + supportFn K (al θ t) * cos (θ - t) - cos (θ - t) - y) /
          sin (θ - t) ^ 2) t ∧
      (∀ z ∈ K, ⟪z, u (al θ t)⟫ = supportFn K (al θ t) →
        z 1 = a' * sin (θ - t) + supportFn K (al θ t) * cos (θ - t)) ∧
      a' * sin (θ - t) + supportFn K (al θ t) * cos (θ - t) ∈ Icc 0 1 := by
  have hT : sin (θ - t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcontact : ∀ z ∈ K, ⟪z, u (al θ t)⟫ = supportFn K (al θ t) →
      z 1 = a' * sin (θ - t) + supportFn K (al θ t) * cos (θ - t) := by
    intro z hz hcon
    have hv := deriv_eq_inner_v_of_contact hK.isCompact (hasDerivAt_al θ t) ha hz hcon
    rw [inner_v_coords, cos_al', sin_al'] at hv
    rw [inner_u_coords, cos_al', sin_al'] at hcon
    rw [← hv, ← hcon]
    linear_combination (-(z 1)) * sin_sq_add_cos_sq (θ - t)
  refine ⟨hasDerivWithinAt_univ.1 (hasDerivWithinAt_abscR ha.hasDerivWithinAt hT y), hcontact, ?_⟩
  rw [← hcontact _ (vtxM_mem hK.isCompact hK.nonempty _) (inner_vtxM_u' K _)]
  exact height_mem hK (vtxM_mem hK.isCompact hK.nonempty _)

/-- **Proposition 19.1.2**, the derivative of `L_y` wherever `b` is differentiable, with the
contact height `h_β = b cos t − b' sin t ∈ [0, 1]`. -/
theorem prop1912_derivL (hK : IsCapI θ K) {t b' : ℝ} (h0 : 0 < t) (h1 : t < θ) (hθ : θ < π)
    (hb : HasDerivAt (fun t => supportFn K (be t)) b' t) (y : ℝ) :
    HasDerivAt (abscL K y)
        ((supportFn K (be t) * cos t - b' * sin t - cos t - y) / sin t ^ 2) t ∧
      (∀ z ∈ K, ⟪z, u (be t)⟫ = supportFn K (be t) →
        z 1 = supportFn K (be t) * cos t - b' * sin t) ∧
      supportFn K (be t) * cos t - b' * sin t ∈ Icc 0 1 := by
  have ht : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  have hcontact : ∀ z ∈ K, ⟪z, u (be t)⟫ = supportFn K (be t) →
      z 1 = supportFn K (be t) * cos t - b' * sin t := by
    intro z hz hcon
    have hv := deriv_eq_inner_v_of_contact hK.isCompact (hasDerivAt_be t) hb hz hcon
    rw [inner_v_coords, cos_be', sin_be'] at hv
    rw [inner_u_coords, cos_be', sin_be'] at hcon
    rw [← hv, ← hcon]
    linear_combination (-(z 1)) * sin_sq_add_cos_sq t
  refine ⟨hasDerivWithinAt_univ.1 (hasDerivWithinAt_abscL hb.hasDerivWithinAt ht y), hcontact, ?_⟩
  rw [← hcontact _ (vtxM_mem hK.isCompact hK.nonempty _) (inner_vtxM_u' K _)]
  exact height_mem hK (vtxM_mem hK.isCompact hK.nonempty _)

/-- The support functions `a`, `b` are differentiable almost everywhere (they are Lipschitz). -/
theorem ae_differentiable_ab (hK : IsCompact K) (hne : K.Nonempty) :
    (∀ᵐ t ∂volume, DifferentiableAt ℝ (fun t => supportFn K (al θ t)) t) ∧
      ∀ᵐ t ∂volume, DifferentiableAt ℝ (fun t => supportFn K (be t)) t := by
  obtain ⟨L1, h1⟩ := lipschitzWith_supportFn_add hK hne (π / 2 - θ)
  obtain ⟨L2, h2⟩ := lipschitzWith_supportFn_add hK hne (π / 2)
  exact ⟨h1.ae_differentiableAt, h2.ae_differentiableAt⟩

/-- **Proposition 19.1.2**, "in particular almost everywhere": for almost every `t ∈ (0, θ)`
both derivative formulas hold, with contact heights in `[0, 1]`. -/
theorem prop1912_ae (hK : IsCapI θ K) (hθ : θ < π) (y : ℝ) :
    ∀ᵐ t ∂volume, t ∈ Ioo 0 θ →
      (∃ hα ∈ Icc (0 : ℝ) 1, HasDerivAt (abscR θ K y)
        ((hα - cos (θ - t) - y) / sin (θ - t) ^ 2) t) ∧
      (∃ hβ ∈ Icc (0 : ℝ) 1, HasDerivAt (abscL K y) ((hβ - cos t - y) / sin t ^ 2) t) := by
  obtain ⟨hA, hB⟩ := ae_differentiable_ab (θ := θ) hK.isCompact hK.nonempty
  filter_upwards [hA, hB] with t hta htb ht
  obtain ⟨R, -, hRm⟩ := prop1912_derivR hK ht.1 ht.2 hθ hta.hasDerivAt y
  obtain ⟨L, -, hLm⟩ := prop1912_derivL hK ht.1 ht.2 hθ htb.hasDerivAt y
  exact ⟨⟨_, hRm, R⟩, ⟨_, hLm, L⟩⟩

/-! ## Local absolute continuity -/

theorem continuous_a (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous fun t => supportFn K (al θ t) := by
  obtain ⟨L, h⟩ := lipschitzWith_supportFn_add hK hne (π / 2 - θ)
  exact h.continuous

theorem continuous_b (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous fun t => supportFn K (be t) := by
  obtain ⟨L, h⟩ := lipschitzWith_supportFn_add hK hne (π / 2)
  exact h.continuous

/-- **Proposition 19.1.2**: `R_y` is absolutely continuous on every compact subinterval of
`(0, θ)`. -/
theorem abscR_absolutelyContinuous (hK : IsCompact K) (hne : K.Nonempty) (y : ℝ) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Ioo 0 θ) (h2 : t₂ ∈ Ioo 0 θ) (hθ : θ < π) :
    AbsolutelyContinuousOnInterval (abscR θ K y) t₁ t₂ := by
  obtain ⟨L, hL⟩ := lipschitzWith_supportFn_add hK hne (π / 2 - θ)
  have hsub : uIcc t₁ t₂ ⊆ Ioo 0 θ := by
    intro x hx
    rcases le_total t₁ t₂ with h | h
    · rw [uIcc_of_le h] at hx; exact ⟨h1.1.trans_le hx.1, hx.2.trans_lt h2.2⟩
    · rw [uIcc_of_ge h] at hx; exact ⟨h2.1.trans_le hx.1, hx.2.trans_lt h1.2⟩
  have hA : AbsolutelyContinuousOnInterval (fun t => supportFn K (al θ t)) t₁ t₂ :=
    (hL.lipschitzOnWith (s := uIcc t₁ t₂)).absolutelyContinuousOnInterval
  have hC : AbsolutelyContinuousOnInterval (fun t => 1 + y * cos (θ - t)) t₁ t₂ :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hD : AbsolutelyContinuousOnInterval (fun t => 1 / sin (θ - t)) t₁ t₂ := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    refine ContDiffOn.div contDiffOn_const (by fun_prop) fun x hx => ?_
    have := hsub hx
    exact (sin_pos_of_pos_of_lt_pi (by linarith [this.2]) (by linarith [this.1])).ne'
  have e2 : abscR θ K y = ((fun t => supportFn K (al θ t)) - (fun t => 1 + y * cos (θ - t))) *
      (fun t => 1 / sin (θ - t)) := by
    funext t; simp only [abscR, Pi.mul_apply, Pi.sub_apply]; ring
  rw [e2]
  exact (hA.sub hC).mul hD

/-- **Proposition 19.1.2**: `L_y` is absolutely continuous on every compact subinterval of
`(0, θ)`. -/
theorem abscL_absolutelyContinuous (hK : IsCompact K) (hne : K.Nonempty) (y : ℝ) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Ioo 0 θ) (h2 : t₂ ∈ Ioo 0 θ) (hθ : θ < π) :
    AbsolutelyContinuousOnInterval (abscL K y) t₁ t₂ := by
  obtain ⟨L, hL⟩ := lipschitzWith_supportFn_add hK hne (π / 2)
  have hsub : uIcc t₁ t₂ ⊆ Ioo 0 θ := by
    intro x hx
    rcases le_total t₁ t₂ with h | h
    · rw [uIcc_of_le h] at hx; exact ⟨h1.1.trans_le hx.1, hx.2.trans_lt h2.2⟩
    · rw [uIcc_of_ge h] at hx; exact ⟨h2.1.trans_le hx.1, hx.2.trans_lt h1.2⟩
  have hB : AbsolutelyContinuousOnInterval (fun t => supportFn K (be t)) t₁ t₂ :=
    (hL.lipschitzOnWith (s := uIcc t₁ t₂)).absolutelyContinuousOnInterval
  have hC : AbsolutelyContinuousOnInterval (fun t => y * cos t + 1) t₁ t₂ :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hD : AbsolutelyContinuousOnInterval (fun t => 1 / sin t) t₁ t₂ := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    refine ContDiffOn.div contDiffOn_const (by fun_prop) fun x hx => ?_
    have := hsub hx
    exact (sin_pos_of_pos_of_lt_pi this.1 (by linarith [this.2])).ne'
  have e2 : abscL K y = ((fun t => y * cos t + 1) - (fun t => supportFn K (be t))) *
      (fun t => 1 / sin t) := by
    funext t; simp only [abscL, Pi.mul_apply, Pi.sub_apply]; ring
  rw [e2]
  exact (hC.sub hB).mul hD

/-! ## The gap between the walls -/

/-- **Proposition 19.1.2**: `R_y − L_y = s (q₂ − y)/(sin t sin T)`. -/
theorem abscR_sub_abscL (hθ0 : 0 < θ) (hθ : θ < π) {t : ℝ} (h0 : 0 < t) (h1 : t < θ)
    (y : ℝ) :
    abscR θ K y t - abscL K y t = sin θ * (cornerH θ K t - y) / (sin t * sin (θ - t)) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθ).ne'
  have hc1 : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθ
    rw [cos_pi] at this; linarith
  have hT : sin (θ - t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have ht : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  have hqa := inner_innerC_u_al hs hc1 K t
  have hqb := inner_innerC_u_be hs hc1 K t
  rw [inner_u_coords, cos_al', sin_al'] at hqa
  rw [inner_u_coords, cos_be', sin_be'] at hqb
  have hsin : sin θ = sin t * cos (θ - t) + cos t * sin (θ - t) := by
    rw [← sin_add]; ring_nf
  unfold abscR abscL cornerH
  rw [div_sub_div _ _ hT ht, div_eq_div_iff (mul_ne_zero hT ht) (mul_ne_zero ht hT)]
  set q := innerC θ K t
  linear_combination (sin t * sin (θ - t)) * (-(q 1 - y) * hsin - sin t * hqa - sin (θ - t) * hqb)

/-! ## The top line for obtuse angles -/

/-- For `π/2 < θ < π − arcsin((√5 − 1)/2)`: `s² + s > 1`, equivalently `s/c² − 1 > 0`. -/
theorem slope_pos (h0 : π / 2 < θ) (h1 : θ < π - arcsin ((√5 - 1) / 2)) :
    0 < sin θ / cos θ ^ 2 - 1 := by
  have h5 : (2 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5' : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h55 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set r := (√5 - 1) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hrr : r ^ 2 + r = 1 := by rw [hr]; nlinarith
  have hpi := pi_pos
  have harc : arcsin r < π - θ := by linarith
  have harc0 : -(π / 2) ≤ arcsin r := neg_pi_div_two_le_arcsin r
  have hsr : r < sin θ := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two harc0 (by linarith) harc
    rwa [sin_arcsin (by linarith) hr1.le, sin_pi_sub] at this
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hc2 : 0 < cos θ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc.ne))
  have hsc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [sub_pos, one_lt_div hc2, hsc]
  nlinarith

/-- `−1 ≤ (h − cos x − 1)/sin² x` when `h ≥ 0`, `cos x ≤ 0` and `sin x ≠ 0`. -/
theorem lowA {h x : ℝ} (hh : 0 ≤ h) (hc : cos x ≤ 0) (hs : sin x ≠ 0) :
    -1 ≤ (h - cos x - 1) / sin x ^ 2 := by
  have hs2 : 0 < sin x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  rw [le_div_iff₀ hs2]
  nlinarith [sin_sq_add_cos_sq x]

/-- `(h − cos x − 1)/sin² x ≤ −s/c²` when `h ≤ 1` and `0 < x ≤ θ − π/2`, `π/2 < θ < π`. -/
theorem upB {h x : ℝ} (hh : h ≤ 1) (h0 : π / 2 < θ) (hθ : θ < π) (hx0 : 0 < x)
    (hx1 : x ≤ θ - π / 2) : (h - cos x - 1) / sin x ^ 2 ≤ -(sin θ / cos θ ^ 2) := by
  have hpi := pi_pos
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcx : sin θ ≤ cos x := by
    have := cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) hx1
    rwa [cos_sub_pi_div_two] at this
  have hsx1 : sin x ≤ -cos θ := by
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx1
    rwa [sin_sub_pi_div_two] at this
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ
  have hc2 : 0 < cos θ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc.ne))
  have hsx2 : sin x ^ 2 ≤ cos θ ^ 2 := by nlinarith
  have hk : sin θ / cos θ ^ 2 * sin x ^ 2 ≤ cos x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc2]
    nlinarith [mul_le_mul hcx hsx2 (sq_nonneg (sin x)) (by linarith)]
  rw [div_le_iff₀ (pow_pos hsx 2)]
  linarith

/-- The pointwise bound behind `(R₁ − L₁)' ≥ s/c² − 1` on `(0, θ − π/2]`. -/
theorem gap_slope_lower {hα hβ t : ℝ} (hα0 : 0 ≤ hα) (hβ1 : hβ ≤ 1) (h0 : π / 2 < θ)
    (hθ : θ < π) (ht0 : 0 < t) (ht1 : t ≤ θ - π / 2) :
    sin θ / cos θ ^ 2 - 1 ≤
      (hα - cos (θ - t) - 1) / sin (θ - t) ^ 2 - (hβ - cos t - 1) / sin t ^ 2 := by
  have hpi := pi_pos
  have hA := lowA (x := θ - t) hα0
    (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hB := upB hβ1 h0 hθ ht0 ht1
  linarith

/-- The reflected bound `(R₁ − L₁)' ≤ 1 − s/c²` on `[π/2, θ)`. -/
theorem gap_slope_upper {hα hβ t : ℝ} (hα1 : hα ≤ 1) (hβ0 : 0 ≤ hβ) (h0 : π / 2 < θ)
    (hθ : θ < π) (ht0 : π / 2 ≤ t) (ht1 : t < θ) :
    (hα - cos (θ - t) - 1) / sin (θ - t) ^ 2 - (hβ - cos t - 1) / sin t ^ 2 ≤
      -(sin θ / cos θ ^ 2 - 1) := by
  have hpi := pi_pos
  have hA := upB (x := θ - t) hα1 h0 hθ (by linarith) (by linarith)
  have hB := lowA (x := t) hβ0 (cos_nonpos_of_pi_div_two_le_of_le ht0 (by linarith))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  linarith

theorem continuousOn_gap (hK : IsCompact K) (hne : K.Nonempty) (hθ : θ < π) (y : ℝ) :
    ContinuousOn (fun t => abscR θ K y t - abscL K y t) (Ioo 0 θ) := by
  have ha := continuous_a (θ := θ) hK hne
  have hb := continuous_b hK hne
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    exact (sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1])).ne'
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    exact (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])).ne'

/-- **Proposition 19.1.2**, the top line: for `π/2 < θ < π − arcsin((√5 − 1)/2)`,
`(R₁ − L₁)' ≥ s/c² − 1 > 0` at every `t ∈ (0, θ − π/2]` where both supports are
differentiable, hence almost everywhere there. Moreover `q₂(θ − π/2) ≤ 1` implies `q₂ < 1` on
`(0, θ − π/2)`, and `q₂(π/2) ≤ 1` implies `q₂ < 1` on `(π/2, θ)`. -/
theorem prop1912_top (hK : IsCapI θ K) (h0 : π / 2 < θ)
    (h1 : θ < π - arcsin ((√5 - 1) / 2)) :
    0 < sin θ / cos θ ^ 2 - 1 ∧
      (∀ t ∈ Ioc 0 (θ - π / 2), ∀ a' b' : ℝ,
        HasDerivAt (fun t => supportFn K (al θ t)) a' t →
        HasDerivAt (fun t => supportFn K (be t)) b' t →
        ∃ D, HasDerivAt (fun t => abscR θ K 1 t - abscL K 1 t) D t ∧
          sin θ / cos θ ^ 2 - 1 ≤ D) ∧
      (∀ᵐ t ∂volume, t ∈ Ioc 0 (θ - π / 2) →
        ∃ D, HasDerivAt (fun t => abscR θ K 1 t - abscL K 1 t) D t ∧
          sin θ / cos θ ^ 2 - 1 ≤ D) ∧
      (cornerH θ K (θ - π / 2) ≤ 1 → ∀ t ∈ Ioo 0 (θ - π / 2), cornerH θ K t < 1) ∧
      (cornerH θ K (π / 2) ≤ 1 → ∀ t ∈ Ioo (π / 2) θ, cornerH θ K t < 1) := by
  have hpi := pi_pos
  have harc : 0 ≤ arcsin ((√5 - 1) / 2) := by
    have h5 : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact arcsin_nonneg.2 (by linarith)
  have hθ : θ < π := by linarith
  have hm := slope_pos h0 h1
  set m := sin θ / cos θ ^ 2 - 1 with hmdef
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ
  have hcK := hK.isCompact
  have hne := hK.nonempty
  -- the derivative bound wherever both supports are differentiable
  have hpt : ∀ t ∈ Ioc 0 (θ - π / 2), ∀ a' b' : ℝ,
      HasDerivAt (fun t => supportFn K (al θ t)) a' t →
      HasDerivAt (fun t => supportFn K (be t)) b' t →
      ∃ D, HasDerivAt (fun t => abscR θ K 1 t - abscL K 1 t) D t ∧ m ≤ D := by
    intro t ht a' b' ha hb
    obtain ⟨hR, -, hRm⟩ := prop1912_derivR hK ht.1 (by linarith [ht.2]) hθ ha 1
    obtain ⟨hL, -, hLm⟩ := prop1912_derivL hK ht.1 (by linarith [ht.2]) hθ hb 1
    exact ⟨_, hR.sub hL, gap_slope_lower hRm.1 hLm.2 h0 hθ ht.1 ht.2⟩
  refine ⟨hm, hpt, ?_, ?_, ?_⟩
  · obtain ⟨hA, hB⟩ := ae_differentiable_ab (θ := θ) hcK hne
    filter_upwards [hA, hB] with t hta htb ht
    exact hpt t ht _ _ hta.hasDerivAt htb.hasDerivAt
  · -- monotonicity from the left derivatives
    intro hq t ht
    set t₀ := θ - π / 2
    have ht₀ : 0 < t₀ := by simp only [t₀]; linarith
    set g : ℝ → ℝ := fun x => (abscR θ K 1 x - abscL K 1 x) - m * x with hg
    have hgc : ContinuousOn g (Icc t t₀) := by
      refine ((continuousOn_gap hcK hne hθ 1).mono ?_).sub (by fun_prop)
      intro x hx; exact ⟨ht.1.trans_le hx.1, by simp only [t₀] at hx; linarith [hx.2]⟩
    have hgd : ∀ x ∈ Ioc t t₀, HasDerivWithinAt g
        ((vtxM K (al θ x) 1 - cos (θ - x) - 1) / sin (θ - x) ^ 2 -
          (vtxM K (be x) 1 - cos x - 1) / sin x ^ 2 - m) (Iio x) x := by
      intro x hx
      have hx0 : 0 < x := ht.1.trans hx.1
      obtain ⟨hR, -, hL, -, -, -, -, -⟩ := prop1912_oneSided hK hx0
        (by simp only [t₀] at hx; linarith [hx.2]) hθ 1
      exact (hR.sub hL).sub ((hasDerivAt_id' x).const_mul m).hasDerivWithinAt |>.congr_deriv
        (by ring)
    have hgp : ∀ x ∈ Ioc t t₀, 0 ≤
        (vtxM K (al θ x) 1 - cos (θ - x) - 1) / sin (θ - x) ^ 2 -
          (vtxM K (be x) 1 - cos x - 1) / sin x ^ 2 - m := by
      intro x hx
      have hx0 : 0 < x := ht.1.trans hx.1
      obtain ⟨-, -, -, -, hM1, -, hM2, -⟩ := prop1912_oneSided hK hx0
        (by simp only [t₀] at hx; linarith [hx.2]) hθ 1
      have := gap_slope_lower hM1.1 hM2.2 h0 hθ hx0 hx.2
      linarith
    have hle := le_of_hasDerivWithinAt_Iio_nonneg ht.2.le hgc hgd hgp
    simp only [hg] at hle
    have he₀ := abscR_sub_abscL (K := K) (t := t₀) (by linarith) hθ ht₀ (by simp only [t₀]; linarith) 1
    have he := abscR_sub_abscL (K := K) (by linarith) hθ ht.1 (by simp only [t₀] at ht; linarith [ht.2]) 1
    have hd₀ : 0 < sin t₀ * sin (θ - t₀) := mul_pos
      (sin_pos_of_pos_of_lt_pi ht₀ (by simp only [t₀]; linarith))
      (sin_pos_of_pos_of_lt_pi (by simp only [t₀]; linarith) (by simp only [t₀]; linarith))
    have hd : 0 < sin t * sin (θ - t) := mul_pos
      (sin_pos_of_pos_of_lt_pi ht.1 (by simp only [t₀] at ht; linarith [ht.2]))
      (sin_pos_of_pos_of_lt_pi (by simp only [t₀] at ht; linarith [ht.2]) (by linarith [ht.1]))
    have hn₀ : sin θ * (cornerH θ K t₀ - 1) / (sin t₀ * sin (θ - t₀)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 hq))
        hd₀.le
    have hlt : sin θ * (cornerH θ K t - 1) / (sin t * sin (θ - t)) < 0 := by
      rw [← he]; rw [he₀] at hle; nlinarith [mul_pos hm (sub_pos.2 ht.2)]
    by_contra hcon
    push Not at hcon
    have : 0 ≤ sin θ * (cornerH θ K t - 1) / (sin t * sin (θ - t)) :=
      div_nonneg (mul_nonneg hs.le (by linarith)) hd.le
    linarith
  · -- the reflected statement, from the right derivatives
    intro hq t ht
    set g : ℝ → ℝ := fun x => (abscR θ K 1 x - abscL K 1 x) + m * x with hg
    have hgc : ContinuousOn g (Icc (π / 2) t) := by
      refine ((continuousOn_gap hcK hne hθ 1).mono ?_).add (by fun_prop)
      intro x hx; exact ⟨by linarith [hx.1], hx.2.trans_lt ht.2⟩
    have hgd : ∀ x ∈ Ico (π / 2) t, HasDerivWithinAt g
        ((vtxP K (al θ x) 1 - cos (θ - x) - 1) / sin (θ - x) ^ 2 -
          (vtxP K (be x) 1 - cos x - 1) / sin x ^ 2 + m) (Ioi x) x := by
      intro x hx
      obtain ⟨-, hR, -, hL, -, -, -, -⟩ := prop1912_oneSided hK (by linarith [hx.1])
        (hx.2.trans ht.2) hθ 1
      exact (hR.sub hL).add ((hasDerivAt_id' x).const_mul m).hasDerivWithinAt |>.congr_deriv
        (by ring)
    have hgn : ∀ x ∈ Ico (π / 2) t,
        (vtxP K (al θ x) 1 - cos (θ - x) - 1) / sin (θ - x) ^ 2 -
          (vtxP K (be x) 1 - cos x - 1) / sin x ^ 2 + m ≤ 0 := by
      intro x hx
      obtain ⟨-, -, -, -, -, hP1, -, hP2⟩ := prop1912_oneSided hK (by linarith [hx.1])
        (hx.2.trans ht.2) hθ 1
      have := gap_slope_upper hP1.2 hP2.1 h0 hθ hx.1 (hx.2.trans ht.2)
      linarith
    have hle := le_of_hasDerivWithinAt_Ioi_nonpos ht.1.le hgc hgd hgn
    simp only [hg] at hle
    have he₀ := abscR_sub_abscL (K := K) (t := π / 2) (by linarith) hθ (by linarith) (by linarith) 1
    have he := abscR_sub_abscL (K := K) (by linarith) hθ (by linarith [ht.1]) ht.2 1
    have hd₀ : 0 < sin (π / 2) * sin (θ - π / 2) := mul_pos
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hd : 0 < sin t * sin (θ - t) := mul_pos
      (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
      (sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1]))
    have hn₀ : sin θ * (cornerH θ K (π / 2) - 1) / (sin (π / 2) * sin (θ - π / 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 hq))
        hd₀.le
    have hlt : sin θ * (cornerH θ K t - 1) / (sin t * sin (θ - t)) < 0 := by
      rw [← he]; rw [he₀] at hle; nlinarith [mul_pos hm (sub_pos.2 ht.1)]
    by_contra hcon
    push Not at hcon
    have : 0 ≤ sin θ * (cornerH θ K t - 1) / (sin t * sin (θ - t)) :=
      div_nonneg (mul_nonneg hs.le (by linarith)) hd.le
    linarith

end AngledSofa.Obtuse.PatternI.P1912
