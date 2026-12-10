import SofaProof.Acute.OnePhaseBound
import SofaProof.Acute.Reduction

/-!
# The niche bound `A(K) ≤ Q(K)` under (WI) (Lemma 8.2.1, Theorem 8.1.2(b))

Let `K` be a θ-cap (full turn, `ω = θ`, `0 < θ < π/2`) with inner corner
`q_K = (q₁, q₂)` (`innerC`). The endpoints lie on the floor, `q₂(0) = q₂(θ) = 0`, so
integration by parts gives `J(q_K) = −∫_0^θ q₂ q₁'` (`curveJ_innerC_eq_neg`). Under (WI),
`q₁' ≤ 0`, and the change of variables `x = q₁(t)` (on the set where `q₁' ≠ 0`, on which
`q₁` is injective) together with Cavalieri's principle bounds this by the area of the niche:
every vertical segment `{q₁(t)} × [0, q₂(t))`, `t ∈ (0, θ)`, lies in `N(K)` (the points
straight below the apex of the wedge `W_K(t)` are in the wedge). This is **Lemma 8.2.1**:
`J(q_K) ≤ |N(K)|`, hence `A(K) = |K| − |N(K)| ≤ |K| − J(q_K) = Q(K)` (`thm812b`).

The niche is bounded (`nicheθ_bounded`): for `p ∈ W_K(t)` in the upper half-plane, the
supports `a, b` being Lipschitz with `a(θ) = b(0) = 1` give
`|p_x| ≤ (L_a + L_b)/cos θ` and `0 ≤ p_y ≤ (L_a + L_b) θ / sin θ`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal Interval

/-! ## Cavalieri's principle (vertical slices) -/

/-- The identification of the Euclidean plane with `ℝ × ℝ`. -/
def toProdN : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem toProdN_measurePreserving : MeasurePreserving toProdN :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

theorem volume_eq_lintegral_slices {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    volume A = ∫⁻ x, volume {y : ℝ | !₂[x, y] ∈ A} := by
  rw [← toProdN_measurePreserving.symm.measure_preimage_equiv A, Measure.volume_eq_prod,
    Measure.prod_apply (toProdN.symm.measurable hA)]
  rfl

/-! ## Coordinates in the moving frame -/

theorem sin_eq_add (θ t : ℝ) : sin θ = sin t * cos (θ - t) + cos t * sin (θ - t) := by
  rw [← sin_add, add_sub_cancel]

/-- `d_y sin θ = sin t (d · u_α) + sin(θ − t) (d · u_β)`. -/
theorem coord_one_mul_sin (θ t : ℝ) (d : ℝ²) :
    d 1 * sin θ = sin t * ⟪d, u (al θ t)⟫ + sin (θ - t) * ⟪d, u (be t)⟫ := by
  rw [inner_u_al, inner_u_be, sin_eq_add θ t]; ring

/-- `d_x sin θ = cos t (d · u_α) − cos(θ − t) (d · u_β)`. -/
theorem coord_zero_mul_sin (θ t : ℝ) (d : ℝ²) :
    d 0 * sin θ = cos t * ⟪d, u (al θ t)⟫ - cos (θ - t) * ⟪d, u (be t)⟫ := by
  rw [inner_u_al, inner_u_be, sin_eq_add θ t]; ring

theorem mul_cos_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 2) : t * cos t ≤ sin t := by
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have := le_tan h0 h1
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hc] at this

variable {θ : ℝ} {K : Set ℝ²}

theorem innerC_zero_mul_sin (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    innerC θ K t 0 * sin θ = cos t * (suppA θ K t - 1) - cos (θ - t) * (suppB K t - 1) := by
  rw [coord_zero_mul_sin θ t, inner_innerC_u_al hs hc, inner_innerC_u_be hs hc]; rfl

theorem innerC_one_mul_sin (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (t : ℝ) :
    innerC θ K t 1 * sin θ = sin t * (suppA θ K t - 1) + sin (θ - t) * (suppB K t - 1) := by
  rw [coord_one_mul_sin θ t, inner_innerC_u_al hs hc, inner_innerC_u_be hs hc]; rfl

/-! ## The niche is bounded -/

/-- The planar estimate behind `nicheθ_bounded`: a point of the upper half-plane strictly
below both inner walls at time `t ∈ (0, θ)`, with `|X| cos(θ − t) ≤ L_a sin(θ − t)` and
`|Y| cos t ≤ L_b sin t` for the wall offsets `X = a − 1`, `Y = b − 1`. -/
theorem wedge_box {p : ℝ²} {t X Y La Lb : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (ht : t ∈ Ioo 0 θ) (hLa0 : 0 ≤ La) (hLb0 : 0 ≤ Lb) (hp1 : 0 ≤ p 1)
    (hα : ⟪p, u (al θ t)⟫ < X) (hβ : ⟪p, u (be t)⟫ < Y)
    (hXb : |X| ≤ La * (θ - t)) (hYb : |Y| ≤ Lb * t)
    (hXc : |X| * cos (θ - t) ≤ La * sin (θ - t)) (hYc : |Y| * cos t ≤ Lb * sin t) :
    p 0 * cos θ ≤ La ∧ -Lb ≤ p 0 * cos θ ∧ p 1 * sin θ ≤ (La + Lb) * θ := by
  have hpi := pi_pos
  have ht1 := ht.1
  have ht2 := ht.2
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht1 (by linarith)
  have hsθt : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hct : cos θ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi ht1.le (by linarith) ht2.le
  have hcθt : cos θ ≤ cos (θ - t) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have e1 := coord_one_mul_sin θ t p
  have e0 := coord_zero_mul_sin θ t p
  have eθ := sin_eq_add θ t
  generalize ⟪p, u (al θ t)⟫ = A' at e1 e0 hα
  generalize ⟪p, u (be t)⟫ = B' at e1 e0 hβ
  generalize p 0 = x at e0 ⊢
  generalize p 1 = y at e1 hp1 ⊢
  have hys : 0 ≤ y * sin θ := mul_nonneg hp1 hs.le
  have hX0 := abs_nonneg X
  have hY0 := abs_nonneg Y
  refine ⟨?_, ?_, ?_⟩
  · -- `x sin(θ − t) ≤ A' < X`
    have k1 : -(sin t * A') ≤ B' * sin (θ - t) := by linarith
    have k2 : cos (θ - t) * -(sin t * A') ≤ cos (θ - t) * (B' * sin (θ - t)) :=
      mul_le_mul_of_nonneg_left k1 (by linarith)
    have k3 : x * sin θ * sin (θ - t) = cos t * A' * sin (θ - t) -
        cos (θ - t) * (B' * sin (θ - t)) := by rw [e0]; ring
    have k4 : sin θ * (x * sin (θ - t)) ≤ sin θ * A' := by
      rw [eθ] at k3 ⊢; linarith
    have k5 : x * sin (θ - t) < |X| := by
      linarith [le_of_mul_le_mul_left k4 hs, le_abs_self X]
    rcases le_or_gt x 0 with hx | hx
    · nlinarith
    · have k6 : x * sin (θ - t) * cos (θ - t) ≤ La * sin (θ - t) := by
        nlinarith [mul_le_mul_of_nonneg_right k5.le (show 0 ≤ cos (θ - t) by linarith)]
      have k7 : sin (θ - t) * (x * cos (θ - t)) ≤ sin (θ - t) * La := by linarith
      have k8 := le_of_mul_le_mul_left k7 hsθt
      nlinarith
  · -- `x sin t ≥ −B' > −Y`
    have k1 : -(sin (θ - t) * B') ≤ A' * sin t := by linarith
    have k2 : cos t * -(sin (θ - t) * B') ≤ cos t * (A' * sin t) :=
      mul_le_mul_of_nonneg_left k1 (by linarith)
    have k3 : x * sin θ * sin t = cos t * (A' * sin t) - cos (θ - t) * B' * sin t := by
      rw [e0]; ring
    have k4 : sin θ * (-B') ≤ sin θ * (x * sin t) := by
      rw [eθ] at k3 ⊢; linarith
    have k5 : -|Y| < x * sin t := by
      linarith [le_of_mul_le_mul_left k4 hs, le_abs_self Y]
    rcases le_or_gt 0 x with hx | hx
    · nlinarith
    · have k6 : -x * sin t * cos t ≤ Lb * sin t := by
        nlinarith [mul_le_mul_of_nonneg_right (show -x * sin t ≤ |Y| by linarith)
          (show 0 ≤ cos t by linarith)]
      have k7 : sin t * (-x * cos t) ≤ sin t * Lb := by linarith
      have k8 := le_of_mul_le_mul_left k7 hst
      nlinarith
  · have k1 : sin t * A' ≤ sin t * |X| :=
      mul_le_mul_of_nonneg_left (hα.le.trans (le_abs_self X)) hst.le
    have k2 : sin (θ - t) * B' ≤ sin (θ - t) * |Y| :=
      mul_le_mul_of_nonneg_left (hβ.le.trans (le_abs_self Y)) hsθt.le
    have k3 : sin t * |X| ≤ |X| := mul_le_of_le_one_left hX0 (sin_le_one t)
    have k4 : sin (θ - t) * |Y| ≤ |Y| := mul_le_of_le_one_left hY0 (sin_le_one _)
    have k5 := mul_nonneg hLa0 ht1.le
    have k6 := mul_nonneg hLb0 (show 0 ≤ θ - t by linarith)
    linarith

/-- The niche of a θ-cap lies in a bounded box. -/
theorem nicheθ_bounded (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ θ K) :
    ∃ M, ∀ p ∈ nicheθ θ θ K, |p 0| ≤ M ∧ |p 1| ≤ M := by
  have hpi := pi_pos
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcθ : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
  have hLa0 : (0 : ℝ) ≤ La := La.coe_nonneg
  have hLb0 : (0 : ℝ) ≤ Lb := Lb.coe_nonneg
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  refine ⟨(La + Lb) / cos θ + (La + Lb) * θ / sin θ, fun p hp => ?_⟩
  obtain ⟨hpF, hpU⟩ := hp
  obtain ⟨t, ht, hα, hβ⟩ := mem_iUnion₂.1 hpU
  simp only [hpLt, mem_ofPred_eq] at hα hβ
  have hp1 : 0 ≤ p 1 := hpF.1
  have ht1 := ht.1
  have ht2 := ht.2
  have hXb : |suppA θ K t - 1| ≤ La * (θ - t) := by
    have := hLa.dist_le_mul t θ
    rwa [Real.dist_eq, Real.dist_eq, ha1, abs_sub_comm t θ,
      abs_of_pos (show (0 : ℝ) < θ - t by linarith)] at this
  have hYb : |suppB K t - 1| ≤ Lb * t := by
    have := hLb.dist_le_mul t 0
    rwa [Real.dist_eq, Real.dist_eq, hb1, sub_zero, abs_of_pos ht1] at this
  have hXc : |suppA θ K t - 1| * cos (θ - t) ≤ La * sin (θ - t) := by
    have h := mul_cos_le_sin (t := θ - t) (by linarith) (by linarith)
    calc |suppA θ K t - 1| * cos (θ - t) ≤ La * (θ - t) * cos (θ - t) :=
          mul_le_mul_of_nonneg_right hXb
            (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      _ = La * ((θ - t) * cos (θ - t)) := by ring
      _ ≤ La * sin (θ - t) := mul_le_mul_of_nonneg_left h hLa0
  have hYc : |suppB K t - 1| * cos t ≤ Lb * sin t := by
    have h := mul_cos_le_sin (t := t) ht1.le (by linarith)
    calc |suppB K t - 1| * cos t ≤ Lb * t * cos t :=
          mul_le_mul_of_nonneg_right hYb (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      _ = Lb * (t * cos t) := by ring
      _ ≤ Lb * sin t := mul_le_mul_of_nonneg_left h hLb0
  obtain ⟨h0u, h0l, h1u⟩ := wedge_box hθ0 hθ1 ht hLa0 hLb0 hp1 hα hβ hXb hYb hXc hYc
  have hA : 0 ≤ (La + Lb) / cos θ := by positivity
  have hB : 0 ≤ (La + Lb) * θ / sin θ := by positivity
  have hx1 : p 0 ≤ (La + Lb) / cos θ := by
    rw [le_div_iff₀ hcθ]; exact h0u.trans (by linarith)
  have hx2 : -((La + Lb) / cos θ) ≤ p 0 := by
    rw [neg_le, le_div_iff₀ hcθ]
    have := h0l; linarith
  have hy : p 1 ≤ (La + Lb) * θ / sin θ := by rw [le_div_iff₀ hsθ]; exact h1u
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_of_nonneg hp1]; linarith

theorem volume_nicheθ_lt_top (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ θ K) :
    volume (nicheθ θ θ K) < ∞ := by
  obtain ⟨M, hM⟩ := nicheθ_bounded hθ0 hθ1 hK
  refine Bornology.IsBounded.measure_lt_top ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * M, fun p hp => ?_⟩
  obtain ⟨h0, h1⟩ := hM p hp
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h0
  have a0 := sq_abs (p 0)
  have a1 := sq_abs (p 1)
  have b0 : |p 0| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have b1 : |p 1| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [norm_nonneg p]

/-! ## `J(q_K) = −∫ q₂ q₁'` -/

section corner

variable (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ θ K)
include hθ0 hθ1 hK

/-- The first coordinate of the inner corner is absolutely continuous. -/
theorem ac_innerC_coord (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t => innerC θ K t i) 0 θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
  have ha := (hLa.lipschitzOnWith (s := uIcc 0 θ)).absolutelyContinuousOnInterval
  have hb := (hLb.lipschitzOnWith (s := uIcc 0 θ)).absolutelyContinuousOnInterval
  have h1 : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) 0 θ :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hct : AbsolutelyContinuousOnInterval (fun t => cos t) 0 θ :=
    contDiff_cos.contDiffOn.absolutelyContinuousOnInterval
  have hst : AbsolutelyContinuousOnInterval (fun t => sin t) 0 θ :=
    contDiff_sin.contDiffOn.absolutelyContinuousOnInterval
  have hcθt : AbsolutelyContinuousOnInterval (fun t => cos (θ - t)) 0 θ :=
    (show ContDiff ℝ 1 fun t => cos (θ - t) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hsθt : AbsolutelyContinuousOnInterval (fun t => sin (θ - t)) 0 θ :=
    (show ContDiff ℝ 1 fun t => sin (θ - t) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  fin_cases i
  · have := ((hct.fun_mul (ha.fun_sub h1)).fun_sub (hcθt.fun_mul (hb.fun_sub h1))).const_mul
      (sin θ)⁻¹
    convert this using 1
    funext t
    show innerC θ K t 0 = _
    rw [eq_inv_mul_iff_mul_eq₀ hs, mul_comm, innerC_zero_mul_sin hs hc]
  · have := ((hst.fun_mul (ha.fun_sub h1)).fun_add (hsθt.fun_mul (hb.fun_sub h1))).const_mul
      (sin θ)⁻¹
    convert this using 1
    funext t
    show innerC θ K t 1 = _
    rw [eq_inv_mul_iff_mul_eq₀ hs, mul_comm, innerC_one_mul_sin hs hc]

/-- The endpoints of the inner corner lie on the floor: `q₂(0) = q₂(θ) = 0`. -/
theorem innerC_one_zero : innerC θ K 0 1 = 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  have h := innerC_one_mul_sin (K := K) hs hc 0
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  rw [hb1, sin_zero, sub_zero, sub_self, mul_zero, zero_mul, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_right hs

theorem innerC_one_self : innerC θ K θ 1 = 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  have h := innerC_one_mul_sin (K := K) hs hc θ
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  rw [ha1, sub_self, sub_self, sin_zero, mul_zero, zero_mul, add_zero] at h
  exact (mul_eq_zero.1 h).resolve_right hs

/-- `J(q_K) = −∫_0^θ q₂ q₁'` (integration by parts, `q₂(0) = q₂(θ) = 0`). -/
theorem curveJ_innerC_eq_neg :
    curveJ (innerC θ K) 0 θ =
      -∫ t in (0 : ℝ)..θ, innerC θ K t 1 * deriv (fun s => innerC θ K s 0) t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
  set q1 : ℝ → ℝ := fun s => innerC θ K s 0 with hq1
  set q2 : ℝ → ℝ := fun s => innerC θ K s 1 with hq2
  have h1 : AbsolutelyContinuousOnInterval q1 0 θ := ac_innerC_coord hθ0 hθ1 hK 0
  have h2 : AbsolutelyContinuousOnInterval q2 0 θ := ac_innerC_coord hθ0 hθ1 hK 1
  have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) θ →
      cross (innerC θ K t) (deriv (innerC θ K) t) = q1 t * deriv q2 t - q2 t * deriv q1 t := by
    filter_upwards [hLa.ae_differentiableAt, hLb.ae_differentiableAt] with t hta htb _
    have hD := hasDerivAt_innerC hs hc hta htb
    set D := (deriv (suppA θ K) t - Fn.kapA θ (suppA θ K t) (suppB K t)) • u (al θ t) +
        (suppA θ K t - 1 + (deriv (suppB K) t - cos θ * deriv (suppA θ K) t) / sin θ) •
          v (al θ t)
    have hd1 : HasDerivAt q1 (D 0) t := by
      have := hD.inner (𝕜 := ℝ) (hasDerivAt_const t (u 0))
      simp only [inner_zero_right, zero_add, inner_u_zero] at this
      exact this
    have hd2 : HasDerivAt q2 (D 1) t := by
      have := hD.inner (𝕜 := ℝ) (hasDerivAt_const t (u (π / 2)))
      simp only [inner_zero_right, zero_add, inner_u_pi_div_two] at this
      exact this
    rw [hD.deriv, hd1.deriv, hd2.deriv]
    rfl
  have hI1 : IntervalIntegrable (fun t => q1 t * deriv q2 t) volume 0 θ :=
    h2.intervalIntegrable_deriv.continuousOn_mul h1.continuousOn
  have hI2 : IntervalIntegrable (fun t => q2 t * deriv q1 t) volume 0 θ :=
    h1.intervalIntegrable_deriv.continuousOn_mul h2.continuousOn
  have hibp := h1.integral_mul_deriv_eq_deriv_mul h2
  have e0 : q2 0 = 0 := innerC_one_zero hθ0 hθ1 hK
  have eθ : q2 θ = 0 := innerC_one_self hθ0 hθ1 hK
  rw [e0, eθ, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  unfold curveJ
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub hI1 hI2, hibp]
  have : ∫ t in (0 : ℝ)..θ, deriv q1 t * q2 t = ∫ t in (0 : ℝ)..θ, q2 t * deriv q1 t :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [this]
  ring

end corner

/-! ## Lemma 8.2.1 -/

/-- Under (WI) the slope of `q₁` is nonpositive on `(0, θ)`. -/
theorem deriv_innerC_zero_nonpos (hWI : WIθ θ θ K) {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    deriv (fun s => innerC θ K s 0) t ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ (fun s => innerC θ K s 0) t
  · have hacc : AccPt t (𝓟 (Icc 0 θ)) := by
      rw [accPt_principal_iff_nhdsWithin]
      have h1 : 𝓝[Ioo t θ] t ≤ 𝓝[Icc 0 θ \ {t}] t :=
        nhdsWithin_mono t fun x hx => ⟨⟨ht.1.le.trans hx.1.le, hx.2.le⟩, ne_of_gt hx.1⟩
      rw [nhdsWithin_Ioo_eq_nhdsGT ht.2] at h1
      exact Filter.NeBot.mono inferInstance h1
    exact hd.hasDerivAt.hasDerivWithinAt.nonpos_of_antitoneOn hacc hWI
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- `q₁` is injective where its slope does not vanish (it is antitone). -/
theorem injOn_innerC_zero (hWI : WIθ θ θ K) :
    InjOn (fun s => innerC θ K s 0)
      (Ioo 0 θ ∩ deriv (fun s => innerC θ K s 0) ⁻¹' {0}ᶜ) := by
  set q1 : ℝ → ℝ := fun s => innerC θ K s 0
  have key : ∀ t1 ∈ Ioo 0 θ ∩ deriv q1 ⁻¹' {0}ᶜ, ∀ t2 ∈ Icc 0 θ, t1 < t2 → q1 t1 = q1 t2 →
      False := by
    intro t1 ht1 t2 ht2 hlt heq
    have ht1' : t1 ∈ Icc 0 θ := Ioo_subset_Icc_self ht1.1
    have hconst : ∀ x ∈ Icc t1 t2, q1 x = q1 t1 := by
      intro x hx
      have hx' : x ∈ Icc 0 θ := ⟨ht1'.1.trans hx.1, hx.2.trans ht2.2⟩
      have a1 : q1 x ≤ q1 t1 := hWI ht1' hx' hx.1
      have a2 : q1 t2 ≤ q1 x := hWI hx' ht2 hx.2
      linarith
    have hd0 : HasDerivWithinAt q1 0 (Icc t1 t2) t1 :=
      (hasDerivWithinAt_const t1 (Icc t1 t2) (q1 t1)).congr (fun x hx => hconst x hx) rfl
    have hd : HasDerivWithinAt q1 (deriv q1 t1) (Icc t1 t2) t1 :=
      (differentiableAt_of_deriv_ne_zero ht1.2).hasDerivAt.hasDerivWithinAt
    have := (uniqueDiffOn_Icc hlt t1 (left_mem_Icc.2 hlt.le)).eq_deriv _ hd hd0
    exact ht1.2 this
  intro t1 ht1 t2 ht2 heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key t1 ht1 t2 (Ioo_subset_Icc_self ht2.1) h heq
  · exact key t2 ht2 t1 (Ioo_subset_Icc_self ht1.1) h heq.symm

/-- The vertical segment below the inner corner lies in the niche. -/
theorem mem_nicheθ_below (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {t y : ℝ} (ht : t ∈ Ioo 0 θ)
    (hy0 : 0 ≤ y) (hy : y < innerC θ K t 1) : !₂[innerC θ K t 0, y] ∈ nicheθ θ θ K := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith)).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩; linarith
  have hcθt : 0 < cos (θ - t) := cos_pos_of_mem_Ioo ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e0 : (!₂[innerC θ K t 0, y] : ℝ²) 0 = innerC θ K t 0 := by simp
  have e1 : (!₂[innerC θ K t 0, y] : ℝ²) 1 = y := by simp
  refine ⟨⟨by rw [e1]; exact hy0, ?_⟩, mem_iUnion₂.2 ⟨t, ht, ?_, ?_⟩⟩
  · rw [al_self, inner_u_pi_div_two, e1]; exact hy0
  · simp only [hpLt, mem_ofPred_eq]
    have h := inner_innerC_u_al hs hc K t
    rw [inner_u_al] at h ⊢
    rw [e0, e1, ← h]
    nlinarith [mul_lt_mul_of_pos_right hy hcθt]
  · simp only [hpLt, mem_ofPred_eq]
    have h := inner_innerC_u_be hs hc K t
    rw [inner_u_be] at h ⊢
    rw [e0, e1, ← h]
    nlinarith [mul_lt_mul_of_pos_right hy hct]

/-- **Lemma 8.2.1** (`ω = θ`): under (WI), `J(q_K) ≤ |N(K)|`. -/
theorem curveJ_le_volume_nicheθ (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ θ K)
    (hWI : WIθ θ θ K) : curveJ (innerC θ K) 0 θ ≤ (volume (nicheθ θ θ K)).toReal := by
  rw [curveJ_innerC_eq_neg hθ0 hθ1 hK]
  set q1 : ℝ → ℝ := fun s => innerC θ K s 0 with hq1
  set q2 : ℝ → ℝ := fun s => innerC θ K s 1 with hq2
  set N := nicheθ θ θ K
  set S := Ioo 0 θ ∩ deriv q1 ⁻¹' {0}ᶜ with hS
  have hSm : MeasurableSet S :=
    measurableSet_Ioo.inter ((measurable_deriv q1) (measurableSet_singleton 0).compl)
  have hSsub : S ⊆ Ioo 0 θ := inter_subset_left
  -- the lower bound by Cavalieri and the substitution `x = q₁(t)`
  have hlint : ∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * q2 t) ≤ volume N := by
    have hd : ∀ t ∈ S, HasDerivWithinAt q1 (deriv q1 t) S t := fun t ht =>
      (differentiableAt_of_deriv_ne_zero ht.2).hasDerivAt.hasDerivWithinAt
    rw [volume_eq_lintegral_slices (measurableSet_nicheθ θ θ K)]
    calc ∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * q2 t)
        ≤ ∫⁻ t in S, ENNReal.ofReal |deriv q1 t| * volume {y : ℝ | !₂[q1 t, y] ∈ N} := by
          refine lintegral_mono_ae ((ae_restrict_iff' hSm).2 (ae_of_all _ fun t ht => ?_))
          rw [ENNReal.ofReal_mul (abs_nonneg _)]
          gcongr
          have hsub : Ico 0 (q2 t) ⊆ {y : ℝ | !₂[q1 t, y] ∈ N} := fun y hy =>
            mem_nicheθ_below hθ0 hθ1 (hSsub ht) hy.1 hy.2
          calc ENNReal.ofReal (q2 t) = volume (Ico 0 (q2 t)) := by
                rw [Real.volume_Ico, sub_zero]
            _ ≤ _ := measure_mono hsub
      _ = ∫⁻ x in q1 '' S, volume {y : ℝ | !₂[x, y] ∈ N} :=
          (lintegral_image_eq_lintegral_abs_deriv_mul hSm hd (injOn_innerC_zero hWI)
            (fun x => volume {y : ℝ | !₂[x, y] ∈ N})).symm
      _ ≤ ∫⁻ x, volume {y : ℝ | !₂[x, y] ∈ N} := setLIntegral_le_lintegral _ _
  -- the integral as a set integral over `S`
  have hneg : ∀ t ∈ Ioo 0 θ, deriv q1 t ≤ 0 := fun t ht => deriv_innerC_zero_nonpos hWI ht
  have hI : IntervalIntegrable (fun t => q2 t * deriv q1 t) volume 0 θ :=
    (ac_innerC_coord hθ0 hθ1 hK 0).intervalIntegrable_deriv.continuousOn_mul
      (ac_innerC_coord hθ0 hθ1 hK 1).continuousOn
  have hIo : IntegrableOn (fun t => q2 t * deriv q1 t) (Ioo 0 θ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hθ0.le).1 hI).mono_set Ioo_subset_Ioc_self
  set F : ℝ → ℝ := fun t => |deriv q1 t| * q2 t
  have hF : IntegrableOn F (Ioo 0 θ) :=
    (hIo.neg).congr_fun (fun t ht => by
      simp only [F, Pi.neg_apply]; rw [abs_of_nonpos (hneg t ht)]; ring) measurableSet_Ioo
  have e1 : -∫ t in (0 : ℝ)..θ, q2 t * deriv q1 t = ∫ t in S, F t := by
    rw [intervalIntegral.integral_of_le hθ0.le, integral_Ioc_eq_integral_Ioo, ← integral_neg,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hSsub]
    · refine setIntegral_congr_fun hSm fun t ht => ?_
      simp only [F]; rw [abs_of_nonpos (hneg t (hSsub ht))]; ring
    · intro t ht
      have : deriv q1 t = 0 := by
        by_contra h
        exact ht.2 ⟨ht.1, h⟩
      simp [this]
  rw [e1]
  have hFS : IntegrableOn F S := hF.mono_set hSsub
  have hfin := volume_nicheθ_lt_top hθ0 hθ1 hK
  calc ∫ t in S, F t ≤ ∫ t in S, max (F t) 0 :=
        setIntegral_mono hFS hFS.pos_part fun t => le_max_left _ _
    _ = (∫⁻ t in S, ENNReal.ofReal (F t)).toReal := by
        have hm : AEStronglyMeasurable (fun t => max (F t) 0) (volume.restrict S) :=
          hFS.pos_part.aestronglyMeasurable
        rw [integral_eq_lintegral_of_nonneg_ae (f := fun t => max (F t) 0)
          (ae_of_all _ fun t => le_max_right _ _) hm]
        congr 1
        refine lintegral_congr fun t => ?_
        simp
    _ ≤ (volume N).toReal := ENNReal.toReal_mono hfin.ne hlint

/-- **Theorem 8.1.2(b)**: for `θ ∈ (0, π/2)`, every θ-cap satisfying (WI) has `A(K) ≤ Q(K)`. -/
theorem thm812b : Thm812b := by
  intro θ K hθ0 hθ1 hK hWI
  have := curveJ_le_volume_nicheθ hθ0 hθ1 hK hWI
  unfold areaθ Qone
  linarith

end AngledSofa.Acute
