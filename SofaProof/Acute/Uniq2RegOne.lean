import SofaProof.Acute.Uniq2RegTools
import SofaProof.OnePhase.Area

/-!
# The one-phase sofa is regularly closed (Corollary 12.4.3, `0 < θ ≤ φ*`)

For `0 < θ ≤ φ*` the one-phase sofa is `K_θ ∖ D_f`, with `D_f` the region between the floor and
the corner path `q`, which is the graph of `Y = q₂ ∘ q₁⁻¹` over `[2m, 0]`
(`mem_cap_diff_iff`, the proof of Theorem 6.1.2). By Lemma 6.4.3 the open arc lies in `int K_θ`.
We prove the strict inequalities of that lemma (`Q2_pos`, `Q2_lt_one`, `aval_Q_neg`,
`bval_Q_neg`), deduce that the open arc is interior (`mem_interior_cap`), and apply Lemma 12.4.2
(`regClosed_of_graph`).
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set MeasureTheory Filter Topology Sofa

variable {θ : ℝ}

/-! ## Strict containment of the corner path (Lemma 6.4.3) -/

/-- `e^{(θ/2) cot θ} < 1 + cos θ` (strict form of `exp_half_le`). -/
theorem exp_half_lt (h0 : 0 < θ) (h1 : θ < π / 2) :
    exp (cos θ / sin θ * (θ / 2)) < 1 + cos θ := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have ht : θ / 2 ≤ tan (θ / 2) := le_tan (by linarith) (by linarith)
  rw [tan_half_eq hs.ne', le_div_iff₀ hs] at ht
  have hsc := sin_sq_add_cos_sq θ
  have h2 : θ * (1 + cos θ) ≤ 2 * sin θ := by
    have h3 : θ / 2 * sin θ * (1 + cos θ) ≤ (1 - cos θ) * (1 + cos θ) :=
      mul_le_mul_of_nonneg_right ht (by linarith)
    nlinarith
  set x := cos θ / sin θ * (θ / 2) with hx
  have hx1 : x * (1 + cos θ) ≤ cos θ := by
    rw [hx, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith
  have hx0 : 0 < x := mul_pos (div_pos hc hs) (by linarith)
  have hxlt : x < 1 := by nlinarith
  have he : 1 - x < exp (-x) := by linarith [add_one_lt_exp (neg_ne_zero.2 hx0.ne')]
  have he2 : exp x * (1 - x) < 1 := by
    have := mul_lt_mul_of_pos_left he (exp_pos x)
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  nlinarith [exp_pos x]

/-- The corner path is strictly below the ceiling at the midpoint. -/
theorem Q2_half_lt (h0 : 0 < θ) (h1 : θ < π / 2) : Q2 θ (θ / 2) < 1 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hh0 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := sin_eq_half θ
  have hA : (F θ (θ / 2) - cos θ / sin θ) * sin θ < 1 := by
    have he := exp_half_lt h0 h1
    have : (F θ (θ / 2) - cos θ / sin θ) * sin θ = (exp (cos θ / sin θ * (θ / 2)) - 1) / cos θ := by
      rw [F]
      field_simp
      linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ
    rw [this, div_lt_one hc]
    linarith
  have hsub : θ - θ / 2 = θ / 2 := by ring
  have key : cos (θ / 2) + tan (θ / 2) * sin (θ / 2) = 1 / cos (θ / 2) := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linear_combination sin_sq_add_cos_sq (θ / 2)
  rw [Q2, Y2, G, hsub, key]
  have : 2 * (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) < 1 / cos (θ / 2) := by
    rw [lt_div_iff₀ hh0]
    have e : 2 * (F θ (θ / 2) - cos θ / sin θ) * sin (θ / 2) * cos (θ / 2) =
        (F θ (θ / 2) - cos θ / sin θ) * sin θ := by
      rw [hsθ]; ring
    linarith
  linarith

theorem Q2_le_half (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Q2 θ t ≤ Q2 θ (θ / 2) := by
  rcases le_total t (θ / 2) with h | h
  · exact Q2_monotoneOn h0 h1 ⟨ht.1, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact Q2_antitoneOn h0 h1 ⟨le_rfl, by linarith⟩ ⟨h, ht.2⟩ h

theorem Q2_lt_one (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) : Q2 θ t < 1 :=
  (Q2_le_half h0 h1 ht).trans_lt (Q2_half_lt h0 h1)

/-- `q₂` increases strictly on `[0, θ/2]`. -/
theorem Q2_strictMonoOn (h0 : 0 < θ) (h1 : θ < π / 2) : StrictMonoOn (Q2 θ) (Icc 0 (θ / 2)) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_Q2 hs.ne' hc.ne').continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Q2 hs.ne' hc.ne' x).deriv]
  have hFG : F θ x < G θ x := F_strictMono h0 h1 (by linarith [hx.2])
  have hsin : sin x ≤ sin (θ - x) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, pi_pos]) (by linarith [hx.1])
      (by linarith [hx.2])
  have hsin0 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  have hG := G_pos h0 h1 (t := x) (by linarith [hx.2])
  have : F θ x * sin x < G θ x * sin (θ - x) :=
    (mul_lt_mul_of_pos_right hFG hsin0).trans_le (mul_le_mul_of_nonneg_left hsin hG.le)
  exact div_pos (by linarith) hs

/-- The corner path is strictly above the floor at interior times. -/
theorem Q2_pos (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < Q2 θ t := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rcases le_total t (θ / 2) with h | h
  · have := Q2_strictMonoOn h0 h1 ⟨le_rfl, by linarith⟩ ⟨ht.1.le, h⟩ ht.1
    rwa [Q2_zero hc.ne'] at this
  · rw [← Q2_sub hs.ne' t]
    have := Q2_strictMonoOn h0 h1 ⟨le_rfl, by linarith⟩ ⟨by linarith [ht.2], by linarith⟩
      (by linarith [ht.2] : (0 : ℝ) < θ - t)
    rwa [Q2_zero hc.ne'] at this

/-- **Lemma 6.4.3** (strict form): the corner path is strictly inside every wall with normal
`u_α`. -/
theorem aval_Q_neg (h0 : 0 < θ) (h1 : θ < π / 2) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc 0 θ) : aval θ t' (Q1 θ t) (Q2 θ t) < 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rw [aval_Q_eq hs.ne']
  rcases le_total t' t with h | h
  · have h2 := aval_Ca_nonpos h0 h1 ht' ht
    have h3 : 0 < cos (t' - t) := cos_pos_of_mem_Ioo
      ⟨by linarith [ht.2, ht'.1, pi_pos], by linarith [pi_pos]⟩
    have h4 : sin (t' - t) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
      (by linarith [ht.2, ht'.1, pi_pos])
    have h5 := F_pos h0 h1 ht.1
    nlinarith
  · set r := t' - t with hr
    have hr0 : 0 ≤ r := by linarith
    have hrθ : r ≤ θ := by linarith [ht.1, ht'.2]
    have htr : t ≤ θ - r := by linarith [ht'.2]
    have hsinr : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [pi_pos])
    have hI : (∫ x in (0 : ℝ)..r, G θ ((θ - r) + x) * sin (r - x) / sin θ) ≤
        ∫ x in (0 : ℝ)..r, G θ (t + x) * sin (r - x) / sin θ := by
      have hcont : ∀ a, Continuous fun x => G θ (a + x) * sin (r - x) / sin θ := fun a => by
        have := continuous_G θ; fun_prop
      refine intervalIntegral.integral_mono_on hr0 ((hcont _).intervalIntegrable _ _)
        ((hcont _).intervalIntegrable _ _) fun x hx => ?_
      have hG : G θ ((θ - r) + x) ≤ G θ (t + x) :=
        (G_strictAnti h0 h1).antitone (by linarith)
      have hsx : 0 ≤ sin (r - x) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1, pi_pos])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG hsx) hs.le
    have hF : F θ t * sin r ≤ F θ (θ - r) * sin r :=
      mul_le_mul_of_nonneg_right ((F_strictMono h0 h1).monotone htr) hsinr
    have e1 := neg_aval_Ca_eq_integral hs.ne' hc.ne' t r
    have e2 := neg_aval_Ca_eq_integral hs.ne' hc.ne' (θ - r) r
    rw [show t + r = t' by ring] at e1
    rw [show θ - r + r = θ by ring] at e2
    have e3 := aval_Q_eq hs.ne' (θ - r) θ
    rw [show θ - (θ - r) = r by ring] at e3
    have hQ := Q2_lt_one h0 h1 (t := θ - r) ⟨by linarith, by linarith⟩
    have e4 : aval θ θ (Q1 θ (θ - r)) (Q2 θ (θ - r)) = Q2 θ (θ - r) - 1 := by
      simp [aval, Y2_self hc.ne']
    linarith

/-- **Lemma 6.4.3** (strict form), the walls with normal `u_β`, by reflection. -/
theorem bval_Q_neg (h0 : 0 < θ) (h1 : θ < π / 2) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc 0 θ) : bval θ t' (Q1 θ t) (Q2 θ t) < 0 := by
  have hs := sin_pos_of_acute h0 h1
  have e1 := Q1_sub hs.ne' t
  have e2 := Q2_sub hs.ne' t
  rw [bval_eq_aval, ← e1, ← e2]
  exact aval_Q_neg h0 h1 (mem_Icc_sub ht) (mem_Icc_sub ht')

/-- A point strictly inside the ceiling, the floor and all walls is interior to the cap. -/
theorem mem_interior_cap {x y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hw : ∀ t ∈ Icc 0 θ, aval θ t x y < 0 ∧ bval θ t x y < 0) : pt x y ∈ interior (cap θ) := by
  have hcF := continuous_F θ
  have hcG := continuous_G θ
  have hF : Continuous fun z : ℝ × ℝ² =>
      max (aval θ z.1 (z.2 0) (z.2 1)) (bval θ z.1 (z.2 0) (z.2 1)) := by
    unfold aval bval Y1 Y2; fun_prop
  have hev := Acute.eventually_forall_lt (T := Icc 0 θ)
    (F := fun t q => max (aval θ t (q 0) (q 1)) (bval θ t (q 0) (q 1))) isCompact_Icc hF
    (p := pt x y) fun t ht => by
    simp only [pt_zero, pt_one]; exact max_lt (hw t ht).1 (hw t ht).2
  have hc1 : Continuous fun q : ℝ² => q 1 := by fun_prop
  have hlo : ∀ᶠ q in 𝓝 (pt x y), 0 < q 1 :=
    hc1.continuousAt.eventually (Ioi_mem_nhds (by simp only [pt_one]; exact hy0))
  have hhi : ∀ᶠ q in 𝓝 (pt x y), q 1 < 1 :=
    hc1.continuousAt.eventually (Iio_mem_nhds (by simp only [pt_one]; exact hy1))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hev, hlo, hhi] with q hq h2 h3
  refine ⟨h2.le, h3.le, fun t ht => ?_⟩
  have := hq t ht
  exact ⟨(le_max_left _ _).trans this.le, (le_max_right _ _).trans this.le⟩

/-! ## The one-phase sofa as `K ∖ D_f` -/

theorem σq_eq (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    σq θ (Q1 θ t) = t := by
  have hx : Q1 θ t ∈ Icc (2 * m θ) 0 := by rw [← image_Q1 h0 h1]; exact ⟨t, ht, rfl⟩
  obtain ⟨hm, he⟩ := σq_spec h0 h1 hx
  exact (Q1_strictAntiOn h0 h1).injOn hm ht he

theorem Yq_left (h0 : 0 < θ) (h1 : θ < π / 2) : Yq θ (2 * m θ) = 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rw [Yq, ← Q1_self hs.ne' hc.ne', σq_eq h0 h1 ⟨h0.le, le_rfl⟩, Q2_self hs.ne' hc.ne']

theorem Yq_right (h0 : 0 < θ) (h1 : θ < π / 2) : Yq θ 0 = 0 := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have e := σq_eq h0 h1 ⟨le_rfl, h0.le⟩
  rw [Q1_zero hs.ne' hc.ne'] at e
  rw [Yq, e, Q2_zero hc.ne']

theorem continuousOn_Yq (h0 : 0 < θ) (h1 : θ < π / 2) : ContinuousOn (Yq θ) (Icc (2 * m θ) 0) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hσ : ContinuousOn (σq θ) (Icc (2 * m θ) 0) := by
    rw [← image_Q1 h0 h1]
    exact Acute.continuousOn_invFunOn_image isCompact_Icc
      (continuous_Q1 hs.ne' hc.ne').continuousOn (Q1_strictAntiOn h0 h1).injOn
  exact (continuous_Q2 hs.ne' hc.ne').comp_continuousOn hσ

/-- `S_θ = K_θ ∖ D_f` (the proof of Theorem 6.1.2). -/
theorem onePhaseSofa_eq (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    onePhaseSofa θ = cap θ \ {p | p 0 ∈ Ioo (2 * m θ) 0 ∧ 0 ≤ p 1 ∧ p 1 < Yq θ (p 0)} := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hIcc : ∀ x y : ℝ, (x ∈ Icc (2 * m θ) 0 ∧ y ∈ Ico 0 (Yq θ x)) ↔
      (x ∈ Ioo (2 * m θ) 0 ∧ 0 ≤ y ∧ y < Yq θ x) := by
    intro x y
    constructor
    · rintro ⟨hx, hy0, hy⟩
      refine ⟨⟨lt_of_le_of_ne hx.1 fun e => ?_, lt_of_le_of_ne hx.2 fun e => ?_⟩, hy0, hy⟩
      · rw [← e, Yq_left h0 h1] at hy; linarith
      · rw [e, Yq_right h0 h1] at hy; linarith
    · rintro ⟨hx, hy0, hy⟩
      exact ⟨Ioo_subset_Icc_self hx, hy0, hy⟩
  ext p
  have h := mem_cap_diff_iff h0 hφ (p 0) (p 1)
  rw [hIcc] at h
  rw [mem_onePhaseSofa_iff h0 hs.ne' hc.ne', Set.mem_sdiff, mem_ofPred_eq]
  simp only [cap, mem_ofPred_eq]
  rw [← h]
  tauto

/-- **Corollary 12.4.3** for the one-phase sofa: `S_θ = cl(int S_θ)` for `0 < θ ≤ φ*`. -/
theorem closure_interior_onePhaseSofa (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    closure (interior (onePhaseSofa θ)) = onePhaseSofa θ := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  rw [onePhaseSofa_eq h0 hφ]
  refine Acute.regClosed_of_graph (isClosed_cap θ) (convex_cap θ) (fun p hp => hp.1)
    (m_neg h0 h1) (continuousOn_Yq h0 h1) (Yq_left h0 h1) (Yq_right h0 h1) fun x hx => ?_
  refine Acute.eventually_above_of_mem_interior ?_
  obtain ⟨hm, he⟩ := σq_spec h0 h1 (Ioo_subset_Icc_self hx)
  set t := σq θ x
  have ht0 : 0 < t := lt_of_le_of_ne hm.1 fun e => by
    rw [← e, Q1_zero hs.ne' hc.ne'] at he; linarith [hx.2]
  have htθ : t < θ := lt_of_le_of_ne hm.2 fun e => by
    rw [e, Q1_self hs.ne' hc.ne'] at he; linarith [hx.1]
  have hY : Yq θ x = Q2 θ t := rfl
  rw [hY, ← he]
  exact mem_interior_cap (Q2_pos h0 h1 ⟨ht0, htθ⟩) (Q2_lt_one h0 h1 hm)
    fun t' ht' => ⟨aval_Q_neg h0 h1 hm ht', bval_Q_neg h0 h1 hm ht'⟩

end OnePhase

end AngledSofa
