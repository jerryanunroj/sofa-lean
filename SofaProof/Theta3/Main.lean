import SofaProof.Theta3.Bounds

/-!
# The angle `θ₃` (Theorem 13.6.1(c)) and the comparison `θc < θ₃`

Theorem 13.6.1(c): `λs² − 1 = s² G(0)` is strictly decreasing on `I₃` and has exactly one zero
`θ₃` (`θ₃ ≈ 141.4777°`). The specification has no `θ₃`; we define it here by its equation
(`Theta3Spec`, `θ₃`).

Proved unconditionally:
* `continuousOn_m₃`: `λs² − 1` is continuous on `(π/2, π)`;
* `theta3_exists`: a zero in `(β, arccos (-4/5))`, `β = arccos (-3/4) ≈ 138.59°`;
* `theta3Spec_θ₃`, `β_lt_θ₃`, `θ₃_lt_θR`: `θ₃` is a zero in `I₃`, with `β < θ₃ < arccos (-4/5)`;
* `m₃_pos` (in `Bounds.lean`): `λs² − 1 > 0` on `[arccos (-1/3), β]`;
* `m₃_pos_of_θc_le` and `θc_lt_θ₃`: `λs² − 1 > 0` on `[θ₂, θc]` and `θc < θ₃`, given `θc ≤ β`;
* `θc_lt_β`: `θc < β` from Theorem 13.6.1(e) (`G3StrictAnti`) and the single comparison
  `G₃(β) < T(β)` (`GapNegAtβ`); `θc_le_β_of_lt_θplus`: from the bound `θc < θ₊` of the
  paper (Lemma 15.3.2).

Under the named hypothesis `MatchedSpeedAntitone` (the matched speed `U = 1 + G₁` decreases on
`I₃`, "`U′ = −∂θH₃/∂uH₃ < 0`" in the proof of Theorem 13.6.1(b)–(d), from Lemma 15.2.2):
* `m₃_strictAntiOn`: `λs² − 1` is strictly decreasing on `I₃`;
* `theta3_existsUnique`, `m₃_pos_of_lt_θ₃`, `m₃_neg_of_θ₃_lt`: Theorem 13.6.1(c) in full.
The step from `U` to `λs²` is the paper's: `(λs²)² = s⁴(U² + 𝖺/(1 − 𝖺))` decreases in `𝖺` at
fixed `U > 1` since `𝖺 ≥ 1/3` on `I₃`, and increases in `U`.
-/

noncomputable section

namespace AngledSofa

open Real Set Filter Topology

namespace Theta3

open ThreePhaseMatch

/-! ## Continuity and existence of the zero -/

lemma continuous_m₃_obt : Continuous fun x : Obt => m₃ (x : ℝ) := by
  have ht := continuous_threePhaseAngle_obt
  have hs : Continuous fun x : Obt => sin (x : ℝ) := continuous_sin.comp continuous_subtype_val
  have hc : Continuous fun x : Obt => cos (x : ℝ) := continuous_cos.comp continuous_subtype_val
  unfold m₃ lam3
  refine ((Continuous.div (by fun_prop) (by fun_prop) fun x => ?_).mul (by fun_prop)).sub
    continuous_const
  have h1 := sin_pos_obt x
  have hr := root_mem x.2.1 x.2.2
  have h2 : 0 < sin (threePhaseAngle (x : ℝ)) :=
    sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, x.2.2, pi_pos])
  positivity

lemma continuousOn_m₃ : ContinuousOn m₃ (Ioo (π / 2) π) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_m₃_obt

lemma arccos_third_le_β : arccos (-(1 / 3)) ≤ β := arccos_le_arccos (by norm_num)

lemma β_le_θR : β ≤ θR := arccos_le_arccos (by norm_num)

lemma β_lt_θR : β < θR := arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

lemma θR_mem' : θR ∈ threePhaseRange := ⟨arccos_le_arccos (by norm_num), le_rfl⟩

lemma β_mem : β ∈ threePhaseRange := ⟨arccos_third_le_β, β_le_θR⟩

/-- `λs² − 1` has a zero strictly between `β = arccos (-3/4)` and `arccos (-4/5)`. -/
theorem theta3_exists : ∃ x ∈ Ioo β θR, m₃ x = 0 := by
  have hsub : Icc β θR ⊆ Ioo (π / 2) π := fun x hx =>
    ⟨lt_of_lt_of_le pi_div_two_lt_β hx.1, lt_of_le_of_lt hx.2 θR_obtuse.2⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' β_le_θR (continuousOn_m₃.mono hsub)
    ⟨m₃_neg_right.le, (m₃_pos arccos_third_le_β le_rfl).le⟩
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hx0⟩
  · rintro rfl; linarith [m₃_pos arccos_third_le_β le_rfl]
  · rintro rfl; linarith [m₃_neg_right]

/-- The equation of `θ₃`: the zero of `λs² − 1 = s² G(0)` in `I₃` (Theorem 13.6.1(c)). -/
def Theta3Spec (x : ℝ) : Prop := x ∈ threePhaseRange ∧ m₃ x = 0

/-- The angle `θ₃ ≈ 141.4777°` at which the initial arm length `G(0)` vanishes. -/
def θ₃ : ℝ := Classical.epsilon Theta3Spec

theorem theta3Spec_θ₃ : Theta3Spec θ₃ := by
  obtain ⟨x, hx, hx0⟩ := theta3_exists
  exact Classical.epsilon_spec ⟨x, ⟨⟨arccos_third_le_β.trans hx.1.le, hx.2.le⟩, hx0⟩⟩

/-- Every zero of `λs² − 1` in `I₃` lies above `β`. -/
lemma β_lt_of_spec {x : ℝ} (hx : Theta3Spec x) : β < x := by
  by_contra hle
  push Not at hle
  have := m₃_pos hx.1.1 hle
  linarith [hx.2]

theorem β_lt_θ₃ : β < θ₃ := β_lt_of_spec theta3Spec_θ₃

theorem θ₃_lt_θR : θ₃ < θR := by
  refine lt_of_le_of_ne theta3Spec_θ₃.1.2 fun h => ?_
  have := theta3Spec_θ₃.2
  rw [show θ₃ = θR from h] at this
  linarith [m₃_neg_right]

/-! ## The comparison with `θc` -/

/-- `θ₂ ≥ arccos (-1/3)`, so `[θ₂, β] ⊆ [arccos (-1/3), β]`. -/
theorem m₃_pos_of_θc_le (hθc : θc ≤ β) : ∀ θ ∈ Icc θ₂ θc, 0 < m₃ θ :=
  fun _ hθ => m₃_pos (θ₂_mem.1.trans hθ.1) (hθ.2.trans hθc)

/-- The same statement for `G(0) = (g_I(0) − τ)/s`, the initial value of the arm-length
function `G` of Lemma 13.6.2. -/
theorem G0_pos_of_θc_le (hθc : θc ≤ β) : ∀ θ ∈ Icc θ₂ θc,
    0 < (gI θ (lam3 θ (threePhaseAngle θ)) 0 - tan (θ / 2)) / sin θ := by
  intro θ hθ
  have h := m₃_pos_of_θc_le hθc θ hθ
  have hm : θ ∈ threePhaseRange := ⟨θ₂_mem.1.trans hθ.1, (hθ.2.trans hθc).trans β_le_θR⟩
  obtain ⟨h1, h2⟩ := left_obtuse hm.1 (hθ.2.trans hθc)
  rw [← m₃_eq_sq_mul_G0 h1 h2] at h
  have : 0 < sin θ ^ 2 := by have := sin_pos' h1 h2; positivity
  exact pos_of_mul_pos_right h this.le

theorem θc_lt_θ₃ (hθc : θc ≤ β) : θc < θ₃ := hθc.trans_lt β_lt_θ₃

/-- The comparison `G₃(β) < T(β)` at `β = arccos (-3/4)`: the three-phase sofa is already
smaller than the teardrop at `β` (Theorem 13.6.5(b) with the numerical crossing
`θc ≈ 136.672° < β ≈ 138.59°`; the paper places `θc` below `θ₊ < β` by Lemma 15.3.2). -/
def GapNegAtβ : Prop := G3 β < Tarea β

/-- `θc < β`, from Theorem 13.6.1(e) and the comparison at `β`. -/
theorem θc_lt_β (hG : G3StrictAnti) (hgap : GapNegAtβ) : θc < β := by
  by_contra hle
  push Not at hle
  have h0 := G3_θc hG
  rcases hle.lt_or_eq with hlt | heq
  · have := gap_strictAntiOn hG β_mem (θc_mem hG) hlt
    simp only at this
    unfold GapNegAtβ at hgap
    linarith
  · rw [← heq] at h0
    unfold GapNegAtβ at hgap
    linarith

/-- `θ₊ = arccos (1 − √3)` of Section 15.3.2. -/
def θplus : ℝ := arccos (1 - sqrt 3)

lemma θplus_lt_β : θplus < β := by
  have h3 : sqrt 3 < 7 / 4 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have h3' : 0 ≤ sqrt 3 := sqrt_nonneg 3
  exact arccos_lt_arccos (by norm_num) (by linarith) (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3
    by norm_num)])

/-- The bound `θc < θ₊` of the paper (Lemma 15.3.2 with Theorem 13.6.5(b)) implies `θc ≤ β`. -/
theorem θc_le_β_of_lt_θplus (h : θc < θplus) : θc ≤ β := (h.trans θplus_lt_β).le

/-- The final form for the three-phase construction: given Theorem 13.6.1(e) and the
comparison at `β`, `λs² − 1 = s² G(0) > 0` on `[θ₂, θc]`, and `θc < θ₃`. -/
theorem m₃_pos_on_θ₂_θc (hG : G3StrictAnti) (hgap : GapNegAtβ) :
    (∀ θ ∈ Icc θ₂ θc, 0 < m₃ θ) ∧ θc < θ₃ :=
  ⟨m₃_pos_of_θc_le (θc_lt_β hG hgap).le, θc_lt_θ₃ (θc_lt_β hG hgap).le⟩

/-! ## Strict decrease, given the monotonicity of the matched speed -/

/-- The matched speed `U = 1 + G₁` decreases on `I₃`. This is the statement
"`U′ = −∂θH₃/∂uH₃ < 0`" in the proof of Theorem 13.6.1(b)–(d), which rests on Lemma 15.2.2
(`∂θH₃ > 0` for `u ≥ √3`) and Lemma 15.2.3 (`U > √3` on `I₃`). -/
def MatchedSpeedAntitone : Prop := AntitoneOn Uspeed threePhaseRange

/-- `φ_u(c) = u²(1 − c²)² + (c² − c)(1 − c²) = (λs²)²` increases in `c` on `[-1, -1/3]` for
`u > 1`; in the paper's variable `𝖺 = -c`, `∂𝖺 (s²W)² = (1 + 𝖺)[1 − 3𝖺 − 4𝖺(1 − 𝖺)(u² − 1)] < 0`. -/
lemma phi_strictMonoOn {u : ℝ} (hu : 1 < u) :
    StrictMonoOn (fun c : ℝ => u ^ 2 * (1 - c ^ 2) ^ 2 + (c ^ 2 - c) * (1 - c ^ 2))
      (Icc (-1) (-(1 / 3))) := by
  have hd : ∀ c : ℝ, HasDerivAt (fun c : ℝ => u ^ 2 * (1 - c ^ 2) ^ 2 + (c ^ 2 - c) * (1 - c ^ 2))
      ((1 - c) * (1 + c) * (-4 * c * u ^ 2 + 2 * c - 1) - 2 * c * (c ^ 2 - c)) c := by
    intro c
    have h1 : HasDerivAt (fun c : ℝ => 1 - c ^ 2) (-(2 * c)) c := by
      have := (hasDerivAt_pow 2 c).const_sub 1
      refine this.congr_deriv ?_; push_cast; ring
    have h2 : HasDerivAt (fun c : ℝ => c ^ 2 - c) (2 * c - 1) c := by
      have := (hasDerivAt_pow 2 c).sub (hasDerivAt_id c)
      refine this.congr_deriv ?_; push_cast; simp
    have := ((h1.fun_pow 2).const_mul (u ^ 2)).add (h2.mul h1)
    refine this.congr_deriv ?_
    push_cast; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun c _ => (hd c).continuousAt.continuousWithinAt) ?_
  intro c hc
  rw [interior_Icc] at hc
  rw [(hd c).deriv]
  obtain ⟨hc1, hc2⟩ := hc
  have hu2 : 1 < u ^ 2 := by nlinarith
  have h1 : 0 < (1 - c) * (1 + c) := by nlinarith
  -- `(1 + 𝖺)[4𝖺(1 − 𝖺)u² − 1 − 𝖺 + 4𝖺²]` with `𝖺 = -c`
  have e : (1 - c) * (1 + c) * (-4 * c * u ^ 2 + 2 * c - 1) - 2 * c * (c ^ 2 - c) =
      (1 + -c) * (4 * (-c) * (1 - -c) * u ^ 2 - 1 - -c + 4 * c ^ 2) := by ring
  rw [e]
  have : 0 < 4 * (-c) * (1 - -c) * (u ^ 2 - 1) := by
    have : 0 < -c := by linarith
    have : 0 < 1 - -c := by linarith
    have : 0 < u ^ 2 - 1 := by linarith
    positivity
  apply mul_pos (by linarith)
  nlinarith

/-- **Theorem 13.6.1(c)**, first half: `λs² − 1` is strictly decreasing on `I₃`, given the
monotonicity of the matched speed. -/
theorem m₃_strictAntiOn (hU : MatchedSpeedAntitone) : StrictAntiOn m₃ threePhaseRange := by
  intro x hx y hy hxy
  obtain ⟨hx1, hx2, -⟩ := mem_range_bounds hx
  obtain ⟨hy1, hy2, -⟩ := mem_range_bounds hy
  have hcx : cos x ≤ -(1 / 3) := by
    rw [← cos_arccos_third]
    exact cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hx2.le hx.1
  have hcxy : cos y < cos x :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hy2.le hxy
  have hcy1 : -1 ≤ cos y := neg_one_le_cos y
  have hUx := one_lt_Uspeed hx1 hx2
  have hUy := one_lt_Uspeed hy1 hy2
  have hUxy : Uspeed y ≤ Uspeed x := hU hx hy hxy.le
  have hsx : sin x ^ 2 = 1 - cos x ^ 2 := by linarith [sin_sq_add_cos_sq x]
  have hsy : sin y ^ 2 = 1 - cos y ^ 2 := by linarith [sin_sq_add_cos_sq y]
  have ex : (lam3 x (threePhaseAngle x) * sin x ^ 2) ^ 2 =
      Uspeed x ^ 2 * (1 - cos x ^ 2) ^ 2 + (cos x ^ 2 - cos x) * (1 - cos x ^ 2) := by
    rw [sq_lam_mul hx1 hx2, show sin x ^ 4 = (sin x ^ 2) ^ 2 by ring, hsx]
  have ey : (lam3 y (threePhaseAngle y) * sin y ^ 2) ^ 2 =
      Uspeed y ^ 2 * (1 - cos y ^ 2) ^ 2 + (cos y ^ 2 - cos y) * (1 - cos y ^ 2) := by
    rw [sq_lam_mul hy1 hy2, show sin y ^ 4 = (sin y ^ 2) ^ 2 by ring, hsy]
  have hφ := phi_strictMonoOn hUx ⟨hcy1, hcxy.le.trans hcx⟩ ⟨by linarith, hcx⟩ hcxy
  simp only at hφ
  have hU2 : Uspeed y ^ 2 ≤ Uspeed x ^ 2 := by nlinarith
  have hmono : Uspeed y ^ 2 * (1 - cos y ^ 2) ^ 2 ≤ Uspeed x ^ 2 * (1 - cos y ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hU2 (sq_nonneg _)
  have hsq : (lam3 y (threePhaseAngle y) * sin y ^ 2) ^ 2 <
      (lam3 x (threePhaseAngle x) * sin x ^ 2) ^ 2 := by
    rw [ex, ey]; linarith
  have hpx := lam_mul_pos hx1 hx2
  have hpy := lam_mul_pos hy1 hy2
  unfold m₃
  nlinarith

/-- **Theorem 13.6.1(c)**, second half: `λs² − 1` has exactly one zero in `I₃`, given the
monotonicity of the matched speed. -/
theorem theta3_existsUnique (hU : MatchedSpeedAntitone) : ∃! x, Theta3Spec x :=
  ⟨θ₃, theta3Spec_θ₃, fun _ hy =>
    (m₃_strictAntiOn hU).injOn hy.1 theta3Spec_θ₃.1 (hy.2.trans theta3Spec_θ₃.2.symm)⟩

theorem m₃_pos_of_lt_θ₃ (hU : MatchedSpeedAntitone) {θ : ℝ} (hθ : θ ∈ threePhaseRange)
    (hlt : θ < θ₃) : 0 < m₃ θ := by
  have := m₃_strictAntiOn hU hθ theta3Spec_θ₃.1 hlt
  linarith [theta3Spec_θ₃.2]

theorem m₃_neg_of_θ₃_lt (hU : MatchedSpeedAntitone) {θ : ℝ} (hθ : θ ∈ threePhaseRange)
    (hlt : θ₃ < θ) : m₃ θ < 0 := by
  have := m₃_strictAntiOn hU theta3Spec_θ₃.1 hθ hlt
  linarith [theta3Spec_θ₃.2]

end Theta3

end AngledSofa
