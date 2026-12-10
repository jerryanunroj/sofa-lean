import SofaProof.ObtuseMono.AreaDeriv2Core

/-!
# Green's formulas for the cap and the `D`-tail (`ObtuseCapGreen`, `ObtuseTailGreen`)

On each piece between two consecutive breakpoints of the density table (13.3), `ρ_β` is
`p + q F` with constants `p, q` (Definition 13.3.1).  Both weights `∂_t (-c_{β,2}) = ρ_β sin t`
(the cap) and `∂_t E_{D,2} = (1 - ρ_β) sin t` (the `D`-tail) have the form `(c - σ ρ_β) sin t`
with `(c, σ) = (0, -1)` or `(1, 1)`, and the integrated function is `c_{β,1} + c sin t`
(`c_{β,1}` or `E_{D,1}`).  On a piece, Green's formula along the curve
(`AcuteMono.hasDerivAt_greenPrim`) gives `-∫ (p + q F) Ẏ·u_β` plus end terms (`pieceO`): the
arm terms cancel since `∂_θ c_β = Ẏ - ∂_θ f(θ - t) (cos t, sin t)` and `u_β ⊥ (cos t, sin t)`.

The cap `A = ∫_0^{θ-φ} ρ_β sin t (m - c_{β,1}) = m - ∑ ∫ c_{β,1} (p + q F) sin t` uses
`∫_0^{θ-φ} ρ_β sin = 1` (`capO_split`); the end terms telescope to the fixed heights
`c_{β,2}(0) = 1` and `c_{β,2}(θ - φ) = 0` (Lemma 13.2.4(d), Lemma 13.3.2).  The `D`-tail
`B = m E_{D,2}(ψ) - ∑ ∫ E_{D,1} (p + q F) sin t` uses `E_{D,2}(0) = 0` (`tailO_split`).
This proves `ObtuseCapGreen` and `ObtuseTailGreen` (Lemma 9.6.7 along `c_β` and `E_D`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory ObtuseFive FiveSofa
open AcuteMono (ULip KK dotA dotB hasDerivAt_greenPrim hasDerivAt_along_const)
open scoped NNReal Interval

/-! ## Splitting the cap and the tail at the breakpoints -/

namespace SliceHyp

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : SliceHyp θ f φ ψ a b B)
include S

theorem memφ : φ ∈ Icc 0 θ := ⟨S.hφ.le, by linarith [S.hφm, S.h0]⟩

/-- The cap with `m` taken out and split at the breakpoints `φ`, `ψ`. -/
theorem capO_split (m : ℝ) :
    ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t * (m - Cb1 θ f t) =
      m - ((∫ t in (0 : ℝ)..φ, (Cb1 θ f t + 0 * sin t) * ((1 / 2 + 0 * Fa θ f t) * sin t)) +
        (∫ t in φ..ψ, (Cb1 θ f t + 0 * sin t) * ((1 / 2 + 1 / 2 * Fa θ f t) * sin t)) +
        ∫ t in ψ..θ - φ, (Cb1 θ f t + 0 * sin t) * ((0 + 1 * Fa θ f t) * sin t)) := by
  have hC : Continuous fun t => Cb1 θ f t * sin t := (continuous_Cb1 S.hf).mul continuous_sin
  have i1 := S.ii_rho_mul' hC S.mem0 S.memφ
  have i2 := S.ii_rho_mul' hC S.memφ S.memψ
  have i3 := S.ii_rho_mul' hC S.memψ S.memχ
  have e0 : ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t * (m - Cb1 θ f t) =
      m * (∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t) -
        ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * (Cb1 θ f t * sin t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((S.ii_rho_mul' continuous_sin S.mem0 S.memχ).const_mul m) (S.ii_rho_mul' hC S.mem0 S.memχ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e0, S.integral_rho_sin, mul_one,
    ← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3,
    integral_congr_Ioo S.hφ.le (g := fun t => rhoB θ φ ψ f t * (Cb1 θ f t * sin t))
      (k := fun t => (Cb1 θ f t + 0 * sin t) * ((1 / 2 + 0 * Fa θ f t) * sin t))
      (fun t ht => by rw [S.rho_I ht.2]; ring),
    integral_congr_Ioo S.hφψ (g := fun t => rhoB θ φ ψ f t * (Cb1 θ f t * sin t))
      (k := fun t => (Cb1 θ f t + 0 * sin t) * ((1 / 2 + 1 / 2 * Fa θ f t) * sin t))
      (fun t ht => by rw [S.rho_II ht.1.le ht.2.le]; ring),
    integral_congr_Ioo S.hψχ (g := fun t => rhoB θ φ ψ f t * (Cb1 θ f t * sin t))
      (k := fun t => (Cb1 θ f t + 0 * sin t) * ((0 + 1 * Fa θ f t) * sin t))
      (fun t ht => by rw [S.rho_III ht.1 ht.2.le]; ring)]
  ring

/-- The target of the cap formula, split at the breakpoints. -/
theorem capO_target {w : ℝ → ℝ} (hw : Continuous w) (m : ℝ) :
    ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * (m * sin t + w t) =
      m + ((∫ t in (0 : ℝ)..φ, (1 / 2 + 0 * Fa θ f t) * w t) +
        (∫ t in φ..ψ, (1 / 2 + 1 / 2 * Fa θ f t) * w t) +
        ∫ t in ψ..θ - φ, (0 + 1 * Fa θ f t) * w t) := by
  have i1 := S.ii_rho_mul' hw S.mem0 S.memφ
  have i2 := S.ii_rho_mul' hw S.memφ S.memψ
  have i3 := S.ii_rho_mul' hw S.memψ S.memχ
  have e0 : ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * (m * sin t + w t) =
      m * (∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * sin t) +
        ∫ t in (0 : ℝ)..θ - φ, rhoB θ φ ψ f t * w t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((S.ii_rho_mul' continuous_sin S.mem0 S.memχ).const_mul m) (S.ii_rho_mul' hw S.mem0 S.memχ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e0, S.integral_rho_sin, mul_one,
    ← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3,
    integral_congr_Ioo S.hφ.le (g := fun t => rhoB θ φ ψ f t * w t)
      (k := fun t => (1 / 2 + 0 * Fa θ f t) * w t)
      (fun t ht => by rw [S.rho_I ht.2]; ring),
    integral_congr_Ioo S.hφψ (g := fun t => rhoB θ φ ψ f t * w t)
      (k := fun t => (1 / 2 + 1 / 2 * Fa θ f t) * w t)
      (fun t ht => by rw [S.rho_II ht.1.le ht.2.le]; ring),
    integral_congr_Ioo S.hψχ (g := fun t => rhoB θ φ ψ f t * w t)
      (k := fun t => (0 + 1 * Fa θ f t) * w t)
      (fun t ht => by rw [S.rho_III ht.1 ht.2.le]; ring)]
  ring

omit S in
theorem ED2_zero : ED2 θ f 0 = 0 := by simp [ED2, Cb2, Y2_zero]

/-- `∫_0^ψ (1 - ρ_β) sin = E_{D,2}(ψ)`. -/
theorem integral_one_sub_rho_sin :
    ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t = ED2 θ f ψ := by
  rw [integral_eq_sub_off S.hB S.memψ.1 (continuous_ED2 S.hf).continuousOn
    (fun t ht hB => S.hED2 t ⟨ht.1, ht.2.trans S.D.hψθ⟩ hB)
    (S.ii_one_sub_rho_mul continuous_sin S.mem0 S.memψ), ED2_zero, sub_zero]

/-- The `D`-tail with `m` taken out and split at the breakpoint `φ`. -/
theorem tailO_split (m : ℝ) :
    ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (m - ED1 θ f t) =
      m * ED2 θ f ψ - ((∫ t in (0 : ℝ)..φ,
          (Cb1 θ f t + 1 * sin t) * ((1 / 2 + 0 * Fa θ f t) * sin t)) +
        ∫ t in φ..ψ, (Cb1 θ f t + 1 * sin t) * ((1 / 2 + -1 / 2 * Fa θ f t) * sin t)) := by
  have hC : Continuous fun t => ED1 θ f t * sin t := (continuous_ED1 S.hf).mul continuous_sin
  have i1 := S.ii_one_sub_rho_mul hC S.mem0 S.memφ
  have i2 := S.ii_one_sub_rho_mul hC S.memφ S.memψ
  have e0 : ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (m - ED1 θ f t) =
      m * (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t) -
        ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * (ED1 θ f t * sin t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((S.ii_one_sub_rho_mul continuous_sin S.mem0 S.memψ).const_mul m)
      (S.ii_one_sub_rho_mul hC S.mem0 S.memψ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e0, S.integral_one_sub_rho_sin,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    integral_congr_Ioo S.hφ.le (g := fun t => (1 - rhoB θ φ ψ f t) * (ED1 θ f t * sin t))
      (k := fun t => (Cb1 θ f t + 1 * sin t) * ((1 / 2 + 0 * Fa θ f t) * sin t))
      (fun t ht => by simp only [ED1]; rw [S.rho_I ht.2]; ring),
    integral_congr_Ioo S.hφψ (g := fun t => (1 - rhoB θ φ ψ f t) * (ED1 θ f t * sin t))
      (k := fun t => (Cb1 θ f t + 1 * sin t) * ((1 / 2 + -1 / 2 * Fa θ f t) * sin t))
      (fun t ht => by simp only [ED1]; rw [S.rho_II ht.1.le ht.2.le]; ring)]

/-- The target of the tail formula, split at the breakpoint `φ`. -/
theorem tailO_target {w : ℝ → ℝ} (hw : Continuous w) (m : ℝ) :
    ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * (m * sin t + w t) =
      m * ED2 θ f ψ + ((∫ t in (0 : ℝ)..φ, (1 / 2 + 0 * Fa θ f t) * w t) +
        ∫ t in φ..ψ, (1 / 2 + -1 / 2 * Fa θ f t) * w t) := by
  have i1 := S.ii_one_sub_rho_mul hw S.mem0 S.memφ
  have i2 := S.ii_one_sub_rho_mul hw S.memφ S.memψ
  have e0 : ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * (m * sin t + w t) =
      m * (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t) +
        ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * w t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((S.ii_one_sub_rho_mul continuous_sin S.mem0 S.memψ).const_mul m)
      (S.ii_one_sub_rho_mul hw S.mem0 S.memψ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e0, S.integral_one_sub_rho_sin,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    integral_congr_Ioo S.hφ.le (g := fun t => (1 - rhoB θ φ ψ f t) * w t)
      (k := fun t => (1 / 2 + 0 * Fa θ f t) * w t)
      (fun t ht => by rw [S.rho_I ht.2]; ring),
    integral_congr_Ioo S.hφψ (g := fun t => (1 - rhoB θ φ ψ f t) * w t)
      (k := fun t => (1 / 2 + -1 / 2 * Fa θ f t) * w t)
      (fun t ht => by rw [S.rho_II ht.1.le ht.2.le]; ring)]

end SliceHyp

/-! ## Green's formula on a piece -/

section Piece

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
include po hfv

/-- The slice hypotheses at every angle of the branch. -/
theorem sliceO (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) {θ : ℝ}
    (hθ : θ ∈ Ioo (π / 2) θ₂) : ∃ a b, SliceHyp θ (armO θ) (obtuseFivePhaseConstants θ).1
      (obtuseFivePhaseConstants θ).2.1 a b
      (OSetup.breaksD θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1) := by
  obtain ⟨a, b, D⟩ := hσ θ hθ.1 hθ.2
  exact ⟨a, b, sliceHyp_branch po hfv hθ D⟩

variable (hG : GerverSimple) (hO : ObtuseSimple)
include hG hO

/-- **Green's formula on a piece of the cap or of the `D`-tail**: the weight is
`(c - σ ρ_β) sin t = (P + Q F) sin t` and the integrated function is `c_{β,1} + c sin t`,
with `σ² = 1` and `σ c = c`. -/
theorem pieceO (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) {θ₀ : ℝ}
    (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsObtuseCornerVariation θ₀ Y₁ Y₂) {a b : ℝ → ℝ} {a' b' P Q c σ : ℝ}
    (hσ2 : σ * σ = 1) (hcσ : σ * c = c)
    (ha : HasDerivAt a a' θ₀) (hb : HasDerivAt b b' θ₀) (hab : a θ₀ < b θ₀)
    (hρ : ∀ᶠ θ in 𝓝 θ₀, 0 ≤ a θ ∧ b θ < θ ∧ ∀ t ∈ Ioo (a θ) (b θ),
      c - σ * rhoB θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1 (armO θ) t =
        P + Q * Fa θ (armO θ) t) :
    HasDerivAt (fun θ => ∫ t in a θ..b θ,
        (Cb1 θ (armO θ) t + c * sin t) * ((P + Q * Fa θ (armO θ) t) * sin t))
      (-(∫ t in a θ₀..b θ₀, (P + Q * Fa θ₀ (armO θ₀) t) * dotB Y₁ Y₂ t) +
        (Cb1 θ₀ (armO θ₀) (b θ₀) + c * sin (b θ₀)) *
          deriv (fun θ => σ * Cb2 θ (armO θ) (b θ) - c * cos (b θ)) θ₀ -
        (Cb1 θ₀ (armO θ₀) (a θ₀) + c * sin (a θ₀)) *
          deriv (fun θ => σ * Cb2 θ (armO θ) (a θ) - c * cos (a θ)) θ₀) θ₀ := by
  obtain ⟨ha0, hb0, hρ0⟩ := hρ.self_of_nhds
  have OS := oSetup_branch po hfv hθ
  have hf0 : Continuous (armO θ₀) := OS.hf
  obtain ⟨A0, B0, S₀⟩ := sliceO po hfv hσ hθ
  obtain ⟨ε, hε, hsU, hU1, hU2, hUt, hUi, hUa, hUr⟩ := family_ctxO po hfv hG hO hθ hne
  obtain ⟨hUY1, -, hUF, -⟩ :=
    ulip_YO po hfv hsU hU1 hU2 hUt hUi hUa hUr (by linarith [pi_pos, hθ.1])
  have hsn : Metric.ball θ₀ ε ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hε
  have hK : Icc (a θ₀) (b θ₀) ⊆ KK θ₀ := Icc_subset_Icc (by linarith) (by linarith)
  have hI : Icc (a θ₀) (b θ₀) ⊆ Icc 0 θ₀ := Icc_subset_Icc ha0 hb0.le
  have hcosb : ∀ x ∈ KK θ₀, |cos x| ≤ 1 := fun x _ => abs_cos_le_one x
  have hsinb : ∀ x ∈ KK θ₀, |sin x| ≤ 1 := fun x _ => abs_sin_le_one x
  have hUX : ULip (Metric.ball θ₀ ε) (KK θ₀) fun θ t => Cb1 θ (armO θ) t + c * sin t :=
    ((hUY1.sub (hUr.mul (AcuteMono.ULip.ofX hcosb))).add
      ((AcuteMono.ULip.const c).mul (AcuteMono.ULip.ofX hsinb))).congr fun _ _ _ _ => rfl
  have hUW : ULip (Metric.ball θ₀ ε) (KK θ₀) fun θ t => (P + Q * Fa θ (armO θ) t) * sin t :=
    ((AcuteMono.ULip.const P).add ((AcuteMono.ULip.const Q).mul hUF)).mul
      (AcuteMono.ULip.ofX hsinb)
  have hcont : ∀ θ ∈ Metric.ball θ₀ ε, Continuous (armO θ) := fun θ hθ' =>
    continuous_armO_of po hfv (hsU hθ').1
  have hF0 := continuous_Fa (θ := θ₀) hf0
  refine (hasDerivAt_greenPrim (X := fun θ t => Cb1 θ (armO θ) t + c * sin t)
    (W := fun θ t => (P + Q * Fa θ (armO θ) t) * sin t)
    (E := fun θ t => σ * Cb2 θ (armO θ) t - c * cos t)
    (Xd := fun t => Y₁ t - armDRO θ₀ t * cos t)
    (Wd := fun t => Q * FaDO θ₀ t * sin t)
    (Xt := fun t => σ * (P + Q * Fa θ₀ (armO θ₀) t) * cos t)
    (Ed := fun t => σ * (Y₂ t - armDRO θ₀ t * sin t))
    (S := brkO θ₀ ∪ OSetup.breaksD θ₀ (obtuseFivePhaseConstants θ₀).1
      (obtuseFivePhaseConstants θ₀).2.1) hab ha hb hsn (hUX.mono subset_rfl hK)
    (hUW.mono subset_rfl hK) (fun θ hθ' => ?_) (fun θ hθ' => ?_) (fun t ht => ?_)
    (fun t _ => ?_) ((brkO_countable θ₀).union S₀.hB) (fun t ht htS => ?_)
    (fun t _ htS => ?_) (fun t _ htS => ?_) (fun t ht htS => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ (fun t ht htS => ?_)).congr_deriv ?_
  · have := continuous_Cb1 (θ := θ) (hcont θ hθ')
    fun_prop
  · have := continuous_Fa (θ := θ) (hcont θ hθ')
    fun_prop
  · -- joint continuity of `c_{β,1} + c sin t`
    have h1 := (hY.2.2.1 t (hI ht)).continuousAt
    have hR : ContinuousAt (fun z : ℝ × ℝ => armO z.1 (z.1 - z.2)) (θ₀, t) := by
      have := continuousAt_armO po hfv (x := θ₀ - t) hθ hne
      exact ContinuousAt.comp (g := fun q : ℝ × ℝ => armO q.1 q.2)
        (f := fun z : ℝ × ℝ => (z.1, z.1 - z.2)) this (by fun_prop)
    simp only [Cb1]
    exact (h1.sub (hR.mul (by fun_prop))).add (by fun_prop)
  · exact (continuousAt_const.add (continuousAt_const.mul
      (continuousAt_Fa_jointO po hfv hθ hne t))).mul (by fun_prop)
  · -- `∂_θ (c_{β,1} + c sin t)`
    have hR := hasDerivAt_armO_refl po hfv hG hO hθ hne (fun h => htS (Or.inl h))
    exact ((hasDerivAt_along_const (hY.2.2.1 t (hI ht))).sub
      (hR.mul_const (cos t))).add_const (c * sin t)
  · have hFd := (hasDerivAt_Fa_fixedO po hfv hG hO hθ hne (fun h => htS (Or.inl h))).1
    exact ((hFd.const_mul Q).const_add P).mul_const (sin t)
  · have hFc := (hasDerivAt_Fa_fixedO po hfv hG hO hθ hne (fun h => htS (Or.inl h))).2
    exact (continuousAt_const.mul hFc).mul continuous_sin.continuousAt
  · -- `∂_t (c_{β,1} + c sin t)`
    have htI : t ∈ Ioo 0 θ₀ := ⟨ha0.trans_lt ht.1, ht.2.trans hb0⟩
    have h := hρ0 t ht
    exact ((S₀.hasDerivAt_Cb1 htI (fun h => htS (Or.inr h))).add
      ((hasDerivAt_sin t).const_mul c)).congr_deriv (by
        linear_combination (σ * cos t) * h +
          (rhoB θ₀ (obtuseFivePhaseConstants θ₀).1 (obtuseFivePhaseConstants θ₀).2.1
            (armO θ₀) t * cos t) * hσ2 - cos t * hcσ)
  · -- the primitive relation
    filter_upwards [hρ, Ioo_mem_nhds hθ.1 hθ.2] with θ hρθ hθ' u hu v hv
    obtain ⟨ha0', hb0', hρθ⟩ := hρθ
    obtain ⟨A', B', S'⟩ := sliceO po hfv hσ hθ'
    have hfθ : Continuous (armO θ) := S'.hf
    have hFθ := continuous_Fa (θ := θ) hfθ
    have hC2 := continuous_Cb2 (θ := θ) hfθ
    refine (integral_eq_of_hasDerivAt_off_countable (fun t => σ * Cb2 θ (armO θ) t - c * cos t)
      (fun t => (P + Q * Fa θ (armO θ) t) * sin t) S'.hB
      (Continuous.continuousOn (by fun_prop)) (fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    have htI : t ∈ Ioo (a θ) (b θ) :=
      ⟨(le_min hu.1 hv.1).trans_lt ht.1.1, ht.1.2.trans_le (max_le hu.2 hv.2)⟩
    have ht0 : t ∈ Ioo 0 θ := ⟨ha0'.trans_lt htI.1, htI.2.trans hb0'⟩
    exact (((S'.hasDerivAt_Cb2 ht0 ht.2).const_mul σ).sub
      ((hasDerivAt_cos t).const_mul c)).congr_deriv (by
        linear_combination (sin t) * hρθ t htI)
  · -- `∂_θ (σ c_{β,2} - c cos t)`
    have hR := hasDerivAt_armO_refl po hfv hG hO hθ hne (fun h => htS (Or.inl h))
    exact (((hasDerivAt_along_const (hY.2.2.2 t (hI (Ioo_subset_Icc_self ht)))).sub
      (hR.mul_const (sin t))).const_mul σ).sub_const (c * cos t)
  · -- the bulk term
    have hbulk : ∀ t, (Y₁ t - armDRO θ₀ t * cos t) * ((P + Q * Fa θ₀ (armO θ₀) t) * sin t) -
        σ * (P + Q * Fa θ₀ (armO θ₀) t) * cos t * (σ * (Y₂ t - armDRO θ₀ t * sin t)) =
        -((P + Q * Fa θ₀ (armO θ₀) t) * dotB Y₁ Y₂ t) := fun t => by
      simp only [dotB]
      linear_combination (-(P + Q * Fa θ₀ (armO θ₀) t) * cos t *
        (Y₂ t - armDRO θ₀ t * sin t)) * hσ2
    simp only [hbulk, intervalIntegral.integral_neg]

end Piece

end AngledSofa.ObtuseMono
