import SofaProof.ObtuseFive.JacobianLin
import SofaProof.FivePhase.Crossing

/-!
# Simplicity of the Gerver-type roots: reduction to the plane (Lemma 16.4.2)

The proof of Lemma 16.4.2 replaces `λ` by the offset `d = f(φ) - τ` (invertibly, since
`∂d/∂λ = sin φ > 0`), and the junction and the two moments by the residuals `P`, `N`, `T` of
Lemma A.2.1 ("Equating the two formulas for `f(φ)` replaces `λ` by `κ` invertibly ... these
changes preserve the rank at a zero"). Here we prove this reduction:

* for `0 < φ < ψ < θ/2` the Gerver system is `PhiG = ΨG ∘ σG`, with
  `σG (φ, ψ, λ) = (φ, ψ, d)` and
  `ΨG (φ, ψ, d) = ((Pnum - d m) / sin φ, s N - c T, c N + s T)`, where `m = slopeP` and
  `N = NC`, `T = TC` are the closed forms of the acute residuals (`phiG_eq_ΨG`);
* at a Gerver root the partial Jacobian of `PhiG` is injective as soon as the Jacobian of
  `(N, T)` in `(φ, ψ)` along the continuity equation `d = dOf (φ, ψ)` is nonsingular
  (`gerverSimple_of_jac2`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology MeasureTheory AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-- The sine moment in the reflected variable, for the offset `d`. -/
def gsI (θ φ ψ d : ℝ) : ℝ := ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (θ - x - φ)

/-- The cosine moment residual in the reflected variable, for the offset `d`. -/
def gsR (θ φ ψ d : ℝ) : ℝ := (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (θ - x - φ)) - d

theorem gs_split {θ φ ψ d : ℝ} (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * w x) =
      (∫ x in ψ..θ - ψ, (midArm θ φ d x / sin θ - 1) * w x) +
        ∫ x in θ - ψ..θ - φ, ((d * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ - 1) * w x := by
  have hF := continuous_Fx θ φ ψ d
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - ψ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hψ] at hx
    simp only [Fx_of_le hx.2]
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [Fx_of_ge hx.1]

/-- The two pieces of the Gerver moments in the reflected variable. -/
theorem gs_pieces {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0) (w : ℝ → ℝ) :
    (∫ t in φ..ψ, yIV (θ, φ, ψ, lam) t * w (θ - t)) =
        ∫ x in θ - ψ..θ - φ, ((((fI θ lam φ - tan (θ / 2)) * Bcoef θ φ ψ x + Ccoef θ φ ψ x) /
          sin θ) - 1) * w x ∧
      (∫ t in ψ..θ - ψ, yM (θ, φ, ψ, lam) t * w (θ - t)) =
        ∫ x in ψ..θ - ψ, (midArm θ φ (fI θ lam φ - tan (θ / 2)) x / sin θ - 1) * w x := by
  constructor
  · have h := intervalIntegral.integral_comp_sub_left
      (fun x => ((((fI θ lam φ - tan (θ / 2)) * Bcoef θ φ ψ x + Ccoef θ φ ψ x) / sin θ) - 1) *
        w x) θ (a := φ) (b := ψ)
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [yIV, fIV_sub_tan_half hs]
  · have h := intervalIntegral.integral_comp_sub_left
      (fun x => (midArm θ φ (fI θ lam φ - tan (θ / 2)) x / sin θ - 1) * w x) θ
      (a := ψ) (b := θ - ψ)
    rw [sub_sub_cancel] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [yM, fMid_sub_tan_half hs, midArm]

theorem MIG_eq {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    MIG (θ, φ, ψ, lam) = gsI θ φ ψ (fI θ lam φ - tan (θ / 2)) := by
  obtain ⟨h1, h2⟩ := gs_pieces (φ := φ) (ψ := ψ) (lam := lam) hs (fun x => sin (θ - x - φ))
  simp only [sub_sub_cancel] at h1 h2
  rw [MIG, gsI, gs_split hφψ hψ _ (by fun_prop)]
  simp only
  rw [h1, h2, add_comm]

theorem MRG_eq {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    MRG (θ, φ, ψ, lam) = gsR θ φ ψ (fI θ lam φ - tan (θ / 2)) := by
  obtain ⟨h1, h2⟩ := gs_pieces (φ := φ) (ψ := ψ) (lam := lam) hs (fun x => cos (θ - x - φ))
  simp only [sub_sub_cancel] at h1 h2
  rw [MRG, gsR, gs_split hφψ hψ _ (by fun_prop)]
  simp only
  rw [h1, h2, add_comm]

/-- The rotation of Section 10.5 for an arbitrary offset: `N = c R + s I`, `T = s R - c I`. -/
theorem NC_TC_rot {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (d : ℝ) :
    NC θ φ ψ d = cos θ * gsR θ φ ψ d + sin θ * gsI θ φ ψ d ∧
      TC θ φ ψ d = sin θ * gsR θ φ ψ d - cos θ * gsI θ φ ψ d := by
  rw [← Ngen_eq_NC hs hφψ hψ d, ← Tgen_eq_TC hs hφψ hψ d, gsR, gsI]
  have hF := continuous_Fx θ φ ψ d
  constructor
  · have e : ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (x + φ) =
        cos θ * (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (θ - x - φ)) +
          sin θ * ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (θ - x - φ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have : cos (x + φ) = cos θ * cos (θ - x - φ) + sin θ * sin (θ - x - φ) := by
        rw [← cos_sub]; ring_nf
      simp only [this]; ring
    rw [e]; ring
  · have e : ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x + φ) =
        sin θ * (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (θ - x - φ)) -
          cos θ * ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (θ - x - φ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have : sin (x + φ) = sin θ * cos (θ - x - φ) - cos θ * sin (θ - x - φ) := by
        rw [← sin_sub]; ring_nf
      simp only [this]; ring
    rw [e]; ring

/-! ## The Gerver system in the coordinates `(φ, ψ, d)` -/

/-- The numerator of the continuity equation (P): `sin φ · J_G = Pnum - d · slopeP`. -/
def Pnum (θ φ ψ : ℝ) : ℝ := Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2

/-- The Gerver system in the coordinates `q = (φ, ψ, d)`. -/
def ΨG (θ : ℝ) (q : E3) : E3 :=
  ((Pnum θ q.1 q.2.1 - q.2.2 * slopeP θ q.1 q.2.1) / sin q.1,
    sin θ * NC θ q.1 q.2.1 q.2.2 - cos θ * TC θ q.1 q.2.1 q.2.2,
    cos θ * NC θ q.1 q.2.1 q.2.2 + sin θ * TC θ q.1 q.2.1 q.2.2)

/-- The change of coordinates `(φ, ψ, λ) ↦ (φ, ψ, d)`, `d = f(φ) - τ`. -/
def σG (θ : ℝ) (c : E3) : E3 := (c.1, c.2.1, fI θ c.2.2 c.1 - tan (θ / 2))

theorem phiG_eq_ΨG {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0) (hsφ : sin φ ≠ 0) (hφψ : φ ≤ ψ)
    (hψ : ψ ≤ θ - ψ) : PhiG (θ, φ, ψ, lam) = ΨG θ (σG θ (φ, ψ, lam)) := by
  obtain ⟨hN, hT⟩ := NC_TC_rot hs hφψ hψ (fI θ lam φ - tan (θ / 2))
  have hJ := sin_mul_junction_defect (φ := φ) (ψ := ψ) (lam := lam) hs
  have h1 := sin_sq_add_cos_sq θ
  simp only [PhiG, ΨG, σG]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [JG]
    rw [eq_div_iff hsφ, Pnum, slopeP]
    linear_combination hJ
  · simp only
    rw [MIG_eq hs hφψ hψ, hN, hT]
    linear_combination (-gsI θ φ ψ (fI θ lam φ - tan (θ / 2))) * h1
  · simp only
    rw [MRG_eq hs hφψ hψ, hN, hT]
    linear_combination (-gsR θ φ ψ (fI θ lam φ - tan (θ / 2))) * h1

theorem differentiableAt_ΨG (θ : ℝ) {q : E3} (hq : sin q.1 ≠ 0) :
    DifferentiableAt ℝ (ΨG θ) q := by
  have hg : Differentiable ℝ (fun q : E3 => ((q.1, q.2.1) : ℝ × ℝ)) := by fun_prop
  have hB : Differentiable ℝ (fun q : E3 => Bcoef θ q.1 q.2.1 (θ - q.1)) :=
    (differentiable_Bdiag θ).comp hg
  have hC : Differentiable ℝ (fun q : E3 => Ccoef θ q.1 q.2.1 (θ - q.1)) :=
    (differentiable_Cdiag θ).comp hg
  have hF : Differentiable ℝ (fun q : E3 => F0 θ q.1 q.2.1) :=
    (differentiable_F0_two θ).comp hg
  have hB' := hB q
  have hC' := hC q
  have hF' := hF q
  unfold ΨG Pnum slopeP NC TC midArm
  fun_prop (disch := exact hq)

theorem differentiable_σG (θ : ℝ) : Differentiable ℝ (σG θ) := by
  unfold σG fI
  fun_prop

/-- The open Gerver region, as a set of `c = (φ, ψ, λ)` at a fixed angle. -/
def ΩGθ (θ : ℝ) : Set E3 := {c | 0 < c.1 ∧ c.1 < c.2.1 ∧ c.2.1 < θ / 2}

theorem isOpen_ΩGθ (θ : ℝ) : IsOpen (ΩGθ θ) := by
  unfold ΩGθ
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd.fst).inter
      (isOpen_lt continuous_snd.fst continuous_const))

/-- **The partial Jacobian of the Gerver system through the coordinates `(φ, ψ, d)`.** -/
theorem partialC_PhiG_eq {θ : ℝ} (hθ : θ ∈ AngW) {c₀ : E3} (hc : c₀ ∈ ΩGθ θ) :
    partialC PhiG (θ, c₀) = (fderiv ℝ (ΨG θ) (σG θ c₀)).comp (fderiv ℝ (σG θ) c₀) := by
  have hs : sin θ ≠ 0 := (sin_pos_W hθ).ne'
  have hθπ : θ < π := by linarith [hθ.2, pi_pos]
  have hSP : (θ, c₀) ∈ SP := hθ
  have hdiff : DifferentiableAt ℝ PhiG (θ, c₀) :=
    (contDiffOn_PhiG.contDiffAt (isOpen_SP.mem_nhds hSP)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun c => PhiG (θ, c)) (partialC PhiG (θ, c₀)) c₀ :=
    hdiff.hasFDerivAt.comp c₀ (hasFDerivAt_prodMk_right θ c₀)
  have hc' : 0 < c₀.1 ∧ c₀.1 < c₀.2.1 ∧ c₀.2.1 < θ / 2 := hc
  have hsφ : sin (σG θ c₀).1 ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hc'.1 (by linarith [hc'.2.1, hc'.2.2])).ne'
  have h2 : HasFDerivAt (fun c => ΨG θ (σG θ c))
      ((fderiv ℝ (ΨG θ) (σG θ c₀)).comp (fderiv ℝ (σG θ) c₀)) c₀ :=
    (differentiableAt_ΨG θ hsφ).hasFDerivAt.comp c₀ (differentiable_σG θ c₀).hasFDerivAt
  have heq : (fun c => PhiG (θ, c)) =ᶠ[𝓝 c₀] fun c => ΨG θ (σG θ c) := by
    filter_upwards [(isOpen_ΩGθ θ).mem_nhds hc] with c hc'
    obtain ⟨φ, ψ, lam⟩ := c
    obtain ⟨h0, h1, h2⟩ := hc'
    simp only at h0 h1 h2
    exact phiG_eq_ΨG hs (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne' h1.le (by linarith)
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-! ## Directional derivatives -/

theorem gs_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {w d : E}
    (hf : DifferentiableAt ℝ f w) {A : F}
    (h : HasDerivAt (fun r : ℝ => f (w + r • d)) A 0) : fderiv ℝ f w d = A := by
  have hl : HasDerivAt (fun r : ℝ => w + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have h1 : HasDerivAt (fun r : ℝ => f (w + r • d)) (fderiv ℝ f w d) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h1.unique h

theorem gs_line (x a : ℝ) : HasDerivAt (fun r : ℝ => x + r * a) a 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x

theorem fderiv_σG_apply (θ : ℝ) (c δ : E3) :
    fderiv ℝ (σG θ) c δ = (δ.1, δ.2.1,
      (-sin c.1 / (2 * sin θ) + c.2.2 * cos c.1) * δ.1 + sin c.1 * δ.2.2) := by
  apply gs_fderiv_apply (differentiable_σG θ c)
  have e : (fun r : ℝ => σG θ (c + r • δ)) = fun r => (c.1 + r * δ.1, c.2.1 + r * δ.2.1,
      (1 + cos (c.1 + r * δ.1)) / (2 * sin θ) + (c.2.2 + r * δ.2.2) * sin (c.1 + r * δ.1) -
        tan (θ / 2)) := by
    funext r; simp [σG, fI]
  rw [e]
  have h1 := gs_line c.1 δ.1
  have h3 := ((((h1.cos).const_add 1).div_const (2 * sin θ)).add
    ((gs_line c.2.2 δ.2.2).mul h1.sin)).sub_const (tan (θ / 2))
  refine (h1.prodMk ((gs_line c.2.1 δ.2.1).prodMk h3)).congr_deriv ?_
  simp only [zero_mul, add_zero]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ring

theorem NC_add (θ φ ψ d r : ℝ) : NC θ φ ψ (d + r) = NC θ φ ψ d + r * NdOf θ φ ψ := by
  unfold NC NdOf midArm; ring

theorem TC_add (θ φ ψ d r : ℝ) : TC θ φ ψ (d + r) = TC θ φ ψ d + r * TdOf θ φ ψ := by
  unfold TC TdOf midArm; ring

/-- The `d`-column of the Jacobian of `ΨG`. -/
theorem fderiv_ΨG_d {θ : ℝ} {q : E3} (hq : sin q.1 ≠ 0) :
    fderiv ℝ (ΨG θ) q (0, 0, 1) = (-slopeP θ q.1 q.2.1 / sin q.1,
      sin θ * NdOf θ q.1 q.2.1 - cos θ * TdOf θ q.1 q.2.1,
      cos θ * NdOf θ q.1 q.2.1 + sin θ * TdOf θ q.1 q.2.1) := by
  apply gs_fderiv_apply (differentiableAt_ΨG θ hq)
  have e : (fun r : ℝ => ΨG θ (q + r • ((0, 0, 1) : E3))) = fun r =>
      ((Pnum θ q.1 q.2.1 - (q.2.2 + r) * slopeP θ q.1 q.2.1) / sin q.1,
        sin θ * (NC θ q.1 q.2.1 q.2.2 + r * NdOf θ q.1 q.2.1) -
          cos θ * (TC θ q.1 q.2.1 q.2.2 + r * TdOf θ q.1 q.2.1),
        cos θ * (NC θ q.1 q.2.1 q.2.2 + r * NdOf θ q.1 q.2.1) +
          sin θ * (TC θ q.1 q.2.1 q.2.2 + r * TdOf θ q.1 q.2.1)) := by
    funext r
    simp only [ΨG, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero,
      mul_one, NC_add, TC_add]
  rw [e]
  have hr : HasDerivAt (fun r : ℝ => r) 1 0 := hasDerivAt_id 0
  have h1 := ((((hr.const_add q.2.2).mul_const (slopeP θ q.1 q.2.1)).const_sub
    (Pnum θ q.1 q.2.1)).div_const (sin q.1))
  have hN := (hr.mul_const (NdOf θ q.1 q.2.1)).const_add (NC θ q.1 q.2.1 q.2.2)
  have hT := (hr.mul_const (TdOf θ q.1 q.2.1)).const_add (TC θ q.1 q.2.1 q.2.2)
  refine (h1.prodMk (((hN.const_mul (sin θ)).sub (hT.const_mul (cos θ))).prodMk
    ((hN.const_mul (cos θ)).add (hT.const_mul (sin θ))))).congr_deriv ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-! ## The Jacobian of `(N, T)` along the continuity equation -/

/-- `∂_φ N` along the continuity equation (`hasDerivAt_Nres_phi`). -/
def gNφ (θ φ ψ : ℝ) : ℝ :=
  Mf θ φ ψ / slopeP θ φ ψ * NdOf θ φ ψ - TC θ φ ψ (dOf θ φ ψ) -
    (dOf θ φ ψ + bOf θ φ ψ * cos θ) / sin θ

/-- `∂_φ T` along the continuity equation (`hasDerivAt_Tres_phi`). -/
def gTφ (θ φ ψ : ℝ) : ℝ :=
  Mf θ φ ψ / slopeP θ φ ψ * TdOf θ φ ψ + (NC θ φ ψ (dOf θ φ ψ) - bOf θ φ ψ)

/-- `∂_ψ N` along the continuity equation (`hasDerivAt_Nres_psi`). -/
def gNψ (θ φ ψ : ℝ) : ℝ :=
  -(hf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ) * NdOf θ φ ψ + hf θ φ ψ * BNf θ φ ψ

/-- `∂_ψ T` along the continuity equation (`hasDerivAt_Tres_psi`). -/
def gTψ (θ φ ψ : ℝ) : ℝ :=
  -(hf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ) * TdOf θ φ ψ + hf θ φ ψ * BTf φ ψ

/-- The Jacobian determinant of `(N, T)` in `(φ, ψ)` along the continuity equation. -/
def gJac2 (θ φ ψ : ℝ) : ℝ := gNφ θ φ ψ * gTψ θ φ ψ - gNψ θ φ ψ * gTφ θ φ ψ

theorem gs_shift {F : ℝ → ℝ} {F' x : ℝ} (h : HasDerivAt F F' x) :
    HasDerivAt (fun r : ℝ => F (x + r)) F' 0 := by
  have h2 : HasDerivAt (fun r : ℝ => x + r) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have := h.comp_of_eq (0 : ℝ) h2 (by simp)
  rwa [mul_one] at this

theorem fderiv_NCd_apply {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) (hφψ : φ < ψ)
    (hψ : ψ < θ - ψ) (w : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => NC θ p.1 p.2 (dOf θ p.1 p.2)) (φ, ψ) w =
      w.1 * gNφ θ φ ψ + w.2 * gNψ θ φ ψ := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => NC θ p.1 p.2 (dOf θ p.1 p.2)) (φ, ψ) :=
    differentiableAt_NC hm
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  congr 1
  · congr 1
    apply gs_fderiv_apply hd
    have e : (fun r : ℝ => NC θ ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).1 ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).2
        (dOf θ ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).1 ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).2)) =
        fun r => NC θ (φ + r) ψ (dOf θ (φ + r) ψ) := by
      funext r; simp
    rw [e]
    have h1 := hasDerivAt_Nres_phi hs hm hφψ hψ.le
    have h2 : HasDerivAt (fun φ => NC θ φ ψ (dOf θ φ ψ)) (gNφ θ φ ψ) φ := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hφψ] with x hx
      exact (Nres_eq_NC hs hx.le hψ.le).symm
    exact gs_shift h2
  · congr 1
    apply gs_fderiv_apply hd
    have e : (fun r : ℝ => NC θ ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).1 ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).2
        (dOf θ ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).1 ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).2)) =
        fun r => NC θ φ (ψ + r) (dOf θ φ (ψ + r)) := by
      funext r; simp
    rw [e]
    have h1 := hasDerivAt_Nres_psi hs hm hφψ hψ
    have h2 : HasDerivAt (fun ψ => NC θ φ ψ (dOf θ φ ψ)) (gNψ θ φ ψ) ψ := by
      refine h1.congr_of_eventuallyEq ?_
      have o2 : IsOpen {ψ : ℝ | ψ < θ - ψ} :=
        isOpen_lt continuous_id (continuous_const.sub continuous_id)
      filter_upwards [Ioi_mem_nhds hφψ, o2.mem_nhds (show ψ ∈ {ψ : ℝ | ψ < θ - ψ} from hψ)]
        with x h1 h2
      exact (Nres_eq_NC hs h1.le (le_of_lt h2)).symm
    exact gs_shift h2

theorem fderiv_TCd_apply {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) (hφψ : φ < ψ)
    (hψ : ψ < θ - ψ) (w : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => TC θ p.1 p.2 (dOf θ p.1 p.2)) (φ, ψ) w =
      w.1 * gTφ θ φ ψ + w.2 * gTψ θ φ ψ := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => TC θ p.1 p.2 (dOf θ p.1 p.2)) (φ, ψ) :=
    differentiableAt_TC hm
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  congr 1
  · congr 1
    apply gs_fderiv_apply hd
    have e : (fun r : ℝ => TC θ ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).1 ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).2
        (dOf θ ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).1 ((φ, ψ) + r • ((1, 0) : ℝ × ℝ)).2)) =
        fun r => TC θ (φ + r) ψ (dOf θ (φ + r) ψ) := by
      funext r; simp
    rw [e]
    have h1 := hasDerivAt_Tres_phi hs hm hφψ hψ.le
    have h2 : HasDerivAt (fun φ => TC θ φ ψ (dOf θ φ ψ)) (gTφ θ φ ψ) φ := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hφψ] with x hx
      exact (Tres_eq_TC hs hx.le hψ.le).symm
    exact gs_shift h2
  · congr 1
    apply gs_fderiv_apply hd
    have e : (fun r : ℝ => TC θ ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).1 ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).2
        (dOf θ ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).1 ((φ, ψ) + r • ((0, 1) : ℝ × ℝ)).2)) =
        fun r => TC θ φ (ψ + r) (dOf θ φ (ψ + r)) := by
      funext r; simp
    rw [e]
    have h1 := hasDerivAt_Tres_psi hs hm hφψ hψ
    have h2 : HasDerivAt (fun ψ => TC θ φ ψ (dOf θ φ ψ)) (gTψ θ φ ψ) ψ := by
      refine h1.congr_of_eventuallyEq ?_
      have o2 : IsOpen {ψ : ℝ | ψ < θ - ψ} :=
        isOpen_lt continuous_id (continuous_const.sub continuous_id)
      filter_upwards [Ioi_mem_nhds hφψ, o2.mem_nhds (show ψ ∈ {ψ : ℝ | ψ < θ - ψ} from hψ)]
        with x h1 h2
      exact (Tres_eq_TC hs h1.le (le_of_lt h2)).symm
    exact gs_shift h2

/-! ## Injectivity of the partial Jacobian -/

theorem continuous_slopeP (θ : ℝ) : Continuous (fun p : ℝ × ℝ => slopeP θ p.1 p.2) := by
  have hB := (differentiable_Bdiag θ).continuous
  unfold slopeP
  fun_prop

/-- **Reduction of Lemma 16.4.2 to the plane**: at a Gerver root, if the continuity equation
is nondegenerate (`slopeP ≠ 0`) and the Jacobian of `(N, T)` in `(φ, ψ)` along it is
nonsingular, then the partial Jacobian of the Gerver system is injective. -/
theorem partialC_PhiG_injective {θ : ℝ} (hθ : θ ∈ AngW) {c₀ : E3}
    (hroot : GerverTypeRoot θ c₀.1 c₀.2.1 c₀.2.2) (hm : slopeP θ c₀.1 c₀.2.1 ≠ 0)
    (hJ : gJac2 θ c₀.1 c₀.2.1 ≠ 0) : Function.Injective (partialC PhiG (θ, c₀)) := by
  obtain ⟨φ, ψ, lam⟩ := c₀
  obtain ⟨hφ, hφψ, hψ, hM⟩ := hroot
  simp only at hφ hφψ hψ hm hJ
  have hs : sin θ ≠ 0 := (sin_pos_W hθ).ne'
  have hθπ : θ < π := by linarith [hθ.2, pi_pos]
  have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφ (by linarith)).ne'
  have hψψ : ψ < θ - ψ := by linarith
  have hc : ((φ, ψ, lam) : E3) ∈ ΩGθ θ := ⟨hφ, hφψ, hψ⟩
  rw [partialC_PhiG_eq hθ hc]
  -- the offset at the root solves the continuity equation
  have hd0 : fI θ lam φ - tan (θ / 2) = dOf θ φ ψ := by
    have hJ0 := sin_mul_junction_defect (φ := φ) (ψ := ψ) (lam := lam) hs
    rw [hM.1, sub_self, mul_zero] at hJ0
    unfold slopeP at hm
    rw [dOf, eq_div_iff hm]
    linarith
  have hq0 : σG θ (φ, ψ, lam) = (φ, ψ, dOf θ φ ψ) := by simp [σG, hd0]
  rw [hq0]
  set L := fderiv ℝ (ΨG θ) (φ, ψ, dOf θ φ ψ) with hL
  -- the section `Γ (φ, ψ) = (φ, ψ, dOf)` of the continuity equation
  set DdOf := fderiv ℝ (fun p : ℝ × ℝ => dOf θ p.1 p.2) (φ, ψ)
  have hmu : sin (θ - (φ, ψ).1) - Bcoef θ (φ, ψ).1 (φ, ψ).2 (θ - (φ, ψ).1) * sin (φ, ψ).1 ≠ 0 :=
    hm
  have hdOf := (differentiableAt_dOf hmu).hasFDerivAt
  have hΓ : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, p.2, dOf θ p.1 p.2) : E3))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod DdOf))
      (φ, ψ) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hdOf)
  have hΨ := (differentiableAt_ΨG θ (q := (φ, ψ, dOf θ φ ψ)) hsφ).hasFDerivAt
  have h1 := hΨ.comp (φ, ψ) hΓ
  -- `ΨG ∘ Γ` has vanishing first component near the root
  set DN := fderiv ℝ (fun p : ℝ × ℝ => NC θ p.1 p.2 (dOf θ p.1 p.2)) (φ, ψ)
  set DT := fderiv ℝ (fun p : ℝ × ℝ => TC θ p.1 p.2 (dOf θ p.1 p.2)) (φ, ψ)
  have hN := (differentiableAt_NC hmu).hasFDerivAt
  have hT := (differentiableAt_TC hmu).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => ((0 : ℝ),
      sin θ * NC θ p.1 p.2 (dOf θ p.1 p.2) - cos θ * TC θ p.1 p.2 (dOf θ p.1 p.2),
      cos θ * NC θ p.1 p.2 (dOf θ p.1 p.2) + sin θ * TC θ p.1 p.2 (dOf θ p.1 p.2)))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((sin θ • DN - cos θ • DT).prod (cos θ • DN + sin θ • DT)))
      (φ, ψ) :=
    (hasFDerivAt_const _ _).prodMk (((hN.const_mul (sin θ)).sub (hT.const_mul (cos θ))).prodMk
      ((hN.const_mul (cos θ)).add (hT.const_mul (sin θ))))
  have heq : (fun p : ℝ × ℝ => ΨG θ ((p.1, p.2, dOf θ p.1 p.2) : E3)) =ᶠ[𝓝 (φ, ψ)]
      fun p : ℝ × ℝ => ((0 : ℝ),
        sin θ * NC θ p.1 p.2 (dOf θ p.1 p.2) - cos θ * TC θ p.1 p.2 (dOf θ p.1 p.2),
        cos θ * NC θ p.1 p.2 (dOf θ p.1 p.2) + sin θ * TC θ p.1 p.2 (dOf θ p.1 p.2)) := by
    have hopen : IsOpen {p : ℝ × ℝ | slopeP θ p.1 p.2 ≠ 0} :=
      isOpen_ne_fun (continuous_slopeP θ) continuous_const
    filter_upwards [hopen.mem_nhds (show ((φ, ψ) : ℝ × ℝ) ∈ {p : ℝ × ℝ | slopeP θ p.1 p.2 ≠ 0}
      from hm)] with p hp
    simp only [ΨG]
    refine Prod.ext ?_ rfl
    simp only
    have : Pnum θ p.1 p.2 - dOf θ p.1 p.2 * slopeP θ p.1 p.2 = 0 := by
      unfold slopeP at hp ⊢
      rw [dOf, Pnum, div_mul_cancel₀ _ hp, sub_self]
    rw [this, zero_div]
  have hcomp : L.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod DdOf)) =
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((sin θ • DN - cos θ • DT).prod (cos θ • DN + sin θ • DT)) :=
    h1.unique (h2.congr_of_eventuallyEq heq)
  -- the `d`-column
  have hcol := fderiv_ΨG_d (θ := θ) (q := (φ, ψ, dOf θ φ ψ)) hsφ
  simp only at hcol
  rw [← hL] at hcol
  -- injectivity
  intro δ₁ δ₂ hδ
  rw [← sub_eq_zero, ← map_sub] at hδ
  rw [← sub_eq_zero]
  set δ := δ₁ - δ₂
  have hε := fderiv_σG_apply θ (φ, ψ, lam) δ
  simp only at hε
  rw [ContinuousLinearMap.comp_apply, hε] at hδ
  set w : ℝ × ℝ := (δ.1, δ.2.1)
  set e3 := (-sin φ / (2 * sin θ) + lam * cos φ) * δ.1 + sin φ * δ.2.2
  set η := e3 - DdOf w
  have hsplit : ((δ.1, δ.2.1, e3) : E3) =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod DdOf)) w +
        η • ((0, 0, 1) : E3) := by
    simp [w, η]
  rw [hsplit, map_add, map_smul, ← ContinuousLinearMap.comp_apply, hcomp, hcol] at hδ
  simp only [ContinuousLinearMap.prod_apply, zero_apply, add_apply, sub_apply,
    smul_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk_eq_zero] at hδ
  obtain ⟨e1, e2, e3'⟩ := hδ
  have hη : η = 0 := by
    have hm' : -slopeP θ φ ψ / sin φ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hm) hsφ
    have : η * (-slopeP θ φ ψ / sin φ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hm'
  rw [hη] at e2 e3'
  have hDN : DN w = 0 := by
    have := sin_sq_add_cos_sq θ
    linear_combination sin θ * e2 + cos θ * e3' - DN w * this
  have hDT : DT w = 0 := by
    have := sin_sq_add_cos_sq θ
    linear_combination -cos θ * e2 + sin θ * e3' - DT w * this
  rw [fderiv_NCd_apply hs hm hφψ hψψ] at hDN
  rw [fderiv_TCd_apply hs hm hφψ hψψ] at hDT
  simp only [w] at hDN hDT
  unfold gJac2 at hJ
  have hx : δ.1 = 0 := by
    have : δ.1 * (gNφ θ φ ψ * gTψ θ φ ψ - gNψ θ φ ψ * gTφ θ φ ψ) = 0 := by
      linear_combination gTψ θ φ ψ * hDN - gNψ θ φ ψ * hDT
    exact (mul_eq_zero.mp this).resolve_right hJ
  have hy : δ.2.1 = 0 := by
    have : δ.2.1 * (gNφ θ φ ψ * gTψ θ φ ψ - gNψ θ φ ψ * gTφ θ φ ψ) = 0 := by
      linear_combination gNφ θ φ ψ * hDT - gTφ θ φ ψ * hDN
    exact (mul_eq_zero.mp this).resolve_right hJ
  have hw0 : w = 0 := by simp [w, hx, hy]
  have he3 : e3 = 0 := by
    have : η = e3 - DdOf w := rfl
    rw [hw0, map_zero, sub_zero] at this
    rw [← this, hη]
  have hz : δ.2.2 = 0 := by
    have : sin φ * δ.2.2 = 0 := by
      have h := he3
      simp only [e3, hx, mul_zero, zero_add] at h
      exact h
    exact (mul_eq_zero.mp this).resolve_left hsφ
  exact Prod.ext hx (Prod.ext hy hz)

/-- **`GerverSimple` (Lemma 16.4.2) from the plane Jacobian**: it suffices that at every
Gerver root over `[π/2, θ₂)` the continuity equation is nondegenerate and the Jacobian of
`(N, T)` in `(φ, ψ)` along it is nonsingular. -/
theorem gerverSimple_of_jac2 (h : ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ ψ lam : ℝ,
    GerverTypeRoot θ φ ψ lam → slopeP θ φ ψ ≠ 0 ∧ gJac2 θ φ ψ ≠ 0) : GerverSimple := by
  intro θ hθ c hc
  obtain ⟨hm, hJ⟩ := h θ hθ c.1 c.2.1 c.2.2 hc
  exact det_ne_zero_of_injective (partialC_PhiG_injective (Ico_sub_W hθ) hc hm hJ)

end AngledSofa.ObtuseFive
