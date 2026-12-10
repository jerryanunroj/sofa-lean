import SofaProof.ObtuseFive.JacobianLin
import SofaProof.ObtuseFive.RootSmooth

/-!
# The obtuse system in the coordinates `(L, u, v)` of Section 16.4.1

Section 16.4.1 describes the obtuse-type arms after the cut through
* the length `L = θ - ψ - φ` of the matching interval, and
* the normalized initial values `u = (f(φ) - τ)/s` and `v = (g(φ) - τ)/s`.

The constant-coefficient arm equations make the arms on `[φ, θ - ψ]` translates of the arms
`fw`, `gw` started at `0` with these values. So the two moments depend only on `(L, u, v)`
(`MIw`, `MRw`), and the junction depends on `(φ, L, u, v)` (`Jw`). We prove that the partial
Jacobian of `PhiO` factors through these coordinates (`partialC_PhiO_apply`). Then
`det_ne_zero_of_pivots` reduces `ObtuseSimple` to three pivots: the phase pivot, the moment
matrix, and the crossing derivative (`obtuseSimple_of_pivots`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-! ## Translation of the arm equations -/

theorem linODE_shift (k : ℝ) (r : ℝ → ℝ) (t₀ a x : ℝ) :
    linODE k r t₀ a (t₀ + x) = linODE k (fun y => r (t₀ + y)) 0 a x := by
  unfold linODE
  have h := intervalIntegral.integral_comp_add_left
    (fun z => exp (k * (t₀ + x - z)) * r z) t₀ (a := 0) (b := x)
  rw [add_zero] at h
  rw [← h]
  congr 1
  · ring_nf
  · refine intervalIntegral.integral_congr fun y _ => ?_
    simp only
    ring_nf

/-! ## The arms and the residuals in the coordinates `(L, u, v)` -/

/-- The phase-II arm `f` started at `0` with the value `τ + s u`. -/
def fw (θ u x : ℝ) : ℝ :=
  linODE (cos θ / sin θ) (fun _ => tan (θ / 2) / sin θ) 0 (tan (θ / 2) + sin θ * u) x

/-- The phase-II arm `g` started at `0` with the value `τ + s v`. -/
def gw (θ u v x : ℝ) : ℝ :=
  linODE (-(cos θ / sin θ))
    (fun y => 1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ u y / (2 * sin θ)) 0
    (tan (θ / 2) + sin θ * v) x

/-- The normalized arm `Y = G - 1`. -/
def Yw (θ u v x : ℝ) : ℝ := (gw θ u v x - tan (θ / 2)) / sin θ - 1

/-- The sine moment in the coordinates `w = (L, u, v)`. -/
def MIw (θ : ℝ) (w : E3) : ℝ := ∫ x in (0 : ℝ)..w.1, Yw θ w.2.1 w.2.2 x * sin x

/-- The cosine moment in the coordinates `w = (L, u, v)`. -/
def MRw (θ : ℝ) (w : E3) : ℝ :=
  (∫ x in (0 : ℝ)..w.1, Yw θ w.2.1 w.2.2 x * cos x) - sin θ * w.2.1

/-- The obtuse junction in the coordinates `q = (φ, L, u, v)`; here `ψ - θ/2 = θ/2 - φ - L`. -/
def Jw (θ : ℝ) (q : ℝ × E3) : ℝ :=
  (fw θ q.2.2.1 q.2.1 - gw θ q.2.2.1 q.2.2.2 q.2.1) * sin θ * C₀ θ (θ / 2 - q.1 - q.2.1) +
    S₁ θ (θ / 2 - q.1 - q.2.1) *
      ((cos θ + 1 / 2) * (fw θ q.2.2.1 q.2.1 + gw θ q.2.2.1 q.2.2.2 q.2.1) + tan (θ / 2) -
        sin θ)

/-- The normalized initial value `u = (f(φ) - τ)/s`. -/
def uOf (θ φ lam : ℝ) : ℝ := (fI θ lam φ - tan (θ / 2)) / sin θ

/-- The normalized initial value `v = (g(φ) - τ)/s`. -/
def vOf (θ φ lam : ℝ) : ℝ := (gI θ lam φ - tan (θ / 2)) / sin θ

/-- The change of coordinates `(φ, ψ, λ) ↦ (L, u, v)`. -/
def sig (θ : ℝ) (c : E3) : E3 := (θ - c.2.1 - c.1, uOf θ c.1 c.2.2, vOf θ c.1 c.2.2)

theorem fMid_shift {θ : ℝ} (hs : sin θ ≠ 0) (φ lam x : ℝ) :
    fMid θ φ lam (φ + x) = fw θ (uOf θ φ lam) x := by
  unfold fMid fw uOf
  rw [linODE_shift]
  congr 1
  field_simp
  ring

theorem gII_shift {θ : ℝ} (hs : sin θ ≠ 0) (φ lam x : ℝ) :
    gII θ φ lam (φ + x) = gw θ (uOf θ φ lam) (vOf θ φ lam) x := by
  unfold gII gw
  rw [linODE_shift]
  simp only [fMid_shift hs]
  congr 1
  unfold vOf
  field_simp
  ring

theorem phiO_eq {θ : ℝ} (hs : sin θ ≠ 0) (φ L lam : ℝ) :
    PhiO (θ, φ, θ - φ - L, lam) =
      (Jw θ (φ, L, uOf θ φ lam, vOf θ φ lam), MIw θ (L, uOf θ φ lam, vOf θ φ lam),
        MRw θ (L, uOf θ φ lam, vOf θ φ lam)) := by
  have e1 : θ - (θ - φ - L) = φ + L := by ring
  have e2 : θ - φ - L - θ / 2 = θ / 2 - φ - L := by ring
  have hint : ∀ F : ℝ → ℝ, (∫ t in φ..φ + L, F t) = ∫ x in (0 : ℝ)..L, F (φ + x) := by
    intro F
    have h := intervalIntegral.integral_comp_add_left F φ (a := 0) (b := L)
    rw [add_zero] at h
    exact h.symm
  simp only [PhiO, JOf, momentIO, momentRO, Jw, MIw, MRw, Yw, e1, e2, fMid_shift hs,
    gII_shift hs, hint, add_sub_cancel_left]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  congr 1
  unfold uOf
  field_simp

theorem phiO_eq_sig {θ : ℝ} (hs : sin θ ≠ 0) (c : E3) :
    PhiO (θ, c) = (Jw θ (c.1, sig θ c), MIw θ (sig θ c), MRw θ (sig θ c)) := by
  obtain ⟨φ, ψ, lam⟩ := c
  have h := phiO_eq hs φ (θ - ψ - φ) lam
  rw [show θ - φ - (θ - ψ - φ) = ψ by ring] at h
  exact h

/-! ## Smoothness in the coordinates -/

section Smooth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Set Z} {θ : ℝ}

theorem cd_fw (hS : IsOpen S) {U X : Z → ℝ} (hU : ContDiffOn ℝ 1 U S)
    (hX : ContDiffOn ℝ 1 X S) : ContDiffOn ℝ 1 (fun z => fw θ (U z) (X z)) S :=
  cd_linODE hS (k := fun _ => cos θ / sin θ) (R := fun _ => tan (θ / 2) / sin θ)
    (t₀ := fun _ => 0) (a := fun z => tan (θ / 2) + sin θ * U z) contDiffOn_const
    contDiffOn_const contDiffOn_const (contDiffOn_const.add (contDiffOn_const.mul hU)) hX

theorem cd_gw (hS : IsOpen S) {U V X : Z → ℝ} (hU : ContDiffOn ℝ 1 U S)
    (hV : ContDiffOn ℝ 1 V S) (hX : ContDiffOn ℝ 1 X S) :
    ContDiffOn ℝ 1 (fun z => gw θ (U z) (V z) (X z)) S := by
  have hR : ContDiffOn ℝ 1 (fun w : Z × ℝ =>
      1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ (U w.1) w.2 / (2 * sin θ)) (S ×ˢ univ) :=
    contDiffOn_const.sub ((cd_fw (hS.prod isOpen_univ)
      (hU.comp contDiffOn_fst fun w hw => hw.1) contDiffOn_snd).div_const _)
  exact cd_linODE hS (k := fun _ => -(cos θ / sin θ)) (t₀ := fun _ => 0)
    (a := fun z => tan (θ / 2) + sin θ * V z) contDiffOn_const hR contDiffOn_const
    (contDiffOn_const.add (contDiffOn_const.mul hV)) hX

theorem cd_Yw (hS : IsOpen S) {U V X : Z → ℝ} (hU : ContDiffOn ℝ 1 U S)
    (hV : ContDiffOn ℝ 1 V S) (hX : ContDiffOn ℝ 1 X S) :
    ContDiffOn ℝ 1 (fun z => Yw θ (U z) (V z) (X z)) S :=
  (((cd_gw hS hU hV hX).sub contDiffOn_const).div_const _).sub contDiffOn_const

end Smooth

theorem contDiff_MIw (θ : ℝ) : ContDiff ℝ 1 (MIw θ) := by
  rw [← contDiffOn_univ]
  have hF : ContDiffOn ℝ 1 (fun w : E3 × ℝ => Yw θ w.1.2.1 w.1.2.2 w.2 * sin w.2)
      (univ ×ˢ univ) :=
    (cd_Yw (isOpen_univ.prod isOpen_univ) (contDiffOn_fst.snd.fst) (contDiffOn_fst.snd.snd)
      contDiffOn_snd).mul (Real.contDiff_sin.comp_contDiffOn contDiffOn_snd)
  exact contDiffOn_integral_param isOpen_univ hF contDiffOn_const contDiffOn_fst

theorem contDiff_MRw (θ : ℝ) : ContDiff ℝ 1 (MRw θ) := by
  rw [← contDiffOn_univ]
  have hF : ContDiffOn ℝ 1 (fun w : E3 × ℝ => Yw θ w.1.2.1 w.1.2.2 w.2 * cos w.2)
      (univ ×ˢ univ) :=
    (cd_Yw (isOpen_univ.prod isOpen_univ) (contDiffOn_fst.snd.fst) (contDiffOn_fst.snd.snd)
      contDiffOn_snd).mul (Real.contDiff_cos.comp_contDiffOn contDiffOn_snd)
  exact (contDiffOn_integral_param isOpen_univ hF contDiffOn_const contDiffOn_fst).sub
    (contDiffOn_const.mul contDiffOn_snd.fst)

theorem contDiff_Jw {θ : ℝ} (hθ : θ ∈ AngW) : ContDiff ℝ 1 (Jw θ) := by
  rw [← contDiffOn_univ]
  have hW : ∀ z ∈ (univ : Set (ℝ × E3)), (fun _ => θ) z ∈ AngW := fun _ _ => hθ
  have hξ : ContDiffOn ℝ 1 (fun q : ℝ × E3 => θ / 2 - q.1 - q.2.1) univ :=
    (contDiffOn_const.sub contDiffOn_fst).sub contDiffOn_snd.fst
  have hf := cd_fw (θ := θ) isOpen_univ (U := fun q : ℝ × E3 => q.2.2.1) (X := fun q => q.2.1)
    contDiffOn_snd.snd.fst contDiffOn_snd.fst
  have hg := cd_gw (θ := θ) isOpen_univ (U := fun q : ℝ × E3 => q.2.2.1)
    (V := fun q => q.2.2.2) (X := fun q => q.2.1) contDiffOn_snd.snd.fst contDiffOn_snd.snd.snd
    contDiffOn_snd.fst
  unfold Jw
  exact (((hf.sub hg).mul contDiffOn_const).mul (cd_C₀ contDiffOn_const hW hξ)).add
    ((cd_S₁ contDiffOn_const hW hξ).mul
      (((contDiffOn_const.mul (hf.add hg)).add contDiffOn_const).sub contDiffOn_const))

theorem differentiable_sig (θ : ℝ) : Differentiable ℝ (sig θ) := by
  unfold sig uOf vOf fI gI
  fun_prop

/-! ## The factorization of the partial Jacobian -/

/-- **The partial Jacobian of the obtuse system through the coordinates `(L, u, v)`.** -/
theorem partialC_PhiO_apply {θ : ℝ} (hθ : θ ∈ AngW) (c₀ δ : E3) :
    partialC PhiO (θ, c₀) δ =
      (fderiv ℝ (Jw θ) (c₀.1, sig θ c₀) (δ.1, fderiv ℝ (sig θ) c₀ δ),
        fderiv ℝ (MIw θ) (sig θ c₀) (fderiv ℝ (sig θ) c₀ δ),
        fderiv ℝ (MRw θ) (sig θ c₀) (fderiv ℝ (sig θ) c₀ δ)) := by
  have hs : sin θ ≠ 0 := (sin_pos_W hθ).ne'
  have hSP : (θ, c₀) ∈ SP := hθ
  have hdiff : DifferentiableAt ℝ PhiO (θ, c₀) :=
    (contDiffOn_PhiO.contDiffAt (isOpen_SP.mem_nhds hSP)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun c => PhiO (θ, c)) (partialC PhiO (θ, c₀)) c₀ :=
    hdiff.hasFDerivAt.comp c₀ (hasFDerivAt_prodMk_right θ c₀)
  have hsig : HasFDerivAt (sig θ) (fderiv ℝ (sig θ) c₀) c₀ :=
    (differentiable_sig θ c₀).hasFDerivAt
  have hJ := (((contDiff_Jw hθ).differentiable (by norm_num)) (c₀.1, sig θ c₀)).hasFDerivAt.comp
    c₀ (hasFDerivAt_fst.prodMk hsig)
  have hI := (((contDiff_MIw θ).differentiable (by norm_num)) (sig θ c₀)).hasFDerivAt.comp
    c₀ hsig
  have hR := (((contDiff_MRw θ).differentiable (by norm_num)) (sig θ c₀)).hasFDerivAt.comp
    c₀ hsig
  have h2 := hJ.prodMk (hI.prodMk hR)
  have heq : (fun c => PhiO (θ, c)) =
      fun c => (Jw θ (c.1, sig θ c), MIw θ (sig θ c), MRw θ (sig θ c)) :=
    funext (phiO_eq_sig hs)
  rw [heq] at h1
  rw [h1.unique h2]
  rfl

/-! ## The three pivots -/

/-- The phase pivot: the change of coordinates `(φ, ψ, λ) ↦ (L, u, v)` is a local
diffeomorphism at every obtuse-type root with `ψ > θ/2`. -/
def PhasePivotO : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    LinearMap.det (fderiv ℝ (sig θ) c : E3 →ₗ[ℝ] E3) ≠ 0

/-- **The moment matrix** (Section 16.4.1, "two nonzero pivots"; Section 16.4.3, "the
moment matrix is invertible"): the `(u, v)` block of the two moments is invertible at every
obtuse-type root with `ψ > θ/2`. -/
def MomentPivotO : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    momDet (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) ≠ 0

/-- **The crossing derivative** (Lemma 16.4.1, `S_L > 0`): the derivative of the obtuse
junction along the solutions of the linearized moment equations is nonzero at every
obtuse-type root with `ψ > θ/2`. The junction is a nonzero multiple of the excess `S`
(Section 16.4.1, "a nonsingular change of residual"), so this is `S_L ≠ 0` at the root. -/
def CrossingO : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
      (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) ≠ 0

/-- **`ObtuseSimple` from the three pivots.** -/
theorem obtuseSimple_of (hP : PhasePivotO) (hM : MomentPivotO) (hK : CrossingO) :
    ObtuseSimple := by
  intro θ hθ c hc hψ
  exact det_ne_zero_of_pivots (partialC_PhiO_apply (Ico_sub_W hθ) c) (hP θ hθ c hc hψ)
    (hM θ hθ c hc hψ) (hK θ hθ c hc hψ)

/-! ## The phase pivot -/

/-- The derivative of the change of coordinates `(φ, ψ, λ) ↦ (L, u, v)`. -/
theorem fderiv_sig_apply (θ : ℝ) (c δ : E3) :
    fderiv ℝ (sig θ) c δ =
      (-δ.2.1 - δ.1,
        ((-sin c.1 / (2 * sin θ) + c.2.2 * cos c.1) * δ.1 + sin c.1 * δ.2.2) / sin θ,
        ((-cos c.1 / 2 + cos θ * sin c.1 / (2 * sin θ) - c.2.2 * cos (θ - c.1)) * δ.1 +
          sin (θ - c.1) * δ.2.2) / sin θ) := by
  have h1 : HasFDerivAt (fun c : E3 => c.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) c :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun c : E3 => c.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) c :=
    hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun c : E3 => c.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) c :=
    hasFDerivAt_snd.snd
  have hθφ : HasFDerivAt (fun c : E3 => θ - c.1) (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) c := by
    simpa using h1.const_sub θ
  have hu := ((((h1.cos).const_add 1).mul_const (2 * sin θ)⁻¹).add (h3.mul h1.sin)).sub_const
    (tan (θ / 2)) |>.mul_const (sin θ)⁻¹
  have hv := (((((h1.sin).neg.mul_const (2 : ℝ)⁻¹).sub
    ((((h1.cos).const_add 1).const_mul (cos θ)).mul_const (2 * sin θ)⁻¹)).add
    (h3.mul hθφ.sin)).sub_const (tan (θ / 2))).mul_const (sin θ)⁻¹
  have hL := ((hasFDerivAt_const θ c).sub h2).sub h1
  have hsig := hL.prodMk (hu.prodMk hv)
  have heq : sig θ = fun c : E3 => (θ - c.2.1 - c.1,
      ((1 + cos c.1) * (2 * sin θ)⁻¹ + c.2.2 * sin c.1 - tan (θ / 2)) * (sin θ)⁻¹,
      (-sin c.1 * (2 : ℝ)⁻¹ - cos θ * (1 + cos c.1) * (2 * sin θ)⁻¹ + c.2.2 * sin (θ - c.1) -
        tan (θ / 2)) * (sin θ)⁻¹) := by
    funext c
    simp only [sig, uOf, vOf, fI, gI, div_eq_mul_inv]
  have hsig' := hsig.congr_of_eventuallyEq (f₁ := sig θ)
    (Filter.Eventually.of_forall fun x => by rw [heq]; rfl)
  rw [hsig'.fderiv]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, neg_apply,
    zero_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  refine Prod.ext (by ring) (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring

/-- **The phase pivot is `λ s`**: the change of coordinates is a local diffeomorphism
wherever `λ ≠ 0` and `sin φ ≠ 0`. -/
theorem sig_injective {θ : ℝ} (hs : sin θ ≠ 0) {c : E3} (hl : c.2.2 ≠ 0) (hφ : sin c.1 ≠ 0) :
    Function.Injective (fderiv ℝ (sig θ) c) := by
  refine (injective_iff_map_eq_zero _).mpr fun δ hδ => ?_
  rw [fderiv_sig_apply] at hδ
  have e1 : -δ.2.1 - δ.1 = 0 := congrArg Prod.fst hδ
  have e2 := congrArg (fun x : E3 => x.2.1 * sin θ) hδ
  have e3 := congrArg (fun x : E3 => x.2.2 * sin θ) hδ
  simp only [Prod.snd_zero, Prod.fst_zero, zero_mul] at e2 e3
  rw [div_mul_cancel₀ _ hs] at e2 e3
  have e2' : (-sin c.1 + 2 * sin θ * c.2.2 * cos c.1) * δ.1 + 2 * sin θ * sin c.1 * δ.2.2 = 0 := by
    have := congrArg (fun x => 2 * sin θ * x) e2
    simp only [mul_zero] at this
    rw [← this]; field_simp
  have e3' : (-sin θ * cos c.1 + cos θ * sin c.1 - 2 * sin θ * c.2.2 * cos (θ - c.1)) * δ.1 +
      2 * sin θ * sin (θ - c.1) * δ.2.2 = 0 := by
    have := congrArg (fun x => 2 * sin θ * x) e3
    simp only [mul_zero] at this
    rw [← this]; field_simp
  rw [sin_sub, cos_sub] at e3'
  have hz : 2 * sin θ * (c.2.2 * sin θ * δ.1) = 0 := by
    linear_combination (sin θ * cos c.1 - cos θ * sin c.1) * e2' - sin c.1 * e3' -
      2 * sin θ * c.2.2 * sin θ * δ.1 * (sin_sq_add_cos_sq c.1)
  have hδ1 : δ.1 = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hs)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (mul_ne_zero hl hs)
      · exact h
  rw [hδ1, mul_zero, zero_add] at e2'
  have hδ3 : δ.2.2 = 0 := by
    rcases mul_eq_zero.mp e2' with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero hs) hφ)
    · exact h
  have hδ2 : δ.2.1 = 0 := by linarith
  exact Prod.ext hδ1 (Prod.ext hδ2 hδ3)

/-- **The phase pivot at the obtuse roots**, from `λ ≥ 2` (Lemma 16.1.2). -/
theorem phasePivotO_of (hL : LamBounds) : PhasePivotO := by
  intro θ hθ c hc _
  have hW := Ico_sub_W hθ
  have hs := (sin_pos_W hW).ne'
  have hl : c.2.2 ≠ 0 := by linarith [(hL θ hθ c (Or.inr hc)).1]
  have hφ : sin c.1 ≠ 0 := by
    have h1 := hc.1
    have h2 : c.1 < π := by linarith [hc.2.1, hc.2.2.1, hθ.2.trans θ₂_lt_pi']
    exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  exact det_ne_zero_of_injective (sig_injective hs hl hφ)

/-- **`ObtuseSimple` from `λ ≥ 2`, the moment matrix and the crossing derivative.** -/
theorem obtuseSimple_of' (hL : LamBounds) (hM : MomentPivotO) (hK : CrossingO) :
    ObtuseSimple :=
  obtuseSimple_of (phasePivotO_of hL) hM hK

end AngledSofa.ObtuseFive
