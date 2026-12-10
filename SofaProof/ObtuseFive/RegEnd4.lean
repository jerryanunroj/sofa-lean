import SofaProof.ObtuseFive.RegEnd3

/-!
# The regularized pivot and the implicit function at the endpoint

The partial Jacobian of the regularized moments `(I/L², R)` in `(φ, λ)` at the base point
`((θ₂, 0), (t₂, λ₃))` is invertible: its determinant is a multiple of `λ₃ sin θ₂ > 0`
(`slice_det`). This is the regularized pivot of Section 16.4.1 ("the pivot `S_L(a, 0)`"). The
implicit function theorem then gives a `C¹` map `ψ(θ, L) = (φ, λ)` solving the two moment
equations near `(θ₂, 0)` (`ψ_eq`).

Along `θ = θ₂` the derivative of `L ↦ J_O((θ₂, L), ψ(θ₂, L))` at `L = 0` is
`S₁(h₂) (-(2e/3) - δφ (1 + 3e))` with `λ₃ s δφ = -(2e/3) sin t₂` (`hasDerivAt_Jline`), which
is negative (`dJ_neg`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ThreePhaseMatch

local notation "Q" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ## Directional derivatives at the base point -/

theorem hasFDerivAt_bQ {F : Q → ℝ} (hF : ContDiffOn ℝ 1 F UQ) :
    HasFDerivAt F (fderiv ℝ F bQ) bQ :=
  (differentiableAt_bQ hF).hasFDerivAt

theorem fderiv_dirL {F : Q → ℝ} (hF : ContDiffOn ℝ 1 F UQ) {v : ℝ}
    (h : HasDerivAt (fun L => F ((θ₂, L), (ObtuseMono.t₂, lam₀))) v 0) :
    fderiv ℝ F bQ ((0, 1), (0, 0)) = v :=
  ((hasFDerivAt_bQ hF).comp_hasDerivAt_of_eq (0 : ℝ) hasDerivAt_curveL rfl).unique h

theorem fderiv_dirS {F : Q → ℝ} (hF : ContDiffOn ℝ 1 F UQ) {dp dl v : ℝ}
    (h : HasDerivAt (fun t => F ((θ₂, 0), (ObtuseMono.t₂ + t * dp, lam₀ + t * dl))) v 0) :
    fderiv ℝ F bQ ((0, 0), (dp, dl)) = v :=
  ((hasFDerivAt_bQ hF).comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_curveS θ₂ ObtuseMono.t₂ lam₀ dp dl) (by simp [bQ])).unique h

theorem fderiv_Mreg : fderiv ℝ Mreg bQ = (fderiv ℝ MIreg bQ).prod (fderiv ℝ MRreg bQ) := by
  have e : Mreg = fun q => (MIreg q, MRreg q) := rfl
  rw [e]
  exact ((hasFDerivAt_bQ cd_MIreg).prodMk (hasFDerivAt_bQ cd_MRreg)).fderiv

/-! ## The regularized pivot -/

/-- `sin(θ - φ) f' - sin φ g' = λ sin θ dφ` for the slice derivatives: the determinant of the
partial Jacobian of `(f, g)` in `(φ, λ)` is `λ sin θ`. -/
theorem slice_det {θ φ lam dp dl : ℝ} (hs : sin θ ≠ 0) :
    sin (θ - φ) * fId θ φ lam dp dl - sin φ * gId θ φ lam dp dl = lam * sin θ * dp := by
  unfold fId gId
  rw [sin_sub, cos_sub]
  field_simp
  linear_combination (2 * lam * sin θ ^ 2 * dp) * sin_sq_add_cos_sq φ

theorem lam₀_mul : lam₀ * sin θ₂ * (2 * sin ObtuseMono.t₂) = 1 - 2 * cos θ₂ - cos ObtuseMono.t₂ := by
  unfold lam₀ lam3
  field_simp [sθ₂_pos.ne', sin_t₂_pos.ne']

theorem lam₀_pos : 0 < lam₀ := by
  have h := lam₀_mul
  have h1 := cos_le_one ObtuseMono.t₂
  have h2 := cθ₂_lt
  have h3 : 0 < sin θ₂ * (2 * sin ObtuseMono.t₂) := by
    have := sθ₂_pos; have := sin_t₂_pos; positivity
  by_contra hn
  push Not at hn
  nlinarith

/-- The partial Jacobian of `(I/L², R)` in `(φ, λ)` at the base point. -/
def Tb : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ Mreg bQ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)

theorem Tb_apply (dp dl : ℝ) :
    Tb (dp, dl) = (gId θ₂ ObtuseMono.t₂ lam₀ dp dl / sin θ₂ / 2,
      -fId θ₂ ObtuseMono.t₂ lam₀ dp dl) := by
  unfold Tb
  have e : ((0 : ℝ × ℝ), (dp, dl)) = (((0 : ℝ), (0 : ℝ)), (dp, dl)) := rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, fderiv_Mreg,
    ContinuousLinearMap.prod_apply, e, fderiv_dirS cd_MIreg (MIreg_lineS _ _ _ dp dl),
    fderiv_dirS cd_MRreg (MRreg_lineS _ _ _ dp dl)]

theorem Tb_inj : Function.Injective Tb := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨dp, dl⟩ h
  rw [Tb_apply, Prod.mk_eq_zero] at h
  obtain ⟨hg, hf⟩ := h
  have hs := sθ₂_pos.ne'
  have hg' : gId θ₂ ObtuseMono.t₂ lam₀ dp dl = 0 := by
    field_simp at hg; simpa using hg
  have hf' : fId θ₂ ObtuseMono.t₂ lam₀ dp dl = 0 := neg_eq_zero.mp hf
  have hd := slice_det (φ := ObtuseMono.t₂) (lam := lam₀) (dp := dp) (dl := dl) hs
  rw [hf', hg', mul_zero, mul_zero, sub_zero] at hd
  have hp : dp = 0 := by
    have := mul_pos lam₀_pos sθ₂_pos
    rcases mul_eq_zero.mp hd.symm with h | h
    · exact absurd h this.ne'
    · exact h
  subst hp
  unfold fId at hf'
  simp only [mul_zero, zero_add] at hf'
  have hl : dl = 0 := by
    rcases mul_eq_zero.mp hf' with h | h
    · exact absurd h sin_t₂_pos.ne'
    · exact h
  rw [hl]; rfl

theorem Tb_inv :
    (fderiv ℝ Mreg bQ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
  refine ⟨(LinearEquiv.ofInjectiveEndo (Tb : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    Tb_inj).toContinuousLinearEquiv, ?_⟩
  ext <;> rfl

/-! ## The implicit function -/

theorem cdAt_Mreg : ContDiffAt ℝ 1 Mreg bQ := cd_Mreg.contDiffAt (isOpen_UQ.mem_nhds bQ_mem)

/-- The implicit function `(θ, L) ↦ (φ, λ)` of the regularized moment equations. -/
def ψ : ℝ × ℝ → ℝ × ℝ := cdAt_Mreg.implicitFunction one_ne_zero Tb_inv

theorem ψ_self : ψ (θ₂, 0) = (ObtuseMono.t₂, lam₀) :=
  cdAt_Mreg.implicitFunction_apply_self one_ne_zero Tb_inv

theorem ψ_eq : ∀ᶠ x in 𝓝 ((θ₂, 0) : ℝ × ℝ), Mreg (x, ψ x) = 0 := by
  have h := cdAt_Mreg.eventually_apply_implicitFunction one_ne_zero Tb_inv
  rw [Mreg_base] at h
  exact h

theorem ψ_cd : ∀ᶠ x in 𝓝 ((θ₂, 0) : ℝ × ℝ), ContDiffAt ℝ 1 ψ x :=
  (cdAt_Mreg.contDiffAt_implicitFunction one_ne_zero Tb_inv).eventually (by simp)

theorem ψ_diff : DifferentiableAt ℝ ψ (θ₂, 0) :=
  (cdAt_Mreg.contDiffAt_implicitFunction one_ne_zero Tb_inv).differentiableAt one_ne_zero

/-! ## The derivative of the junction along `θ = θ₂` -/

/-- The derivative of `L ↦ ψ(θ₂, L)` at `0`. -/
def δψ : ℝ × ℝ := fderiv ℝ ψ (θ₂, 0) (0, 1)

/-- The curve `L ↦ ((θ₂, L), ψ(θ₂, L))`. -/
def γ (L : ℝ) : Q := ((θ₂, L), ψ (θ₂, L))

theorem γ_zero : γ 0 = bQ := by
  unfold γ; rw [ψ_self]; rfl

theorem hasDerivAt_γ : HasDerivAt γ ((0, 1), δψ) 0 := by
  have h1 : HasDerivAt (fun L : ℝ => ((θ₂, L) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h2 := ψ_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  exact h1.prodMk h2

theorem fderiv_γ {F : Q → ℝ} (hF : ContDiffOn ℝ 1 F UQ) :
    HasDerivAt (fun L => F (γ L)) (fderiv ℝ F bQ ((0, 1), (0, 0)) +
      fderiv ℝ F bQ ((0, 0), (δψ.1, δψ.2))) 0 := by
  have h := (hasFDerivAt_bQ hF).comp_hasDerivAt_of_eq (0 : ℝ) hasDerivAt_γ γ_zero.symm
  rw [← map_add] at *
  refine h.congr_deriv ?_
  congr 1
  ext <;> simp

theorem Mreg_γ_eventually : ∀ᶠ L in 𝓝 (0 : ℝ), Mreg (γ L) = 0 := by
  have ht : Tendsto (fun L : ℝ => ((θ₂, L) : ℝ × ℝ)) (𝓝 0) (𝓝 (θ₂, 0)) :=
    (Continuous.tendsto (by fun_prop) 0)
  exact ht.eventually ψ_eq

theorem zero_of_eventually {F : Q → ℝ} {v : ℝ}
    (hv : HasDerivAt (fun L => F (γ L)) v 0) (h0 : ∀ᶠ L in 𝓝 (0 : ℝ), F (γ L) = 0) : v = 0 :=
  hv.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)

/-- `g'(δ) = 2e/3` and `f'(δ) = 0`: the slice derivative of `(f, g)` along `δψ`. -/
theorem δψ_eqs :
    gId θ₂ ObtuseMono.t₂ lam₀ δψ.1 δψ.2 = 2 * (cos θ₂ + 1 / 2) / 3 ∧
      fId θ₂ ObtuseMono.t₂ lam₀ δψ.1 δψ.2 = 0 := by
  have hI := zero_of_eventually (fderiv_γ cd_MIreg)
    (Mreg_γ_eventually.mono fun L h => congrArg Prod.fst h)
  have hR := zero_of_eventually (fderiv_γ cd_MRreg)
    (Mreg_γ_eventually.mono fun L h => congrArg Prod.snd h)
  rw [fderiv_dirL cd_MIreg MIreg_lineL, fderiv_dirS cd_MIreg (MIreg_lineS _ _ _ _ _)] at hI
  rw [fderiv_dirL cd_MRreg MRreg_lineL, fderiv_dirS cd_MRreg (MRreg_lineS _ _ _ _ _)] at hR
  have hs := sθ₂_pos.ne'
  constructor
  · field_simp at hI; linarith
  · linarith

theorem δψ_fst : lam₀ * sin θ₂ * δψ.1 = -(2 * (cos θ₂ + 1 / 2) / 3) * sin ObtuseMono.t₂ := by
  have hd := slice_det (φ := ObtuseMono.t₂) (lam := lam₀) (dp := δψ.1) (dl := δψ.2)
    sθ₂_pos.ne'
  rw [δψ_eqs.1, δψ_eqs.2] at hd
  linarith

/-- The slice derivative of `J_O` at the base point, given `f' = 0` and `g' = 2e/3`. -/
theorem jq_slice_base {dp dl : ℝ} (hf : fId θ₂ ObtuseMono.t₂ lam₀ dp dl = 0)
    (hg : gId θ₂ ObtuseMono.t₂ lam₀ dp dl = 2 * (cos θ₂ + 1 / 2) / 3) :
    (fId θ₂ ObtuseMono.t₂ lam₀ dp dl - gId θ₂ ObtuseMono.t₂ lam₀ dp dl) * sin θ₂ *
          C₀ θ₂ (θ₂ / 2 - ObtuseMono.t₂) +
        (fI θ₂ lam₀ ObtuseMono.t₂ - gI θ₂ lam₀ ObtuseMono.t₂) * sin θ₂ *
          (kappa3Sq θ₂ * S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂) * (-dp)) +
        (C₀ θ₂ (θ₂ / 2 - ObtuseMono.t₂) * (-dp) *
            ((cos θ₂ + 1 / 2) * (fI θ₂ lam₀ ObtuseMono.t₂ + gI θ₂ lam₀ ObtuseMono.t₂) +
              tan (θ₂ / 2) - sin θ₂) +
          S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂) *
            ((cos θ₂ + 1 / 2) * (fId θ₂ ObtuseMono.t₂ lam₀ dp dl + gId θ₂ ObtuseMono.t₂ lam₀ dp dl))) =
      S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂) *
        (-(2 * (cos θ₂ + 1 / 2) / 3) - dp * (1 + 3 * (cos θ₂ + 1 / 2))) := by
  rw [hf, hg, fI_base, gI_base]
  have hΓ := Γ_base
  unfold dd at hΓ
  have hτ := tau_θ₂
  have hk := kappa_mul_sq sθ₂_pos.ne'
  linear_combination (-(2 * (cos θ₂ + 1 / 2) / 3) - dp * (1 + (cos θ₂ + 1 / 2))) * hΓ +
    dp * S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂) * hk - 2 * dp * C₀ θ₂ (θ₂ / 2 - ObtuseMono.t₂) * hτ

/-- The derivative of the junction along `θ = θ₂`. -/
def dJ : ℝ :=
  S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂) * (-(2 * (cos θ₂ + 1 / 2) / 3) - δψ.1 * (1 + 3 * (cos θ₂ + 1 / 2)))

theorem hasDerivAt_Jline : HasDerivAt (fun L => jq (γ L)) dJ 0 := by
  have h := fderiv_γ cd_jq
  rw [fderiv_dirL cd_jq jq_lineL, fderiv_dirS cd_jq (jq_lineS _ _ _ _ _), zero_add,
    jq_slice_base δψ_eqs.2 δψ_eqs.1] at h
  exact h

/-- `(1 + 3e) sin t₂ < λ₃ sin θ₂`. -/
theorem pivot_bound :
    (1 + 3 * (cos θ₂ + 1 / 2)) * sin ObtuseMono.t₂ < lam₀ * sin θ₂ := by
  have h := lam₀_mul
  have hc1 := cθ₂_gt
  have hc2 := cθ₂_lt
  have hst := sin_t₂_pos
  have hs := sθ₂_pos
  have hle := sin_t₂_le
  have h1 := cos_le_one ObtuseMono.t₂
  have hsc := sin_sq_add_cos_sq θ₂
  -- `4 s² sin² t₂ ≤ c² < 1/4` and `s² > 3/4`
  have hq : (2 * sin θ₂ * sin ObtuseMono.t₂) ^ 2 ≤ cos θ₂ ^ 2 := by
    have : 0 ≤ 2 * sin θ₂ * sin ObtuseMono.t₂ := by positivity
    nlinarith
  have hs2 : 3 / 4 < sin θ₂ ^ 2 := by nlinarith
  have hsin2 : sin ObtuseMono.t₂ ^ 2 < 1 / 12 := by nlinarith
  -- multiply the claim by `2 sin t₂ > 0`
  have key : (1 + 3 * (cos θ₂ + 1 / 2)) * sin ObtuseMono.t₂ * (2 * sin ObtuseMono.t₂) <
      lam₀ * sin θ₂ * (2 * sin ObtuseMono.t₂) := by
    rw [h]
    have : 0 < 1 + 3 * (cos θ₂ + 1 / 2) := by linarith
    nlinarith
  exact lt_of_mul_lt_mul_right key (by positivity)

theorem dJ_neg : dJ < 0 := by
  unfold dJ
  have hS : 0 < S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂) :=
    S₁_pos sθ₂_pos.ne' (by linarith [t₂_lt_half]) (by linarith [t₂_pos, θ₂_lt_pi', pi_pos])
  refine mul_neg_of_pos_of_neg hS ?_
  have hD := mul_pos lam₀_pos sθ₂_pos
  have he : 0 < cos θ₂ + 1 / 2 := by linarith [cθ₂_gt]
  have hb := pivot_bound
  have hf := δψ_fst
  have hst := sin_t₂_pos
  -- multiply by `λ₃ s > 0`
  have : (-(2 * (cos θ₂ + 1 / 2) / 3) - δψ.1 * (1 + 3 * (cos θ₂ + 1 / 2))) * (lam₀ * sin θ₂) < 0 := by
    have e : (-(2 * (cos θ₂ + 1 / 2) / 3) - δψ.1 * (1 + 3 * (cos θ₂ + 1 / 2))) * (lam₀ * sin θ₂) =
        -(2 * (cos θ₂ + 1 / 2) / 3) * (lam₀ * sin θ₂ - (1 + 3 * (cos θ₂ + 1 / 2)) * sin ObtuseMono.t₂) := by
      linear_combination (-(1 + 3 * (cos θ₂ + 1 / 2))) * hf
    rw [e]
    have : 0 < lam₀ * sin θ₂ - (1 + 3 * (cos θ₂ + 1 / 2)) * sin ObtuseMono.t₂ := by linarith
    nlinarith
  exact neg_of_mul_neg_left this hD.le

end AngledSofa.ObtuseFive
