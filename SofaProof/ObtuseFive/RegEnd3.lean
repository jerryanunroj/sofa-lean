import SofaProof.ObtuseFive.RegEnd2

/-!
# The regularized system: derivatives in the length and along the zero-length slice

Continuing `RegEnd2.lean`: the derivatives of `R` and `J_O` in the length at the base point
(`MRreg_lineL`: `R_L = Y(t₂) = 0`; `jq_lineL`: `J_L = 0`, the cancellation "along the middle
flow the time remaining decreases at unit speed" of Lemma 16.4.1), and the derivatives of the
three functions along the zero-length slice `L = 0` in a direction `(dφ, dλ)`, where they are
explicit (`MIreg_zero`, `MRreg_zero`, `jq_zero`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ThreePhaseMatch

local notation "Q" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ## The length derivatives of `R` and `J_O` -/

theorem MRreg_lineL : HasDerivAt (fun L => MRreg ((θ₂, L), (ObtuseMono.t₂, lam₀))) 0 0 := by
  set Y := Yg θ₂ ObtuseMono.t₂ lam₀
  have e : (fun L => MRreg ((θ₂, L), (ObtuseMono.t₂, lam₀))) = fun L =>
      (∫ t in ObtuseMono.t₂..ObtuseMono.t₂ + L, Y t * cos (t - ObtuseMono.t₂)) -
        (fI θ₂ lam₀ ObtuseMono.t₂ - tan (θ₂ / 2)) := by
    funext L
    unfold MRreg momentRO
    rw [show θ₂ - (θ₂ - ObtuseMono.t₂ - L) = ObtuseMono.t₂ + L by ring]
    rfl
  rw [e]
  have hc : Continuous fun t => Y t * cos (t - ObtuseMono.t₂) := by
    have := continuous_Yg θ₂ ObtuseMono.t₂ lam₀; fun_prop
  have h1 := ((hc.integral_hasStrictDerivAt ObtuseMono.t₂ (ObtuseMono.t₂ + 0)).hasDerivAt.comp
    (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add ObtuseMono.t₂)).sub_const
    (fI θ₂ lam₀ ObtuseMono.t₂ - tan (θ₂ / 2))
  refine h1.congr_deriv ?_
  simp only [add_zero, sub_self, cos_zero, mul_one, Y, Yg_base]

theorem jq_L_eq (L : ℝ) :
    jq ((θ₂, L), (ObtuseMono.t₂, lam₀)) =
      (fMid θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + L) -
          gII θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + L)) * sin θ₂ *
          C₀ θ₂ (θ₂ / 2 - ObtuseMono.t₂ - L) +
        S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂ - L) *
          ((cos θ₂ + 1 / 2) * (fMid θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + L) +
            gII θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + L)) + tan (θ₂ / 2) - sin θ₂) := by
  unfold jq JOf Pq
  simp only
  rw [show θ₂ - (θ₂ - ObtuseMono.t₂ - L) = ObtuseMono.t₂ + L by ring,
    show θ₂ - ObtuseMono.t₂ - L - θ₂ / 2 = θ₂ / 2 - ObtuseMono.t₂ - L by ring]

theorem hasDerivAt_C₀_shift (θ h : ℝ) :
    HasDerivAt (fun L => C₀ θ (h - L)) (kappa3Sq θ * S₁ θ h * (-1)) 0 := by
  have h2 : HasDerivAt (fun L => C₀ θ (h - L)) (kappa3Sq θ * S₁ θ (h - 0) * (-1)) 0 :=
    (hasDerivAt_C₀ θ (h - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub h)
  rw [sub_zero] at h2; exact h2

theorem hasDerivAt_S₁_shift (θ h : ℝ) :
    HasDerivAt (fun L => S₁ θ (h - L)) (C₀ θ h * (-1)) 0 := by
  have h2 : HasDerivAt (fun L => S₁ θ (h - L)) (C₀ θ (h - 0) * (-1)) 0 :=
    (hasDerivAt_S₁ θ (h - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub h)
  rw [sub_zero] at h2; exact h2

theorem kappa_mul_sq {θ : ℝ} (hs : sin θ ≠ 0) :
    kappa3Sq θ * sin θ ^ 2 = cos θ ^ 2 - 1 / 4 := by
  unfold kappa3Sq; field_simp

theorem jq_lineL : HasDerivAt (fun L => jq ((θ₂, L), (ObtuseMono.t₂, lam₀))) 0 0 := by
  rw [funext jq_L_eq]
  set h₀ := θ₂ / 2 - ObtuseMono.t₂
  have hf := hasDerivAt_fMid_base
  have hg := hasDerivAt_gII_base
  have hC := hasDerivAt_C₀_shift θ₂ h₀
  have hS := hasDerivAt_S₁_shift θ₂ h₀
  have H := (((hf.sub hg).mul_const (sin θ₂)).mul hC).add
    (hS.mul ((((hf.add hg).const_mul (cos θ₂ + 1 / 2)).add_const (tan (θ₂ / 2))).sub_const
      (sin θ₂)))
  refine H.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, add_zero, fMid_base, gII_base, sub_zero]
  have hs := sθ₂_pos.ne'
  have hτ := tau_θ₂
  have hk := kappa_mul_sq hs
  linear_combination (-(2 : ℝ)) * C₀ θ₂ h₀ * hτ + S₁ θ₂ h₀ * hk

/-! ## The derivatives along the zero-length slice -/

/-- The derivative of `f(φ)` in the direction `(dφ, dλ)`. -/
def fId (θ φ lam dp dl : ℝ) : ℝ := (-sin φ / (2 * sin θ) + lam * cos φ) * dp + sin φ * dl

/-- The derivative of `g(φ)` in the direction `(dφ, dλ)`. -/
def gId (θ φ lam dp dl : ℝ) : ℝ :=
  (-cos φ / 2 + cos θ * sin φ / (2 * sin θ) - lam * cos (θ - φ)) * dp + sin (θ - φ) * dl

theorem hasDerivAt_line (a d : ℝ) : HasDerivAt (fun t : ℝ => a + t * d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add a

theorem fI_line (θ φ lam dp dl : ℝ) :
    HasDerivAt (fun t => fI θ (lam + t * dl) (φ + t * dp)) (fId θ φ lam dp dl) 0 := by
  have hp := hasDerivAt_line φ dp
  have hl := hasDerivAt_line lam dl
  have H := ((hp.cos.const_add 1).div_const (2 * sin θ)).add (hl.mul hp.sin)
  unfold fI fId
  refine H.congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

theorem gI_line (θ φ lam dp dl : ℝ) :
    HasDerivAt (fun t => gI θ (lam + t * dl) (φ + t * dp)) (gId θ φ lam dp dl) 0 := by
  have hp := hasDerivAt_line φ dp
  have hl := hasDerivAt_line lam dl
  have hq : HasDerivAt (fun t : ℝ => θ - (φ + t * dp)) (-dp) 0 := hp.const_sub θ
  have H := ((hp.sin.neg.div_const 2).sub
    ((hp.cos.const_add 1).const_mul (cos θ) |>.div_const (2 * sin θ))).add (hl.mul hq.sin)
  unfold gI gId
  refine H.congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

theorem hasDerivAt_curveS (θ φ lam dp dl : ℝ) :
    HasDerivAt (fun t : ℝ => (((θ, 0), (φ + t * dp, lam + t * dl)) : Q)) ((0, 0), (dp, dl)) 0 :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_line φ dp).prodMk (hasDerivAt_line lam dl))

theorem MIreg_lineS (θ φ lam dp dl : ℝ) :
    HasDerivAt (fun t => MIreg ((θ, 0), (φ + t * dp, lam + t * dl)))
      (gId θ φ lam dp dl / sin θ / 2) 0 := by
  simp only [MIreg_zero]
  exact (((gI_line θ φ lam dp dl).sub_const _).div_const _ |>.sub_const 1).div_const 2

theorem MRreg_lineS (θ φ lam dp dl : ℝ) :
    HasDerivAt (fun t => MRreg ((θ, 0), (φ + t * dp, lam + t * dl))) (-fId θ φ lam dp dl) 0 := by
  simp only [MRreg_zero]
  exact ((fI_line θ φ lam dp dl).sub_const _).neg

theorem jq_lineS (θ φ lam dp dl : ℝ) :
    HasDerivAt (fun t => jq ((θ, 0), (φ + t * dp, lam + t * dl)))
      ((fId θ φ lam dp dl - gId θ φ lam dp dl) * sin θ * C₀ θ (θ / 2 - φ) +
        (fI θ lam φ - gI θ lam φ) * sin θ * (kappa3Sq θ * S₁ θ (θ / 2 - φ) * (-dp)) +
        (C₀ θ (θ / 2 - φ) * (-dp) *
            ((cos θ + 1 / 2) * (fI θ lam φ + gI θ lam φ) + tan (θ / 2) - sin θ) +
          S₁ θ (θ / 2 - φ) * ((cos θ + 1 / 2) * (fId θ φ lam dp dl + gId θ φ lam dp dl)))) 0 := by
  simp only [jq_zero]
  have hf := fI_line θ φ lam dp dl
  have hg := gI_line θ φ lam dp dl
  have hξ : HasDerivAt (fun t : ℝ => θ / 2 - (φ + t * dp)) (-dp) 0 :=
    (hasDerivAt_line φ dp).const_sub _
  have hC : HasDerivAt (fun t => C₀ θ (θ / 2 - (φ + t * dp)))
      (kappa3Sq θ * S₁ θ (θ / 2 - φ) * (-dp)) 0 := by
    exact (hasDerivAt_C₀ θ (θ / 2 - φ)).comp_of_eq (0 : ℝ) hξ (by ring)
  have hS : HasDerivAt (fun t => S₁ θ (θ / 2 - (φ + t * dp))) (C₀ θ (θ / 2 - φ) * (-dp)) 0 := by
    exact (hasDerivAt_S₁ θ (θ / 2 - φ)).comp_of_eq (0 : ℝ) hξ (by ring)
  have H := (((hf.sub hg).mul_const (sin θ)).mul hC).add
    (hS.mul ((((hf.add hg).const_mul (cos θ + 1 / 2)).add_const (tan (θ / 2))).sub_const
      (sin θ)))
  refine H.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, zero_mul, add_zero]

end AngledSofa.ObtuseFive
