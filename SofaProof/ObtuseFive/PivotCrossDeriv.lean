import SofaProof.ObtuseFive.PivotMoment
import SofaProof.ObtuseFive.PivotPhase
import SofaProof.ThreePhase.Match
import SofaStatement.Tests

/-!
# The crossing derivative in closed form (Lemma 16.4.1, first part)

We compute the crossing derivative `crossK` of `JacobianO.lean` explicitly, at a point
`q = (φ, L, u, v)` with `λ ≠ 0` and `sin φ ≠ 0`:

* the length derivatives of the moments are `∂_L MI = Y(L) sin L` and `∂_L MR = Y(L) cos L`
  (`fderiv_MIw_L`, `fderiv_MRw_L`);
* the four partial derivatives of the junction `Jw` (`fderiv_Jw_φ`, `fderiv_Jw_L`, `fderiv_Jw_u`,
  `fderiv_Jw_v`), with `C₀' = κ₃² S₁` and `S₁' = C₀`;
* the phase response `Φ_L = (sin (θ - φ) u_L - sin φ v_L)/λ` (formula (16.17) of the proof of
  Lemma 16.2.3, from (16.4)), the first component of the inverse of the change of coordinates
  applied to `momDir` (`inverse_sig_apply_fst`).

Together, `crossK = Φ_L ∂_φ J + ∂_L J + u_L ∂_u J + v_L ∂_v J` (`crossK_eq`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-! ## Directional derivatives along lines -/

theorem fderiv_apply_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {w d : E} (hf : DifferentiableAt ℝ f w) {A : ℝ}
    (h : HasDerivAt (fun r : ℝ => f (w + r • d)) A 0) : fderiv ℝ f w d = A := by
  have hl : HasDerivAt (fun r : ℝ => w + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have h1 : HasDerivAt (fun r : ℝ => f (w + r • d)) (fderiv ℝ f w d) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h1.unique h

theorem line3 (w : E3) (r a b c : ℝ) :
    w + r • ((a, b, c) : E3) = (w.1 + r * a, w.2.1 + r * b, w.2.2 + r * c) := by
  ext <;> simp

theorem line4 (q : ℝ × E3) (r a b c d : ℝ) :
    q + r • ((a, b, c, d) : ℝ × E3) =
      (q.1 + r * a, q.2.1 + r * b, q.2.2.1 + r * c, q.2.2.2 + r * d) := by
  ext <;> simp

theorem hasDerivAt_shift {F : ℝ → ℝ} {F' x : ℝ} (h : HasDerivAt F F' x) :
    HasDerivAt (fun r : ℝ => F (x + r)) F' 0 := by
  have h2 : HasDerivAt (fun r : ℝ => x + r) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have := h.comp_of_eq (0 : ℝ) h2 (by simp)
  rw [mul_one] at this
  exact this

/-! ## The arms -/

theorem hasDerivAt_fw (θ u x : ℝ) :
    HasDerivAt (fw θ u) (cos θ / sin θ * fw θ u x + tan (θ / 2) / sin θ) x := by
  unfold fw
  exact hasDerivAt_linODE _ continuous_const _ _ x

theorem hasDerivAt_gw (θ u v x : ℝ) :
    HasDerivAt (gw θ u v) (-(cos θ / sin θ) * gw θ u v x +
      (1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ u x / (2 * sin θ))) x := by
  have hc := continuous_fw θ u
  unfold gw
  exact hasDerivAt_linODE _ (by fun_prop) _ _ x

/-! ## The length derivatives of the moments -/

theorem fderiv_MIw_L (θ : ℝ) (w : E3) :
    fderiv ℝ (MIw θ) w (1, 0, 0) = Yw θ w.2.1 w.2.2 w.1 * sin w.1 := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_MIw θ).differentiable (by norm_num) w) ?_
  have hc : Continuous fun x => Yw θ w.2.1 w.2.2 x * sin x :=
    (continuous_Yw θ _ _).mul continuous_sin
  have h1 := hasDerivAt_shift (hc.integral_hasStrictDerivAt 0 w.1).hasDerivAt
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [line3, MIw, mul_one, mul_zero, add_zero]

theorem fderiv_MRw_L (θ : ℝ) (w : E3) :
    fderiv ℝ (MRw θ) w (1, 0, 0) = Yw θ w.2.1 w.2.2 w.1 * cos w.1 := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_MRw θ).differentiable (by norm_num) w) ?_
  have hc : Continuous fun x => Yw θ w.2.1 w.2.2 x * cos x :=
    (continuous_Yw θ _ _).mul continuous_cos
  have h1 := (hasDerivAt_shift (hc.integral_hasStrictDerivAt 0 w.1).hasDerivAt).sub_const
    (sin θ * w.2.1)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [line3, MRw, mul_one, mul_zero, add_zero]

/-! ## The junction -/

/-- The junction as a function of the two arm values `f, g` and of `ξ = ψ - θ/2`. -/
def jfun (θ f g ξ : ℝ) : ℝ :=
  (f - g) * sin θ * C₀ θ ξ + S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + tan (θ / 2) - sin θ)

/-- The derivative of `jfun` along a curve. -/
def jder (θ f g ξ f' g' ξ' : ℝ) : ℝ :=
  (f' - g') * sin θ * C₀ θ ξ + (f - g) * sin θ * (kappa3Sq θ * S₁ θ ξ * ξ') +
    C₀ θ ξ * ξ' * ((cos θ + 1 / 2) * (f + g) + tan (θ / 2) - sin θ) +
    S₁ θ ξ * ((cos θ + 1 / 2) * (f' + g'))

theorem Jw_eq (θ : ℝ) (q : ℝ × E3) :
    Jw θ q = jfun θ (fw θ q.2.2.1 q.2.1) (gw θ q.2.2.1 q.2.2.2 q.2.1) (θ / 2 - q.1 - q.2.1) :=
  rfl

theorem hasDerivAt_jfun (θ : ℝ) {F G X : ℝ → ℝ} {F' G' X' : ℝ} (hF : HasDerivAt F F' 0)
    (hG : HasDerivAt G G' 0) (hX : HasDerivAt X X' 0) :
    HasDerivAt (fun r => jfun θ (F r) (G r) (X r)) (jder θ (F 0) (G 0) (X 0) F' G' X') 0 := by
  have hC := (ThreePhaseMatch.hasDerivAt_C₀ θ (X 0)).comp (0 : ℝ) hX
  have hS := (ThreePhaseMatch.hasDerivAt_S₁ θ (X 0)).comp (0 : ℝ) hX
  have h := ((((hF.sub hG).mul_const (sin θ)).mul hC).add
    (hS.mul ((((hF.add hG).const_mul (cos θ + 1 / 2)).add_const (tan (θ / 2))).sub_const
      (sin θ))))
  refine h.congr_deriv ?_
  simp only [jder, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- `∂_φ J`. -/
theorem fderiv_Jw_φ {θ : ℝ} (hθ : θ ∈ AngW) (q : ℝ × E3) :
    fderiv ℝ (Jw θ) q (1, 0, 0, 0) =
      jder θ (fw θ q.2.2.1 q.2.1) (gw θ q.2.2.1 q.2.2.2 q.2.1) (θ / 2 - q.1 - q.2.1) 0 0 (-1) := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_Jw hθ).differentiable (by norm_num) q) ?_
  have hX : HasDerivAt (fun r : ℝ => θ / 2 - (q.1 + r * 1) - q.2.1) (-1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add q.1).const_sub (θ / 2)
      |>.sub_const q.2.1
  have h := hasDerivAt_jfun θ (hasDerivAt_const (0 : ℝ) (fw θ q.2.2.1 q.2.1))
    (hasDerivAt_const (0 : ℝ) (gw θ q.2.2.1 q.2.2.2 q.2.1)) hX
  simp only [mul_one, add_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [line4, Jw_eq, mul_one, mul_zero, add_zero]

/-- `∂_L J`. -/
theorem fderiv_Jw_L {θ : ℝ} (hθ : θ ∈ AngW) (q : ℝ × E3) :
    fderiv ℝ (Jw θ) q (0, 1, 0, 0) =
      jder θ (fw θ q.2.2.1 q.2.1) (gw θ q.2.2.1 q.2.2.2 q.2.1) (θ / 2 - q.1 - q.2.1)
        (cos θ / sin θ * fw θ q.2.2.1 q.2.1 + tan (θ / 2) / sin θ)
        (-(cos θ / sin θ) * gw θ q.2.2.1 q.2.2.2 q.2.1 +
          (1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ q.2.2.1 q.2.1 / (2 * sin θ))) (-1) := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_Jw hθ).differentiable (by norm_num) q) ?_
  have hX : HasDerivAt (fun r : ℝ => θ / 2 - q.1 - (q.2.1 + r)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add q.2.1).const_sub (θ / 2 - q.1)
  have h := hasDerivAt_jfun θ (hasDerivAt_shift (hasDerivAt_fw θ q.2.2.1 q.2.1))
    (hasDerivAt_shift (hasDerivAt_gw θ q.2.2.1 q.2.2.2 q.2.1)) hX
  simp only [add_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [line4, Jw_eq, mul_one, mul_zero, add_zero]

/-- `∂_u J`. -/
theorem fderiv_Jw_u {θ : ℝ} (hθ : θ ∈ AngW) (q : ℝ × E3) :
    fderiv ℝ (Jw θ) q (0, 0, 1, 0) =
      jder θ (fw θ q.2.2.1 q.2.1) (gw θ q.2.2.1 q.2.2.2 q.2.1) (θ / 2 - q.1 - q.2.1)
        (sin θ * exp (cos θ / sin θ * q.2.1)) (-(Ew θ q.2.1 / 2)) 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_W hθ).ne'
  refine fderiv_apply_of_hasDerivAt ((contDiff_Jw hθ).differentiable (by norm_num) q) ?_
  have hF : HasDerivAt (fun r : ℝ => fw θ (q.2.2.1 + r) q.2.1)
      (sin θ * exp (cos θ / sin θ * q.2.1)) 0 := by
    have e : (fun r : ℝ => fw θ (q.2.2.1 + r) q.2.1) = fun r =>
        fw θ q.2.2.1 q.2.1 + r * (sin θ * exp (cos θ / sin θ * q.2.1)) := by
      funext r
      rw [fw_affine θ (q.2.2.1 + r), fw_affine θ q.2.2.1]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (sin θ * exp (cos θ / sin θ * q.2.1))).const_add (fw θ q.2.2.1 q.2.1)
  have hG : HasDerivAt (fun r : ℝ => gw θ (q.2.2.1 + r) q.2.2.2 q.2.1) (-(Ew θ q.2.1 / 2)) 0 := by
    have e : (fun r : ℝ => gw θ (q.2.2.1 + r) q.2.2.2 q.2.1) = fun r =>
        gw θ q.2.2.1 q.2.2.2 q.2.1 + r * (-(Ew θ q.2.1 / 2)) := by
      funext r
      rw [gw_affine hs (q.2.2.1 + r), gw_affine hs q.2.2.1]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (-(Ew θ q.2.1 / 2))).const_add (gw θ q.2.2.1 q.2.2.2 q.2.1)
  have h := hasDerivAt_jfun θ hF hG (hasDerivAt_const (0 : ℝ) (θ / 2 - q.1 - q.2.1))
  simp only [add_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [line4, Jw_eq, mul_one, mul_zero, add_zero]

/-- `∂_v J`. -/
theorem fderiv_Jw_v {θ : ℝ} (hθ : θ ∈ AngW) (q : ℝ × E3) :
    fderiv ℝ (Jw θ) q (0, 0, 0, 1) =
      jder θ (fw θ q.2.2.1 q.2.1) (gw θ q.2.2.1 q.2.2.2 q.2.1) (θ / 2 - q.1 - q.2.1)
        0 (sin θ * exp (-(cos θ / sin θ) * q.2.1)) 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_W hθ).ne'
  refine fderiv_apply_of_hasDerivAt ((contDiff_Jw hθ).differentiable (by norm_num) q) ?_
  have hG : HasDerivAt (fun r : ℝ => gw θ q.2.2.1 (q.2.2.2 + r) q.2.1)
      (sin θ * exp (-(cos θ / sin θ) * q.2.1)) 0 := by
    have e : (fun r : ℝ => gw θ q.2.2.1 (q.2.2.2 + r) q.2.1) = fun r =>
        gw θ q.2.2.1 q.2.2.2 q.2.1 + r * (sin θ * exp (-(cos θ / sin θ) * q.2.1)) := by
      funext r
      rw [gw_affine hs q.2.2.1 (q.2.2.2 + r), gw_affine hs q.2.2.1 q.2.2.2]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (sin θ * exp (-(cos θ / sin θ) * q.2.1))).const_add (gw θ q.2.2.1 q.2.2.2 q.2.1)
  have h := hasDerivAt_jfun θ (hasDerivAt_const (0 : ℝ) (fw θ q.2.2.1 q.2.1)) hG
    (hasDerivAt_const (0 : ℝ) (θ / 2 - q.1 - q.2.1))
  simp only [add_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [line4, Jw_eq, mul_one, mul_zero, add_zero]

theorem clm_apply4 (D : ℝ × E3 →L[ℝ] ℝ) (x y z w : ℝ) :
    D (x, y, z, w) = x * D (1, 0, 0, 0) + y * D (0, 1, 0, 0) + z * D (0, 0, 1, 0) +
      w * D (0, 0, 0, 1) := by
  have : ((x, y, z, w) : ℝ × E3) = x • ((1, 0, 0, 0) : ℝ × E3) + y • ((0, 1, 0, 0) : ℝ × E3) +
      z • ((0, 0, 1, 0) : ℝ × E3) + w • ((0, 0, 0, 1) : ℝ × E3) := by
    ext <;> simp
  rw [this, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-! ## The phase response -/

/-- The phase response `Φ_L = (sin (θ - φ) p - sin φ q)/λ` to a change `(1, p, q)` of `(L, u, v)`
(formula (16.17), from (16.4)). -/
def phiResp (θ : ℝ) (c : E3) (p q : ℝ) : ℝ := (sin (θ - c.1) * p - sin c.1 * q) / c.2.2

theorem inverse_sig_apply_fst {θ : ℝ} (hs : sin θ ≠ 0) {c : E3} (hl : c.2.2 ≠ 0)
    (hφ : sin c.1 ≠ 0) (p q : ℝ) :
    ((fderiv ℝ (sig θ) c).inverse (1, p, q)).1 = phiResp θ c p q := by
  have ha := isInvertible_of_det_ne (det_ne_zero_of_injective (sig_injective hs hl hφ))
  set Φ := phiResp θ c p q with hΦ
  set Λ := (sin θ * p - (-sin c.1 / (2 * sin θ) + c.2.2 * cos c.1) * Φ) / sin c.1 with hΛ
  have key : fderiv ℝ (sig θ) c (Φ, -1 - Φ, Λ) = (1, p, q) := by
    rw [fderiv_sig_apply]
    simp only
    have hst : sin (θ - c.1) = sin θ * cos c.1 - cos θ * sin c.1 := sin_sub _ _
    have hct : cos (θ - c.1) = cos θ * cos c.1 + sin θ * sin c.1 := cos_sub _ _
    have hpc := sin_sq_add_cos_sq c.1
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · simp only [hΛ]
      field_simp
      ring
    · simp only [hΛ, hΦ, phiResp]
      rw [hct, hst]
      field_simp
      linear_combination (2 * cos θ * c.2.2 * p * sin θ ^ 2 * sin c.1 -
        2 * cos c.1 * c.2.2 * p * sin θ ^ 3 + 2 * c.2.2 * q * sin θ ^ 2 * sin c.1) * hpc
  rw [← key, ha.inverse_apply_self]

/-- **The crossing derivative as a sum of partial derivatives.** -/
theorem crossK_eq {θ : ℝ} (hθ : θ ∈ AngW) {c : E3} (hl : c.2.2 ≠ 0) (hφ : sin c.1 ≠ 0) :
    crossK (fderiv ℝ (sig θ) c) (fderiv ℝ (Jw θ) (c.1, sig θ c))
        (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) =
      phiResp θ c (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1
          (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 *
          fderiv ℝ (Jw θ) (c.1, sig θ c) (1, 0, 0, 0) +
        fderiv ℝ (Jw θ) (c.1, sig θ c) (0, 1, 0, 0) +
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1 *
          fderiv ℝ (Jw θ) (c.1, sig θ c) (0, 0, 1, 0) +
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2 *
          fderiv ℝ (Jw θ) (c.1, sig θ c) (0, 0, 0, 1) := by
  have hs : sin θ ≠ 0 := (sin_pos_W hθ).ne'
  unfold crossK
  have hm : momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c)) =
      (1, (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.1,
        (momDir (fderiv ℝ (MIw θ) (sig θ c)) (fderiv ℝ (MRw θ) (sig θ c))).2.2) := rfl
  rw [hm, inverse_sig_apply_fst hs hl hφ, clm_apply4, one_mul]

end AngledSofa.ObtuseFive
