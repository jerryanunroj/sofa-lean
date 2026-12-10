import SofaProof.FiveSofa.L1631Red

/-!
# The arm gap on the diagonal in the coordinates `(L, u, v)` (Lemma 16.2.3)

At fixed angle, the arm gap `D = V - U` of (16.20) is `G(L, u, v) = (g(L) - f(L))/s` in the
coordinates `(L, u, v) = sig θ c` (`gapD_eq_Gw`). Its variation along `(1, u_L, v_L)` is
`s dG = g'(L) - f'(L) - u_L E_w(L)/2 + v_L s e^{kL} - u_L s e^{-kL}` (`fderiv_Gw_apply`), in the
notation of `lin_bounds` (Lean's `k = cos θ/sin θ`). Partial derivatives in `c` pass through
`sig` (`partial_sig`).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1623

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.FiveSofa.L1631

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- Partial derivatives in `c` at fixed angle, through the coordinates `sig`. -/
theorem partial_sig {F : P → ℝ} {G : E3 → ℝ} {θ : ℝ} {c : E3}
    (hF : DifferentiableAt ℝ F (θ, c)) (hG : DifferentiableAt ℝ G (sig θ c))
    (h : ∀ c' : E3, F (θ, c') = G (sig θ c')) (δ : E3) :
    fderiv ℝ F (θ, c) (0, δ) = fderiv ℝ G (sig θ c) (fderiv ℝ (sig θ) c δ) := by
  have h1 := hF.hasFDerivAt.comp c (hasFDerivAt_prodMk_right θ c)
  have h2 := hG.hasFDerivAt.comp c ((differentiable_sig θ) c).hasFDerivAt
  have e : (F ∘ fun c' => (θ, c')) = G ∘ sig θ := funext fun c' => h c'
  rw [e] at h1
  have := congrArg (fun L : E3 →L[ℝ] ℝ => L δ) (h1.unique h2)
  simpa using this

/-- The arm gap in the coordinates `w = (L, u, v)`. -/
def Gw (θ : ℝ) (w : E3) : ℝ := (gw θ w.2.1 w.2.2 w.1 - fw θ w.2.1 w.1) / sin θ

theorem gapD_eq_Gw {θ : ℝ} (hs : sin θ ≠ 0) (c : E3) : gapD (θ, c) = Gw θ (sig θ c) := by
  obtain ⟨φ, ψ, lam⟩ := c
  simp only [gapD, Gw, sig]
  rw [show θ - ψ = φ + (θ - ψ - φ) by ring, fMid_shift hs, gII_shift hs, add_sub_cancel_left]

theorem contDiff_Gw (θ : ℝ) : ContDiff ℝ 1 (Gw θ) := by
  rw [← contDiffOn_univ]
  unfold Gw
  exact ((cd_gw (θ := θ) isOpen_univ (U := fun w : E3 => w.2.1) (V := fun w : E3 => w.2.2)
    (X := fun w : E3 => w.1) contDiffOn_snd.fst contDiffOn_snd.snd contDiffOn_fst).sub
    (cd_fw (θ := θ) isOpen_univ (U := fun w : E3 => w.2.1) (X := fun w : E3 => w.1)
      contDiffOn_snd.fst contDiffOn_fst)).div_const _

theorem fderiv_Gw_L (θ : ℝ) (w : E3) :
    fderiv ℝ (Gw θ) w (1, 0, 0) =
      ((-(cos θ / sin θ) * gw θ w.2.1 w.2.2 w.1 +
          (1 / 2 - tan (θ / 2) / (2 * sin θ) - fw θ w.2.1 w.1 / (2 * sin θ))) -
        (cos θ / sin θ * fw θ w.2.1 w.1 + tan (θ / 2) / sin θ)) / sin θ := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_Gw θ).differentiable (by norm_num) w) ?_
  have h := ((hasDerivAt_shift (hasDerivAt_gw θ w.2.1 w.2.2 w.1)).sub
    (hasDerivAt_shift (hasDerivAt_fw θ w.2.1 w.1))).div_const (sin θ)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [line3, Gw, mul_one, mul_zero, add_zero, Pi.sub_apply]

theorem fderiv_Gw_u {θ : ℝ} (hs : sin θ ≠ 0) (w : E3) :
    fderiv ℝ (Gw θ) w (0, 1, 0) =
      (-(Ew θ w.1 / 2) - sin θ * exp (cos θ / sin θ * w.1)) / sin θ := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_Gw θ).differentiable (by norm_num) w) ?_
  have e : (fun r : ℝ => Gw θ (w + r • ((0, 1, 0) : E3))) = fun r =>
      Gw θ w + r * ((-(Ew θ w.1 / 2) - sin θ * exp (cos θ / sin θ * w.1)) / sin θ) := by
    funext r
    simp only [line3, Gw, mul_zero, add_zero, mul_one]
    rw [gw_affine hs (w.2.1 + r), gw_affine hs w.2.1, fw_affine θ (w.2.1 + r), fw_affine θ w.2.1]
    field_simp
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    ((-(Ew θ w.1 / 2) - sin θ * exp (cos θ / sin θ * w.1)) / sin θ)).const_add (Gw θ w)

theorem fderiv_Gw_v {θ : ℝ} (hs : sin θ ≠ 0) (w : E3) :
    fderiv ℝ (Gw θ) w (0, 0, 1) = exp (-(cos θ / sin θ) * w.1) := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_Gw θ).differentiable (by norm_num) w) ?_
  have e : (fun r : ℝ => Gw θ (w + r • ((0, 0, 1) : E3))) = fun r =>
      Gw θ w + r * exp (-(cos θ / sin θ) * w.1) := by
    funext r
    simp only [line3, Gw, mul_zero, add_zero, mul_one]
    rw [gw_affine hs w.2.1 (w.2.2 + r), gw_affine hs w.2.1 w.2.2]
    field_simp
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (exp (-(cos θ / sin θ) * w.1))).const_add (Gw θ w)

end AngledSofa.FiveSofa.L1623
