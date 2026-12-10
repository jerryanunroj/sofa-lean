import SofaProof.FiveSofa.Frame
import SofaProof.Paper.Ch08_L852

/-!
# Remark 13.5.5(ii): the signs of the arms at the cuts

Remark 13.5.5(ii) states: the matching equations and (P0)–(P1) imply `F(φ) > 0`, `F(ψ) < 1` and
`G(φ) > 1` by Lemma 10.6.2. This matters near `θ₂`, where `F(φ) → 0` and `F(ψ) → 1`.

These are the inequalities `F(ψ) < 1 < G(φ)`, `0 < sF(φ) ≤ (G(φ) − 1) sin L` of (10.4), with
`L = θ − ψ − φ`, used as (13.17) in the proof of Theorem 13.5.4. The repository's clearance frame
`FiveSofa.OSetup` assumes `F(φ) > 0` (it is checked at the explicit roots), so the general
implication of the remark is proved here.

Setting (the frame of `SofaProof/FiveSofa/Frame.lean`): `0 < θ < π`, `f` a continuous arm length,
`F = Fa θ f = (f − τ)/s`, `G = Ga θ f`, `G(t) = F(θ − t)`, and cuts `0 < φ < ψ < χ = θ − φ`.
Hypotheses:

* the matching equations in the form of the two moments (I) and (R) of Proposition 10.2.3,
  `∫_φ^{θ−ψ} (1 − G) sin(r − φ) dr = 0` and `∫_φ^{θ−ψ} (1 − G) cos(r − φ) dr = −(f(φ) − τ)`
  (for the arms of Theorem 13.5.4 these follow from the matching equation `q(φ) = E_B(θ − ψ)`,
  see `FiveSofa.OSetup.momentI_eq`, `momentR_eq`, which do not use `F(φ) > 0`);
* (P0): `φ + 2L ≤ π`;
* the consequence of (P1) used by Lemma 10.6.2: `F` is strictly increasing on `[φ, θ − φ]`
  (by (P1), `F' > 0` there, off finitely many breaks, and `F` is continuous).

Conclusion (`remark1355`): `0 < F(φ)`, `F(ψ) < 1`, `1 < G(φ)` and `s F(φ) ≤ (G(φ) − 1) sin L`.

Proof (as in Lemma 10.6.2): the clearance `Γ(t) = ∫_ψ^t (1 − F(x)) sin(t − x) dx` solves
`Γ'' + Γ = 1 − F` with `Γ(ψ) = Γ'(ψ) = 0`; by (I) and (R), `Γ(χ) = 0` and `Γ'(χ) = −s F(φ)`.
Lemma 8.5.2 (`Paper.lemma852`) with the strictly decreasing `1 − F` gives the four inequalities.
-/

noncomputable section

namespace AngledSofa.Paper.R1355

open Real Set intervalIntegral FiveSofa

variable {θ φ ψ : ℝ} {f : ℝ → ℝ}

/-- `∫_ψ^t (1 − F) cos`. -/
def Aint (θ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in ψ..t, (1 - Fa θ f x) * cos x

/-- `∫_ψ^t (1 − F) sin`. -/
def Bint (θ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in ψ..t, (1 - Fa θ f x) * sin x

/-- The clearance `Γ(t) = ∫_ψ^t (1 − F(x)) sin(t − x) dx`. -/
def Gam (θ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := sin t * Aint θ ψ f t - cos t * Bint θ ψ f t

/-- `Γ'(t) = ∫_ψ^t (1 − F(x)) cos(t − x) dx`. -/
def Gam' (θ ψ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := cos t * Aint θ ψ f t + sin t * Bint θ ψ f t

theorem continuous_Fa (hf : Continuous f) : Continuous (Fa θ f) := by
  unfold Fa; fun_prop

theorem hasDerivAt_Aint (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Aint θ ψ f) ((1 - Fa θ f t) * cos t) t :=
  (Continuous.integral_hasStrictDerivAt (by have := continuous_Fa (θ := θ) hf; fun_prop) ψ t).hasDerivAt

theorem hasDerivAt_Bint (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Bint θ ψ f) ((1 - Fa θ f t) * sin t) t :=
  (Continuous.integral_hasStrictDerivAt (by have := continuous_Fa (θ := θ) hf; fun_prop) ψ t).hasDerivAt

theorem hasDerivAt_Gam (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Gam θ ψ f) (Gam' θ ψ f t) t := by
  have h := ((hasDerivAt_sin t).mul (hasDerivAt_Aint (θ := θ) (ψ := ψ) hf t)).sub
    ((hasDerivAt_cos t).mul (hasDerivAt_Bint (θ := θ) (ψ := ψ) hf t))
  refine h.congr_deriv ?_
  simp only [Gam']; ring

theorem hasDerivAt_Gam' (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Gam' θ ψ f) ((1 - Fa θ f t) - Gam θ ψ f t) t := by
  have h := ((hasDerivAt_cos t).mul (hasDerivAt_Aint (θ := θ) (ψ := ψ) hf t)).add
    ((hasDerivAt_sin t).mul (hasDerivAt_Bint (θ := θ) (ψ := ψ) hf t))
  refine h.congr_deriv ?_
  simp only [Gam]
  linear_combination (1 - Fa θ f t) * sin_sq_add_cos_sq t

theorem Gam_eq_integral (hf : Continuous f) (t : ℝ) :
    Gam θ ψ f t = ∫ x in ψ..t, (1 - Fa θ f x) * sin (t - x) := by
  have hF := continuous_Fa (θ := θ) hf
  have e : ∀ x, (1 - Fa θ f x) * sin (t - x) =
      sin t * ((1 - Fa θ f x) * cos x) - cos t * ((1 - Fa θ f x) * sin x) := fun x => by
    rw [sin_sub]; ring
  simp_rw [e]
  rw [integral_sub ((by fun_prop : Continuous fun x => sin t * ((1 - Fa θ f x) * cos x))
      |>.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => cos t * ((1 - Fa θ f x) * sin x)).intervalIntegrable _ _),
    integral_const_mul, integral_const_mul]
  rfl

theorem Gam'_eq_integral (hf : Continuous f) (t : ℝ) :
    Gam' θ ψ f t = ∫ x in ψ..t, (1 - Fa θ f x) * cos (t - x) := by
  have hF := continuous_Fa (θ := θ) hf
  have e : ∀ x, (1 - Fa θ f x) * cos (t - x) =
      cos t * ((1 - Fa θ f x) * cos x) + sin t * ((1 - Fa θ f x) * sin x) := fun x => by
    rw [cos_sub]; ring
  simp_rw [e]
  rw [integral_add ((by fun_prop : Continuous fun x => cos t * ((1 - Fa θ f x) * cos x))
      |>.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => sin t * ((1 - Fa θ f x) * sin x)).intervalIntegrable _ _),
    integral_const_mul, integral_const_mul]
  rfl

/-- The substitution `x = θ − r` in a moment. -/
theorem moment_subst (g : ℝ → ℝ) :
    ∫ r in φ..θ - ψ, (1 - Ga θ f r) * g (r - φ) =
      ∫ x in ψ..θ - φ, (1 - Fa θ f x) * g (θ - φ - x) := by
  have h := integral_comp_sub_left (a := φ) (b := θ - ψ)
    (fun x => (1 - Fa θ f x) * g (θ - φ - x)) θ
  simp only [sub_sub_cancel] at h
  rw [← h]
  refine integral_congr fun r _ => ?_
  simp only [Ga_eq]
  congr 2
  ring

/-- **Remark 13.5.5(ii)** ((10.4), (13.17)): the matching equations (as the moments (I), (R)),
(P0) and the monotonicity of `F` given by (P1) imply `F(φ) > 0`, `F(ψ) < 1`, `G(φ) > 1`, and
moreover `s F(φ) ≤ (G(φ) − 1) sin L` with `L = θ − ψ − φ`. -/
theorem remark1355 (hθ0 : 0 < θ) (hθπ : θ < π) (hφ : 0 < φ) (hφψ : φ < ψ) (hψχ : ψ < θ - φ)
    (hf : Continuous f)
    (hI : ∫ r in φ..θ - ψ, (1 - Ga θ f r) * sin (r - φ) = 0)
    (hR : ∫ r in φ..θ - ψ, (1 - Ga θ f r) * cos (r - φ) = -(f φ - tan (θ / 2)))
    (hP0 : φ + 2 * (θ - ψ - φ) ≤ π)
    (hmono : StrictMonoOn (Fa θ f) (Icc φ (θ - φ))) :
    0 < Fa θ f φ ∧ Fa θ f ψ < 1 ∧ 1 < Ga θ f φ ∧
      sin θ * Fa θ f φ ≤ (Ga θ f φ - 1) * sin (θ - ψ - φ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hF := continuous_Fa (θ := θ) hf
  -- `Γ(χ) = 0` and `Γ'(χ) = −s F(φ)`
  have hb : Gam θ ψ f (θ - φ) = 0 := by
    rw [Gam_eq_integral hf, ← hI, moment_subst sin]
  have hb' : Gam' θ ψ f (θ - φ) = -(sin θ * Fa θ f φ) := by
    rw [moment_subst cos] at hR
    rw [Gam'_eq_integral hf, hR, Fa]; field_simp
  have ha : Gam θ ψ f ψ = 0 := by simp [Gam, Aint, Bint]
  have ha' : Gam' θ ψ f ψ = 0 := by simp [Gam', Aint, Bint]
  have hL : θ - φ - ψ ≤ π / 2 := by linarith
  have hsub : Icc ψ (θ - φ) ⊆ Icc φ (θ - φ) := Icc_subset_Icc_left hφψ.le
  have hanti : StrictAntiOn (fun x => 1 - Fa θ f x) (Icc ψ (θ - φ)) := fun x hx y hy hxy => by
    have := hmono (hsub hx) (hsub hy) hxy
    simp only; linarith
  have h852 := Paper.lemma852 (a := ψ) (b := θ - φ) (H := Gam θ ψ f) (H' := Gam' θ ψ f)
    (f := fun x => 1 - Fa θ f x) (by linarith) (by linarith [pi_pos])
    (fun x _ => (hasDerivAt_Gam hf x).hasDerivWithinAt)
    (fun x _ => (hasDerivAt_Gam' hf x).hasDerivWithinAt)
    (by fun_prop) hanti ha hb
  obtain ⟨h1, h2, h3⟩ := h852.2 ha'
  obtain ⟨h4, h5⟩ := h3 hL
  rw [hb'] at h4 h5
  have hG : Ga θ f φ = Fa θ f (θ - φ) := Ga_eq θ f φ
  refine ⟨?_, by linarith, by rw [hG]; linarith, ?_⟩
  · have := neg_neg (sin θ * Fa θ f φ) ▸ h4
    exact pos_of_mul_pos_right this hs.le
  · rw [neg_neg, show θ - φ - ψ = θ - ψ - φ by ring] at h5
    rw [hG]
    linarith

end AngledSofa.Paper.R1355
