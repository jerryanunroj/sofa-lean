import SofaProof.Paper.Ch18L1842
import SofaProof.Obtuse.PartialII.Thm1852Area

/-!
# Lemma 18.4.1: the area in support coordinates

For `π/2 < θ < π`, `0 < ε < γ` and `ϰ = γ − ε`, `QdK θ ε a b` is `Q_ϰ(d) = J(Γ_d)` for data
`d = (a, b)` (closed curve `q → P⁻ → C(0) → C → V → A(0) → A → P⁺ → q(0)` with the normalized
vertices), and `EK θ ϰ a b` is the support expression of Lemma 17.5.4 and (18.2), defined for
all Lipschitz data.

* `QK_eq_EK`: `Q_ϰ(K) = E_ϰ(a_K, b_K)` for every `ϰ`-cap.
* `QdK_eq_EK`: `J(Γ_d) = E_ϰ(d)` for `C²` data in `H¹_ϰ`.
* `lemma1841`: both, with the Lipschitz property of cap data.
* `EKContinuousW12`: `W^{1,2}` continuity of `E_ϰ` (proved in `Ch18L1841W.lean`).
-/

noncomputable section

namespace AngledSofa.Paper.L184

open Real Set MeasureTheory intervalIntegral
open AngledSofa.Obtuse AngledSofa.Obtuse.PartialQ

variable {θ ε : ℝ}

/-- The endpoint identity behind Lemma 18.4.1 (normalized data). -/
lemma bdry1841_alg {a0 a10 a1k bk b1k st ct sh ch iv ip idet ich : ℝ}
    (hθ : st ^ 2 + ct ^ 2 = 1) (hi : st * iv = 1) (hp : (1 + ct) * ip = 1)
    (hd : (ct*(2*ch*ct*sh + st*(ch^2 - sh^2)) - st*(2*ch*sh*st - ct*(ch^2 - sh^2))) * idet = 1) :
    -a0*a10/2 + a0*(ct*idet*(-a0*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*ct) + idet*st*(-a0*(2*ch*ct*sh + st*(ch^2 - sh^2)) + bk*st))/2 + a1k*(-ch^2 + sh^2)/4 + a1k*(ch^2/2 - sh^2/2)/2 + b1k*bk/2 - bk*(idet*(-a0*(2*ch*ct*sh + st*(ch^2 - sh^2)) + bk*st)*(2*ch*ct*sh + st*(ch^2 - sh^2)) + idet*(-a0*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*ct)*(2*ch*sh*st - ct*(ch^2 - sh^2)))/2 + ich*sh*(-ip*(ch^2 - 2*ch*sh*st + ct*(ch^2 - sh^2) - sh^2) + iv*(-2*bk*ch*sh + (ch^2/2 - sh^2/2)*(2*ch*ct*sh + st*(ch^2 - sh^2))))/2 + ich*sh/4 + idet*(-a0*ct + a10*st)*(-a0*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*ct)/2 - idet*(a0*st + a10*ct)*(-a0*(2*ch*ct*sh + st*(ch^2 - sh^2)) + bk*st)/2 + idet*(-a0*(2*ch*ct*sh + st*(ch^2 - sh^2)) + bk*st)*(b1k*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*(2*ch*ct*sh + st*(ch^2 - sh^2)))/2 - idet*(-a0*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*ct)*(b1k*(2*ch*ct*sh + st*(ch^2 - sh^2)) - bk*(2*ch*sh*st - ct*(ch^2 - sh^2)))/2 + ip*st/4 + ip*(2*ch*ct*sh + 2*ch*sh + st*(ch^2 - sh^2))/4 - iv*(a0 - ct/2)/4 - iv*(-bk*(-ch^2 + sh^2) + (ch^2/2 - sh^2/2)*(2*ch*sh*st - ct*(ch^2 - sh^2)))/4 + (-ip*st + iv*(a0 - ct/2))*(-ip*(-ct - 1) - iv*st/2)/2 - (-ip*(2*ch*ct*sh + 2*ch*sh + st*(ch^2 - sh^2)) + iv*(-bk*(-ch^2 + sh^2) + (ch^2/2 - sh^2/2)*(2*ch*sh*st - ct*(ch^2 - sh^2))))*(-ip*(ch^2 - 2*ch*sh*st + ct*(ch^2 - sh^2) - sh^2) + iv*(-2*bk*ch*sh + (ch^2/2 - sh^2/2)*(2*ch*ct*sh + st*(ch^2 - sh^2))))/2 - (-ich*sh/2 - ip*(2*ch*ct*sh + 2*ch*sh + st*(ch^2 - sh^2))/2 + iv*(-bk*(-ch^2 + sh^2) + (ch^2/2 - sh^2/2)*(2*ch*sh*st - ct*(ch^2 - sh^2)))/2)*(ip*(ch^2 - 2*ch*sh*st + ct*(ch^2 - sh^2) - sh^2) - iv*(-2*bk*ch*sh + (ch^2/2 - sh^2/2)*(2*ch*ct*sh + st*(ch^2 - sh^2))) - 1/2) = 0 := by
  have hst : st ≠ 0 := by rintro rfl; simp at hi
  have hp0 : 1 + ct ≠ 0 := by intro h; rw [h, zero_mul] at hp; exact zero_ne_one hp
  have hd0 : (ct*(2*ch*ct*sh + st*(ch^2 - sh^2)) - st*(2*ch*sh*st - ct*(ch^2 - sh^2))) ≠ 0 := by intro h; rw [h, zero_mul] at hd; exact zero_ne_one hd
  have hM : st ^ 2 * (1 + ct) ^ 2 * (ct*(2*ch*ct*sh + st*(ch^2 - sh^2)) - st*(2*ch*sh*st - ct*(ch^2 - sh^2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hst) (pow_ne_zero 2 hp0)) hd0
  rw [← mul_right_inj' hM, mul_zero]
  linear_combination (st*(ct + 1)^2*(ch*ct - sh*st)*(ch*st + ct*sh)*(4*a0*ct*ip + 4*a0*ip - 2*a0*iv*st - 4*a0 - 2*ct^2*ip - 2*ct*ip + ct*iv*st + 2*ct + 2*ip*st^2)/4) * hi + (st*(ct + 1)^2*(ch*ct - sh*st)*(ch*st + ct*sh)*(2*a0 - ct - 2*ip*st^2)/2) * hp + (st^2*(ct + 1)^2*(a0*a10 - b1k*bk)*(ch*ct - sh*st)*(ch*st + ct*sh)) * hd

/-! ## The data-side objects -/

/-- First coordinate of the inner corner `q = y − w` of the data `d = (a, b)`. -/
def qd1 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  yL1 θ a b t - (1 + cos θ)⁻¹ * (sin (θ + t) + sin t)

/-- Second coordinate of the inner corner `q = y − w`. -/
def qd2 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  yL2 θ a b t - (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t)

/-- **`Q_ϰ(d) = J(Γ_d)`** (Section 18.4) for data `d = (a, b)` on `[0, ϰ]`, `ϰ = π − θ − ε`,
with the normalized vertices `P⁺ = (0, ½)` and `P⁻ = (−tan(ε/2), −½)`: the signed area of
the closed curve `q → P⁻ → C(0) → C → V → A(0) → A → P⁺ → q(0)`, each arc traversed from
`t = 0` to `t = ϰ`. -/
def QdK (θ ε : ℝ) (a b : ℝ → ℝ) : ℝ :=
  curveJ (π - θ - ε) (qd1 θ a b) (qd2 θ a b) +
    segJ (qd1 θ a b (π - θ - ε)) (qd2 θ a b (π - θ - ε)) (-tan (ε / 2)) (-(1 / 2)) +
    segJ (-tan (ε / 2)) (-(1 / 2)) (arcC1 b 0) (arcC2 b 0) +
    curveJ (π - θ - ε) (arcC1 b) (arcC2 b) +
    segJ (arcC1 b (π - θ - ε)) (arcC2 b (π - θ - ε)) (tipV1 θ ε a b) (tipV2 θ ε a b) +
    segJ (tipV1 θ ε a b) (tipV2 θ ε a b) (arcA1 θ a 0) (arcA2 θ a 0) +
    curveJ (π - θ - ε) (arcA1 θ a) (arcA2 θ a) +
    segJ (arcA1 θ a (π - θ - ε)) (arcA2 θ a (π - θ - ε)) 0 (1 / 2) +
    segJ 0 (1 / 2) (qd1 θ a b 0) (qd2 θ a b 0)

/-- First coordinate of the upper vertex `P⁺` on the line `e₁(ϰ) · z = a(ϰ)` at height `½`. -/
def PpK (θ κ : ℝ) (a : ℝ → ℝ) : ℝ := (a κ + cos (θ + κ) / 2) / sin (θ + κ)

/-- First coordinate of the lower vertex `P⁻` on the line `e₁(ϰ) · z = a(ϰ) − 1` at height
`−½`. -/
def PmK (θ κ : ℝ) (a : ℝ → ℝ) : ℝ := (a κ - 1 - cos (θ + κ) / 2) / sin (θ + κ)

/-- First coordinate of the tip `V` (as `tipK`). -/
def tV0 (θ κ : ℝ) (a b : ℝ → ℝ) : ℝ := (cos θ * b κ - cos κ * a 0) / sin (κ - θ)

/-- Second coordinate of the tip `V` (as `tipK`). -/
def tV1 (θ κ : ℝ) (a b : ℝ → ℝ) : ℝ := (sin θ * b κ - sin κ * a 0) / sin (κ - θ)

/-- **The area in support coordinates**: the expression of Lemma 17.5.4 (with `b* = ϰ`) and
(18.2) for data `d = (a, b)` on `[0, ϰ]`,
`½ ∫ (a² − a'²) + ½ ∫ (b² − b'²) + ½ (a(ϰ) (v₁(ϰ) · P⁺) + P⁺₁/2)
  + ½ (b(ϰ) (v₂(ϰ) · V) − a(0) (v₁(0) · V)) + ∫ q₁ q₂' + ½ (q₁(ϰ) + P⁻₁)(−½ − q₂(ϰ))`.
It involves only `a, b, a', b'` on `[0, ϰ]` and the values `a(0), a(ϰ), b(ϰ)`, so it is
defined for all Lipschitz (indeed `W^{1,2}`) data; it is the extension in Lemma 18.4.1. -/
def EK (θ κ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..κ, (a t ^ 2 - deriv a t ^ 2)) +
    (1 / 2) * (∫ t in (0 : ℝ)..κ, (b t ^ 2 - deriv b t ^ 2)) +
    (1 / 2) * (a κ * (PpK θ κ a * cos (θ + κ) + 1 / 2 * sin (θ + κ)) + PpK θ κ a / 2) +
    (1 / 2) * (b κ * (tV0 θ κ a b * cos κ + tV1 θ κ a b * sin κ) -
      a 0 * (tV0 θ κ a b * cos θ + tV1 θ κ a b * sin θ)) +
    (∫ t in (0 : ℝ)..κ, qd1 θ a b t * deriv (qd2 θ a b) t) +
    1 / 2 * (qd1 θ a b κ + PmK θ κ a) * (-(1 / 2) - qd2 θ a b κ)

/-! ## Part (a): the area of a cap is the support expression of its data -/

/-- **Lemma 18.4.1, the cap side**: for `π/2 < θ < π`, `0 < ϰ < γ` and every `ϰ`-cap `K`,
`Q_ϰ(K) = E_ϰ(a_K, b_K)` (Lemma 17.5.4 with `b* = ϰ`, i.e. `integral_xK_kappa`). -/
theorem QK_eq_EK {κ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ < π - θ)
    {K : Set ℝ²} (hK : IsCapK θ κ K) : QK K θ κ = EK θ κ (dataA K θ) (dataB K) := by
  have e1 : (fun t => qII K θ t 1) = qd2 θ (dataA K θ) (dataB K) := by
    funext t; rw [Identity.qII1_eq]; simp [yII, v1, v2, qd2, yL2, div_eq_inv_mul]
  have e0 : ∀ t, qII K θ t 0 = qd1 θ (dataA K θ) (dataB K) t := fun t => by
    rw [Identity.qII0_eq]; simp [yII, v1, v2, qd1, yL1, div_eq_inv_mul]
  have e1' : ∀ t, qII K θ t 1 = qd2 θ (dataA K θ) (dataB K) t := fun t => congrFun e1 t
  rw [QK, integral_xK_kappa h0 h1 hκ0 hκ1 hK, e1]
  simp only [e0, e1', EK, PpK, PmK, tV0, tV1, PplusK, PminusK, tipK, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ## Part (b): agreement with `J(Γ_d)` on `C²` data -/

section Smooth

variable {a b : ℝ → ℝ}

/-- `J(A) = ½ ∫ (a² − a'²) + ½ [a a']` for the envelope arc of `C²` data (Lemma 9.3.2). -/
lemma integral_arcA (ha : ContDiff ℝ 2 a) (L : ℝ) :
    ∫ t in (0 : ℝ)..L, (arcA1 θ a t * deriv (arcA2 θ a) t - arcA2 θ a t * deriv (arcA1 θ a) t) =
      (∫ t in (0 : ℝ)..L, (a t ^ 2 - deriv a t ^ 2)) + (a L * deriv a L - a 0 * deriv a 0) := by
  obtain ⟨ha1, ha2, ca, ca1, ca2⟩ := c2_facts ha
  have cA1 : Continuous (arcA1 θ a) := by unfold arcA1; fun_prop
  have cA2 : Continuous (arcA2 θ a) := by unfold arcA2; fun_prop
  have dA1 : Continuous (deriv (arcA1 θ a)) := by rw [deriv_arcA1 ha]; fun_prop
  have dA2 : Continuous (deriv (arcA2 θ a)) := by rw [deriv_arcA2 ha]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := fun t => a t * deriv a t)
    (f' := fun t => (arcA1 θ a t * deriv (arcA2 θ a) t - arcA2 θ a t * deriv (arcA1 θ a) t) -
      (a t ^ 2 - deriv a t ^ 2))
    (fun t _ => by
      refine ((ha1 t).mul (ha2 t)).congr_deriv ?_
      rw [deriv_arcA1 ha, deriv_arcA2 ha]
      simp only [arcA1, arcA2]
      linear_combination (-(a t) * (a t + deriv (deriv a) t)) * sin_sq_add_cos_sq (θ + t))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  linarith

/-- `J(C) = ½ ∫ (b² − b'²) + ½ [b b']` for the envelope arc of `C²` data (Lemma 9.3.2). -/
lemma integral_arcC (hb : ContDiff ℝ 2 b) (L : ℝ) :
    ∫ t in (0 : ℝ)..L, (arcC1 b t * deriv (arcC2 b) t - arcC2 b t * deriv (arcC1 b) t) =
      (∫ t in (0 : ℝ)..L, (b t ^ 2 - deriv b t ^ 2)) + (b L * deriv b L - b 0 * deriv b 0) := by
  obtain ⟨hb1, hb2, cb, cb1, cb2⟩ := c2_facts hb
  have cC1 : Continuous (arcC1 b) := by unfold arcC1; fun_prop
  have cC2 : Continuous (arcC2 b) := by unfold arcC2; fun_prop
  have dC1 : Continuous (deriv (arcC1 b)) := by rw [deriv_arcC1 hb]; fun_prop
  have dC2 : Continuous (deriv (arcC2 b)) := by rw [deriv_arcC2 hb]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := fun t => b t * deriv b t)
    (f' := fun t => (arcC1 b t * deriv (arcC2 b) t - arcC2 b t * deriv (arcC1 b) t) -
      (b t ^ 2 - deriv b t ^ 2))
    (fun t _ => by
      refine ((hb1 t).mul (hb2 t)).congr_deriv ?_
      rw [deriv_arcC1 hb, deriv_arcC2 hb]
      simp only [arcC1, arcC2]
      linear_combination (-(b t) * (b t + deriv (deriv b) t)) * sin_sq_add_cos_sq t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  linarith

/-- `J(q) = ∫ q₁ q₂' − ½ [q₁ q₂]` for a `C¹` arc. -/
lemma integral_cross {p1 p2 : ℝ → ℝ} (h1 : ContDiff ℝ 1 p1) (h2 : ContDiff ℝ 1 p2) (L : ℝ) :
    ∫ t in (0 : ℝ)..L, (p1 t * deriv p2 t - p2 t * deriv p1 t) =
      2 * (∫ t in (0 : ℝ)..L, p1 t * deriv p2 t) - (p1 L * p2 L - p1 0 * p2 0) := by
  have d1 := h1.differentiable one_ne_zero
  have d2 := h2.differentiable one_ne_zero
  have c1 := h1.continuous
  have c2 := h2.continuous
  have e1 := h1.continuous_deriv le_rfl
  have e2 := h2.continuous_deriv le_rfl
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := fun t => p1 t * p2 t)
    (f' := fun t => 2 * (p1 t * deriv p2 t) - (p1 t * deriv p2 t - p2 t * deriv p1 t))
    (fun t _ => ((d1 t).hasDerivAt.mul (d2 t).hasDerivAt).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h
  linarith

lemma tipDet_eq (θ ε : ℝ) : tipDet θ ε = sin (π - θ - ε - θ) := by
  have := sin_sub (π - θ - ε) θ; rw [tipDet]; linarith

/-- The endpoint terms of `J(Γ_d)` and of `E_ϰ(d)` agree for normalized data. -/
lemma bdry1841_eval (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    (haκ : a (π - θ - ε) = 1 / 2 * cos ε) (hb0 : b 0 = 1 / 2) :
    (1 / 2) * (a (π - θ - ε) * deriv a (π - θ - ε) - a 0 * deriv a 0) +
      (1 / 2) * (b (π - θ - ε) * deriv b (π - θ - ε) - b 0 * deriv b 0) -
      (1 / 2) * (qd1 θ a b (π - θ - ε) * qd2 θ a b (π - θ - ε) - qd1 θ a b 0 * qd2 θ a b 0) +
      segJ (qd1 θ a b (π - θ - ε)) (qd2 θ a b (π - θ - ε)) (-tan (ε / 2)) (-(1 / 2)) +
      segJ (-tan (ε / 2)) (-(1 / 2)) (arcC1 b 0) (arcC2 b 0) +
      segJ (arcC1 b (π - θ - ε)) (arcC2 b (π - θ - ε)) (tipV1 θ ε a b) (tipV2 θ ε a b) +
      segJ (tipV1 θ ε a b) (tipV2 θ ε a b) (arcA1 θ a 0) (arcA2 θ a 0) +
      segJ (arcA1 θ a (π - θ - ε)) (arcA2 θ a (π - θ - ε)) 0 (1 / 2) +
      segJ 0 (1 / 2) (qd1 θ a b 0) (qd2 θ a b 0) -
      ((1 / 2) * (a (π - θ - ε) * (PpK θ (π - θ - ε) a * cos (θ + (π - θ - ε)) +
          1 / 2 * sin (θ + (π - θ - ε))) + PpK θ (π - θ - ε) a / 2) +
        (1 / 2) * (b (π - θ - ε) * (tV0 θ (π - θ - ε) a b * cos (π - θ - ε) +
            tV1 θ (π - θ - ε) a b * sin (π - θ - ε)) -
          a 0 * (tV0 θ (π - θ - ε) a b * cos θ + tV1 θ (π - θ - ε) a b * sin θ)) +
        1 / 2 * (qd1 θ a b (π - θ - ε) + PmK θ (π - θ - ε) a) *
          (-(1 / 2) - qd2 θ a b (π - θ - ε))) = 0 := by
  have hs : sin θ ≠ 0 := (Teardrop.Angle.sin_pos ⟨h0.le, h1⟩).ne'
  have hp : 1 + cos θ ≠ 0 := (Crossings.onePlusCos_pos h0 h1).ne'
  have hD : sin (π - θ - ε - θ) ≠ 0 := by rw [← tipDet_eq]; exact (tipDet_neg h0 hε0 hε1).ne
  have hch : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsh : 0 < sin (ε / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsk : sin (π - θ - ε) = sin θ * cos ε + cos θ * sin ε := by
    rw [show π - θ - ε = π - (θ + ε) by ring, sin_pi_sub, sin_add]
  have hck : cos (π - θ - ε) = -(cos θ * cos ε - sin θ * sin ε) := by
    rw [show π - θ - ε = π - (θ + ε) by ring, cos_pi_sub, cos_add]
  have hck' : cos (θ + (π - θ - ε)) = -cos ε := by
    rw [show θ + (π - θ - ε) = π - ε by ring, cos_pi_sub]
  have hsk' : sin (θ + (π - θ - ε)) = sin ε := by
    rw [show θ + (π - θ - ε) = π - ε by ring, sin_pi_sub]
  have hce : cos ε = cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2 := by
    have := cos_add (ε / 2) (ε / 2); rw [add_halves] at this; linear_combination this
  have hse : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    have := sin_add (ε / 2) (ε / 2); rw [add_halves] at this; linear_combination this
  have hPp : PpK θ (π - θ - ε) a = 0 := by
    rw [PpK, haκ, hck']; ring
  have hPm : PmK θ (π - θ - ε) a = -(sin (ε / 2) * (cos (ε / 2))⁻¹) := by
    rw [PmK, haκ, hck', hsk', hse, hce]
    field_simp
    linear_combination 2 * sin_sq_add_cos_sq (ε / 2)
  have htan : tan (ε / 2) = sin (ε / 2) * (cos (ε / 2))⁻¹ := by
    rw [tan_eq_sin_div_cos, div_eq_mul_inv]
  have key := bdry1841_alg (a0 := a 0) (a10 := deriv a 0) (a1k := deriv a (π - θ - ε))
    (bk := b (π - θ - ε)) (b1k := deriv b (π - θ - ε)) (st := sin θ) (ct := cos θ)
    (sh := sin (ε / 2)) (ch := cos (ε / 2)) (iv := (sin θ)⁻¹) (ip := (1 + cos θ)⁻¹)
    (idet := (sin (π - θ - ε - θ))⁻¹) (ich := (cos (ε / 2))⁻¹)
    (sin_sq_add_cos_sq θ) (mul_inv_cancel₀ hs) (mul_inv_cancel₀ hp)
    (by rw [← mul_inv_cancel₀ hD]; congr 1; rw [sin_sub, hsk, hck, hce, hse]; ring)
  rw [hPp, hPm, htan]
  simp only [segJ, tipV1, tipV2, tV0, tV1, tipDet_eq, arcA1, arcA2, arcC1, arcC2, qd1, qd2, yL1,
    yL2, haκ, hb0, hsk, hck, hck', hsk', add_zero, cos_zero, sin_zero]
  rw [hce, hse]
  linear_combination key

/-- **Lemma 18.4.1, the data side**: for `C²` data `d = (a, b) ∈ H¹_ϰ`
(`a(ϰ) = ½ cos ε`, `b(0) = ½`), `Q_ϰ(d) = J(Γ_d) = E_ϰ(d)`. -/
theorem QdK_eq_EK (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (haκ : a (π - θ - ε) = 1 / 2 * cos ε)
    (hb0 : b 0 = 1 / 2) : QdK θ ε a b = EK θ (π - θ - ε) a b := by
  have hq1 : ContDiff ℝ 1 (qd1 θ a b) := by
    have := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    unfold qd1 yL1; fun_prop
  have hq2 : ContDiff ℝ 1 (qd2 θ a b) := by
    have := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    unfold qd2 yL2; fun_prop
  have IA := integral_arcA (θ := θ) ha (π - θ - ε)
  have IC := integral_arcC hb (π - θ - ε)
  have IQ := integral_cross hq1 hq2 (π - θ - ε)
  have hB := bdry1841_eval h0 h1 hε0 hε1 haκ hb0
  rw [QdK, EK, curveJ, curveJ, curveJ]
  linarith

end Smooth

/-! ## Lemma 18.4.1 -/

open Filter Topology in
/-- The squared `W^{1,2}` distance `∫_0^ϰ ((a − a')² + (ȧ − ȧ')² + (b − b')² + (ḃ − ḃ')²)`
between data `(a, b)` and `(a', b')` on `[0, ϰ]`. -/
def w12dist (κ : ℝ) (a b a' b' : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..κ, ((a t - a' t) ^ 2 + (deriv a t - deriv a' t) ^ 2 + (b t - b' t) ^ 2 +
    (deriv b t - deriv b' t) ^ 2)

open Filter Topology in
/-- **Continuity part of Lemma 18.4.1**: the support expression `E_ϰ` is continuous in
`W^{1,2}` on Lipschitz data. Proved for `0 < ϰ` as `ekContinuousW12` in `Ch18L1841W.lean`. -/
def EKContinuousW12 (θ κ : ℝ) : Prop :=
  ∀ (a b : ℝ → ℝ) (A B : ℕ → ℝ → ℝ), Concavity.LipI κ a → Concavity.LipI κ b →
    (∀ n, Concavity.LipI κ (A n)) → (∀ n, Concavity.LipI κ (B n)) →
    Tendsto (fun n => w12dist κ (A n) (B n) a b) atTop (𝓝 0) →
    Tendsto (fun n => EK θ κ (A n) (B n)) atTop (𝓝 (EK θ κ a b))

/-- **Lemma 18.4.1** (the area in support coordinates), proved part. Let `π/2 < θ < π`,
`0 < ε < γ` and `ϰ = γ − ε`. The support expression `E_ϰ` (`EK`), defined for all Lipschitz
data,
* agrees with `Q_ϰ(d) = J(Γ_d)` for all `C²` data `d ∈ H¹_ϰ` (`a(ϰ) = ½ cos ε`, `b(0) = ½`),
* and gives `Q_ϰ(K) = E_ϰ(d_K)` for every `ϰ`-cap `K`, whose data `d_K` are Lipschitz.
The `W^{1,2}` continuity of `E_ϰ` (`EKContinuousW12`) and the density of `C²` data, which make
it *the* continuous extension, are proved in `Ch18L1841W.lean` (`ekContinuousW12`,
`exists_C2_w12`, `lemma1841_extension`). The `C²` data are taken on `ℝ`. -/
theorem lemma1841 (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ) :
    (∀ a b : ℝ → ℝ, ContDiff ℝ 2 a → ContDiff ℝ 2 b → a (π - θ - ε) = 1 / 2 * cos ε →
      b 0 = 1 / 2 → QdK θ ε a b = EK θ (π - θ - ε) a b) ∧
    (∀ K : Set ℝ², IsCapK θ (π - θ - ε) K →
      Concavity.LipI (π - θ - ε) (dataA K θ) ∧ Concavity.LipI (π - θ - ε) (dataB K) ∧
        QK K θ (π - θ - ε) = EK θ (π - θ - ε) (dataA K θ) (dataB K)) := by
  have hκ0 : 0 < π - θ - ε := by linarith
  have hκ1 : π - θ - ε < π - θ := by linarith
  refine ⟨fun a b ha hb haκ hb0 => QdK_eq_EK h0 h1 hε0 hε1 ha hb haκ hb0, fun K hK => ?_⟩
  have mono : ∀ f : ℝ → ℝ, Concavity.LipI (π - θ) f → Concavity.LipI (π - θ - ε) f :=
    fun f ⟨L, hL⟩ => ⟨L, hL.mono (Icc_subset_Icc le_rfl hκ1.le)⟩
  exact ⟨mono _ (lipI_dataA h0 h1 hκ0 hκ1 hK), mono _ (lipI_dataB h0 h1 hκ0 hκ1 hK),
    QK_eq_EK h0 h1 hκ0 hκ1 hK⟩

end AngledSofa.Paper.L184
