import SofaProof.Obtuse.PatternII.Identity
import SofaProof.Paper.Ch17_P1761
import SofaProof.Paper.Ch18_P1851e

/-!
# Proposition 17.6.1(c): stationarity of `Q` at the teardrop data

For `π/2 < θ < π` and `γ = π − θ`, the functional `Q` on data `d = (a, b)` is the formula
`Lem1751.Qd θ a b` (17.13), the signed area of the closed curve
`q → C(0) → C → V → A(0) → A → q(0)` built from the data alone (no cap is involved). Its
support form is `EII θ a b` (Lemma 17.5.4), which is defined for Lipschitz data.

* `Qd_eq_EII`: `Q(d) = EII(d)` for `C²` data with `a(γ) = b(0) = ½` (the endpoint conditions
  of `H₁`).
* `eII_identity`: for every Lipschitz `d = (a, b)` on `[0, γ]` with `a(γ) = b(0) = ½`,
  `EII(d) = T(θ) + Ψ(y_d − y_T)`, where `y_d − y_T = q_d − q` (`etaT1`, `etaT2`). This is the
  expansion `Q(d_T + L) = Q(d_T) + DQ(d_T)[L] + Q₂(L)` of Theorem 17.8.1 on data, proved by the
  potential of `Identity.qIIIdentity`.
* `etaT_teardrop`: the inner corner of the teardrop data `d_T` is the teardrop corner `q`.
* `prop1761c`: **Proposition 17.6.1(c)**, `DQ(d_T)[L] = 0` for every `L ∈ H₀`, stated as
  `HasDerivAt (fun s => Q(d_T + s L)) 0 0`: for `Q = Qd` and `C²` variations, and for `Q = EII`
  and Lipschitz variations. In both cases `Q(d_T + s L) = T(θ) + s² Ψ(y_L)` for all `s`.

The corner `y_L = (a v₂ − b v₁)/s` and the inner corner `q_d = y_d − w` are written in
coordinates (`yL1`, `yL2`, `qd1`, `qd2`, from Section 18.4); they do not depend on the length of
the turn.
-/

noncomputable section

namespace AngledSofa.Obtuse.P1761c

open Real Set Sofa MeasureTheory AngledSofa.Acute intervalIntegral Filter Topology
open AngledSofa.Obtuse AngledSofa.Obtuse.Concavity AngledSofa.Obtuse.Identity
open AngledSofa.Paper.L184 AngledSofa.Obtuse.P1851e AngledSofa.Teardrop
open scoped RealInnerProductSpace

/-- The support form of `Q` (Lemma 17.5.4 and (17.13)) for data `d = (a, b)` on `[0, γ]`:
`½ ∫ (a² − a'²) + ½ ∫ (b² − b'²) + G_V(a(0), b(γ)) + ∫ q₁ q₂'`, with `q = y − w`. It involves only
`a, b, a', b'` on `[0, γ]` and `a(0), b(γ)`, so it is defined for Lipschitz data. -/
def EII (θ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), (a t ^ 2 - deriv a t ^ 2)) +
    (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), (b t ^ 2 - deriv b t ^ 2)) +
    SupportII.gapV θ (a 0) (b (π - θ)) +
    ∫ t in (0 : ℝ)..(π - θ), qd1 θ a b t * deriv (qd2 θ a b) t

/-- First coordinate of `y_d − y_T = q_d − q` for data `d = (a, b)`. -/
def etaT1 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := qd1 θ a b t - Teardrop.qx θ t

/-- Second coordinate of `y_d − y_T = q_d − q`. -/
def etaT2 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := qd2 θ a b t - Teardrop.qy θ t

set_option maxHeartbeats 1000000 in
/-- **The identity `Q(d) = T(θ) + Ψ(y_d − y_T)` on data** (Theorem 17.8.1, data form): for
`π/2 < θ < π` and Lipschitz data `d = (a, b)` on `[0, γ]` with `a(γ) = b(0) = ½`,
`EII(d) = T(θ) + Ψ(η)` with `η = q_d − q`; and `η₂(0) = η₂(γ) = 0`. -/
theorem eII_identity {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (la : LipI (π - θ) a) (lb : LipI (π - θ) b) (haγ : a (π - θ) = 1 / 2) (hb0 : b 0 = 1 / 2) :
    EII θ a b = Tarea θ + Psi θ (etaT1 θ a b) (etaT2 θ a b) ∧
      LipI (π - θ) (etaT1 θ a b) ∧ LipI (π - θ) (etaT2 θ a b) ∧
      etaT2 θ a b 0 = 0 ∧ etaT2 θ a b (π - θ) = 0 := by
  have h := FullTurn.angle h0 h1
  have hs := Crossings.sinθ_pos h0 h1
  have hs' := hs.ne'
  have hc := SupportII.cos_neg' h0 h1
  have hc' := hc.ne
  have hγ : 0 ≤ π - θ := by linarith
  have hp : 1 + cos θ ≠ 0 := (Crossings.onePlusCos_pos h0 h1).ne'
  have hkk : (1 + cos θ)⁻¹ = (1 - cos θ) * (sin θ)⁻¹ ^ 2 := by
    have e2 : sin θ ^ 2 = (1 - cos θ) * (1 + cos θ) := by nlinarith [sin_sq_add_cos_sq θ]
    have hm : 1 - cos θ ≠ 0 := by linarith
    rw [inv_pow, e2, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  set n1 := etaT1 θ a b with hn1def
  set n2 := etaT2 θ a b with hn2def
  set k := (1 + cos θ)⁻¹ with hkdef
  have e0 : ∀ t, yL1 θ a b t = Teardrop.qx θ t + k * (sin (θ + t) + sin t) + n1 t := fun t => by
    simp only [n1, etaT1, qd1]; ring
  have e1 : ∀ t, yL2 θ a b t = Teardrop.qy θ t + k * (-cos (θ + t) - cos t) + n2 t := fun t => by
    simp only [n2, etaT2, qd2]; ring
  have lq0 : LipI (π - θ) (qd1 θ a b) := lipI_qd1 la lb
  have lq1 : LipI (π - θ) (qd2 θ a b) := lipI_qd2 la lb
  have l1 : LipI (π - θ) n1 := lq0.sub (lipI_qx θ)
  have l2 : LipI (π - θ) n2 := lq1.sub (lipI_qy θ)
  -- `η₂(0) = η₂(γ) = 0`
  have hn20 : n2 0 = 0 := by
    simp only [n2, etaT2, qd2, yL2, Teardrop.qy_zero, hb0, add_zero, sin_zero, cos_zero,
      mul_zero, zero_sub]
    field_simp
    ring
  have hn2γ : n2 (π - θ) = 0 := by
    simp only [n2, etaT2, qd2, yL2, h.qy_end, haγ, show θ + (π - θ) = π by ring, sin_pi,
      cos_pi, sin_pi_sub, cos_pi_sub]
    field_simp
    ring
  -- the six integrands
  have b1 : BM (π - θ) fun t => a t ^ 2 - deriv a t ^ 2 :=
    ((BM.of_lip la).pow 2).sub ((BM.deriv la).pow 2)
  have b2 : BM (π - θ) fun t => b t ^ 2 - deriv b t ^ 2 :=
    ((BM.of_lip lb).pow 2).sub ((BM.deriv lb).pow 2)
  have b3 : BM (π - θ) fun t => qd1 θ a b t * deriv (qd2 θ a b) t :=
    (BM.of_lip lq0).mul (BM.deriv lq1)
  have b4 : BM (π - θ) fun t => Teardrop.xdy θ t := by
    refine BM.of_continuous ?_
    rw [show Teardrop.xdy θ = _ from funext (xdy_eq h)]
    have := continuous_ρA θ; have := continuous_ρC θ
    fun_prop
  have b5 : BM (π - θ) fun t => n1 t * deriv n2 t - n2 t * deriv n1 t :=
    ((BM.of_lip l1).mul (BM.deriv l2)).sub ((BM.of_lip l2).mul (BM.deriv l1))
  have cS1 : BM (π - θ) fun t => sin (θ + t) := BM.of_continuous (by fun_prop)
  have cC1 : BM (π - θ) fun t => cos (θ + t) := BM.of_continuous (by fun_prop)
  have cS : BM (π - θ) fun t => sin t := BM.of_continuous (by fun_prop)
  have cC : BM (π - θ) fun t => cos t := BM.of_continuous (by fun_prop)
  have b6 : BM (π - θ) fun t => (deriv n1 t * sin (θ + t) - deriv n2 t * cos (θ + t)) ^ 2 +
      (deriv n1 t * sin t - deriv n2 t * cos t) ^ 2 :=
    ((((BM.deriv l1).mul cS1).sub ((BM.deriv l2).mul cC1)).pow 2).add
      ((((BM.deriv l1).mul cS).sub ((BM.deriv l2).mul cC)).pow 2)
  have hlin := integral_six hγ b1 b2 b3 b4 b5 b6
  -- the integrand is the derivative of `B`
  have hE : ∫ t in (0 : ℝ)..(π - θ),
      ((1 / 2) * (a t ^ 2 - deriv a t ^ 2) +
        (1 / 2) * (b t ^ 2 - deriv b t ^ 2) +
        qd1 θ a b t * deriv (qd2 θ a b) t - Teardrop.xdy θ t -
        (3 / 2) * (n1 t * deriv n2 t - n2 t * deriv n1 t) +
        (1 / 2) * ((deriv n1 t * sin (θ + t) - deriv n2 t * cos (θ + t)) ^ 2 +
          (deriv n1 t * sin t - deriv n2 t * cos t) ^ 2)) =
      Identity.Bfun θ n1 n2 (π - θ) - Identity.Bfun θ n1 n2 0 := by
    refine Concavity.ftc hγ (lipI_Bfun l1 l2) ?_
    filter_upwards [l1.ae_diff hγ, l2.ae_diff hγ] with t d1 d2 ht
    have hn1 := (d1 ht).hasDerivAt
    have hn2 := (d2 ht).hasDerivAt
    refine (hasDerivAt_Bfun hs' hn1 hn2).congr_deriv ?_
    have hY0 : HasDerivAt (fun t => yL1 θ a b t)
        (-(ρA θ t * cos (θ + t)) - ρC θ t * cos t + k * (cos (θ + t) + cos t) + deriv n1 t) t :=
      (((Teardrop.hasDerivAt_qx θ t).add
        (((hasDerivAt_sin_add θ t).add (hasDerivAt_sin t)).const_mul k)).add
          hn1).congr_of_eventuallyEq (Eventually.of_forall fun x => e0 x)
    have hY1 : HasDerivAt (fun t => yL2 θ a b t)
        (-(ρA θ t * sin (θ + t)) - ρC θ t * sin t + k * (sin (θ + t) + sin t) + deriv n2 t) t := by
      have hf := ((Teardrop.hasDerivAt_qy θ t).add
        ((((hasDerivAt_cos_add θ t).neg).sub (hasDerivAt_cos t)).const_mul k)).add hn2
      exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun x => e1 x)).congr_deriv (by ring)
    have hA := ((hasDerivAt_sin_add θ t).mul hY0).sub ((hasDerivAt_cos_add θ t).mul hY1)
    have hB := ((hasDerivAt_sin t).mul hY0).sub ((hasDerivAt_cos t).mul hY1)
    have hQ1 : HasDerivAt (qd2 θ a b)
        (-(ρA θ t * sin (θ + t)) - ρC θ t * sin t + deriv n2 t) t := by
      have hf := (Teardrop.hasDerivAt_qy θ t).add hn2
      refine (hf.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv (by ring)
      show qd2 θ a b x = Teardrop.qy θ x + n2 x
      simp only [n2, etaT2]; ring
    refine (core (s := sin θ) (c := cos θ) (iv := (sin θ)⁻¹) (k := (1 + cos θ)⁻¹)
      (S := sin t) (C := cos t) (S1 := sin (θ + t)) (C1 := cos (θ + t)) (qx := Teardrop.qx θ t)
      (qy := Teardrop.qy θ t) (rA := ρA θ t) (rC := ρC θ t) (n1 := n1 t) (n2 := n2 t)
      (n1d := deriv n1 t) (n2d := deriv n2 t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (sin_add θ t) (cos_add θ t)
      ?_ (inv_mul_cancel₀ hs') (cos_sq_add_sin_sq θ) (cos_sq_add_sin_sq t)).symm
    · rw [a_eq_yL hs' a b, e0, e1]
    · rw [show a = _ from funext (a_eq_yL hs' a b)]
      refine hA.deriv.trans ?_
      rw [e0, e1]; ring
    · rw [b_eq_yL hs' a b, e0, e1]
    · rw [show b = _ from funext (b_eq_yL hs' a b)]
      refine hB.deriv.trans ?_
      rw [e0, e1]; ring
    · show qd1 θ a b t = Teardrop.qx θ t + n1 t
      simp only [n1, etaT1]; ring
    · exact hQ1.deriv
    · exact xdy_eq h t
    · exact hkk
  -- the endpoint identity
  have hb := boundary (k := (1 + cos θ)⁻¹) (iv := (sin θ)⁻¹) (ic := (cos θ)⁻¹)
    (c := cos θ) (s := sin θ) (Sz := sin 0) (Cz := cos 0) (S1z := sin (θ + 0))
    (C1z := cos (θ + 0)) (qxz := Teardrop.qx θ 0) (qyz := Teardrop.qy θ 0) (rAz := ρA θ 0)
    (rCz := ρC θ 0) (n1z := n1 0) (n2z := n2 0) (Sg := sin (π - θ)) (Cg := cos (π - θ))
    (S1g := sin (θ + (π - θ))) (C1g := cos (θ + (π - θ))) (qxg := Teardrop.qx θ (π - θ))
    (qyg := Teardrop.qy θ (π - θ)) (rAgg := ρA θ (π - θ)) (rCg := ρC θ (π - θ))
    (n1g := n1 (π - θ)) (n2g := n2 (π - θ)) (a0 := a 0) (bg := b (π - θ))
    (q0x := Teardrop.q0x θ) (rAg := ρC θ 0) (rA0 := ρA θ 0) (x0 := n1 0) (x1 := n1 (π - θ))
    sin_zero cos_zero (by simp) (by simp) (Teardrop.qx_zero θ) (Teardrop.qy_zero θ) rfl rfl rfl
    hn20 (sin_pi_sub θ) (cos_pi_sub θ)
    (by rw [show θ + (π - θ) = π by ring, sin_pi]) (by rw [show θ + (π - θ) = π by ring, cos_pi])
    h.qx_end (by rw [h.qy_end]; ring) (by simp [ρC]) (by simp [ρC]) rfl
    hn2γ ?_ ?_ (by rw [Teardrop.q0x]; ring) ?_ ?_
    (inv_mul_cancel₀ hc') (inv_mul_cancel₀ hs') (cos_sq_add_sin_sq θ)
  rotate_left
  · rw [a_eq_yL hs' a b, e0, e1, hn20, Teardrop.qx_zero, Teardrop.qy_zero]
    simp only [add_zero, sin_zero, cos_zero]
    ring
  · rw [b_eq_yL hs' a b, e0, e1, hn2γ, h.qx_end, h.qy_end, show θ + (π - θ) = π by ring,
      sin_pi, cos_pi, sin_pi_sub, cos_pi_sub]
    ring
  · have e := h.R1y_zero
    rw [Teardrop.R1y, add_zero] at e
    field_simp
    nlinarith [e]
  · exact hkk
  -- assembly
  have hX := (mul_eq_zero.1 hb).resolve_left hc'
  have hT := h.integral_xdy
  have hgap : SupportII.gapV θ (a 0) (b (π - θ)) =
      -(cos θ * (a 0 + b (π - θ)) ^ 2) * (sin θ)⁻¹ / 4 +
        sin θ * (a 0 - b (π - θ)) ^ 2 * (cos θ)⁻¹ / 4 := by
    rw [SupportII.gapV]; ring
  have htip : sin θ / (4 * |cos θ|) = sin θ * (cos θ)⁻¹ / 4 * (-1) := by
    rw [abs_of_neg hc]; ring
  have e0' : Identity.Bfun θ n1 n2 0 = Bpoly (sin θ) (cos θ) (1 + cos θ)⁻¹ (sin θ)⁻¹ (sin 0)
      (cos 0) (sin (θ + 0)) (cos (θ + 0)) (Teardrop.qx θ 0) (Teardrop.qy θ 0) (ρA θ 0) (ρC θ 0)
      (n1 0) (n2 0) := rfl
  have eγ : Identity.Bfun θ n1 n2 (π - θ) = Bpoly (sin θ) (cos θ) (1 + cos θ)⁻¹ (sin θ)⁻¹
      (sin (π - θ)) (cos (π - θ)) (sin (θ + (π - θ))) (cos (θ + (π - θ))) (Teardrop.qx θ (π - θ))
      (Teardrop.qy θ (π - θ)) (ρA θ (π - θ)) (ρC θ (π - θ)) (n1 (π - θ)) (n2 (π - θ)) := rfl
  have hBB := hE
  rw [hlin, e0', eγ] at hBB
  refine ⟨?_, l1, l2, hn20, hn2γ⟩
  rw [Psi, EII, ← hT, htip, hgap]
  linear_combination hX + hBB

/-! ## `Q(d) = EII(d)` for `C²` data -/

section Smooth

variable {θ : ℝ} {a b : ℝ → ℝ}

/-- `J(x) = ½ ∫ (x₁ x₂' − x₂ x₁')` for a differentiable plane curve, in coordinates. -/
theorem curveJ_coord {x : ℝ → ℝ²} (hx : Differentiable ℝ x) {f0 f1 : ℝ → ℝ}
    (h0 : ∀ t, x t 0 = f0 t) (h1 : ∀ t, x t 1 = f1 t) (α β : ℝ) :
    Acute.curveJ x α β = (1 / 2) * ∫ t in α..β, (f0 t * deriv f1 t - f1 t * deriv f0 t) := by
  rw [Acute.curveJ]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have d0 := (Tip.hasDerivAt_coord (hx t).hasDerivAt 0).deriv
  have d1 := (Tip.hasDerivAt_coord (hx t).hasDerivAt 1).deriv
  rw [show (fun s => x s 0) = f0 from funext h0] at d0
  rw [show (fun s => x s 1) = f1 from funext h1] at d1
  simp only [Acute.cross, h0, h1, ← d0, ← d1]

theorem AH_coord0 (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : Tip.AH θ a t 0 = arcA1 θ a t := by
  simp only [Tip.AH, Tip.Av, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Tip.e1_zero,
    Tip.v1_zero, arcA1, sin_add, cos_add]

theorem AH_coord1 (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : Tip.AH θ a t 1 = arcA2 θ a t := by
  simp only [Tip.AH, Tip.Av, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Tip.e1_one,
    Tip.v1_one, arcA2, sin_add, cos_add]
  ring

theorem CH_coord0 (b : ℝ → ℝ) (t : ℝ) : Tip.CH b t 0 = arcC1 b t := by
  simp only [Tip.CH, Tip.Cv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Tip.e2_zero,
    Tip.v2_zero, arcC1]

theorem CH_coord1 (b : ℝ → ℝ) (t : ℝ) : Tip.CH b t 1 = arcC2 b t := by
  simp only [Tip.CH, Tip.Cv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Tip.e2_one,
    Tip.v2_one, arcC2]
  ring

theorem qH_coord0 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : Lem1751.qH θ a b t 0 = qd1 θ a b t := by
  simp only [Lem1751.qH, Tip.yH, Tip.yv, wII, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, Tip.v1_zero, Tip.v2_zero, Tip.e1_zero, Tip.e2_zero, qd1, yL1, sin_add, cos_add]
  ring

theorem qH_coord1 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : Lem1751.qH θ a b t 1 = qd2 θ a b t := by
  simp only [Lem1751.qH, Tip.yH, Tip.yv, wII, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, Tip.v1_one, Tip.v2_one, Tip.e1_one, Tip.e2_one, qd2, yL2, sin_add, cos_add]
  ring

/-- **`Q(d) = EII(d)`** (Lemma 17.5.4 for data): for `C²` data with `a(γ) = b(0) = ½`, the signed
area `Q(d)` of (17.13) equals its support form. -/
theorem Qd_eq_EII (h0 : π / 2 < θ) (h1 : θ < π) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (haγ : a (π - θ) = 1 / 2) (hb0 : b 0 = 1 / 2) : Lem1751.Qd θ a b = EII θ a b := by
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hc := (SupportII.cos_neg' h0 h1).ne
  have hp : 1 + cos θ ≠ 0 := (Crossings.onePlusCos_pos h0 h1).ne'
  have ha1 : ContDiff ℝ 1 (deriv a) := ha.deriv'
  have hb1 : ContDiff ℝ 1 (deriv b) := hb.deriv'
  have hda : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hdb : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hda' : Differentiable ℝ (deriv a) := ha1.differentiable (by norm_num)
  have hdb' : Differentiable ℝ (deriv b) := hb1.differentiable (by norm_num)
  have hq1 : ContDiff ℝ 1 (qd1 θ a b) := by
    have := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    unfold qd1 yL1; fun_prop
  have hq2 : ContDiff ℝ 1 (qd2 θ a b) := by
    have := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    unfold qd2 yL2; fun_prop
  have dA : Differentiable ℝ (Tip.AH θ a) := fun t =>
    (Tip.hasDerivAt_AH (θ := θ) hda hda' t).differentiableAt
  have dC : Differentiable ℝ (Tip.CH b) := fun t => (Tip.hasDerivAt_CH hdb hdb' t).differentiableAt
  have dQ : Differentiable ℝ (Lem1751.qH θ a b) := fun t =>
    ((Tip.hasDerivAt_yH (θ := θ) hda hdb t).sub (Lem1751.hasDerivAt_wII θ t)).differentiableAt
  have JA := curveJ_coord dA (AH_coord0 θ a) (AH_coord1 θ a) 0 (π - θ)
  have JC := curveJ_coord dC (CH_coord0 b) (CH_coord1 b) 0 (π - θ)
  have JQ := curveJ_coord dQ (qH_coord0 θ a b) (qH_coord1 θ a b) 0 (π - θ)
  have IA := integral_arcA (θ := θ) ha (π - θ)
  have IC := integral_arcC hb (π - θ)
  have IQ := integral_cross hq1 hq2 (π - θ)
  have hV0 : Lem1751.tipV θ a b 0 = (a 0 + b (π - θ)) / (2 * sin θ) := by simp [Lem1751.tipV]
  have hV1 : Lem1751.tipV θ a b 1 = (b (π - θ) - a 0) / (2 * cos θ) := by simp [Lem1751.tipV]
  rw [Lem1751.Qd, JA, JC, JQ, IA, IC, IQ, EII]
  generalize (∫ t in (0 : ℝ)..(π - θ), qd1 θ a b t * deriv (qd2 θ a b) t) = Iq
  generalize (∫ t in (0 : ℝ)..(π - θ), (a t ^ 2 - deriv a t ^ 2)) = Ia
  generalize (∫ t in (0 : ℝ)..(π - θ), (b t ^ 2 - deriv b t ^ 2)) = Ib
  simp only [Acute.cross, AH_coord0, AH_coord1, CH_coord0, CH_coord1, qH_coord0, qH_coord1,
    hV0, hV1]
  simp only [arcA1, arcA2, arcC1, arcC2, qd1, qd2, yL1, yL2, add_zero, sin_zero, cos_zero,
    show θ + (π - θ) = π by ring, sin_pi, cos_pi, sin_pi_sub, cos_pi_sub, haγ, hb0, SupportII.gapV]
  field_simp
  ring

end Smooth

/-! ## The teardrop data and the line `d_T + s L` -/

section Line

open AngledSofa.Obtuse.P1761

variable {θ : ℝ}

/-- `Ψ` is a quadratic form: `Ψ(s y) = s² Ψ(y)`. -/
theorem psi_smul (s : ℝ) (f g : ℝ → ℝ) :
    Psi θ (fun t => s * f t) (fun t => s * g t) = s ^ 2 * Psi θ f g := by
  unfold Psi
  simp only [deriv_const_mul_field']
  have I1 : ∫ t in (0 : ℝ)..(π - θ), (s * f t * (s * deriv g t) - s * g t * (s * deriv f t)) =
      s ^ 2 * ∫ t in (0 : ℝ)..(π - θ), (f t * deriv g t - g t * deriv f t) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  have I2 : ∫ t in (0 : ℝ)..(π - θ), ((s * deriv f t * sin (θ + t) -
        s * deriv g t * cos (θ + t)) ^ 2 + (s * deriv f t * sin t - s * deriv g t * cos t) ^ 2) =
      s ^ 2 * ∫ t in (0 : ℝ)..(π - θ), ((deriv f t * sin (θ + t) -
        deriv g t * cos (θ + t)) ^ 2 + (deriv f t * sin t - deriv g t * cos t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [I1, I2]
  ring

/-- The inner corner of the teardrop data `d_T` is the teardrop corner: `y_{d_T} − w = q`. -/
theorem etaT_teardrop (h0 : π / 2 < θ) (h1 : θ < π) (t : ℝ) :
    etaT1 θ (aT θ) (bT θ) t = 0 ∧ etaT2 θ (aT θ) (bT θ) t = 0 := by
  have h := FullTurn.angle h0 h1
  have hs : sin θ ≠ 0 := (Crossings.sinθ_pos h0 h1).ne'
  have hc : 1 + cos θ ≠ 0 := (Crossings.onePlusCos_pos h0 h1).ne'
  have hk : (1 + cos θ)⁻¹ * (1 + cos θ) = 1 := inv_mul_cancel₀ hc
  have ea := a_eq_yL hs (aT θ) (bT θ) t
  have eb := b_eq_yL hs (aT θ) (bT θ) t
  have qa : aT θ t = Teardrop.qx θ t * sin (θ + t) - Teardrop.qy θ t * cos (θ + t) + 1 := by
    rw [aT_eq_q h, Teardrop.q_eq, PartialQ.inner_e1']; simp
  have qb : bT θ t = Teardrop.qx θ t * sin t - Teardrop.qy θ t * cos t + 1 := by
    rw [bT_eq_q h, Teardrop.q_eq, PartialQ.inner_e2']; simp
  have c1 : cos θ = cos (θ + t) * cos t + sin (θ + t) * sin t := by rw [← cos_sub]; ring_nf
  have s1 : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by rw [← sin_sub]; ring_nf
  have p1 := sin_sq_add_cos_sq (θ + t)
  have p2 := sin_sq_add_cos_sq t
  set k := (1 + cos θ)⁻¹
  set X := etaT1 θ (aT θ) (bT θ) t
  set Y := etaT2 θ (aT θ) (bT θ) t
  have hX' : X = yL1 θ (aT θ) (bT θ) t - k * (sin (θ + t) + sin t) - Teardrop.qx θ t := rfl
  have hY' : Y = yL2 θ (aT θ) (bT θ) t - k * (-cos (θ + t) - cos t) - Teardrop.qy θ t := rfl
  have E1 : sin (θ + t) * X - cos (θ + t) * Y = 0 := by
    rw [hX', hY']
    linear_combination (-1 : ℝ) * ea + qa - k * p1 + k * c1 - hk
  have E2 : sin t * X - cos t * Y = 0 := by
    rw [hX', hY']
    linear_combination (-1 : ℝ) * eb + qb - k * p2 + k * c1 - hk
  have hX0 : X * sin θ = 0 := by
    rw [s1]; linear_combination cos t * E1 - cos (θ + t) * E2
  have hY0 : Y * sin θ = 0 := by
    rw [s1]; linear_combination sin t * E1 - sin (θ + t) * E2
  exact ⟨(mul_eq_zero.1 hX0).resolve_right hs, (mul_eq_zero.1 hY0).resolve_right hs⟩

theorem aT_gamma (h0 : π / 2 < θ) (h1 : θ < π) : aT θ (π - θ) = 1 / 2 :=
  (prop1761a h0 h1).1.a_gamma

theorem bT_zero (h0 : π / 2 < θ) (h1 : θ < π) : bT θ 0 = 1 / 2 := (prop1761a h0 h1).1.b_zero

/-- Along the line `d_T + s L`, `L ∈ H₀`: `Q(d_T + s L) = T(θ) + s² Ψ(y_L)` (support form). -/
theorem eII_line (h0 : π / 2 < θ) (h1 : θ < π) {La Lb : ℝ → ℝ} (lLa : LipI (π - θ) La)
    (lLb : LipI (π - θ) Lb) (hLa : La (π - θ) = 0) (hLb : Lb 0 = 0) (s : ℝ) :
    EII θ (fun t => aT θ t + s * La t) (fun t => bT θ t + s * Lb t) =
      Tarea θ + s ^ 2 * Psi θ (yL1 θ La Lb) (yL2 θ La Lb) := by
  have lA : LipI (π - θ) (aT θ) := LipI.of_contDiff ((contDiff_aT θ).of_le (by norm_num))
  have lB : LipI (π - θ) (bT θ) := LipI.of_contDiff ((contDiff_bT θ).of_le (by norm_num))
  have hid := (eII_identity h0 h1 (lA.add (lLa.const_mul s)) (lB.add (lLb.const_mul s))
    (by simp only [hLa, mul_zero, add_zero]; exact aT_gamma h0 h1)
    (by simp only [hLb, mul_zero, add_zero]; exact bT_zero h0 h1)).1
  have e1 : etaT1 θ (fun t => aT θ t + s * La t) (fun t => bT θ t + s * Lb t) =
      fun t => s * yL1 θ La Lb t := by
    funext t
    have := (etaT_teardrop h0 h1 t).1
    simp only [etaT1, qd1, yL1] at this ⊢
    linear_combination this
  have e2 : etaT2 θ (fun t => aT θ t + s * La t) (fun t => bT θ t + s * Lb t) =
      fun t => s * yL2 θ La Lb t := by
    funext t
    have := (etaT_teardrop h0 h1 t).2
    simp only [etaT2, qd2, yL2] at this ⊢
    linear_combination this
  rw [hid, e1, e2, psi_smul]

/-- **Proposition 17.6.1(c)** (stationarity of the teardrop): `DQ(d_T)[L] = 0` for every
`L ∈ H₀`, i.e. the derivative at `s = 0` of `s ↦ Q(d_T + s L)` is zero:
* for `Q = Qd` ((17.13), the signed area `J(Γ_d)`) and every `C²` `L = (a, b)` with
  `a(γ) = 0`, `b(0) = 0`;
* for its support form `EII` (Lemma 17.5.4) and every Lipschitz such `L`.
In both cases `Q(d_T + s L) = T(θ) + s² Ψ(y_L)` for all `s`; in particular
`Q(d_T) = EII(d_T) = T(θ)`. -/
theorem prop1761c (h0 : π / 2 < θ) (h1 : θ < π) :
    (∀ La Lb : ℝ → ℝ, ContDiff ℝ 2 La → ContDiff ℝ 2 Lb → La (π - θ) = 0 → Lb 0 = 0 →
      (∀ s : ℝ, Lem1751.Qd θ (fun t => aT θ t + s * La t) (fun t => bT θ t + s * Lb t) =
        Tarea θ + s ^ 2 * Psi θ (yL1 θ La Lb) (yL2 θ La Lb)) ∧
      HasDerivAt (fun s => Lem1751.Qd θ (fun t => aT θ t + s * La t)
        (fun t => bT θ t + s * Lb t)) 0 0) ∧
    (∀ La Lb : ℝ → ℝ, LipI (π - θ) La → LipI (π - θ) Lb → La (π - θ) = 0 → Lb 0 = 0 →
      (∀ s : ℝ, EII θ (fun t => aT θ t + s * La t) (fun t => bT θ t + s * Lb t) =
        Tarea θ + s ^ 2 * Psi θ (yL1 θ La Lb) (yL2 θ La Lb)) ∧
      HasDerivAt (fun s => EII θ (fun t => aT θ t + s * La t) (fun t => bT θ t + s * Lb t)) 0 0) ∧
    Lem1751.Qd θ (aT θ) (bT θ) = Tarea θ ∧ EII θ (aT θ) (bT θ) = Tarea θ := by
  have hD : ∀ c : ℝ, HasDerivAt (fun s : ℝ => Tarea θ + s ^ 2 * c) 0 0 := fun c => by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c).const_add (Tarea θ)
    simpa using this
  have hE0 : EII θ (aT θ) (bT θ) = Tarea θ := by
    have := eII_line h0 h1 (LipI.const _ 0) (LipI.const _ 0) rfl rfl 0
    simpa using this
  refine ⟨fun La Lb cLa cLb hLa hLb => ?_, fun La Lb lLa lLb hLa hLb => ?_, ?_, hE0⟩
  · have lLa : LipI (π - θ) La := LipI.of_contDiff (cLa.of_le (by norm_num))
    have lLb : LipI (π - θ) Lb := LipI.of_contDiff (cLb.of_le (by norm_num))
    have hl : ∀ s : ℝ, Lem1751.Qd θ (fun t => aT θ t + s * La t) (fun t => bT θ t + s * Lb t) =
        Tarea θ + s ^ 2 * Psi θ (yL1 θ La Lb) (yL2 θ La Lb) := fun s => by
      rw [Qd_eq_EII h0 h1 ((contDiff_aT θ).add (contDiff_const.mul cLa))
        ((contDiff_bT θ).add (contDiff_const.mul cLb))
        (by simp only [hLa, mul_zero, add_zero]; exact aT_gamma h0 h1)
        (by simp only [hLb, mul_zero, add_zero]; exact bT_zero h0 h1)]
      exact eII_line h0 h1 lLa lLb hLa hLb s
    exact ⟨hl, by rw [funext hl]; exact hD _⟩
  · have hl := eII_line h0 h1 lLa lLb hLa hLb
    exact ⟨hl, by rw [funext hl]; exact hD _⟩
  · rw [Qd_eq_EII h0 h1 (contDiff_aT θ) (contDiff_bT θ) (aT_gamma h0 h1) (bT_zero h0 h1), hE0]

end Line

end AngledSofa.Obtuse.P1761c
