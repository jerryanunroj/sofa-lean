import SofaProof.Obtuse.PatternII.SupportII
import SofaProof.Obtuse.PatternII.Thm1781

/-!
# Pattern II: the identity `Q_II(K) = T(θ) + Ψ(y_K − y_{K_T})` (Theorem 17.8.1)

This file proves `FullTurn.QIIIdentity`, and with it **Theorem 17.8.1** (`thm1781`).

The paper expands `Q(d_T + L) = Q(d_T) + DQ(d_T)[L] + Q₂(L)` on `C²` data and extends by
density (Lemmas 17.5.3, 17.5.4, Proposition 17.6.1(c), (d)). For Lipschitz data we argue directly:

* Lemma 17.5.4 in support data (`SupportII.integral_xK`) writes `∫ x_K` through `a, a', b, b'`
  and the tip term `G_V`;
* with `y_K = y_T + η`, the integrand of `Q_II(K) − T(θ) − Ψ(η)` (with `T(θ) = ∫ x dy` on the
  teardrop boundary, `Teardrop.Angle.integral_xdy`) is, almost everywhere, the derivative of an
  explicit potential `B` (`core`, `hasDerivAt_Bfun`). This one identity contains the
  Euler–Lagrange equation of the teardrop (Proposition 17.6.1(c)), the quadratic part
  (Lemma 17.5.3) and the area of the teardrop (Proposition 17.6.1(d));
* the endpoint values of `B`, the tip term `G_V` and the term `s λ²/(4|c|)` of `Ψ` cancel
  (`boundary`).

The polynomial identities `core` and `boundary` were found and checked by computer algebra; the
Lean proofs are `linear_combination` certificates (cofactors modulo the relations
`sin² + cos² = 1`, `sin θ · (sin θ)⁻¹ = 1`, ...).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology AngledSofa.Teardrop
open scoped RealInnerProductSpace ENNReal NNReal

namespace Identity

open Concavity

theorem lipI_pow {L : ℝ} {f : ℝ → ℝ} (hf : LipI L f) (n : ℕ) : LipI L fun t => f t ^ n := by
  induction n with
  | zero => simpa using LipI.const L 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem LipI.of_hasDerivAt {L : ℝ} {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') : LipI L f := by
  refine LipI.of_contDiff (contDiff_one_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩)
  rw [show deriv f = f' from funext fun t => (hd t).deriv]
  exact hc

theorem lipI_qx {L : ℝ} (θ : ℝ) : LipI L fun t => Teardrop.qx θ t :=
  LipI.of_hasDerivAt (Teardrop.hasDerivAt_qx θ) (by
    have := continuous_ρA θ; have := continuous_ρC θ; fun_prop)

theorem lipI_qy {L : ℝ} (θ : ℝ) : LipI L fun t => Teardrop.qy θ t :=
  LipI.of_hasDerivAt (Teardrop.hasDerivAt_qy θ) (by
    have := continuous_ρA θ; have := continuous_ρC θ; fun_prop)

theorem contDiff_ρA (θ : ℝ) : ContDiff ℝ 1 (ρA θ) := by
  unfold ρA; fun_prop

theorem lipI_ρA {L : ℝ} (θ : ℝ) : LipI L fun t => ρA θ t := LipI.of_contDiff (contDiff_ρA θ)

theorem lipI_ρC {L : ℝ} (θ : ℝ) : LipI L fun t => ρC θ t := by
  refine LipI.of_contDiff ?_
  have : (fun t => ρC θ t) = fun t => ρA θ (π - θ - t) := rfl
  rw [this]
  exact (contDiff_ρA θ).comp (by fun_prop)

/-- The boundary potential `B` (a polynomial in the frame, the teardrop data and `η`). -/
def Bpoly (s _c _k _iv S C S1 C1 qx qy rA rC n1 n2 : ℝ) : ℝ :=
  (-1 / 2 : ℝ) * s ^ 2 * S * C * rA ^ 2 + (-1 / 2 : ℝ) * s ^ 2 * S1 * C1 * rC ^ 2 + (-1 : ℝ) * s * S ^ 2 * rA + (-1 : ℝ) * s * S * qx * rA + (1 : ℝ) * s * S1 ^ 2 * rC + (1 : ℝ) * s * S1 * qx * rC + (-1 : ℝ) * S ^ 2 * S1 * rA * n2 + (1 : ℝ) * S ^ 2 * C1 * rA * n1 + (-1 : ℝ) * S ^ 2 * qx * qy + (-1 : ℝ) * S ^ 2 * qx * n2 + (-1 : ℝ) * S ^ 2 * qy * n1 + (-1 : ℝ) * S ^ 2 * n1 * n2 + (-1 : ℝ) * S * C * S1 * rA * n1 + (-1 : ℝ) * S * C * C1 * rA * n2 + (-1 / 2 : ℝ) * S * C * qx ^ 2 + (-1 : ℝ) * S * C * qx * n1 + (1 / 2 : ℝ) * S * C * qy ^ 2 + (1 : ℝ) * S * C * qy * n2 + (-1 / 2 : ℝ) * S * C * n1 ^ 2 + (1 / 2 : ℝ) * S * C * n2 ^ 2 + (1 / 2 : ℝ) * S * C + (-1 : ℝ) * S * S1 ^ 2 * rC * n2 + (-1 : ℝ) * S * S1 * C1 * rC * n1 + (-1 : ℝ) * S * qy + (1 : ℝ) * S * rC * n2 + (1 : ℝ) * C * S1 ^ 2 * rC * n1 + (-1 : ℝ) * C * S1 * C1 * rC * n2 + (-1 : ℝ) * S1 ^ 2 * qx * qy + (-1 : ℝ) * S1 ^ 2 * qx * n2 + (-1 : ℝ) * S1 ^ 2 * qy * n1 + (-1 : ℝ) * S1 ^ 2 * n1 * n2 + (-1 / 2 : ℝ) * S1 * C1 * qx ^ 2 + (-1 : ℝ) * S1 * C1 * qx * n1 + (1 / 2 : ℝ) * S1 * C1 * qy ^ 2 + (1 : ℝ) * S1 * C1 * qy * n2 + (-1 / 2 : ℝ) * S1 * C1 * n1 ^ 2 + (1 / 2 : ℝ) * S1 * C1 * n2 ^ 2 + (1 / 2 : ℝ) * S1 * C1 + (-1 : ℝ) * S1 * qy + (1 : ℝ) * S1 * rA * n2 + (3 : ℝ) * qx * n2 + (3 / 2 : ℝ) * n1 * n2

/-- The derivative of `B` along the curve. -/
def BdPoly (s c _k iv S C S1 C1 qx qy rA rC n1 n2 n1d n2d : ℝ) : ℝ :=
  (-1 : ℝ) * s ^ 2 * c * iv * S * C * rA ^ 2 + (1 : ℝ) * s ^ 2 * c * iv * S1 * C1 * rC ^ 2 + (-2 : ℝ) * s ^ 2 * iv * S * C * rA * rC + (1 : ℝ) * s ^ 2 * iv * S * C * rA + (2 : ℝ) * s ^ 2 * iv * S1 * C1 * rA * rC + (-1 : ℝ) * s ^ 2 * iv * S1 * C1 * rC + (1 / 2 : ℝ) * s ^ 2 * S ^ 2 * rA ^ 2 + (-1 / 2 : ℝ) * s ^ 2 * C ^ 2 * rA ^ 2 + (1 / 2 : ℝ) * s ^ 2 * S1 ^ 2 * rC ^ 2 + (-1 / 2 : ℝ) * s ^ 2 * C1 ^ 2 * rC ^ 2 + (-1 : ℝ) * s * c * iv * S ^ 2 * rA + (-1 : ℝ) * s * c * iv * S * qx * rA + (-1 : ℝ) * s * c * iv * S1 ^ 2 * rC + (-1 : ℝ) * s * c * iv * S1 * qx * rC + (-2 : ℝ) * s * iv * S ^ 2 * rC + (1 : ℝ) * s * iv * S ^ 2 + (-2 : ℝ) * s * iv * S * qx * rC + (1 : ℝ) * s * iv * S * qx + (-2 : ℝ) * s * iv * S1 ^ 2 * rA + (1 : ℝ) * s * iv * S1 ^ 2 + (-2 : ℝ) * s * iv * S1 * qx * rA + (1 : ℝ) * s * iv * S1 * qx + (1 : ℝ) * s * S * C * rA * rC + (-2 : ℝ) * s * S * C * rA + (1 : ℝ) * s * S * C1 * rA ^ 2 + (-1 : ℝ) * s * C * S1 * rC ^ 2 + (-1 : ℝ) * s * C * qx * rA + (-1 : ℝ) * s * S1 * C1 * rA * rC + (2 : ℝ) * s * S1 * C1 * rC + (1 : ℝ) * s * C1 * qx * rC + (-1 : ℝ) * c * iv * S ^ 2 * S1 * rA * n2 + (1 : ℝ) * c * iv * S ^ 2 * C1 * rA * n1 + (-1 : ℝ) * c * iv * S * C * S1 * rA * n1 + (-1 : ℝ) * c * iv * S * C * C1 * rA * n2 + (1 : ℝ) * c * iv * S * S1 ^ 2 * rC * n2 + (1 : ℝ) * c * iv * S * S1 * C1 * rC * n1 + (-1 : ℝ) * c * iv * S * rC * n2 + (-1 : ℝ) * c * iv * C * S1 ^ 2 * rC * n1 + (1 : ℝ) * c * iv * C * S1 * C1 * rC * n2 + (1 : ℝ) * c * iv * S1 * rA * n2 + (-2 : ℝ) * iv * S ^ 2 * S1 * rC * n2 + (1 : ℝ) * iv * S ^ 2 * S1 * n2 + (2 : ℝ) * iv * S ^ 2 * C1 * rC * n1 + (-1 : ℝ) * iv * S ^ 2 * C1 * n1 + (-2 : ℝ) * iv * S * C * S1 * rC * n1 + (1 : ℝ) * iv * S * C * S1 * n1 + (-2 : ℝ) * iv * S * C * C1 * rC * n2 + (1 : ℝ) * iv * S * C * C1 * n2 + (2 : ℝ) * iv * S * S1 ^ 2 * rA * n2 + (-1 : ℝ) * iv * S * S1 ^ 2 * n2 + (2 : ℝ) * iv * S * S1 * C1 * rA * n1 + (-1 : ℝ) * iv * S * S1 * C1 * n1 + (-2 : ℝ) * iv * S * rA * n2 + (1 : ℝ) * iv * S * n2 + (-2 : ℝ) * iv * C * S1 ^ 2 * rA * n1 + (1 : ℝ) * iv * C * S1 ^ 2 * n1 + (2 : ℝ) * iv * C * S1 * C1 * rA * n2 + (-1 : ℝ) * iv * C * S1 * C1 * n2 + (2 : ℝ) * iv * S1 * rC * n2 + (-1 : ℝ) * iv * S1 * n2 + (1 : ℝ) * S ^ 3 * qx * rC + (1 : ℝ) * S ^ 3 * rC * n1 + (1 : ℝ) * S ^ 2 * S1 * qx * rA + (1 : ℝ) * S ^ 2 * S1 * rA * n1 + (-1 : ℝ) * S ^ 2 * S1 * rA * n2d + (1 : ℝ) * S ^ 2 * C1 * qy * rA + (1 : ℝ) * S ^ 2 * C1 * rA * n2 + (1 : ℝ) * S ^ 2 * C1 * rA * n1d + (1 / 2 : ℝ) * S ^ 2 * qx ^ 2 + (1 : ℝ) * S ^ 2 * qx * n1 + (-1 : ℝ) * S ^ 2 * qx * n2d + (-1 / 2 : ℝ) * S ^ 2 * qy ^ 2 + (-1 : ℝ) * S ^ 2 * qy * n2 + (-1 : ℝ) * S ^ 2 * qy * n1d + (1 : ℝ) * S ^ 2 * rC + (1 / 2 : ℝ) * S ^ 2 * n1 ^ 2 + (-1 : ℝ) * S ^ 2 * n1 * n2d + (-1 / 2 : ℝ) * S ^ 2 * n2 ^ 2 + (-1 : ℝ) * S ^ 2 * n2 * n1d + (-1 / 2 : ℝ) * S ^ 2 + (1 : ℝ) * S * C ^ 2 * qx * rC + (1 : ℝ) * S * C ^ 2 * rC * n1 + (-1 : ℝ) * S * C * S1 * qy * rA + (-2 : ℝ) * S * C * S1 * rA * n2 + (-1 : ℝ) * S * C * S1 * rA * n1d + (1 : ℝ) * S * C * C1 * qx * rA + (2 : ℝ) * S * C * C1 * rA * n1 + (-1 : ℝ) * S * C * C1 * rA * n2d + (-2 : ℝ) * S * C * qx * qy + (-2 : ℝ) * S * C * qx * n2 + (-1 : ℝ) * S * C * qx * n1d + (-2 : ℝ) * S * C * qy * n1 + (1 : ℝ) * S * C * qy * n2d + (-2 : ℝ) * S * C * n1 * n2 + (-1 : ℝ) * S * C * n1 * n1d + (1 : ℝ) * S * C * n2 * n2d + (1 : ℝ) * S * S1 ^ 2 * qx * rC + (1 : ℝ) * S * S1 ^ 2 * rC * n1 + (-1 : ℝ) * S * S1 ^ 2 * rC * n2d + (-1 : ℝ) * S * S1 * C1 * qy * rC + (-2 : ℝ) * S * S1 * C1 * rC * n2 + (-1 : ℝ) * S * S1 * C1 * rC * n1d + (1 : ℝ) * S * S1 * rA + (1 : ℝ) * S * S1 * rC + (-1 : ℝ) * S * C1 ^ 2 * rC * n1 + (1 : ℝ) * S * rC * n2d + (-1 : ℝ) * C ^ 2 * S1 * rA * n1 + (-1 : ℝ) * C ^ 2 * C1 * rA * n2 + (-1 / 2 : ℝ) * C ^ 2 * qx ^ 2 + (-1 : ℝ) * C ^ 2 * qx * n1 + (1 / 2 : ℝ) * C ^ 2 * qy ^ 2 + (1 : ℝ) * C ^ 2 * qy * n2 + (-1 / 2 : ℝ) * C ^ 2 * n1 ^ 2 + (1 / 2 : ℝ) * C ^ 2 * n2 ^ 2 + (1 / 2 : ℝ) * C ^ 2 + (1 : ℝ) * C * S1 ^ 2 * qy * rC + (1 : ℝ) * C * S1 ^ 2 * rC * n2 + (1 : ℝ) * C * S1 ^ 2 * rC * n1d + (1 : ℝ) * C * S1 * C1 * qx * rC + (2 : ℝ) * C * S1 * C1 * rC * n1 + (-1 : ℝ) * C * S1 * C1 * rC * n2d + (-1 : ℝ) * C * C1 ^ 2 * rC * n2 + (-1 : ℝ) * C * qy + (-2 : ℝ) * C * rC * n2 + (1 : ℝ) * S1 ^ 3 * qx * rA + (1 : ℝ) * S1 ^ 3 * rA * n1 + (1 / 2 : ℝ) * S1 ^ 2 * qx ^ 2 + (1 : ℝ) * S1 ^ 2 * qx * n1 + (-1 : ℝ) * S1 ^ 2 * qx * n2d + (-1 / 2 : ℝ) * S1 ^ 2 * qy ^ 2 + (-1 : ℝ) * S1 ^ 2 * qy * n2 + (-1 : ℝ) * S1 ^ 2 * qy * n1d + (1 : ℝ) * S1 ^ 2 * rA + (1 / 2 : ℝ) * S1 ^ 2 * n1 ^ 2 + (-1 : ℝ) * S1 ^ 2 * n1 * n2d + (-1 / 2 : ℝ) * S1 ^ 2 * n2 ^ 2 + (-1 : ℝ) * S1 ^ 2 * n2 * n1d + (-1 / 2 : ℝ) * S1 ^ 2 + (1 : ℝ) * S1 * C1 ^ 2 * qx * rA + (1 : ℝ) * S1 * C1 ^ 2 * rA * n1 + (-2 : ℝ) * S1 * C1 * qx * qy + (-2 : ℝ) * S1 * C1 * qx * n2 + (-1 : ℝ) * S1 * C1 * qx * n1d + (-2 : ℝ) * S1 * C1 * qy * n1 + (1 : ℝ) * S1 * C1 * qy * n2d + (-2 : ℝ) * S1 * C1 * n1 * n2 + (-1 : ℝ) * S1 * C1 * n1 * n1d + (1 : ℝ) * S1 * C1 * n2 * n2d + (1 : ℝ) * S1 * rA * n2d + (-1 / 2 : ℝ) * C1 ^ 2 * qx ^ 2 + (-1 : ℝ) * C1 ^ 2 * qx * n1 + (1 / 2 : ℝ) * C1 ^ 2 * qy ^ 2 + (1 : ℝ) * C1 ^ 2 * qy * n2 + (-1 / 2 : ℝ) * C1 ^ 2 * n1 ^ 2 + (1 / 2 : ℝ) * C1 ^ 2 * n2 ^ 2 + (1 / 2 : ℝ) * C1 ^ 2 + (-1 : ℝ) * C1 * qy + (-2 : ℝ) * C1 * rA * n2 + (3 : ℝ) * qx * n2d + (3 / 2 : ℝ) * n1 * n2d + (3 / 2 : ℝ) * n2 * n1d

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The pointwise identity `E = B'` behind Theorem 17.8.1 (the cofactors were found by reduction
modulo a Gröbner basis). -/
theorem core {s c iv k S C S1 C1 qx qy rA rC n1 n2 n1d n2d a ad b bd q1 q2d xd : ℝ}
    (ha : a = S1 * (qx + k * (S1 + S) + n1) - C1 * (qy + k * (-C1 - C) + n2))
    (had : ad = C1 * (qx + k * (S1 + S) + n1) + S1 * (qy + k * (-C1 - C) + n2) +
      S1 * (-(rA * C1) - rC * C + k * (C1 + C) + n1d) - C1 * (-(rA * S1) - rC * S + k * (S1 + S) + n2d))
    (hb : b = S * (qx + k * (S1 + S) + n1) - C * (qy + k * (-C1 - C) + n2))
    (hbd : bd = C * (qx + k * (S1 + S) + n1) + S * (qy + k * (-C1 - C) + n2) +
      S * (-(rA * C1) - rC * C + k * (C1 + C) + n1d) - C * (-(rA * S1) - rC * S + k * (S1 + S) + n2d))
    (hq1 : q1 = qx + n1)
    (hq2 : q2d = -(rA * S1) - rC * S + n2d)
    (hxd : xd = (S1 - s * rC * C1) * rA * S1 + (S + s * rA * C) * rC * S)
    (hS1 : S1 = s * C + c * S)
    (hC1 : C1 = c * C - s * S)
    (hk : k = (1 - c) * iv ^ 2)
    (hiv : iv * s = 1)
    (hsc : c ^ 2 + s ^ 2 = 1)
    (hSC : C ^ 2 + S ^ 2 = 1) :
    (1 / 2) * (a ^ 2 - ad ^ 2) + (1 / 2) * (b ^ 2 - bd ^ 2) + q1 * q2d - xd -
      (3 / 2) * (n1 * n2d - n2 * n1d) +
      (1 / 2) * ((n1d * S1 - n2d * C1) ^ 2 + (n1d * S - n2d * C) ^ 2) =
      BdPoly s c k iv S C S1 C1 qx qy rA rC n1 n2 n1d n2d := by
  unfold BdPoly
  linear_combination ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * S1 ^ 2 * k + (1 / 2 : ℝ) * S1 * k * S + (1 / 2 : ℝ) * S1 * qx + (1 / 2 : ℝ) * S1 * n1 + (1 / 2 : ℝ) * C1 ^ 2 * k + (1 / 2 : ℝ) * C1 * k * C + (-1 / 2 : ℝ) * C1 * qy + (-1 / 2 : ℝ) * C1 * n2) * ha + ((-1 / 2 : ℝ) * ad + (1 / 2 : ℝ) * S1 * C * rC + (-1 / 2 : ℝ) * S1 * qy + (-1 / 2 : ℝ) * S1 * n2 + (-1 / 2 : ℝ) * S1 * n1d + (-1 / 2 : ℝ) * C1 * S * rC + (-1 / 2 : ℝ) * C1 * qx + (-1 / 2 : ℝ) * C1 * n1 + (1 / 2 : ℝ) * C1 * n2d) * had + ((1 / 2 : ℝ) * b + (1 / 2 : ℝ) * S1 * k * S + (1 / 2 : ℝ) * C1 * k * C + (1 / 2 : ℝ) * k * C ^ 2 + (1 / 2 : ℝ) * k * S ^ 2 + (-1 / 2 : ℝ) * C * qy + (-1 / 2 : ℝ) * C * n2 + (1 / 2 : ℝ) * S * qx + (1 / 2 : ℝ) * S * n1) * hb + ((-1 / 2 : ℝ) * bd + (-1 / 2 : ℝ) * S1 * C * rA + (1 / 2 : ℝ) * C1 * S * rA + (-1 / 2 : ℝ) * C * qx + (-1 / 2 : ℝ) * C * n1 + (1 / 2 : ℝ) * C * n2d + (-1 / 2 : ℝ) * S * qy + (-1 / 2 : ℝ) * S * n2 + (-1 / 2 : ℝ) * S * n1d) * hbd + ((1 : ℝ) * q2d) * hq1 + ((1 : ℝ) * qx + (1 : ℝ) * n1) * hq2 + ((-1 : ℝ)) * hxd + ((1 / 2 : ℝ) * S1 ^ 3 * k ^ 2 + (1 / 2 : ℝ) * S1 ^ 2 * k ^ 2 * c * S + (1 / 2 : ℝ) * S1 ^ 2 * k ^ 2 * s * C + (1 : ℝ) * S1 ^ 2 * k ^ 2 * S + (1 : ℝ) * S1 ^ 2 * k * qx + (1 : ℝ) * S1 ^ 2 * k * n1 + (-1 : ℝ) * S1 ^ 2 * qx * rA + (-1 : ℝ) * S1 ^ 2 * rA * n1 + (1 : ℝ) * S1 * C1 ^ 2 * k ^ 2 + (1 : ℝ) * S1 * C1 * k ^ 2 * C + (-1 : ℝ) * S1 * C1 * k * qy + (-1 : ℝ) * S1 * C1 * k * n2 + (1 / 2 : ℝ) * S1 * k ^ 2 * c ^ 2 * S ^ 2 + (1 : ℝ) * S1 * k ^ 2 * c * s * C * S + (1 : ℝ) * S1 * k ^ 2 * c * S ^ 2 + (1 / 2 : ℝ) * S1 * k ^ 2 * s ^ 2 * C ^ 2 + (1 : ℝ) * S1 * k ^ 2 * s * C * S + (1 : ℝ) * S1 * k ^ 2 * S ^ 2 + (1 : ℝ) * S1 * k * c * S * qx + (1 : ℝ) * S1 * k * c * S * n1 + (1 : ℝ) * S1 * k * s * C * qx + (1 : ℝ) * S1 * k * s * C * n1 + (1 : ℝ) * S1 * k * S * qx + (1 : ℝ) * S1 * k * S * n1 + (1 : ℝ) * S1 * iv * c * s * rC + (1 : ℝ) * S1 * iv * c * C * rC * n1 + (-1 : ℝ) * S1 * iv * c * S * rC * n2 + (2 : ℝ) * S1 * iv * s * rA + (-1 : ℝ) * S1 * iv * s + (2 : ℝ) * S1 * iv * C * rA * n1 + (-1 : ℝ) * S1 * iv * C * n1 + (-2 : ℝ) * S1 * iv * S * rA * n2 + (1 : ℝ) * S1 * iv * S * n2 + (-1 : ℝ) * S1 * c * S * qx * rA + (-1 : ℝ) * S1 * c * S * rA * n1 + (-1 / 2 : ℝ) * S1 * s ^ 2 * rC ^ 2 + (-1 : ℝ) * S1 * s * C * qx * rA + (-1 : ℝ) * S1 * s * C * rA * n1 + (-1 / 2 : ℝ) * S1 * C ^ 2 * rA ^ 2 + (-1 / 2 : ℝ) * S1 * C ^ 2 * rC ^ 2 + (-1 : ℝ) * S1 * S * qx * rC + (-1 : ℝ) * S1 * S * rC * n1 + (1 : ℝ) * S1 * S * rC * n2d + (1 : ℝ) * S1 * qx * n2d + (-2 : ℝ) * S1 * rA + (1 : ℝ) * S1 * n1 * n2d + (1 / 2 : ℝ) * S1 + (1 : ℝ) * C1 ^ 2 * k ^ 2 * c * S + (1 : ℝ) * C1 ^ 2 * k ^ 2 * s * C + (1 : ℝ) * C1 ^ 2 * k ^ 2 * S + (1 : ℝ) * C1 ^ 2 * k * qx + (1 : ℝ) * C1 ^ 2 * k * n1 + (-1 : ℝ) * C1 ^ 2 * qx * rA + (-1 : ℝ) * C1 ^ 2 * rA * n1 + (1 : ℝ) * C1 * k ^ 2 * c * C * S + (1 : ℝ) * C1 * k ^ 2 * s * C ^ 2 + (2 : ℝ) * C1 * k ^ 2 * C * S + (-1 : ℝ) * C1 * k * c * S * qy + (-1 : ℝ) * C1 * k * c * S * n2 + (-1 : ℝ) * C1 * k * s * C * qy + (-1 : ℝ) * C1 * k * s * C * n2 + (1 : ℝ) * C1 * k * C * qx + (1 : ℝ) * C1 * k * C * n1 + (-1 : ℝ) * C1 * k * S * qy + (-1 : ℝ) * C1 * k * S * n2 + (-1 : ℝ) * C1 * iv * c * s ^ 2 * rC ^ 2 + (-1 : ℝ) * C1 * iv * c * C * rC * n2 + (-1 : ℝ) * C1 * iv * c * S * rC * n1 + (-2 : ℝ) * C1 * iv * s ^ 2 * rA * rC + (1 : ℝ) * C1 * iv * s ^ 2 * rC + (-2 : ℝ) * C1 * iv * C * rA * n2 + (1 : ℝ) * C1 * iv * C * n2 + (-2 : ℝ) * C1 * iv * S * rA * n1 + (1 : ℝ) * C1 * iv * S * n1 + (2 : ℝ) * C1 * s * rA * rC + (-2 : ℝ) * C1 * s * rC + (1 : ℝ) * C1 * C * S * rA ^ 2 + (1 : ℝ) * C1 * C * S * rC ^ 2 + (-1 : ℝ) * C1 * C * rC * n1 + (1 : ℝ) * C1 * S * rC * n2 + (1 / 2 : ℝ) * k ^ 2 * c ^ 3 * S ^ 3 + (3 / 2 : ℝ) * k ^ 2 * c ^ 2 * s * C * S ^ 2 + (1 : ℝ) * k ^ 2 * c ^ 2 * S ^ 3 + (3 / 2 : ℝ) * k ^ 2 * c * s ^ 2 * C ^ 2 * S + (2 : ℝ) * k ^ 2 * c * s * C * S ^ 2 + (1 : ℝ) * k ^ 2 * c * S ^ 3 + (1 / 2 : ℝ) * k ^ 2 * s ^ 3 * C ^ 3 + (1 : ℝ) * k ^ 2 * s ^ 2 * C ^ 2 * S + (1 : ℝ) * k ^ 2 * s * C * S ^ 2 + (1 : ℝ) * k ^ 2 * C ^ 2 * S + (1 : ℝ) * k ^ 2 * S ^ 3 + (1 : ℝ) * k * c ^ 2 * S ^ 2 * qx + (1 : ℝ) * k * c ^ 2 * S ^ 2 * n1 + (2 : ℝ) * k * c * s * C * S * qx + (2 : ℝ) * k * c * s * C * S * n1 + (1 : ℝ) * k * c * S ^ 2 * qx + (1 : ℝ) * k * c * S ^ 2 * n1 + (1 : ℝ) * k * s ^ 2 * C ^ 2 * qx + (1 : ℝ) * k * s ^ 2 * C ^ 2 * n1 + (1 : ℝ) * k * s * C * S * qx + (1 : ℝ) * k * s * C * S * n1 + (-1 : ℝ) * k * C * S * qy + (-1 : ℝ) * k * C * S * n2 + (1 : ℝ) * k * S ^ 2 * qx + (1 : ℝ) * k * S ^ 2 * n1 + (1 : ℝ) * iv * c ^ 2 * s * S * rC + (1 : ℝ) * iv * c ^ 2 * C * S * rC * n1 + (-1 : ℝ) * iv * c ^ 2 * S ^ 2 * rC * n2 + (1 : ℝ) * iv * c * s ^ 2 * C * rC + (1 : ℝ) * iv * c * s * C ^ 2 * rC * n1 + (-1 : ℝ) * iv * c * s * C * S * rC * n2 + (2 : ℝ) * iv * c * s * S * rA + (-1 : ℝ) * iv * c * s * S + (1 : ℝ) * iv * c * s * qx * rC + (3 : ℝ) * iv * c * C * S * rA * n1 + (-1 : ℝ) * iv * c * C * S * n1 + (-1 : ℝ) * iv * c * S ^ 2 * rA * n2 + (1 : ℝ) * iv * c * S ^ 2 * n2 + (-1 : ℝ) * iv * c * rA * n2 + (2 : ℝ) * iv * s ^ 2 * C * rA + (-1 : ℝ) * iv * s ^ 2 * C + (2 : ℝ) * iv * s * C ^ 2 * rA * n1 + (-1 : ℝ) * iv * s * C ^ 2 * n1 + (-2 : ℝ) * iv * s * C * S * rA * n2 + (1 : ℝ) * iv * s * C * S * n2 + (2 : ℝ) * iv * s * qx * rA + (-1 : ℝ) * iv * s * qx + (2 : ℝ) * iv * C * S * rC * n1 + (-1 : ℝ) * iv * C * S * n1 + (2 : ℝ) * iv * S ^ 2 * rC * n2 + (-1 : ℝ) * iv * S ^ 2 * n2 + (-2 : ℝ) * iv * rC * n2 + (1 : ℝ) * iv * n2 + (-1 : ℝ) * c ^ 2 * S ^ 2 * qx * rA + (-1 : ℝ) * c ^ 2 * S ^ 2 * rA * n1 + (-1 / 2 : ℝ) * c * s ^ 2 * S * rC ^ 2 + (-2 : ℝ) * c * s * C * S * qx * rA + (-2 : ℝ) * c * s * C * S * rA * n1 + (-1 / 2 : ℝ) * c * C ^ 2 * S * rA ^ 2 + (-1 / 2 : ℝ) * c * C ^ 2 * S * rC ^ 2 + (-1 : ℝ) * c * S ^ 2 * qx * rC + (-1 : ℝ) * c * S ^ 2 * rC * n1 + (1 : ℝ) * c * S ^ 2 * rC * n2d + (1 : ℝ) * c * S * qx * n2d + (-2 : ℝ) * c * S * rA + (1 : ℝ) * c * S * n1 * n2d + (1 / 2 : ℝ) * c * S + (-1 / 2 : ℝ) * s ^ 3 * C * rC ^ 2 + (-1 : ℝ) * s ^ 2 * C ^ 2 * qx * rA + (-1 : ℝ) * s ^ 2 * C ^ 2 * rA * n1 + (-1 / 2 : ℝ) * s * C ^ 3 * rA ^ 2 + (-1 / 2 : ℝ) * s * C ^ 3 * rC ^ 2 + (-1 : ℝ) * s * C * S * qx * rC + (-1 : ℝ) * s * C * S * rC * n1 + (1 : ℝ) * s * C * S * rC * n2d + (1 : ℝ) * s * C * qx * n2d + (-2 : ℝ) * s * C * rA + (1 : ℝ) * s * C * rC ^ 2 + (1 : ℝ) * s * C * n1 * n2d + (1 / 2 : ℝ) * s * C + (-1 : ℝ) * C ^ 2 * qx * rA + (1 : ℝ) * C ^ 2 * rA * n2d + (1 : ℝ) * C * S * rA * n2 + (-1 : ℝ) * S ^ 2 * qx * rA + (-1 : ℝ) * S ^ 2 * rA * n1 + (1 : ℝ) * S ^ 2 * rA * n2d + (-1 : ℝ) * S * rA + (-1 : ℝ) * S * rC + (-1 : ℝ) * qx * rA + (-1 : ℝ) * rA * n1 + (-1 : ℝ) * rA * n2d) * hS1 + ((1 / 2 : ℝ) * C1 ^ 3 * k ^ 2 + (1 / 2 : ℝ) * C1 ^ 2 * k ^ 2 * c * C + (-1 / 2 : ℝ) * C1 ^ 2 * k ^ 2 * s * S + (1 : ℝ) * C1 ^ 2 * k ^ 2 * C + (-1 : ℝ) * C1 ^ 2 * k * qy + (-1 : ℝ) * C1 ^ 2 * k * n2 + (1 / 2 : ℝ) * C1 * k ^ 2 * c ^ 2 * C ^ 2 + (1 : ℝ) * C1 * k ^ 2 * c ^ 2 * S ^ 2 + (1 : ℝ) * C1 * k ^ 2 * c * s * C * S + (1 : ℝ) * C1 * k ^ 2 * c * C ^ 2 + (1 : ℝ) * C1 * k ^ 2 * c * S ^ 2 + (1 : ℝ) * C1 * k ^ 2 * s ^ 2 * C ^ 2 + (1 / 2 : ℝ) * C1 * k ^ 2 * s ^ 2 * S ^ 2 + (1 : ℝ) * C1 * k ^ 2 * C ^ 2 + (-1 : ℝ) * C1 * k * c * C * qy + (-1 : ℝ) * C1 * k * c * C * n2 + (1 : ℝ) * C1 * k * c * S * qx + (1 : ℝ) * C1 * k * c * S * n1 + (1 : ℝ) * C1 * k * s * C * qx + (1 : ℝ) * C1 * k * s * C * n1 + (1 : ℝ) * C1 * k * s * S * qy + (1 : ℝ) * C1 * k * s * S * n2 + (-1 : ℝ) * C1 * k * C * qy + (-1 : ℝ) * C1 * k * C * n2 + (-1 : ℝ) * C1 * c * S * qx * rA + (-1 : ℝ) * C1 * c * S * rA * n1 + (1 / 2 : ℝ) * C1 * s ^ 2 * rC ^ 2 + (-1 : ℝ) * C1 * s * C * qx * rA + (-1 : ℝ) * C1 * s * C * rA * n1 + (1 : ℝ) * C1 * C * rC * n2 + (-1 / 2 : ℝ) * C1 * S ^ 2 * rA ^ 2 + (-1 / 2 : ℝ) * C1 * S ^ 2 * rC ^ 2 + (-1 : ℝ) * C1 * S * qx * rC + (1 : ℝ) * C1 * S * rC * n2d + (1 : ℝ) * C1 * qx * n2d + (1 : ℝ) * C1 * n1 * n2d + (-1 / 2 : ℝ) * C1 + (1 / 2 : ℝ) * k ^ 2 * c ^ 3 * C ^ 3 + (1 : ℝ) * k ^ 2 * c ^ 3 * C * S ^ 2 + (1 / 2 : ℝ) * k ^ 2 * c ^ 2 * s * C ^ 2 * S + (-1 : ℝ) * k ^ 2 * c ^ 2 * s * S ^ 3 + (1 : ℝ) * k ^ 2 * c ^ 2 * C ^ 3 + (2 : ℝ) * k ^ 2 * c ^ 2 * C * S ^ 2 + (1 : ℝ) * k ^ 2 * c * s ^ 2 * C ^ 3 + (-1 / 2 : ℝ) * k ^ 2 * c * s ^ 2 * C * S ^ 2 + (1 : ℝ) * k ^ 2 * c * s * C ^ 2 * S + (-1 : ℝ) * k ^ 2 * c * s * S ^ 3 + (1 : ℝ) * k ^ 2 * c * C ^ 3 + (2 : ℝ) * k ^ 2 * c * C * S ^ 2 + (-1 : ℝ) * k ^ 2 * s ^ 3 * C ^ 2 * S + (-1 / 2 : ℝ) * k ^ 2 * s ^ 3 * S ^ 3 + (1 : ℝ) * k ^ 2 * s ^ 2 * C ^ 3 + (1 : ℝ) * k ^ 2 * s * C ^ 2 * S + (1 : ℝ) * k ^ 2 * C ^ 3 + (1 : ℝ) * k ^ 2 * C * S ^ 2 + (-1 : ℝ) * k * c ^ 2 * C ^ 2 * qy + (-1 : ℝ) * k * c ^ 2 * C ^ 2 * n2 + (1 : ℝ) * k * c ^ 2 * C * S * qx + (1 : ℝ) * k * c ^ 2 * C * S * n1 + (-1 : ℝ) * k * c ^ 2 * S ^ 2 * qy + (-1 : ℝ) * k * c ^ 2 * S ^ 2 * n2 + (1 : ℝ) * k * c * s * C ^ 2 * qx + (1 : ℝ) * k * c * s * C ^ 2 * n1 + (-1 : ℝ) * k * c * s * S ^ 2 * qx + (-1 : ℝ) * k * c * s * S ^ 2 * n1 + (-1 : ℝ) * k * c * C ^ 2 * qy + (-1 : ℝ) * k * c * C ^ 2 * n2 + (1 : ℝ) * k * c * C * S * qx + (1 : ℝ) * k * c * C * S * n1 + (-1 : ℝ) * k * c * S ^ 2 * qy + (-1 : ℝ) * k * c * S ^ 2 * n2 + (-1 : ℝ) * k * s ^ 2 * C ^ 2 * qy + (-1 : ℝ) * k * s ^ 2 * C ^ 2 * n2 + (-1 : ℝ) * k * s ^ 2 * C * S * qx + (-1 : ℝ) * k * s ^ 2 * C * S * n1 + (-1 : ℝ) * k * s ^ 2 * S ^ 2 * qy + (-1 : ℝ) * k * s ^ 2 * S ^ 2 * n2 + (1 : ℝ) * k * s * C ^ 2 * qx + (1 : ℝ) * k * s * C ^ 2 * n1 + (-1 : ℝ) * k * C ^ 2 * qy + (-1 : ℝ) * k * C ^ 2 * n2 + (1 : ℝ) * k * C * S * qx + (1 : ℝ) * k * C * S * n1 + (-1 : ℝ) * iv * c ^ 2 * s ^ 2 * S * rC ^ 2 + (-1 : ℝ) * iv * c ^ 2 * C * S * rC * n2 + (-1 : ℝ) * iv * c ^ 2 * S ^ 2 * rC * n1 + (-1 : ℝ) * iv * c * s ^ 3 * C * rC ^ 2 + (-2 : ℝ) * iv * c * s ^ 2 * S * rA * rC + (1 : ℝ) * iv * c * s ^ 2 * S * rC + (-1 : ℝ) * iv * c * s * C ^ 2 * rC * n2 + (-1 : ℝ) * iv * c * s * C * S * rC * n1 + (-1 : ℝ) * iv * c * C * S * rA * n2 + (1 : ℝ) * iv * c * C * S * n2 + (-3 : ℝ) * iv * c * S ^ 2 * rA * n1 + (1 : ℝ) * iv * c * S ^ 2 * n1 + (-2 : ℝ) * iv * s ^ 3 * C * rA * rC + (1 : ℝ) * iv * s ^ 3 * C * rC + (-2 : ℝ) * iv * s * C ^ 2 * rA * n2 + (1 : ℝ) * iv * s * C ^ 2 * n2 + (-2 : ℝ) * iv * s * C * S * rA * n1 + (1 : ℝ) * iv * s * C * S * n1 + (2 : ℝ) * iv * C * S * rC * n2 + (-1 : ℝ) * iv * C * S * n2 + (-2 : ℝ) * iv * S ^ 2 * rC * n1 + (1 : ℝ) * iv * S ^ 2 * n1 + (-1 : ℝ) * c ^ 2 * C * S * qx * rA + (-1 : ℝ) * c ^ 2 * C * S * rA * n1 + (1 / 2 : ℝ) * c * s ^ 2 * C * rC ^ 2 + (-1 : ℝ) * c * s * C ^ 2 * qx * rA + (-1 : ℝ) * c * s * C ^ 2 * rA * n1 + (1 : ℝ) * c * s * S ^ 2 * qx * rA + (1 : ℝ) * c * s * S ^ 2 * rA * n1 + (2 : ℝ) * c * s * S * rA * rC + (-2 : ℝ) * c * s * S * rC + (1 : ℝ) * c * C ^ 2 * rC * n2 + (1 / 2 : ℝ) * c * C * S ^ 2 * rA ^ 2 + (1 / 2 : ℝ) * c * C * S ^ 2 * rC ^ 2 + (-1 : ℝ) * c * C * S * qx * rC + (-1 : ℝ) * c * C * S * rC * n1 + (1 : ℝ) * c * C * S * rC * n2d + (1 : ℝ) * c * C * qx * n2d + (1 : ℝ) * c * C * n1 * n2d + (-1 / 2 : ℝ) * c * C + (1 : ℝ) * c * S ^ 2 * rC * n2 + (-1 / 2 : ℝ) * s ^ 3 * S * rC ^ 2 + (1 : ℝ) * s ^ 2 * C * S * qx * rA + (1 : ℝ) * s ^ 2 * C * S * rA * n1 + (2 : ℝ) * s ^ 2 * C * rA * rC + (-2 : ℝ) * s ^ 2 * C * rC + (1 : ℝ) * s * C ^ 2 * S * rA ^ 2 + (1 : ℝ) * s * C ^ 2 * S * rC ^ 2 + (-1 : ℝ) * s * C ^ 2 * rC * n1 + (1 / 2 : ℝ) * s * S ^ 3 * rA ^ 2 + (1 / 2 : ℝ) * s * S ^ 3 * rC ^ 2 + (1 : ℝ) * s * S ^ 2 * qx * rC + (-1 : ℝ) * s * S ^ 2 * rC * n2d + (-1 : ℝ) * s * S * qx * n2d + (-1 : ℝ) * s * S * rA ^ 2 + (-1 : ℝ) * s * S * n1 * n2d + (1 / 2 : ℝ) * s * S + (-1 : ℝ) * s * qx * rC + (1 : ℝ) * C ^ 2 * rA * n2 + (-1 : ℝ) * C * S * rA * n1 + (1 : ℝ) * qy + (2 : ℝ) * rA * n2) * hC1 + ((1 / 2 : ℝ) * k * c ^ 4 * C ^ 4 + (1 : ℝ) * k * c ^ 4 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * k * c ^ 4 * S ^ 4 + (1 : ℝ) * k * c ^ 3 * C ^ 4 + (2 : ℝ) * k * c ^ 3 * C ^ 2 * S ^ 2 + (1 : ℝ) * k * c ^ 3 * S ^ 4 + (1 : ℝ) * k * c ^ 2 * s ^ 2 * C ^ 4 + (2 : ℝ) * k * c ^ 2 * s ^ 2 * C ^ 2 * S ^ 2 + (1 : ℝ) * k * c ^ 2 * s ^ 2 * S ^ 4 + (1 : ℝ) * k * c ^ 2 * C ^ 4 + (2 : ℝ) * k * c ^ 2 * C ^ 2 * S ^ 2 + (1 : ℝ) * k * c ^ 2 * S ^ 4 + (1 : ℝ) * k * c * s ^ 2 * C ^ 4 + (2 : ℝ) * k * c * s ^ 2 * C ^ 2 * S ^ 2 + (1 : ℝ) * k * c * s ^ 2 * S ^ 4 + (1 : ℝ) * k * c * C ^ 4 + (2 : ℝ) * k * c * C ^ 2 * S ^ 2 + (1 : ℝ) * k * c * S ^ 4 + (1 / 2 : ℝ) * k * s ^ 4 * C ^ 4 + (1 : ℝ) * k * s ^ 4 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * k * s ^ 4 * S ^ 4 + (1 / 2 : ℝ) * k * C ^ 4 + (1 : ℝ) * k * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * k * S ^ 4 + (-1 / 2 : ℝ) * iv ^ 2 * c ^ 5 * C ^ 4 + (-1 : ℝ) * iv ^ 2 * c ^ 5 * C ^ 2 * S ^ 2 + (-1 / 2 : ℝ) * iv ^ 2 * c ^ 5 * S ^ 4 + (-1 / 2 : ℝ) * iv ^ 2 * c ^ 4 * C ^ 4 + (-1 : ℝ) * iv ^ 2 * c ^ 4 * C ^ 2 * S ^ 2 + (-1 / 2 : ℝ) * iv ^ 2 * c ^ 4 * S ^ 4 + (-1 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 2 * C ^ 4 + (-2 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 2 * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 2 * S ^ 4 + (-1 / 2 : ℝ) * iv ^ 2 * c * s ^ 4 * C ^ 4 + (-1 : ℝ) * iv ^ 2 * c * s ^ 4 * C ^ 2 * S ^ 2 + (-1 / 2 : ℝ) * iv ^ 2 * c * s ^ 4 * S ^ 4 + (1 : ℝ) * iv ^ 2 * c * s ^ 2 * C ^ 4 + (2 : ℝ) * iv ^ 2 * c * s ^ 2 * C ^ 2 * S ^ 2 + (1 : ℝ) * iv ^ 2 * c * s ^ 2 * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * c * C ^ 4 + (1 : ℝ) * iv ^ 2 * c * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 2 * c * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * s ^ 4 * C ^ 4 + (1 : ℝ) * iv ^ 2 * s ^ 4 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 2 * s ^ 4 * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * C ^ 4 + (1 : ℝ) * iv ^ 2 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 2 * S ^ 4 + (-1 : ℝ) * c ^ 3 * C ^ 3 * qy + (-1 : ℝ) * c ^ 3 * C ^ 3 * n2 + (1 : ℝ) * c ^ 3 * C ^ 2 * S * qx + (1 : ℝ) * c ^ 3 * C ^ 2 * S * n1 + (-1 : ℝ) * c ^ 3 * C * S ^ 2 * qy + (-1 : ℝ) * c ^ 3 * C * S ^ 2 * n2 + (1 : ℝ) * c ^ 3 * S ^ 3 * qx + (1 : ℝ) * c ^ 3 * S ^ 3 * n1 + (1 : ℝ) * c ^ 2 * s * C ^ 3 * qx + (1 : ℝ) * c ^ 2 * s * C ^ 3 * n1 + (1 : ℝ) * c ^ 2 * s * C ^ 2 * S * qy + (1 : ℝ) * c ^ 2 * s * C ^ 2 * S * n2 + (1 : ℝ) * c ^ 2 * s * C * S ^ 2 * qx + (1 : ℝ) * c ^ 2 * s * C * S ^ 2 * n1 + (1 : ℝ) * c ^ 2 * s * S ^ 3 * qy + (1 : ℝ) * c ^ 2 * s * S ^ 3 * n2 + (-1 : ℝ) * c ^ 2 * C ^ 3 * qy + (-1 : ℝ) * c ^ 2 * C ^ 3 * n2 + (1 : ℝ) * c ^ 2 * C ^ 2 * S * qx + (1 : ℝ) * c ^ 2 * C ^ 2 * S * n1 + (-1 : ℝ) * c ^ 2 * C * S ^ 2 * qy + (-1 : ℝ) * c ^ 2 * C * S ^ 2 * n2 + (1 : ℝ) * c ^ 2 * S ^ 3 * qx + (1 : ℝ) * c ^ 2 * S ^ 3 * n1 + (-1 : ℝ) * c * s ^ 2 * C ^ 3 * qy + (-1 : ℝ) * c * s ^ 2 * C ^ 3 * n2 + (1 : ℝ) * c * s ^ 2 * C ^ 2 * S * qx + (1 : ℝ) * c * s ^ 2 * C ^ 2 * S * n1 + (-1 : ℝ) * c * s ^ 2 * C * S ^ 2 * qy + (-1 : ℝ) * c * s ^ 2 * C * S ^ 2 * n2 + (1 : ℝ) * c * s ^ 2 * S ^ 3 * qx + (1 : ℝ) * c * s ^ 2 * S ^ 3 * n1 + (1 : ℝ) * c * s * C ^ 3 * qx + (1 : ℝ) * c * s * C ^ 3 * n1 + (1 : ℝ) * c * s * C ^ 2 * S * qy + (1 : ℝ) * c * s * C ^ 2 * S * n2 + (1 : ℝ) * c * s * C * S ^ 2 * qx + (1 : ℝ) * c * s * C * S ^ 2 * n1 + (1 : ℝ) * c * s * S ^ 3 * qy + (1 : ℝ) * c * s * S ^ 3 * n2 + (-1 : ℝ) * c * C ^ 3 * qy + (-1 : ℝ) * c * C ^ 3 * n2 + (1 : ℝ) * c * C ^ 2 * S * qx + (1 : ℝ) * c * C ^ 2 * S * n1 + (-1 : ℝ) * c * C * S ^ 2 * qy + (-1 : ℝ) * c * C * S ^ 2 * n2 + (1 : ℝ) * c * S ^ 3 * qx + (1 : ℝ) * c * S ^ 3 * n1 + (1 : ℝ) * s ^ 3 * C ^ 3 * qx + (1 : ℝ) * s ^ 3 * C ^ 3 * n1 + (1 : ℝ) * s ^ 3 * C ^ 2 * S * qy + (1 : ℝ) * s ^ 3 * C ^ 2 * S * n2 + (1 : ℝ) * s ^ 3 * C * S ^ 2 * qx + (1 : ℝ) * s ^ 3 * C * S ^ 2 * n1 + (1 : ℝ) * s ^ 3 * S ^ 3 * qy + (1 : ℝ) * s ^ 3 * S ^ 3 * n2 + (-1 : ℝ) * C ^ 3 * qy + (-1 : ℝ) * C ^ 3 * n2 + (1 : ℝ) * C ^ 2 * S * qx + (1 : ℝ) * C ^ 2 * S * n1 + (-1 : ℝ) * C * S ^ 2 * qy + (-1 : ℝ) * C * S ^ 2 * n2 + (1 : ℝ) * S ^ 3 * qx + (1 : ℝ) * S ^ 3 * n1) * hk + ((1 / 2 : ℝ) * iv ^ 3 * c ^ 4 * s * C ^ 4 + (1 : ℝ) * iv ^ 3 * c ^ 4 * s * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 3 * c ^ 4 * s * S ^ 4 + (-1 : ℝ) * iv ^ 3 * c ^ 3 * s * C ^ 4 + (-2 : ℝ) * iv ^ 3 * c ^ 3 * s * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 3 * c ^ 3 * s * S ^ 4 + (1 / 2 : ℝ) * iv ^ 3 * c ^ 2 * s ^ 3 * C ^ 4 + (1 : ℝ) * iv ^ 3 * c ^ 2 * s ^ 3 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 3 * c ^ 2 * s ^ 3 * S ^ 4 + (-1 : ℝ) * iv ^ 3 * c ^ 2 * s * C ^ 4 + (-2 : ℝ) * iv ^ 3 * c ^ 2 * s * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 3 * c ^ 2 * s * S ^ 4 + (-1 : ℝ) * iv ^ 3 * c * s ^ 3 * C ^ 4 + (-2 : ℝ) * iv ^ 3 * c * s ^ 3 * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 3 * c * s ^ 3 * S ^ 4 + (1 : ℝ) * iv ^ 3 * c * s * C ^ 4 + (2 : ℝ) * iv ^ 3 * c * s * C ^ 2 * S ^ 2 + (1 : ℝ) * iv ^ 3 * c * s * S ^ 4 + (1 / 2 : ℝ) * iv ^ 3 * s ^ 3 * C ^ 4 + (1 : ℝ) * iv ^ 3 * s ^ 3 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 3 * s ^ 3 * S ^ 4 + (1 / 2 : ℝ) * iv ^ 3 * s * C ^ 4 + (1 : ℝ) * iv ^ 3 * s * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 3 * s * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * c ^ 4 * C ^ 4 + (1 : ℝ) * iv ^ 2 * c ^ 4 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 2 * c ^ 4 * S ^ 4 + (-1 : ℝ) * iv ^ 2 * c ^ 3 * C ^ 4 + (-2 : ℝ) * iv ^ 2 * c ^ 3 * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 2 * c ^ 3 * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 2 * C ^ 4 + (1 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 2 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 2 * S ^ 4 + (-1 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 4 + (-2 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 2 * c ^ 2 * S ^ 4 + (-1 : ℝ) * iv ^ 2 * c * s ^ 2 * C ^ 4 + (-2 : ℝ) * iv ^ 2 * c * s ^ 2 * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 2 * c * s ^ 2 * S ^ 4 + (1 : ℝ) * iv ^ 2 * c * C ^ 4 + (2 : ℝ) * iv ^ 2 * c * C ^ 2 * S ^ 2 + (1 : ℝ) * iv ^ 2 * c * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * s ^ 2 * C ^ 4 + (1 : ℝ) * iv ^ 2 * s ^ 2 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 2 * s ^ 2 * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * C ^ 4 + (1 : ℝ) * iv ^ 2 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 2 * S ^ 4 + (-1 : ℝ) * iv * c ^ 3 * C ^ 3 * qx + (-1 : ℝ) * iv * c ^ 3 * C ^ 3 * n1 + (-1 : ℝ) * iv * c ^ 3 * C ^ 2 * S * qy + (-1 : ℝ) * iv * c ^ 3 * C ^ 2 * S * n2 + (-1 : ℝ) * iv * c ^ 3 * C * S ^ 2 * qx + (-1 : ℝ) * iv * c ^ 3 * C * S ^ 2 * n1 + (-1 : ℝ) * iv * c ^ 3 * S ^ 3 * qy + (-1 : ℝ) * iv * c ^ 3 * S ^ 3 * n2 + (-1 : ℝ) * iv * c * s ^ 2 * C ^ 3 * qx + (-1 : ℝ) * iv * c * s ^ 2 * C ^ 3 * n1 + (-1 : ℝ) * iv * c * s ^ 2 * C ^ 2 * S * qy + (-1 : ℝ) * iv * c * s ^ 2 * C ^ 2 * S * n2 + (-1 : ℝ) * iv * c * s ^ 2 * C * S ^ 2 * qx + (-1 : ℝ) * iv * c * s ^ 2 * C * S ^ 2 * n1 + (-1 : ℝ) * iv * c * s ^ 2 * S ^ 3 * qy + (-1 : ℝ) * iv * c * s ^ 2 * S ^ 3 * n2 + (-1 : ℝ) * iv * c * s * C ^ 3 * qy + (-1 : ℝ) * iv * c * s * C ^ 3 * n2 + (1 : ℝ) * iv * c * s * C ^ 2 * S * qx + (1 : ℝ) * iv * c * s * C ^ 2 * S * n1 + (-1 : ℝ) * iv * c * s * C * S ^ 2 * qy + (-1 : ℝ) * iv * c * s * C * S ^ 2 * n2 + (1 : ℝ) * iv * c * s * S ^ 3 * qx + (1 : ℝ) * iv * c * s * S ^ 3 * n1 + (1 : ℝ) * iv * c * C ^ 3 * qx + (1 : ℝ) * iv * c * C ^ 3 * n1 + (1 : ℝ) * iv * c * C ^ 2 * S * qy + (1 : ℝ) * iv * c * C ^ 2 * S * n2 + (1 : ℝ) * iv * c * C * S ^ 2 * qx + (1 : ℝ) * iv * c * C * S ^ 2 * n1 + (1 : ℝ) * iv * c * S ^ 3 * qy + (1 : ℝ) * iv * c * S ^ 3 * n2 + (1 : ℝ) * iv * s ^ 2 * C ^ 3 * qx + (1 : ℝ) * iv * s ^ 2 * C ^ 3 * n1 + (1 : ℝ) * iv * s ^ 2 * C ^ 2 * S * qy + (1 : ℝ) * iv * s ^ 2 * C ^ 2 * S * n2 + (1 : ℝ) * iv * s ^ 2 * C * S ^ 2 * qx + (1 : ℝ) * iv * s ^ 2 * C * S ^ 2 * n1 + (1 : ℝ) * iv * s ^ 2 * S ^ 3 * qy + (1 : ℝ) * iv * s ^ 2 * S ^ 3 * n2 + (1 : ℝ) * iv * s * C ^ 4 + (-1 : ℝ) * iv * s * C ^ 3 * qy + (-1 : ℝ) * iv * s * C ^ 3 * n2 + (2 : ℝ) * iv * s * C ^ 2 * S ^ 2 + (1 : ℝ) * iv * s * C ^ 2 * S * qx + (1 : ℝ) * iv * s * C ^ 2 * S * n1 + (-1 : ℝ) * iv * s * C * S ^ 2 * qy + (-1 : ℝ) * iv * s * C * S ^ 2 * n2 + (1 : ℝ) * iv * s * S ^ 4 + (1 : ℝ) * iv * s * S ^ 3 * qx + (1 : ℝ) * iv * s * S ^ 3 * n1 + (-1 : ℝ) * c ^ 3 * s * C * S * rC ^ 2 + (1 : ℝ) * c ^ 3 * S ^ 2 * rC + (-1 : ℝ) * c ^ 2 * s ^ 2 * C ^ 2 * rC ^ 2 + (1 : ℝ) * c ^ 2 * s ^ 2 * S ^ 2 * rC ^ 2 + (-2 : ℝ) * c ^ 2 * s * C * S * rA * rC + (3 : ℝ) * c ^ 2 * s * C * S * rC + (-1 : ℝ) * c ^ 2 * C ^ 3 * rC * n2 + (1 : ℝ) * c ^ 2 * C ^ 2 * S * rC * n1 + (-1 : ℝ) * c ^ 2 * C * S ^ 2 * rC * n2 + (1 : ℝ) * c ^ 2 * S ^ 3 * rC * n1 + (2 : ℝ) * c ^ 2 * S ^ 2 * rA + (-1 : ℝ) * c ^ 2 * S ^ 2 + (1 : ℝ) * c ^ 2 * S * qx * rC + (1 : ℝ) * c * s ^ 3 * C * S * rC ^ 2 + (-2 : ℝ) * c * s ^ 2 * C ^ 2 * rA * rC + (2 : ℝ) * c * s ^ 2 * C ^ 2 * rC + (2 : ℝ) * c * s ^ 2 * S ^ 2 * rA * rC + (-1 : ℝ) * c * s ^ 2 * S ^ 2 * rC + (1 : ℝ) * c * s * C ^ 3 * rC * n1 + (1 : ℝ) * c * s * C ^ 2 * S * rC * n2 + (1 : ℝ) * c * s * C * S ^ 2 * rC * n1 + (1 : ℝ) * c * s * C * S * rA ^ 2 + (4 : ℝ) * c * s * C * S * rA + (-2 : ℝ) * c * s * C * S + (1 : ℝ) * c * s * C * qx * rC + (1 : ℝ) * c * s * S ^ 3 * rC * n2 + (-1 : ℝ) * c * C ^ 3 * qy + (-2 : ℝ) * c * C ^ 3 * rA * n2 + (1 : ℝ) * c * C ^ 2 * S * qx + (3 : ℝ) * c * C ^ 2 * S * rA * n1 + (-1 : ℝ) * c * C * S ^ 2 * qy + (-2 : ℝ) * c * C * S ^ 2 * rA * n2 + (-1 : ℝ) * c * C * rA * n2 + (1 : ℝ) * c * S ^ 3 * qx + (3 : ℝ) * c * S ^ 3 * rA * n1 + (1 : ℝ) * c * S ^ 2 * rA + (3 : ℝ) * c * S * qx * rA + (-1 : ℝ) * c * S * qx + (2 : ℝ) * s ^ 3 * C * S * rA * rC + (-1 : ℝ) * s ^ 3 * C * S * rC + (2 : ℝ) * s ^ 2 * C ^ 2 * rA + (-1 : ℝ) * s ^ 2 * C ^ 2 + (1 : ℝ) * s * C ^ 3 * qx + (2 : ℝ) * s * C ^ 3 * rA * n1 + (1 : ℝ) * s * C ^ 2 * S * qy + (1 : ℝ) * s * C ^ 2 * S * rA * n2 + (1 : ℝ) * s * C * S ^ 2 * qx + (2 : ℝ) * s * C * S ^ 2 * rA * n1 + (2 : ℝ) * s * C * S * rA * rC + (-1 : ℝ) * s * C * S * rA + (2 : ℝ) * s * C * qx * rA + (-1 : ℝ) * s * C * qx + (1 : ℝ) * s * S ^ 3 * qy + (1 : ℝ) * s * S ^ 3 * rA * n2 + (1 : ℝ) * s * S * rA * n2 + (1 : ℝ) * C ^ 4 + (-1 : ℝ) * C ^ 3 * qy + (-1 : ℝ) * C ^ 3 * n2 + (2 : ℝ) * C ^ 2 * S ^ 2 + (1 : ℝ) * C ^ 2 * S * qx + (2 : ℝ) * C ^ 2 * S * rC * n1 + (-1 : ℝ) * C * S ^ 2 * qy + (-1 : ℝ) * C * S ^ 2 * n2 + (-2 : ℝ) * C * rC * n2 + (1 : ℝ) * C * n2 + (1 : ℝ) * S ^ 4 + (1 : ℝ) * S ^ 3 * qx + (2 : ℝ) * S ^ 3 * rC * n1 + (2 : ℝ) * S ^ 2 * rC + (-1 : ℝ) * S ^ 2 + (2 : ℝ) * S * qx * rC + (-1 : ℝ) * S * qx) * hiv + ((1 / 2 : ℝ) * iv ^ 4 * c ^ 4 * C ^ 4 + (1 : ℝ) * iv ^ 4 * c ^ 4 * C ^ 2 * S ^ 2 + (1 / 2 : ℝ) * iv ^ 4 * c ^ 4 * S ^ 4 + (-1 / 2 : ℝ) * iv ^ 4 * C ^ 4 + (-1 : ℝ) * iv ^ 4 * C ^ 2 * S ^ 2 + (-1 / 2 : ℝ) * iv ^ 4 * S ^ 4 + (1 / 2 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 4 + (1 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 3 * qy + (1 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 3 * n2 + (1 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 2 * S * qx + (-1 : ℝ) * iv ^ 2 * c ^ 2 * C ^ 2 * S * n1 + (1 : ℝ) * iv ^ 2 * c ^ 2 * C * S ^ 2 * qy + (1 : ℝ) * iv ^ 2 * c ^ 2 * C * S ^ 2 * n2 + (1 / 2 : ℝ) * iv ^ 2 * c ^ 2 * S ^ 4 + (-1 : ℝ) * iv ^ 2 * c ^ 2 * S ^ 3 * qx + (-1 : ℝ) * iv ^ 2 * c ^ 2 * S ^ 3 * n1 + (-1 : ℝ) * iv ^ 2 * c * C ^ 4 + (-2 : ℝ) * iv ^ 2 * c * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 2 * c * S ^ 4 + (-1 / 2 : ℝ) * iv ^ 2 * C ^ 4 + (1 : ℝ) * iv ^ 2 * C ^ 3 * qy + (1 : ℝ) * iv ^ 2 * C ^ 3 * n2 + (-1 : ℝ) * iv ^ 2 * C ^ 2 * S ^ 2 + (-1 : ℝ) * iv ^ 2 * C ^ 2 * S * qx + (-1 : ℝ) * iv ^ 2 * C ^ 2 * S * n1 + (1 : ℝ) * iv ^ 2 * C * S ^ 2 * qy + (1 : ℝ) * iv ^ 2 * C * S ^ 2 * n2 + (-1 / 2 : ℝ) * iv ^ 2 * S ^ 4 + (-1 : ℝ) * iv ^ 2 * S ^ 3 * qx + (-1 : ℝ) * iv ^ 2 * S ^ 3 * n1 + (-1 : ℝ) * iv * c * C ^ 3 * qx + (-1 : ℝ) * iv * c * C ^ 3 * n1 + (-1 : ℝ) * iv * c * C ^ 2 * S * qy + (-1 : ℝ) * iv * c * C ^ 2 * S * rC * n2 + (-1 : ℝ) * iv * c * C ^ 2 * S * n2 + (-1 : ℝ) * iv * c * C * S ^ 2 * qx + (-1 : ℝ) * iv * c * C * S ^ 2 * n1 + (-1 : ℝ) * iv * c * S ^ 3 * qy + (-1 : ℝ) * iv * c * S ^ 3 * rC * n2 + (-1 : ℝ) * iv * c * S ^ 3 * n2 + (-1 : ℝ) * iv * C ^ 2 * S * rA * n2 + (1 : ℝ) * iv * C ^ 2 * S * n2 + (-1 : ℝ) * iv * S ^ 3 * rA * n2 + (1 : ℝ) * iv * S ^ 3 * n2 + (-1 : ℝ) * iv * S * rA * n2 + (-1 : ℝ) * c * s * C * S * rC ^ 2 + (-1 : ℝ) * c * C ^ 2 * S * qx * rA + (-1 : ℝ) * c * C ^ 2 * S * rA * n1 + (-1 : ℝ) * c * S ^ 3 * qx * rA + (-1 : ℝ) * c * S ^ 3 * rA * n1 + (1 : ℝ) * c * S ^ 2 * rC + (-1 / 2 : ℝ) * s ^ 2 * C ^ 2 * rC ^ 2 + (1 / 2 : ℝ) * s ^ 2 * S ^ 2 * rC ^ 2 + (-1 : ℝ) * s * C ^ 3 * qx * rA + (-1 : ℝ) * s * C ^ 3 * rA * n1 + (-1 : ℝ) * s * C * S ^ 2 * qx * rA + (-1 : ℝ) * s * C * S ^ 2 * rA * n1 + (1 : ℝ) * s * C * S * rC + (-1 : ℝ) * C ^ 2 * S * qx * rC + (1 : ℝ) * C ^ 2 * S * rC * n2d + (1 : ℝ) * C ^ 2 * qx * n2d + (1 : ℝ) * C ^ 2 * n1 * n2d + (-1 / 2 : ℝ) * C ^ 2 + (-1 : ℝ) * S ^ 3 * qx * rC + (1 : ℝ) * S ^ 3 * rC * n2d + (1 : ℝ) * S ^ 2 * qx * n2d + (1 : ℝ) * S ^ 2 * n1 * n2d + (-1 / 2 : ℝ) * S ^ 2 + (1 : ℝ) * S * qx * rC) * hsc + ((1 : ℝ) * iv * c * S * rC * n2 + (-1 : ℝ) * iv * c * S * n2 + (-1 : ℝ) * iv * S * rA * n2 + (1 : ℝ) * iv * S * n2 + (-1 : ℝ) * c * C * qy + (-1 : ℝ) * c * C * rA * n2 + (-2 : ℝ) * c * S * qx * rA + (1 : ℝ) * c * S * qx + (1 : ℝ) * c * S * rA * n1 + (1 : ℝ) * c * S * rA * n2d + (-1 / 2 : ℝ) * s ^ 2 * C ^ 2 * rA ^ 2 + (-1 / 2 : ℝ) * s ^ 2 * C ^ 2 * rC ^ 2 + (-1 / 2 : ℝ) * s ^ 2 * S ^ 2 * rA ^ 2 + (-1 / 2 : ℝ) * s ^ 2 * S ^ 2 * rC ^ 2 + (-2 : ℝ) * s * C * qx * rA + (1 : ℝ) * s * C * qx + (1 : ℝ) * s * C * rA * n1 + (1 : ℝ) * s * C * rA * n2d + (1 : ℝ) * s * S * qy + (1 : ℝ) * s * S * rA * n2 + (1 : ℝ) * C ^ 2 + (-1 : ℝ) * C * qy + (-1 : ℝ) * C * n2 + (1 : ℝ) * S ^ 2 + (-2 : ℝ) * S * qx * rC + (1 : ℝ) * S * qx + (1 : ℝ) * S * rC * n1 + (1 : ℝ) * S * rC * n2d + (2 : ℝ) * qx * n2d + (2 : ℝ) * n1 * n2d) * hSC

/-- `B(t)` along the curve `y_T + η`. -/
def Bfun (θ : ℝ) (n1 n2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  Bpoly (sin θ) (cos θ) (1 + cos θ)⁻¹ (sin θ)⁻¹ (sin t) (cos t) (sin (θ + t)) (cos (θ + t)) (Teardrop.qx θ t) (Teardrop.qy θ t) (ρA θ t) (ρC θ t) (n1 t) (n2 t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hasDerivAt_Bfun {θ t n1d n2d : ℝ} (hs : sin θ ≠ 0) {n1 n2 : ℝ → ℝ}
    (hn1 : HasDerivAt n1 n1d t) (hn2 : HasDerivAt n2 n2d t) :
    HasDerivAt (Bfun θ n1 n2) (BdPoly (sin θ) (cos θ) (1 + cos θ)⁻¹ (sin θ)⁻¹ (sin t) (cos t) (sin (θ + t)) (cos (θ + t)) (Teardrop.qx θ t) (Teardrop.qy θ t) (ρA θ t) (ρC θ t) (n1 t) (n2 t) n1d n2d) t := by
  have hs0 := hasDerivAt_const t (sin θ)
  have hc0 := hasDerivAt_const t (cos θ)
  have hk0 := hasDerivAt_const t (1 + cos θ)⁻¹
  have hiv0 := hasDerivAt_const t (sin θ)⁻¹
  have hS : HasDerivAt (fun t => sin t) (cos t) t := hasDerivAt_sin t
  have hC : HasDerivAt (fun t => cos t) (-sin t) t := hasDerivAt_cos t
  have hS1 : HasDerivAt (fun t => sin (θ + t)) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have hC1 : HasDerivAt (fun t => cos (θ + t)) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have hqx : HasDerivAt (fun t => Teardrop.qx θ t) _ t := Teardrop.hasDerivAt_qx θ t
  have hqy : HasDerivAt (fun t => Teardrop.qy θ t) _ t := Teardrop.hasDerivAt_qy θ t
  have hrA : HasDerivAt (fun t => ρA θ t) _ t := hasDerivAt_ρA hs t
  have hrC : HasDerivAt (fun t => ρC θ t) _ t := hasDerivAt_ρC hs t
  have H := ((((((((((((((((((((((((((((((((((((((((((((((hasDerivAt_const t (-1 / 2 : ℝ)).mul (hs0.pow 2)).mul hS).mul hC).mul (hrA.pow 2)).add (((((hasDerivAt_const t (-1 / 2 : ℝ)).mul (hs0.pow 2)).mul hS1).mul hC1).mul (hrC.pow 2))).add ((((hasDerivAt_const t (-1 : ℝ)).mul hs0).mul (hS.pow 2)).mul hrA)).add (((((hasDerivAt_const t (-1 : ℝ)).mul hs0).mul hS).mul hqx).mul hrA)).add ((((hasDerivAt_const t (1 : ℝ)).mul hs0).mul (hS1.pow 2)).mul hrC)).add (((((hasDerivAt_const t (1 : ℝ)).mul hs0).mul hS1).mul hqx).mul hrC)).add (((((hasDerivAt_const t (-1 : ℝ)).mul (hS.pow 2)).mul hS1).mul hrA).mul hn2)).add (((((hasDerivAt_const t (1 : ℝ)).mul (hS.pow 2)).mul hC1).mul hrA).mul hn1)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS.pow 2)).mul hqx).mul hqy)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS.pow 2)).mul hqx).mul hn2)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS.pow 2)).mul hqy).mul hn1)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS.pow 2)).mul hn1).mul hn2)).add ((((((hasDerivAt_const t (-1 : ℝ)).mul hS).mul hC).mul hS1).mul hrA).mul hn1)).add ((((((hasDerivAt_const t (-1 : ℝ)).mul hS).mul hC).mul hC1).mul hrA).mul hn2)).add ((((hasDerivAt_const t (-1 / 2 : ℝ)).mul hS).mul hC).mul (hqx.pow 2))).add (((((hasDerivAt_const t (-1 : ℝ)).mul hS).mul hC).mul hqx).mul hn1)).add ((((hasDerivAt_const t (1 / 2 : ℝ)).mul hS).mul hC).mul (hqy.pow 2))).add (((((hasDerivAt_const t (1 : ℝ)).mul hS).mul hC).mul hqy).mul hn2)).add ((((hasDerivAt_const t (-1 / 2 : ℝ)).mul hS).mul hC).mul (hn1.pow 2))).add ((((hasDerivAt_const t (1 / 2 : ℝ)).mul hS).mul hC).mul (hn2.pow 2))).add (((hasDerivAt_const t (1 / 2 : ℝ)).mul hS).mul hC)).add (((((hasDerivAt_const t (-1 : ℝ)).mul hS).mul (hS1.pow 2)).mul hrC).mul hn2)).add ((((((hasDerivAt_const t (-1 : ℝ)).mul hS).mul hS1).mul hC1).mul hrC).mul hn1)).add (((hasDerivAt_const t (-1 : ℝ)).mul hS).mul hqy)).add ((((hasDerivAt_const t (1 : ℝ)).mul hS).mul hrC).mul hn2)).add (((((hasDerivAt_const t (1 : ℝ)).mul hC).mul (hS1.pow 2)).mul hrC).mul hn1)).add ((((((hasDerivAt_const t (-1 : ℝ)).mul hC).mul hS1).mul hC1).mul hrC).mul hn2)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS1.pow 2)).mul hqx).mul hqy)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS1.pow 2)).mul hqx).mul hn2)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS1.pow 2)).mul hqy).mul hn1)).add ((((hasDerivAt_const t (-1 : ℝ)).mul (hS1.pow 2)).mul hn1).mul hn2)).add ((((hasDerivAt_const t (-1 / 2 : ℝ)).mul hS1).mul hC1).mul (hqx.pow 2))).add (((((hasDerivAt_const t (-1 : ℝ)).mul hS1).mul hC1).mul hqx).mul hn1)).add ((((hasDerivAt_const t (1 / 2 : ℝ)).mul hS1).mul hC1).mul (hqy.pow 2))).add (((((hasDerivAt_const t (1 : ℝ)).mul hS1).mul hC1).mul hqy).mul hn2)).add ((((hasDerivAt_const t (-1 / 2 : ℝ)).mul hS1).mul hC1).mul (hn1.pow 2))).add ((((hasDerivAt_const t (1 / 2 : ℝ)).mul hS1).mul hC1).mul (hn2.pow 2))).add (((hasDerivAt_const t (1 / 2 : ℝ)).mul hS1).mul hC1)).add (((hasDerivAt_const t (-1 : ℝ)).mul hS1).mul hqy)).add ((((hasDerivAt_const t (1 : ℝ)).mul hS1).mul hrA).mul hn2)).add (((hasDerivAt_const t (3 : ℝ)).mul hqx).mul hn2)).add (((hasDerivAt_const t (3 / 2 : ℝ)).mul hn1).mul hn2))
  refine H.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [BdPoly]
  ring

set_option maxRecDepth 100000 in
theorem lipI_Bfun {θ L : ℝ} {n1 n2 : ℝ → ℝ} (l1 : LipI L n1) (l2 : LipI L n2) :
    LipI L (Bfun θ n1 n2) := by
  have ls0 := LipI.const L (sin θ)
  have lc0 := LipI.const L (cos θ)
  have lk0 := LipI.const L (1 + cos θ)⁻¹
  have liv0 := LipI.const L (sin θ)⁻¹
  have lS : LipI L fun t => sin t := LipI.of_contDiff (by fun_prop)
  have lC : LipI L fun t => cos t := LipI.of_contDiff (by fun_prop)
  have lS1 : LipI L fun t => sin (θ + t) := LipI.of_contDiff (by fun_prop)
  have lC1 : LipI L fun t => cos (θ + t) := LipI.of_contDiff (by fun_prop)
  have lqx : LipI L fun t => Teardrop.qx θ t := lipI_qx θ
  have lqy : LipI L fun t => Teardrop.qy θ t := lipI_qy θ
  have lrA : LipI L fun t => ρA θ t := lipI_ρA θ
  have lrC : LipI L fun t => ρC θ t := lipI_ρC θ
  exact (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.add (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 / 2 : ℝ)) (lipI_pow ls0 2)) lS) lC) (lipI_pow lrA 2)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 / 2 : ℝ)) (lipI_pow ls0 2)) lS1) lC1) (lipI_pow lrC 2))) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) ls0) (lipI_pow lS 2)) lrA)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) ls0) lS) lqx) lrA)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) ls0) (lipI_pow lS1 2)) lrC)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) ls0) lS1) lqx) lrC)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS 2)) lS1) lrA) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) (lipI_pow lS 2)) lC1) lrA) l1)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS 2)) lqx) lqy)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS 2)) lqx) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS 2)) lqy) l1)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS 2)) l1) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS) lC) lS1) lrA) l1)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS) lC) lC1) lrA) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 / 2 : ℝ)) lS) lC) (lipI_pow lqx 2))) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS) lC) lqx) l1)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 / 2 : ℝ)) lS) lC) (lipI_pow lqy 2))) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) lS) lC) lqy) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 / 2 : ℝ)) lS) lC) (lipI_pow l1 2))) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 / 2 : ℝ)) lS) lC) (lipI_pow l2 2))) (LipI.mul (LipI.mul (LipI.const _ (1 / 2 : ℝ)) lS) lC)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS) (lipI_pow lS1 2)) lrC) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS) lS1) lC1) lrC) l1)) (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS) lqy)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) lS) lrC) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) lC) (lipI_pow lS1 2)) lrC) l1)) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lC) lS1) lC1) lrC) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS1 2)) lqx) lqy)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS1 2)) lqx) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS1 2)) lqy) l1)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) (lipI_pow lS1 2)) l1) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 / 2 : ℝ)) lS1) lC1) (lipI_pow lqx 2))) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS1) lC1) lqx) l1)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 / 2 : ℝ)) lS1) lC1) (lipI_pow lqy 2))) (LipI.mul (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) lS1) lC1) lqy) l2)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (-1 / 2 : ℝ)) lS1) lC1) (lipI_pow l1 2))) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 / 2 : ℝ)) lS1) lC1) (lipI_pow l2 2))) (LipI.mul (LipI.mul (LipI.const _ (1 / 2 : ℝ)) lS1) lC1)) (LipI.mul (LipI.mul (LipI.const _ (-1 : ℝ)) lS1) lqy)) (LipI.mul (LipI.mul (LipI.mul (LipI.const _ (1 : ℝ)) lS1) lrA) l2)) (LipI.mul (LipI.mul (LipI.const _ (3 : ℝ)) lqx) l2)) (LipI.mul (LipI.mul (LipI.const _ (3 / 2 : ℝ)) l1) l2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The endpoint identity: `B(γ) − B(0) + G_V − s λ²/(4|c|) = 0` (multiplied by `c`). -/
theorem boundary {k iv ic c s Sz Cz S1z C1z qxz qyz rAz rCz n1z n2z Sg Cg S1g C1g qxg qyg rAgg rCg n1g n2g
    a0 bg q0x rAg rA0 x0 x1 : ℝ}
    (h0 : Sz = 0)
    (h1 : Cz = 1)
    (h2 : S1z = s)
    (h3 : C1z = c)
    (h4 : qxz = q0x)
    (h5 : qyz = 1 / 2)
    (h6 : rAz = rA0)
    (h7 : rCz = rAg)
    (h8 : n1z = x0)
    (h9 : n2z = 0)
    (h10 : Sg = s)
    (h11 : Cg = -c)
    (h12 : S1g = 0)
    (h13 : C1g = -1)
    (h14 : qxg = q0x)
    (h15 : qyg = -(1 / 2))
    (h16 : rAgg = rAg)
    (h17 : rCg = rA0)
    (h18 : n1g = x1)
    (h19 : n2g = 0)
    (h20 : a0 = s * (q0x + k * s + x0) - c * (1 / 2 - k * (c + 1)))
    (h21 : bg = s * (q0x + k * s + x1) + c * (-(1 / 2) + k * (1 + c)))
    (h22 : q0x = -(2 - c) * iv / 2)
    (h23 : rAg = (1 - 2 * c) * iv ^ 2 / 2)
    (h24 : k = (1 - c) * iv ^ 2)
    (h25 : ic * c = 1)
    (h26 : iv * s = 1)
    (h27 : c ^ 2 + s ^ 2 = 1) :
    c * (Bpoly s c k iv Sg Cg S1g C1g qxg qyg rAgg rCg n1g n2g - Bpoly s c k iv Sz Cz S1z C1z qxz qyz rAz rCz n1z n2z +
      (-(c * (a0 + bg) ^ 2) * iv / 4 + s * (a0 - bg) ^ 2 * ic / 4) + -(s * ic / 4) * (x1 - x0) ^ 2) = 0 := by
  unfold Bpoly
  linear_combination ((1 : ℝ) * Sz * S1z * rAz * n2z * c + (-1 : ℝ) * Sz * C1z * rAz * n1z * c + (1 : ℝ) * Sz * qxz * qyz * c + (1 : ℝ) * Sz * qxz * n2z * c + (1 : ℝ) * Sz * qyz * n1z * c + (1 : ℝ) * Sz * rAz * c * s + (1 : ℝ) * Sz * n1z * n2z * c + (1 : ℝ) * Cz * S1z * rAz * n1z * c + (1 : ℝ) * Cz * C1z * rAz * n2z * c + (1 / 2 : ℝ) * Cz * qxz ^ 2 * c + (1 : ℝ) * Cz * qxz * n1z * c + (-1 / 2 : ℝ) * Cz * qyz ^ 2 * c + (-1 : ℝ) * Cz * qyz * n2z * c + (1 / 2 : ℝ) * Cz * rAz ^ 2 * c * s ^ 2 + (1 / 2 : ℝ) * Cz * n1z ^ 2 * c + (-1 / 2 : ℝ) * Cz * n2z ^ 2 * c + (-1 / 2 : ℝ) * Cz * c + (1 : ℝ) * S1z ^ 2 * rCz * n2z * c + (1 : ℝ) * S1z * C1z * rCz * n1z * c + (1 : ℝ) * qxz * rAz * c * s + (1 : ℝ) * qyz * c + (-1 : ℝ) * rCz * n2z * c) * h0 + ((-1 : ℝ) * S1z ^ 2 * rCz * n1z * c + (1 : ℝ) * S1z * C1z * rCz * n2z * c) * h1 + ((1 : ℝ) * S1z * qxz * qyz * c + (1 : ℝ) * S1z * qxz * n2z * c + (1 : ℝ) * S1z * qyz * n1z * c + (-1 : ℝ) * S1z * rCz * n1z * c + (-1 : ℝ) * S1z * rCz * c * s + (1 : ℝ) * S1z * n1z * n2z * c + (1 / 2 : ℝ) * C1z * qxz ^ 2 * c + (1 : ℝ) * C1z * qxz * n1z * c + (-1 / 2 : ℝ) * C1z * qyz ^ 2 * c + (-1 : ℝ) * C1z * qyz * n2z * c + (1 / 2 : ℝ) * C1z * rCz ^ 2 * c * s ^ 2 + (1 : ℝ) * C1z * rCz * n2z * c + (1 / 2 : ℝ) * C1z * n1z ^ 2 * c + (-1 / 2 : ℝ) * C1z * n2z ^ 2 * c + (-1 / 2 : ℝ) * C1z * c + (1 : ℝ) * qxz * qyz * c * s + (-1 : ℝ) * qxz * rCz * c * s + (1 : ℝ) * qxz * n2z * c * s + (1 : ℝ) * qyz * n1z * c * s + (1 : ℝ) * qyz * c + (-1 : ℝ) * rAz * n2z * c + (-1 : ℝ) * rCz * n1z * c * s + (-1 : ℝ) * rCz * c * s ^ 2 + (1 : ℝ) * n1z * n2z * c * s) * h2 + ((1 / 2 : ℝ) * qxz ^ 2 * c * s + (1 : ℝ) * qxz * n1z * c * s + (-1 / 2 : ℝ) * qyz ^ 2 * c * s + (-1 : ℝ) * qyz * n2z * c * s + (1 / 2 : ℝ) * rCz ^ 2 * c * s ^ 3 + (1 : ℝ) * rCz * n2z * c * s + (1 / 2 : ℝ) * n1z ^ 2 * c * s + (-1 / 2 : ℝ) * n2z ^ 2 * c * s + (-1 / 2 : ℝ) * c * s) * h3 + ((1 / 2 : ℝ) * qxz * c ^ 2 * s + (1 : ℝ) * qyz * c * s ^ 2 + (-1 : ℝ) * rCz * c * s ^ 2 + (1 : ℝ) * n1z * c ^ 2 * s + (1 : ℝ) * n2z * c * s ^ 2 + (-3 : ℝ) * n2z * c + (1 / 2 : ℝ) * q0x * c ^ 2 * s) * h4 + ((-1 / 2 : ℝ) * qyz * c ^ 2 * s + (1 : ℝ) * n1z * c * s ^ 2 + (-1 : ℝ) * n2z * c ^ 2 * s + (1 : ℝ) * q0x * c * s ^ 2 + (-1 / 4 : ℝ) * c ^ 2 * s + (1 : ℝ) * c * s) * h5 + ((-1 : ℝ) * n2z * c * s) * h6 + ((1 / 2 : ℝ) * rCz * c ^ 2 * s ^ 3 + (-1 : ℝ) * n1z * c * s ^ 2 + (1 : ℝ) * n2z * c ^ 2 * s + (-1 : ℝ) * q0x * c * s ^ 2 + (1 / 2 : ℝ) * rAg * c ^ 2 * s ^ 3 + (-1 : ℝ) * c * s ^ 3) * h7 + ((1 / 2 : ℝ) * n1z * c ^ 2 * s + (1 : ℝ) * n2z * c * s ^ 2 + (-3 / 2 : ℝ) * n2z * c + (1 : ℝ) * q0x * c ^ 2 * s + (-1 : ℝ) * rAg * c * s ^ 2 + (1 / 2 : ℝ) * c ^ 2 * s * x0 + (1 / 2 : ℝ) * c * s ^ 2) * h8 + ((-1 / 2 : ℝ) * n2z * c ^ 2 * s + (1 : ℝ) * q0x * c * s ^ 2 + (-3 : ℝ) * q0x * c + (1 : ℝ) * rAg * c ^ 2 * s + (-1 / 2 : ℝ) * c ^ 2 * s + (1 : ℝ) * c * s ^ 2 * x0 + (-1 : ℝ) * c * s * rA0 + (-3 / 2 : ℝ) * c * x0) * h9 + ((-1 : ℝ) * Sg * S1g * rAgg * n2g * c + (1 : ℝ) * Sg * C1g * rAgg * n1g * c + (-1 : ℝ) * Sg * qxg * qyg * c + (-1 : ℝ) * Sg * qxg * n2g * c + (-1 : ℝ) * Sg * qyg * n1g * c + (-1 : ℝ) * Sg * rAgg * c * s + (-1 : ℝ) * Sg * n1g * n2g * c + (-1 : ℝ) * Cg * S1g * rAgg * n1g * c + (-1 : ℝ) * Cg * C1g * rAgg * n2g * c + (-1 / 2 : ℝ) * Cg * qxg ^ 2 * c + (-1 : ℝ) * Cg * qxg * n1g * c + (1 / 2 : ℝ) * Cg * qyg ^ 2 * c + (1 : ℝ) * Cg * qyg * n2g * c + (-1 / 2 : ℝ) * Cg * rAgg ^ 2 * c * s ^ 2 + (-1 / 2 : ℝ) * Cg * n1g ^ 2 * c + (1 / 2 : ℝ) * Cg * n2g ^ 2 * c + (1 / 2 : ℝ) * Cg * c + (-1 : ℝ) * S1g ^ 2 * rCg * n2g * c + (-1 : ℝ) * S1g * C1g * rCg * n1g * c + (-1 : ℝ) * S1g * rAgg * n2g * c * s + (1 : ℝ) * C1g * rAgg * n1g * c * s + (-1 : ℝ) * qxg * qyg * c * s + (-1 : ℝ) * qxg * rAgg * c * s + (-1 : ℝ) * qxg * n2g * c * s + (-1 : ℝ) * qyg * n1g * c * s + (-1 : ℝ) * qyg * c + (-1 : ℝ) * rAgg * c * s ^ 2 + (1 : ℝ) * rCg * n2g * c + (-1 : ℝ) * n1g * n2g * c * s) * h10 + ((1 : ℝ) * S1g ^ 2 * rCg * n1g * c + (-1 : ℝ) * S1g * C1g * rCg * n2g * c + (-1 : ℝ) * S1g * rAgg * n1g * c * s + (-1 : ℝ) * C1g * rAgg * n2g * c * s + (-1 / 2 : ℝ) * qxg ^ 2 * c * s + (-1 : ℝ) * qxg * n1g * c * s + (1 / 2 : ℝ) * qyg ^ 2 * c * s + (1 : ℝ) * qyg * n2g * c * s + (-1 / 2 : ℝ) * rAgg ^ 2 * c * s ^ 3 + (-1 / 2 : ℝ) * n1g ^ 2 * c * s + (1 / 2 : ℝ) * n2g ^ 2 * c * s + (1 / 2 : ℝ) * c * s) * h11 + ((-1 : ℝ) * S1g * qxg * qyg * c + (-1 : ℝ) * S1g * qxg * n2g * c + (-1 : ℝ) * S1g * qyg * n1g * c + (-1 : ℝ) * S1g * rCg * n1g * c ^ 2 + (-1 : ℝ) * S1g * rCg * n2g * c * s + (1 : ℝ) * S1g * rCg * c * s + (-1 : ℝ) * S1g * n1g * n2g * c + (-1 / 2 : ℝ) * C1g * qxg ^ 2 * c + (-1 : ℝ) * C1g * qxg * n1g * c + (1 / 2 : ℝ) * C1g * qyg ^ 2 * c + (1 : ℝ) * C1g * qyg * n2g * c + (-1 / 2 : ℝ) * C1g * rCg ^ 2 * c * s ^ 2 + (-1 : ℝ) * C1g * rCg * n1g * c * s + (1 : ℝ) * C1g * rCg * n2g * c ^ 2 + (-1 / 2 : ℝ) * C1g * n1g ^ 2 * c + (1 / 2 : ℝ) * C1g * n2g ^ 2 * c + (1 / 2 : ℝ) * C1g * c + (1 : ℝ) * qxg * rCg * c * s + (-1 : ℝ) * qyg * c + (1 : ℝ) * rAgg * n1g * c ^ 2 * s + (-1 : ℝ) * rAgg * n2g * c * s ^ 2 + (1 : ℝ) * rAgg * n2g * c) * h12 + ((1 : ℝ) * rAgg * n1g * c * s ^ 2 + (1 : ℝ) * rAgg * n2g * c ^ 2 * s) * h13 + ((1 / 2 : ℝ) * qxg * c ^ 2 * s + (-1 : ℝ) * qyg * c * s ^ 2 + (-1 : ℝ) * rAgg * c * s ^ 2 + (1 : ℝ) * n1g * c ^ 2 * s + (-1 : ℝ) * n2g * c * s ^ 2 + (3 : ℝ) * n2g * c + (1 / 2 : ℝ) * q0x * c ^ 2 * s) * h14 + ((-1 / 2 : ℝ) * qyg * c ^ 2 * s + (-1 : ℝ) * n1g * c * s ^ 2 + (-1 : ℝ) * n2g * c ^ 2 * s + (-1 : ℝ) * q0x * c * s ^ 2 + (1 / 4 : ℝ) * c ^ 2 * s + (-1 : ℝ) * c * s) * h15 + ((1 / 2 : ℝ) * rAgg * c ^ 2 * s ^ 3 + (-1 : ℝ) * n1g * c * s ^ 2 + (-1 : ℝ) * n2g * c ^ 2 * s + (-1 : ℝ) * q0x * c * s ^ 2 + (1 / 2 : ℝ) * rAg * c ^ 2 * s ^ 3 + (-1 : ℝ) * c * s ^ 3) * h16 + ((1 : ℝ) * n2g * c * s) * h17 + ((1 / 2 : ℝ) * n1g * c ^ 2 * s + (-1 : ℝ) * n2g * c * s ^ 2 + (3 / 2 : ℝ) * n2g * c + (1 : ℝ) * q0x * c ^ 2 * s + (-1 : ℝ) * rAg * c * s ^ 2 + (1 / 2 : ℝ) * c ^ 2 * s * x1 + (1 / 2 : ℝ) * c * s ^ 2) * h18 + ((-1 / 2 : ℝ) * n2g * c ^ 2 * s + (-1 : ℝ) * q0x * c * s ^ 2 + (3 : ℝ) * q0x * c + (-1 : ℝ) * rAg * c ^ 2 * s + (1 / 2 : ℝ) * c ^ 2 * s + (-1 : ℝ) * c * s ^ 2 * x1 + (1 : ℝ) * c * s * rA0 + (3 / 2 : ℝ) * c * x1) * h19 + ((1 / 4 : ℝ) * a0 * ic * c * s + (-1 / 4 : ℝ) * a0 * iv * c ^ 2 + (-1 / 2 : ℝ) * bg * ic * c * s + (-1 / 2 : ℝ) * bg * iv * c ^ 2 + (1 / 4 : ℝ) * q0x * ic * c * s ^ 2 + (-1 / 4 : ℝ) * q0x * iv * c ^ 2 * s + (1 / 4 : ℝ) * k * ic * c ^ 3 * s + (1 / 4 : ℝ) * k * ic * c ^ 2 * s + (1 / 4 : ℝ) * k * ic * c * s ^ 3 + (-1 / 4 : ℝ) * k * iv * c ^ 4 + (-1 / 4 : ℝ) * k * iv * c ^ 3 + (-1 / 4 : ℝ) * k * iv * c ^ 2 * s ^ 2 + (-1 / 8 : ℝ) * ic * c ^ 2 * s + (1 / 4 : ℝ) * ic * c * s ^ 2 * x0 + (1 / 8 : ℝ) * iv * c ^ 3 + (-1 / 4 : ℝ) * iv * c ^ 2 * s * x0) * h20 + ((1 / 4 : ℝ) * bg * ic * c * s + (-1 / 4 : ℝ) * bg * iv * c ^ 2 + (-1 / 4 : ℝ) * q0x * ic * c * s ^ 2 + (-3 / 4 : ℝ) * q0x * iv * c ^ 2 * s + (-1 / 4 : ℝ) * k * ic * c ^ 3 * s + (-1 / 4 : ℝ) * k * ic * c ^ 2 * s + (-1 / 4 : ℝ) * k * ic * c * s ^ 3 + (-3 / 4 : ℝ) * k * iv * c ^ 4 + (-3 / 4 : ℝ) * k * iv * c ^ 3 + (-3 / 4 : ℝ) * k * iv * c ^ 2 * s ^ 2 + (1 / 8 : ℝ) * ic * c ^ 2 * s + (-1 / 2 : ℝ) * ic * c * s ^ 2 * x0 + (1 / 4 : ℝ) * ic * c * s ^ 2 * x1 + (3 / 8 : ℝ) * iv * c ^ 3 + (-1 / 2 : ℝ) * iv * c ^ 2 * s * x0 + (-1 / 4 : ℝ) * iv * c ^ 2 * s * x1) * h21 + ((-1 : ℝ) * q0x * iv * c ^ 2 * s ^ 2 + (1 : ℝ) * q0x * c ^ 2 * s + (-2 : ℝ) * rAg * c * s ^ 2 + (-2 : ℝ) * k * iv * c ^ 4 * s + (-2 : ℝ) * k * iv * c ^ 3 * s + (-2 : ℝ) * k * iv * c ^ 2 * s ^ 3 + (-1 / 2 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 2 + (1 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 2 + (3 / 2 : ℝ) * iv * c ^ 3 * s + (-1 : ℝ) * iv * c ^ 2 * s ^ 2 * x0 + (-1 : ℝ) * iv * c ^ 2 * s ^ 2 * x1 + (-1 : ℝ) * iv * c ^ 2 * s + (1 : ℝ) * c ^ 2 * s * x0 + (1 : ℝ) * c ^ 2 * s * x1 + (1 : ℝ) * c * s ^ 2) * h22 + ((1 : ℝ) * rAg * c ^ 2 * s ^ 3 + (-1 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 3 + (1 / 2 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 3 + (-1 : ℝ) * iv * c ^ 2 * s ^ 2 + (2 : ℝ) * iv * c * s ^ 2 + (-2 : ℝ) * c * s ^ 3 + (-1 : ℝ) * c * s ^ 2 * x0 + (-1 : ℝ) * c * s ^ 2 * x1) * h23 + ((-1 : ℝ) * k * iv * c ^ 6 + (-2 : ℝ) * k * iv * c ^ 5 + (-2 : ℝ) * k * iv * c ^ 4 * s ^ 2 + (-1 : ℝ) * k * iv * c ^ 4 + (-2 : ℝ) * k * iv * c ^ 3 * s ^ 2 + (-1 : ℝ) * k * iv * c ^ 2 * s ^ 4 + (1 : ℝ) * iv ^ 3 * c ^ 7 + (1 : ℝ) * iv ^ 3 * c ^ 6 + (2 : ℝ) * iv ^ 3 * c ^ 5 * s ^ 2 + (-1 : ℝ) * iv ^ 3 * c ^ 5 + (-1 : ℝ) * iv ^ 3 * c ^ 4 + (1 : ℝ) * iv ^ 3 * c ^ 3 * s ^ 4 + (-2 : ℝ) * iv ^ 3 * c ^ 3 * s ^ 2 + (-1 : ℝ) * iv ^ 3 * c ^ 2 * s ^ 4 + (-1 : ℝ) * iv ^ 2 * c ^ 5 * s + (1 : ℝ) * iv ^ 2 * c ^ 4 * s + (-1 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 3 + (2 : ℝ) * iv ^ 2 * c ^ 3 * s + (2 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 3 + (1 : ℝ) * iv * c ^ 5 + (-1 : ℝ) * iv * c ^ 4 * s * x0 + (-1 : ℝ) * iv * c ^ 4 * s * x1 + (1 : ℝ) * iv * c ^ 4 + (1 : ℝ) * iv * c ^ 3 * s ^ 2 + (-1 : ℝ) * iv * c ^ 3 * s * x0 + (-1 : ℝ) * iv * c ^ 3 * s * x1 + (-1 : ℝ) * iv * c ^ 2 * s ^ 3 * x0 + (-1 : ℝ) * iv * c ^ 2 * s ^ 3 * x1) * h24 + ((1 / 4 : ℝ) * s ^ 3 * x0 ^ 2 + (-1 / 2 : ℝ) * s ^ 3 * x0 * x1 + (1 / 4 : ℝ) * s ^ 3 * x1 ^ 2 + (-1 / 4 : ℝ) * s * x0 ^ 2 + (1 / 2 : ℝ) * s * x0 * x1 + (-1 / 4 : ℝ) * s * x1 ^ 2) * h25 + ((-1 : ℝ) * iv ^ 4 * c ^ 6 * s + (2 : ℝ) * iv ^ 4 * c ^ 5 * s + (-1 : ℝ) * iv ^ 4 * c ^ 4 * s ^ 3 + (1 : ℝ) * iv ^ 4 * c ^ 4 * s + (2 : ℝ) * iv ^ 4 * c ^ 3 * s ^ 3 + (-2 : ℝ) * iv ^ 4 * c ^ 3 * s + (-1 : ℝ) * iv ^ 4 * c ^ 2 * s ^ 3 + (1 : ℝ) * iv ^ 3 * c ^ 4 * s ^ 2 + (-2 : ℝ) * iv ^ 3 * c ^ 3 * s ^ 2 + (5 / 4 : ℝ) * iv ^ 3 * c ^ 2 * s ^ 2 + (1 : ℝ) * iv ^ 2 * c ^ 5 * x0 + (1 : ℝ) * iv ^ 2 * c ^ 5 * x1 + (3 / 4 : ℝ) * iv ^ 2 * c ^ 4 * s + (1 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 2 * x0 + (1 : ℝ) * iv ^ 2 * c ^ 3 * s ^ 2 * x1 + (1 : ℝ) * iv ^ 2 * c ^ 3 * s + (-1 : ℝ) * iv ^ 2 * c ^ 3 * x0 + (-1 : ℝ) * iv ^ 2 * c ^ 3 * x1 + (-1 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 2 * x0 + (-1 : ℝ) * iv ^ 2 * c ^ 2 * s ^ 2 * x1 + (-9 / 4 : ℝ) * iv ^ 2 * c ^ 2 * s + (1 : ℝ) * iv ^ 2 * c * s + (3 / 2 : ℝ) * iv * c ^ 4 + (-1 / 2 : ℝ) * iv * c ^ 3 * s * x0 + (-1 / 2 : ℝ) * iv * c ^ 3 * s * x1 + (-1 : ℝ) * iv * c ^ 3 + (2 : ℝ) * iv * c ^ 2 * s ^ 2 + (1 : ℝ) * iv * c ^ 2 * s * x0 + (1 : ℝ) * iv * c ^ 2 * s * x1 + (-5 / 4 : ℝ) * iv * c ^ 2 + (-1 : ℝ) * iv * c * s ^ 2 + (-1 / 2 : ℝ) * iv * c * s * x0 + (-1 / 2 : ℝ) * iv * c * s * x1 + (1 : ℝ) * iv * c + (1 / 2 : ℝ) * c ^ 3 * x0 + (1 / 2 : ℝ) * c ^ 3 * x1 + (-1 / 4 : ℝ) * c ^ 2 * s * x0 ^ 2 + (-1 / 2 : ℝ) * c ^ 2 * s * x0 * x1 + (-1 / 4 : ℝ) * c ^ 2 * s * x1 ^ 2 + (5 / 4 : ℝ) * c ^ 2 * s + (-1 : ℝ) * c * s + (-1 / 2 : ℝ) * c * x0 + (-1 / 2 : ℝ) * c * x1) * h26 + ((-1 : ℝ) * iv ^ 5 * c ^ 6 + (1 : ℝ) * iv ^ 5 * c ^ 4 + (-1 : ℝ) * iv ^ 3 * c ^ 4 + (1 : ℝ) * iv ^ 2 * c ^ 3 * x0 + (1 : ℝ) * iv ^ 2 * c ^ 3 * x1 + (5 / 4 : ℝ) * iv * c ^ 2 + (-1 : ℝ) * iv * c + (1 / 2 : ℝ) * c * x0 + (1 / 2 : ℝ) * c * x1 + (1 / 4 : ℝ) * s * x0 ^ 2 + (-1 / 2 : ℝ) * s * x0 * x1 + (1 / 4 : ℝ) * s * x1 ^ 2) * h27
/-! ## The curve `y_K = y_T + η` -/

theorem hasDerivAt_sin_add (θ t : ℝ) : HasDerivAt (fun t => sin (θ + t)) (cos (θ + t)) t := by
  simpa using ((hasDerivAt_id t).const_add θ).sin

theorem hasDerivAt_cos_add (θ t : ℝ) : HasDerivAt (fun t => cos (θ + t)) (-sin (θ + t)) t := by
  simpa using ((hasDerivAt_id t).const_add θ).cos

theorem yK0_eq {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (K : Set ℝ²) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) :
    yII K θ t 0 = Teardrop.qx θ t + (1 + cos θ)⁻¹ * (sin (θ + t) + sin t) +
      FullTurn.etaK1 K θ t := by
  have hT : yII (capT θ) θ t 0 = Teardrop.qx θ t + (1 + cos θ)⁻¹ * (sin (θ + t) + sin t) := by
    rw [FullTurn.yII_eq, qII_capT (FullTurn.angle h0 h1) ht, Teardrop.q_eq]
    simp [wII]; ring
  rw [FullTurn.etaK1, hT]; ring

theorem yK1_eq {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (K : Set ℝ²) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) :
    yII K θ t 1 = Teardrop.qy θ t + (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t) +
      FullTurn.etaK2 K θ t := by
  have hT : yII (capT θ) θ t 1 = Teardrop.qy θ t + (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t) := by
    rw [FullTurn.yII_eq, qII_capT (FullTurn.angle h0 h1) ht, Teardrop.q_eq]
    simp [wII]; ring
  rw [FullTurn.etaK2, hT]; ring

theorem dataA_eq' {θ : ℝ} (hs : sin θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    dataA K θ t = sin (θ + t) * yII K θ t 0 - cos (θ + t) * yII K θ t 1 := by
  rw [← inner_yII_e1 hs K t, inner_eq]; simp; ring

theorem dataB_eq' {θ : ℝ} (hs : sin θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    dataB K t = sin t * yII K θ t 0 - cos t * yII K θ t 1 := by
  rw [← inner_yII_e2 hs K t, inner_eq]; simp; ring

theorem qII0_eq (K : Set ℝ²) (θ t : ℝ) :
    qII K θ t 0 = yII K θ t 0 - (1 + cos θ)⁻¹ * (sin (θ + t) + sin t) := by
  rw [qII]; simp [wII]; ring

theorem qII1_eq (K : Set ℝ²) (θ t : ℝ) :
    qII K θ t 1 = yII K θ t 1 - (1 + cos θ)⁻¹ * (-cos (θ + t) - cos t) := by
  rw [qII]; simp [wII]; ring

theorem hasDerivAt_yK0 {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (K : Set ℝ²) {t n1d : ℝ}
    (ht : t ∈ Ioo 0 (π - θ)) (hn1 : HasDerivAt (FullTurn.etaK1 K θ) n1d t) :
    HasDerivAt (fun t => yII K θ t 0)
      (-(ρA θ t * cos (θ + t)) - ρC θ t * cos t + (1 + cos θ)⁻¹ * (cos (θ + t) + cos t) + n1d) t := by
  have hf := ((Teardrop.hasDerivAt_qx θ t).add
    (((hasDerivAt_sin_add θ t).add (hasDerivAt_sin t)).const_mul (1 + cos θ)⁻¹)).add hn1
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact yK0_eq h0 h1 K (Ioo_subset_Icc_self hs)

theorem hasDerivAt_yK1 {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (K : Set ℝ²) {t n2d : ℝ}
    (ht : t ∈ Ioo 0 (π - θ)) (hn2 : HasDerivAt (FullTurn.etaK2 K θ) n2d t) :
    HasDerivAt (fun t => yII K θ t 1)
      (-(ρA θ t * sin (θ + t)) - ρC θ t * sin t + (1 + cos θ)⁻¹ * (sin (θ + t) + sin t) + n2d) t := by
  have hf := ((Teardrop.hasDerivAt_qy θ t).add
    ((((hasDerivAt_cos_add θ t).neg).sub (hasDerivAt_cos t)).const_mul (1 + cos θ)⁻¹)).add hn2
  refine (hf.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact yK1_eq h0 h1 K (Ioo_subset_Icc_self hs)

theorem xdy_eq {θ : ℝ} (h : Teardrop.Angle θ) (t : ℝ) :
    Teardrop.xdy θ t = (sin (θ + t) - sin θ * ρC θ t * cos (θ + t)) * ρA θ t * sin (θ + t) +
      (sin t + sin θ * ρA θ t * cos t) * ρC θ t * sin t := by
  have e1 := h.Ax_sub_qx t
  have e2 := h.Cx_sub_qx t
  rw [Teardrop.R1x] at e1
  rw [Teardrop.R2x] at e2
  rw [Teardrop.xdy]
  linear_combination (ρA θ t * sin (θ + t)) * e1 + (ρC θ t * sin t) * e2

/-- Linearity of the integral for six bounded measurable integrands. -/
theorem integral_six {L : ℝ} (hL : 0 ≤ L) {F1 F2 F3 F4 F5 F6 : ℝ → ℝ} (b1 : BM L F1)
    (b2 : BM L F2) (b3 : BM L F3) (b4 : BM L F4) (b5 : BM L F5) (b6 : BM L F6) :
    ∫ t in (0 : ℝ)..L, ((1 / 2) * F1 t + (1 / 2) * F2 t + F3 t - F4 t - (3 / 2) * F5 t +
      (1 / 2) * F6 t) =
      (1 / 2) * (∫ t in (0 : ℝ)..L, F1 t) + (1 / 2) * (∫ t in (0 : ℝ)..L, F2 t) +
        (∫ t in (0 : ℝ)..L, F3 t) - (∫ t in (0 : ℝ)..L, F4 t) -
        (3 / 2) * (∫ t in (0 : ℝ)..L, F5 t) + (1 / 2) * (∫ t in (0 : ℝ)..L, F6 t) := by
  have c1 := b1.const_mul (1 / 2)
  have c2 := b2.const_mul (1 / 2)
  have c5 := b5.const_mul (3 / 2)
  have c6 := b6.const_mul (1 / 2)
  rw [intervalIntegral.integral_add (BM.ii hL ((((c1.add c2).add b3).sub b4).sub c5)) (BM.ii hL c6),
    intervalIntegral.integral_sub (BM.ii hL (((c1.add c2).add b3).sub b4)) (BM.ii hL c5),
    intervalIntegral.integral_sub (BM.ii hL ((c1.add c2).add b3)) (BM.ii hL b4),
    intervalIntegral.integral_add (BM.ii hL (c1.add c2)) (BM.ii hL b3),
    intervalIntegral.integral_add (BM.ii hL c1) (BM.ii hL c2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-! ## The identity -/

set_option maxHeartbeats 1000000 in
/-- **The identity of Theorem 17.8.1**: `Q_II(K) = T(θ) + Ψ(y_K − y_{K_T})` for every cap of full
height. -/
theorem qIIIdentity : FullTurn.QIIIdentity := by
  intro θ h0 h1 K hK hFH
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
  set n1 := FullTurn.etaK1 K θ with hn1def
  set n2 := FullTurn.etaK2 K θ with hn2def
  have l1 : LipI (π - θ) n1 := FullTurn.lipI_etaK1 h0 h1 hK hFH
  have l2 : LipI (π - θ) n2 := FullTurn.lipI_etaK2 h0 h1 hK hFH
  have ly0 := FullTurn.lipI_yII h0 h1 hK hFH 0
  have ly1 := FullTurn.lipI_yII h0 h1 hK hFH 1
  have lA : LipI (π - θ) (dataA K θ) := by
    rw [show dataA K θ = _ from funext (dataA_eq' hs' K)]
    exact LipI.sub (LipI.mul (LipI.of_contDiff (by fun_prop)) ly0)
      (LipI.mul (LipI.of_contDiff (by fun_prop)) ly1)
  have lB : LipI (π - θ) (dataB K) := by
    rw [show dataB K = _ from funext (dataB_eq' hs' K)]
    exact LipI.sub (LipI.mul (LipI.of_contDiff (by fun_prop)) ly0)
      (LipI.mul (LipI.of_contDiff (by fun_prop)) ly1)
  have lq0 : LipI (π - θ) fun t => qII K θ t 0 := by
    obtain ⟨L, hL⟩ := Crossings.lip_q0 h0 h1 hK hFH; exact ⟨L, hL⟩
  have lq1 : LipI (π - θ) fun t => qII K θ t 1 := by
    obtain ⟨L, hL⟩ := Crossings.lip_q1 h0 h1 hK hFH; exact ⟨L, hL⟩
  -- the six integrands
  have b1 : BM (π - θ) fun t => dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2 :=
    ((BM.of_lip lA).pow 2).sub ((BM.deriv lA).pow 2)
  have b2 : BM (π - θ) fun t => dataB K t ^ 2 - deriv (dataB K) t ^ 2 :=
    ((BM.of_lip lB).pow 2).sub ((BM.deriv lB).pow 2)
  have b3 : BM (π - θ) fun t => qII K θ t 0 * deriv (fun t => qII K θ t 1) t :=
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
      ((1 / 2) * (dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2) +
        (1 / 2) * (dataB K t ^ 2 - deriv (dataB K) t ^ 2) +
        qII K θ t 0 * deriv (fun t => qII K θ t 1) t - Teardrop.xdy θ t -
        (3 / 2) * (n1 t * deriv n2 t - n2 t * deriv n1 t) +
        (1 / 2) * ((deriv n1 t * sin (θ + t) - deriv n2 t * cos (θ + t)) ^ 2 +
          (deriv n1 t * sin t - deriv n2 t * cos t) ^ 2)) =
      Bfun θ n1 n2 (π - θ) - Bfun θ n1 n2 0 := by
    refine Concavity.ftc hγ (lipI_Bfun l1 l2) ?_
    filter_upwards [l1.ae_diff hγ, l2.ae_diff hγ] with t d1 d2 ht
    have hn1 := (d1 ht).hasDerivAt
    have hn2 := (d2 ht).hasDerivAt
    have hti := Ioo_subset_Icc_self ht
    refine (hasDerivAt_Bfun hs' hn1 hn2).congr_deriv ?_
    have hY0 := hasDerivAt_yK0 h0 h1 K ht hn1
    have hY1 := hasDerivAt_yK1 h0 h1 K ht hn2
    have e0 := yK0_eq h0 h1 K hti
    have e1 := yK1_eq h0 h1 K hti
    have hA := ((hasDerivAt_sin_add θ t).mul hY0).sub ((hasDerivAt_cos_add θ t).mul hY1)
    have hB := ((hasDerivAt_sin t).mul hY0).sub ((hasDerivAt_cos t).mul hY1)
    have hQ1 : HasDerivAt (fun t => qII K θ t 1)
        (-(ρA θ t * sin (θ + t)) - ρC θ t * sin t + deriv n2 t) t := by
      have hf := (Teardrop.hasDerivAt_qy θ t).add hn2
      refine (hf.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [qII1_eq, yK1_eq h0 h1 K (Ioo_subset_Icc_self hs)]
      simp only [Pi.add_apply]; ring
    refine (core (s := sin θ) (c := cos θ) (iv := (sin θ)⁻¹) (k := (1 + cos θ)⁻¹)
      (S := sin t) (C := cos t) (S1 := sin (θ + t)) (C1 := cos (θ + t)) (qx := Teardrop.qx θ t)
      (qy := Teardrop.qy θ t) (rA := ρA θ t) (rC := ρC θ t) (n1 := n1 t) (n2 := n2 t)
      (n1d := deriv n1 t) (n2d := deriv n2 t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (sin_add θ t) (cos_add θ t)
      ?_ (inv_mul_cancel₀ hs') (cos_sq_add_sin_sq θ) (cos_sq_add_sin_sq t)).symm
    · rw [dataA_eq' hs' K, e0, e1]
    · rw [show dataA K θ = _ from funext (dataA_eq' hs' K)]
      refine hA.deriv.trans ?_
      rw [e0, e1]; ring
    · rw [dataB_eq' hs' K, e0, e1]
    · rw [show dataB K = _ from funext (dataB_eq' hs' K)]
      refine hB.deriv.trans ?_
      rw [e0, e1]; ring
    · rw [qII0_eq, e0]; ring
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
    (n1g := n1 (π - θ)) (n2g := n2 (π - θ)) (a0 := dataA K θ 0) (bg := dataB K (π - θ))
    (q0x := Teardrop.q0x θ) (rAg := ρC θ 0) (rA0 := ρA θ 0) (x0 := n1 0) (x1 := n1 (π - θ))
    sin_zero cos_zero (by simp) (by simp) (Teardrop.qx_zero θ) (Teardrop.qy_zero θ) rfl rfl rfl
    (FullTurn.etaK2_zero h0 h1 hK hFH) (sin_pi_sub θ) (cos_pi_sub θ)
    (by rw [show θ + (π - θ) = π by ring, sin_pi]) (by rw [show θ + (π - θ) = π by ring, cos_pi])
    h.qx_end (by rw [h.qy_end]; ring) (by simp [ρC]) (by simp [ρC]) rfl
    (FullTurn.etaK2_gamma h0 h1 hK hFH) ?_ ?_ (by rw [Teardrop.q0x]; ring) ?_ ?_
    (inv_mul_cancel₀ hc') (inv_mul_cancel₀ hs') (cos_sq_add_sin_sq θ)
  rotate_left
  · have i0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, hγ⟩
    rw [dataA_eq' hs' K, yK0_eq h0 h1 K i0, yK1_eq h0 h1 K i0, FullTurn.etaK2_zero h0 h1 hK hFH,
      Teardrop.qx_zero, Teardrop.qy_zero]
    simp only [add_zero, sin_zero, cos_zero]
    ring
  · have iγ : π - θ ∈ Icc 0 (π - θ) := ⟨hγ, le_rfl⟩
    rw [dataB_eq' hs' K, yK0_eq h0 h1 K iγ, yK1_eq h0 h1 K iγ,
      FullTurn.etaK2_gamma h0 h1 hK hFH, h.qx_end, h.qy_end, show θ + (π - θ) = π by ring,
      sin_pi, cos_pi, sin_pi_sub, cos_pi_sub]
    ring
  · have e := h.R1y_zero
    rw [Teardrop.R1y, add_zero] at e
    field_simp
    nlinarith [e]
  · exact hkk
  -- assembly
  have hX := (mul_eq_zero.1 hb).resolve_left hc'
  have hQ : QII K θ = (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h) +
      ∫ t in (0 : ℝ)..(π - θ), qII K θ t 0 * deriv (fun t => qII K θ t 1) t := rfl
  have hxK := SupportII.integral_xK h0 h1 hK hFH
  have hT := h.integral_xdy
  have hgap : SupportII.gapV θ (dataA K θ 0) (dataB K (π - θ)) =
      -(cos θ * (dataA K θ 0 + dataB K (π - θ)) ^ 2) * (sin θ)⁻¹ / 4 +
        sin θ * (dataA K θ 0 - dataB K (π - θ)) ^ 2 * (cos θ)⁻¹ / 4 := by
    rw [SupportII.gapV]; ring
  have htip : sin θ / (4 * |cos θ|) = sin θ * (cos θ)⁻¹ / 4 * (-1) := by
    rw [abs_of_neg hc]; ring
  have e0 : Bfun θ n1 n2 0 = Bpoly (sin θ) (cos θ) (1 + cos θ)⁻¹ (sin θ)⁻¹ (sin 0) (cos 0)
      (sin (θ + 0)) (cos (θ + 0)) (Teardrop.qx θ 0) (Teardrop.qy θ 0) (ρA θ 0) (ρC θ 0) (n1 0)
      (n2 0) := rfl
  have eγ : Bfun θ n1 n2 (π - θ) = Bpoly (sin θ) (cos θ) (1 + cos θ)⁻¹ (sin θ)⁻¹ (sin (π - θ))
      (cos (π - θ)) (sin (θ + (π - θ))) (cos (θ + (π - θ))) (Teardrop.qx θ (π - θ))
      (Teardrop.qy θ (π - θ)) (ρA θ (π - θ)) (ρC θ (π - θ)) (n1 (π - θ)) (n2 (π - θ)) := rfl
  have hBB := hE
  rw [hlin, e0, eγ] at hBB
  rw [Concavity.Psi, hQ, hxK, ← hT, htip, hgap]
  linear_combination hX + hBB

/-- **Theorem 17.8.1** (the sharp bound at full height): for `π/2 < θ < π` and every cap `K` of
full height, `Q_II(K) ≤ T(θ)`, with equality only for horizontal translates of the teardrop cap
`K_T`. -/
theorem thm1781 : Thm1781 := FullTurn.thm1781_of qIIIdentity

end Identity

end AngledSofa.Obtuse
