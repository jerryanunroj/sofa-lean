import SofaProof.Paper.Ch18AttainRadii
import SofaProof.Paper.Ch17_P1761

/-!
# Proposition 18.5.1(b)–(d): closure, contact relations and the stationary data

**Proposition 18.5.1** (The stationary data). Let `θ ∈ (π/2, π)` and `0 < ε < γ`.
(b) (Closure.) `A(κ) = P⁺ − ℓ_ε v` and `q(κ) = P⁻ + ℓ_ε v`. So the four segments `[q(0), P⁺]`,
`[A(κ), P⁺]`, `[P⁻, C(0)]` and `[q(κ), P⁻]` (the slide) have the same length `ℓ_ε`.
(c) (Contact relations.) `e₁ · (A − q) = 1`, `v₁ · (A − q) = −s ϱ_C`, `e₂ · (C − q) = 1`,
`v₂ · (C − q) = s ϱ_A` on `[0, κ]`.
(d) `d* = (a*, b*)` with `a* = e₁ · A`, `b* = e₂ · C` belongs to `H₁^κ`. Its contact points are
`A` and `C`, with `ρ₁ = ϱ_A`, `ρ₂ = ϱ_C`; its tip is `V = C(κ) = A(0)`; its inner corner is `q`;
and `F = −s ϱ_C`, `G = −s ϱ_A`.

The curves are those of (18.3), defined here as printed, by integrals
(`curveC`, `curveA`, `curveQ`):
`C(t) = P⁻ + (ℓ_ε, 0) + ∫₀ᵗ ϱ_C v₂`, `A(t) = C(κ) + ∫₀ᵗ ϱ_A v₁`,
`q(t) = P⁺ − (ℓ_ε, 0) − ∫₀ᵗ (ϱ_A v₁ + ϱ_C v₂)`, with `P⁺ = (0, ½)`, `P⁻ = (−tan(ε/2), −½)`,
`v = (−cos ε, sin ε)` and `κ = γ − ε`. The radii are `PartialQ.rhoAK`, `rhoCK`, the length
`ℓ_ε` is `PartialQ.ellII` (Section 18.5). The repository's `Attain` files work with the closed
forms `A = q + R₁`, `C = q + R₂` (`Attain.Ax`, …) and the closed-form corner `PartialQ.qsx`,
`qsy`. Here `curveA_eq`, `curveC_eq`, `curveQ_eq` prove that the printed integral curves are
these closed forms; then:

* `prop1851b`: (b), closure, and the four segment lengths are `ℓ_ε`.
* `prop1851c`: (c), the four contact relations, at every time.
* `prop1851d`: (d). `a*`, `b*` (`aS`, `bS`) are `C²` (on all of `ℝ`) with `a*(κ) = ½ cos ε`,
  `b*(0) = ½`, so `d* ∈ H₁^κ`; the contacts built from the data are `A` and `C`
  (`Tip.AH`, `Tip.CH`); `a* + a*'' = ϱ_A`, `b* + b*'' = ϱ_C`; the tip, the unique point of
  `{e₁(0) · z = a*(0)} ∩ {e₂(κ) · z = b*(κ)}`, is `C(κ) = A(0)`; the inner corner
  `y − w` of the data is `q`; and `F = f − τ = −s ϱ_C`, `G = g − τ = −s ϱ_A` (with
  `f = e₁ · y′`, `g = −e₂ · y′`, `τ = s/(1 + c)`, `F = f − τ`, `G = g − τ` as in Section 17.3).

Part (e) (`DQ_κ(d*)[L] = 0`) is not formalized here.
-/

noncomputable section

namespace AngledSofa.Obtuse.P1851

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PartialQ
open AngledSofa.Obtuse.Attain AngledSofa.Obtuse.P1761 AngledSofa.Obtuse.Lem1751
open scoped RealInnerProductSpace

variable {θ ε : ℝ}

/-- `P⁺ = (0, ½)`. -/
def Pplus : ℝ² := !₂[0, 1 / 2]

/-- `P⁻ = (−tan(ε/2), −½)`. -/
def Pminus (ε : ℝ) : ℝ² := !₂[-tan (ε / 2), -(1 / 2)]

/-- `v = (−cos ε, sin ε)`. -/
def vE (ε : ℝ) : ℝ² := !₂[-cos ε, sin ε]

/-- `C(t) = P⁻ + (ℓ_ε, 0) + ∫₀ᵗ ϱ_C v₂` (18.3). -/
def curveC (θ ε t : ℝ) : ℝ² :=
  Pminus ε + !₂[ellII θ ε, 0] + ∫ x in (0 : ℝ)..t, rhoCK θ ε x • v2 x

/-- `A(t) = C(κ) + ∫₀ᵗ ϱ_A v₁` (18.3). -/
def curveA (θ ε t : ℝ) : ℝ² := curveC θ ε (kap θ ε) + ∫ x in (0 : ℝ)..t, rhoAK θ ε x • v1 θ x

/-- `q(t) = P⁺ − (ℓ_ε, 0) − ∫₀ᵗ (ϱ_A v₁ + ϱ_C v₂)` (18.3). -/
def curveQ (θ ε t : ℝ) : ℝ² :=
  Pplus - !₂[ellII θ ε, 0] - ∫ x in (0 : ℝ)..t, (rhoAK θ ε x • v1 θ x + rhoCK θ ε x • v2 x)

/-- The closed forms as vectors. -/
def vecA (θ ε t : ℝ) : ℝ² := !₂[Ax θ ε t, Ay θ ε t]
def vecC (θ ε t : ℝ) : ℝ² := !₂[Cx θ ε t, Cy θ ε t]
def vecQ (θ ε t : ℝ) : ℝ² := !₂[qsx θ ε t, qsy θ ε t]

/-- A path `!₂[x(t), y(t)]` has the derivative `!₂[x′, y′]`. -/
theorem hasDerivAt_vec2 {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (fun s => (!₂[x s, y s] : ℝ²)) (!₂[x', y']) t := by
  have := (hx.smul_const (!₂[1, 0] : ℝ²)).add (hy.smul_const (!₂[0, 1] : ℝ²))
  have hfun : (fun s => (!₂[x s, y s] : ℝ²)) =
      (fun s => x s • (!₂[1, 0] : ℝ²)) + fun s => y s • (!₂[0, 1] : ℝ²) := by
    funext s; ext i; fin_cases i <;> simp
  have hval : (!₂[x', y'] : ℝ²) = x' • (!₂[1, 0] : ℝ²) + y' • (!₂[0, 1] : ℝ²) := by
    ext i; fin_cases i <;> simp
  rw [hfun, hval]; exact this

theorem smul_v1_eq (r θ t : ℝ) : r • v1 θ t = !₂[r * cos (θ + t), r * sin (θ + t)] := by
  ext i; fin_cases i <;> simp [v1_zero', v1_one']

theorem smul_v2_eq (r t : ℝ) : r • v2 t = !₂[r * cos t, r * sin t] := by
  ext i; fin_cases i <;> simp [v2_zero', v2_one']

theorem continuous_v1' (θ : ℝ) : Continuous (v1 θ) := by unfold v1 u; fun_prop
theorem continuous_v2' : Continuous v2 := by unfold v2 u; fun_prop

theorem inner_vec (a b : ℝ) (z : ℝ²) : ⟪(!₂[a, b] : ℝ²), z⟫ = a * z 0 + b * z 1 := by
  rw [inner_eq]; simp

section Std

variable (h : Std θ ε)
include h

theorem hasDerivAt_vecA (t : ℝ) : HasDerivAt (vecA θ ε) (rhoAK θ ε t • v1 θ t) t := by
  rw [smul_v1_eq]; exact hasDerivAt_vec2 (h.hasDerivAt_Ax t) (h.hasDerivAt_Ay t)

theorem hasDerivAt_vecC (t : ℝ) : HasDerivAt (vecC θ ε) (rhoCK θ ε t • v2 t) t := by
  rw [smul_v2_eq]; exact hasDerivAt_vec2 (h.hasDerivAt_Cx t) (h.hasDerivAt_Cy t)

theorem hasDerivAt_vecQ (t : ℝ) :
    HasDerivAt (vecQ θ ε) (-(rhoAK θ ε t • v1 θ t + rhoCK θ ε t • v2 t)) t := by
  have e : -(rhoAK θ ε t • v1 θ t + rhoCK θ ε t • v2 t) =
      !₂[-(rhoAK θ ε t * cos (θ + t)) - rhoCK θ ε t * cos t,
        -(rhoAK θ ε t * sin (θ + t)) - rhoCK θ ε t * sin t] := by
    rw [smul_v1_eq, smul_v2_eq]; ext i; fin_cases i <;> simp <;> ring
  rw [e]
  exact hasDerivAt_vec2 (hasDerivAt_qsx ε h.angle t) (hasDerivAt_qsy ε h.angle t)

theorem integral_rhoA_v1 (t : ℝ) :
    ∫ x in (0 : ℝ)..t, rhoAK θ ε x • v1 θ x = vecA θ ε t - vecA θ ε 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_vecA h x)
    (((continuous_rhoAK ε).smul (continuous_v1' θ)).intervalIntegrable _ _)

theorem integral_rhoC_v2 (t : ℝ) :
    ∫ x in (0 : ℝ)..t, rhoCK θ ε x • v2 x = vecC θ ε t - vecC θ ε 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_vecC h x)
    (((continuous_rhoCK ε).smul continuous_v2').intervalIntegrable _ _)

theorem integral_q (t : ℝ) :
    ∫ x in (0 : ℝ)..t, (rhoAK θ ε x • v1 θ x + rhoCK θ ε x • v2 x) =
      vecQ θ ε 0 - vecQ θ ε t := by
  have hc : Continuous fun x => -(rhoAK θ ε x • v1 θ x + rhoCK θ ε x • v2 x) :=
    (((continuous_rhoAK ε).smul (continuous_v1' θ)).add
      ((continuous_rhoCK ε).smul continuous_v2')).neg
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_vecQ h x)
    (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at this
  rw [← neg_sub, ← this, neg_neg]

/-- The printed `C` of (18.3) is the closed form `q + R₂`. -/
theorem curveC_eq : curveC θ ε = vecC θ ε := by
  funext t
  rw [curveC, integral_rhoC_v2 h]
  have h0 : vecC θ ε 0 = Pminus ε + !₂[ellII θ ε, 0] := by
    ext i; fin_cases i
    · simp [vecC, Pminus, h.Cx_zero]
    · simp [vecC, Pminus, h.Cy_zero]
  rw [h0]; abel

/-- The printed `A` of (18.3) is the closed form `q + R₁`. -/
theorem curveA_eq : curveA θ ε = vecA θ ε := by
  funext t
  rw [curveA, integral_rhoA_v1 h, curveC_eq h]
  have h0 : vecC θ ε (kap θ ε) = vecA θ ε 0 := by
    ext i; fin_cases i
    · simp [vecC, vecA, h.Cx_kap]
    · simp [vecC, vecA, h.Cy_kap]
  rw [h0]; abel

/-- The printed `q` of (18.3) is the closed form `(qsx, qsy)`. -/
theorem curveQ_eq : curveQ θ ε = vecQ θ ε := by
  funext t
  rw [curveQ, integral_q h]
  have h0 : vecQ θ ε 0 = Pplus - !₂[ellII θ ε, 0] := by
    ext i; fin_cases i
    · simp [vecQ, Pplus, qsx_zero]
    · simp [vecQ, Pplus, qsy_zero]
  rw [h0]; abel

/-! ## (b) Closure -/

/-- **Proposition 18.5.1(b)** (closure): `A(κ) = P⁺ − ℓ_ε v`, `q(κ) = P⁻ + ℓ_ε v`, and the four
segments `[q(0), P⁺]`, `[A(κ), P⁺]`, `[P⁻, C(0)]`, `[q(κ), P⁻]` all have length `ℓ_ε`. -/
theorem prop1851b :
    curveA θ ε (kap θ ε) = Pplus - ellII θ ε • vE ε ∧
      curveQ θ ε (kap θ ε) = Pminus ε + ellII θ ε • vE ε ∧
      dist (curveQ θ ε 0) Pplus = ellII θ ε ∧ dist (curveA θ ε (kap θ ε)) Pplus = ellII θ ε ∧
      dist (Pminus ε) (curveC θ ε 0) = ellII θ ε ∧
      dist (curveQ θ ε (kap θ ε)) (Pminus ε) = ellII θ ε := by
  have hl := h.ell_pos
  have hA : curveA θ ε (kap θ ε) = Pplus - ellII θ ε • vE ε := by
    rw [curveA_eq h]
    ext i; fin_cases i
    · simp [vecA, Pplus, vE, h.Ax_kap]
    · simp [vecA, Pplus, vE, h.Ay_kap]
  have hQ : curveQ θ ε (kap θ ε) = Pminus ε + ellII θ ε • vE ε := by
    rw [curveQ_eq h]
    ext i; fin_cases i
    · simp [vecQ, Pminus, vE, h.qsx_kap]; ring
    · simp [vecQ, Pminus, vE, h.qsy_kap]
  have hv : ‖vE ε‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [vE, cos_sq_add_sin_sq]
  have hx : ‖(!₂[ellII θ ε, 0] : ℝ²)‖ = ellII θ ε := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq hl.le]
  refine ⟨hA, hQ, ?_, ?_, ?_, ?_⟩
  · rw [curveQ_eq h, dist_eq_norm]
    have : vecQ θ ε 0 - Pplus = -(!₂[ellII θ ε, 0] : ℝ²) := by
      ext i; fin_cases i <;> simp [vecQ, Pplus, qsx_zero, qsy_zero]
    rw [this, norm_neg, hx]
  · rw [hA, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hv, mul_one,
      Real.norm_of_nonneg hl.le]
  · rw [curveC_eq h, dist_eq_norm]
    have : Pminus ε - vecC θ ε 0 = -(!₂[ellII θ ε, 0] : ℝ²) := by
      ext i; fin_cases i
      · simp [vecC, Pminus, h.Cx_zero]
      · simp [vecC, Pminus, h.Cy_zero]
    rw [this, norm_neg, hx]
  · rw [hQ, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg hl.le]

/-! ## (c) Contact relations -/

/-- **Proposition 18.5.1(c)** (contact relations), at every time:
`e₁ · (A − q) = 1`, `v₁ · (A − q) = −s ϱ_C`, `e₂ · (C − q) = 1`, `v₂ · (C − q) = s ϱ_A`. -/
theorem prop1851c (t : ℝ) :
    ⟪curveA θ ε t - curveQ θ ε t, e1 θ t⟫ = 1 ∧
      ⟪curveA θ ε t - curveQ θ ε t, v1 θ t⟫ = -(sin θ * rhoCK θ ε t) ∧
      ⟪curveC θ ε t - curveQ θ ε t, e2 t⟫ = 1 ∧
      ⟪curveC θ ε t - curveQ θ ε t, v2 t⟫ = sin θ * rhoAK θ ε t := by
  rw [curveA_eq h, curveC_eq h, curveQ_eq h]
  have hA : vecA θ ε t - vecQ θ ε t = !₂[R1x θ ε t, R1y θ ε t] := by
    ext i; fin_cases i <;> simp [vecA, vecQ, Ax, Ay]
  have hC : vecC θ ε t - vecQ θ ε t = !₂[R2x θ ε t, R2y θ ε t] := by
    ext i; fin_cases i <;> simp [vecC, vecQ, Cx, Cy]
  rw [hA, hC, inner_vec, inner_vec, inner_vec, inner_vec, e1_zero, e1_one, v1_zero', v1_one',
    e2_zero, e2_one, v2_zero', v2_one']
  unfold R1x R1y R2x R2y
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination sin_sq_add_cos_sq (θ + t)
  · linear_combination (-(sin θ * rhoCK θ ε t)) * sin_sq_add_cos_sq (θ + t)
  · linear_combination sin_sq_add_cos_sq t
  · linear_combination (sin θ * rhoAK θ ε t) * sin_sq_add_cos_sq t

end Std

/-! ## (d) The stationary data -/

/-- `a*(t) = e₁(t) · A(t)`. -/
def aS (θ ε t : ℝ) : ℝ := ⟪curveA θ ε t, e1 θ t⟫

/-- `b*(t) = e₂(t) · C(t)`. -/
def bS (θ ε t : ℝ) : ℝ := ⟪curveC θ ε t, e2 t⟫

/-- `a*′ = v₁ · A`. -/
def aS1 (θ ε t : ℝ) : ℝ := Ax θ ε t * cos (θ + t) + Ay θ ε t * sin (θ + t)

/-- `b*′ = v₂ · C`. -/
def bS1 (θ ε t : ℝ) : ℝ := Cx θ ε t * cos t + Cy θ ε t * sin t

section Data

variable (h : Std θ ε)
include h

theorem aS_eq (t : ℝ) : aS θ ε t = Ax θ ε t * sin (θ + t) - Ay θ ε t * cos (θ + t) := by
  rw [aS, curveA_eq h, inner_eq, e1_zero, e1_one]; simp [vecA]; ring

theorem bS_eq (t : ℝ) : bS θ ε t = Cx θ ε t * sin t - Cy θ ε t * cos t := by
  rw [bS, curveC_eq h, inner_eq, e2_zero, e2_one]; simp [vecC]; ring

theorem hasDerivAt_aS (t : ℝ) : HasDerivAt (aS θ ε) (aS1 θ ε t) t := by
  rw [show aS θ ε = fun t => Ax θ ε t * sin (θ + t) - Ay θ ε t * cos (θ + t) from
    funext (aS_eq h)]
  exact (((h.hasDerivAt_Ax t).mul (hasDerivAt_sin_add' θ t)).sub
    ((h.hasDerivAt_Ay t).mul (hasDerivAt_cos_add' θ t))).congr_deriv (by rw [aS1]; ring)

theorem hasDerivAt_aS1 (t : ℝ) : HasDerivAt (aS1 θ ε) (rhoAK θ ε t - aS θ ε t) t := by
  exact (((h.hasDerivAt_Ax t).mul (hasDerivAt_cos_add' θ t)).add
    ((h.hasDerivAt_Ay t).mul (hasDerivAt_sin_add' θ t))).congr_deriv (by
      rw [aS_eq h]; linear_combination rhoAK θ ε t * sin_sq_add_cos_sq (θ + t))

theorem hasDerivAt_bS (t : ℝ) : HasDerivAt (bS θ ε) (bS1 θ ε t) t := by
  rw [show bS θ ε = fun t => Cx θ ε t * sin t - Cy θ ε t * cos t from funext (bS_eq h)]
  exact (((h.hasDerivAt_Cx t).mul (hasDerivAt_sin t)).sub
    ((h.hasDerivAt_Cy t).mul (hasDerivAt_cos t))).congr_deriv (by rw [bS1]; ring)

theorem hasDerivAt_bS1 (t : ℝ) : HasDerivAt (bS1 θ ε) (rhoCK θ ε t - bS θ ε t) t := by
  exact (((h.hasDerivAt_Cx t).mul (hasDerivAt_cos t)).add
    ((h.hasDerivAt_Cy t).mul (hasDerivAt_sin t))).congr_deriv (by
      rw [bS_eq h]; linear_combination rhoCK θ ε t * sin_sq_add_cos_sq t)

theorem deriv_aS : deriv (aS θ ε) = aS1 θ ε := funext fun t => (hasDerivAt_aS h t).deriv

theorem deriv_bS : deriv (bS θ ε) = bS1 θ ε := funext fun t => (hasDerivAt_bS h t).deriv

theorem deriv_deriv_aS : deriv (deriv (aS θ ε)) = fun t => rhoAK θ ε t - aS θ ε t := by
  rw [deriv_aS h]; exact funext fun t => (hasDerivAt_aS1 h t).deriv

theorem deriv_deriv_bS : deriv (deriv (bS θ ε)) = fun t => rhoCK θ ε t - bS θ ε t := by
  rw [deriv_bS h]; exact funext fun t => (hasDerivAt_bS1 h t).deriv

theorem contDiff_aS : ContDiff ℝ 2 (aS θ ε) := by
  have hc : Continuous (aS θ ε) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_aS h t).continuousAt
  have h1 : ContDiff ℝ 1 (aS1 θ ε) := contDiff_one_iff_deriv.2
    ⟨fun t => (hasDerivAt_aS1 h t).differentiableAt, by
      rw [show deriv (aS1 θ ε) = fun t => rhoAK θ ε t - aS θ ε t from
        funext fun t => (hasDerivAt_aS1 h t).deriv]
      exact (continuous_rhoAK ε).sub hc⟩
  have : ContDiff ℝ (1 + 1) (aS θ ε) := contDiff_succ_iff_deriv.2
    ⟨fun t => (hasDerivAt_aS h t).differentiableAt, by simp, by rwa [deriv_aS h]⟩
  rwa [one_add_one_eq_two] at this

theorem contDiff_bS : ContDiff ℝ 2 (bS θ ε) := by
  have hc : Continuous (bS θ ε) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_bS h t).continuousAt
  have h1 : ContDiff ℝ 1 (bS1 θ ε) := contDiff_one_iff_deriv.2
    ⟨fun t => (hasDerivAt_bS1 h t).differentiableAt, by
      rw [show deriv (bS1 θ ε) = fun t => rhoCK θ ε t - bS θ ε t from
        funext fun t => (hasDerivAt_bS1 h t).deriv]
      exact (continuous_rhoCK ε).sub hc⟩
  have : ContDiff ℝ (1 + 1) (bS θ ε) := contDiff_succ_iff_deriv.2
    ⟨fun t => (hasDerivAt_bS h t).differentiableAt, by simp, by rwa [deriv_bS h]⟩
  rwa [one_add_one_eq_two] at this

theorem AH_aS : Tip.AH θ (aS θ ε) = curveA θ ε := by
  funext t
  rw [Tip.AH, Tip.Av, deriv_aS h, curveA_eq h]
  ext i; fin_cases i
  · simp [e1_zero, v1_zero', aS_eq h, aS1, vecA]
    linear_combination Ax θ ε t * sin_sq_add_cos_sq (θ + t)
  · simp [e1_one, v1_one', aS_eq h, aS1, vecA]
    linear_combination Ay θ ε t * sin_sq_add_cos_sq (θ + t)

theorem CH_bS : Tip.CH (bS θ ε) = curveC θ ε := by
  funext t
  rw [Tip.CH, Tip.Cv, deriv_bS h, curveC_eq h]
  ext i; fin_cases i
  · simp [e2_zero, v2_zero', bS_eq h, bS1, vecC]
    linear_combination Cx θ ε t * sin_sq_add_cos_sq t
  · simp [e2_one, v2_one', bS_eq h, bS1, vecC]
    linear_combination Cy θ ε t * sin_sq_add_cos_sq t

theorem aS_eq_q (t : ℝ) : aS θ ε t = ⟪curveQ θ ε t, e1 θ t⟫ + 1 := by
  have := (prop1851c h t).1
  rw [inner_sub_left] at this
  rw [aS]; linarith

theorem bS_eq_q (t : ℝ) : bS θ ε t = ⟪curveQ θ ε t, e2 t⟫ + 1 := by
  have := (prop1851c h t).2.2.1
  rw [inner_sub_left] at this
  rw [bS]; linarith

/-- The outer corner of the data is `y = q + w`. -/
theorem yH_stat (t : ℝ) : Tip.yH θ (aS θ ε) (bS θ ε) t = curveQ θ ε t + wII θ t := by
  have hs := h.sin_pos.ne'
  have hc := (one_add_cos_pos (by linarith [pi_pos, h.h0]) h.h1).ne'
  refine eq_of_inner_e1_e2 hs (t := t) ?_ ?_
  · rw [Tip.yH, Tip.yv, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_v2_e1, inner_v1_e1, inner_add_left, inner_wII_e1 hc,
      ← aS_eq_q h]
    field_simp; ring
  · rw [Tip.yH, Tip.yv, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_v2_e2, inner_v1_e2, inner_add_left, inner_wII_e2 hc,
      ← bS_eq_q h]
    field_simp; ring

theorem hasDerivAt_yH_stat (t : ℝ) :
    HasDerivAt (Tip.yH θ (aS θ ε) (bS θ ε))
      (-(rhoAK θ ε t • v1 θ t + rhoCK θ ε t • v2 t) + (1 + cos θ)⁻¹ • (v1 θ t + v2 t)) t := by
  rw [show Tip.yH θ (aS θ ε) (bS θ ε) = fun t => curveQ θ ε t + wII θ t from
    funext (yH_stat h), curveQ_eq h]
  exact (hasDerivAt_vecQ h t).add (hasDerivAt_wII θ t)

theorem fH_stat (t : ℝ) :
    Tip.fH θ (aS θ ε) (bS θ ε) t - sin θ / (1 + cos θ) = -(sin θ * rhoCK θ ε t) := by
  rw [Tip.fH, (hasDerivAt_yH_stat h t).deriv, inner_add_left, inner_neg_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
    inner_v1_e1, inner_v2_e1]
  rw [div_eq_inv_mul]; ring

theorem gH_stat (t : ℝ) :
    Tip.gH θ (aS θ ε) (bS θ ε) t - sin θ / (1 + cos θ) = -(sin θ * rhoAK θ ε t) := by
  rw [Tip.gH, (hasDerivAt_yH_stat h t).deriv, inner_add_left, inner_neg_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
    inner_v1_e2, inner_v2_e2]
  rw [div_eq_inv_mul]; ring

/-- The tip: `A(0)` is the unique point of `{e₁(0) · z = a*(0)} ∩ {e₂(κ) · z = b*(κ)}`, and it
equals `C(κ)`. -/
theorem tip_stat (z : ℝ²) :
    (⟪z, e1 θ 0⟫ = aS θ ε 0 ∧ ⟪z, e2 (kap θ ε)⟫ = bS θ ε (kap θ ε)) ↔ z = curveA θ ε 0 := by
  have hCA : curveC θ ε (kap θ ε) = curveA θ ε 0 := by
    rw [curveA, intervalIntegral.integral_same, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [aS] at h1
    rw [bS, hCA] at h2
    have d1 : ⟪z - curveA θ ε 0, e1 θ 0⟫ = 0 := by rw [inner_sub_left, h1, sub_self]
    have d2 : ⟪z - curveA θ ε 0, e2 (kap θ ε)⟫ = 0 := by rw [inner_sub_left, h2, sub_self]
    rw [inner_e1, add_zero] at d1
    rw [inner_e2] at d2
    -- the two normals are independent: `sin(θ − κ) ≠ 0`
    have hdet : sin (θ - kap θ ε) ≠ 0 := by
      refine (sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
      · unfold kap; linarith [h.h0, h.hε0]
      · unfold kap; linarith [h.hε1, h.h1, h.h0]
    rw [sin_sub] at hdet
    set p := z - curveA θ ε 0
    have hp0 : p 0 = 0 := by
      have : p 0 * (sin θ * cos (kap θ ε) - cos θ * sin (kap θ ε)) = 0 := by
        linear_combination (cos (kap θ ε)) * d1 - (cos θ) * d2
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hdet
    have hp1 : p 1 = 0 := by
      have : p 1 * (sin θ * cos (kap θ ε) - cos θ * sin (kap θ ε)) = 0 := by
        linear_combination (sin (kap θ ε)) * d1 - (sin θ) * d2
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hdet
    have : p = 0 := by ext i; fin_cases i <;> simp [hp0, hp1]
    exact sub_eq_zero.1 this
  · rintro rfl
    exact ⟨rfl, by rw [bS, hCA]⟩

/-- **Proposition 18.5.1(d)**: `d* = (a*, b*)` is `C²` with `a*(κ) = ½ cos ε`, `b*(0) = ½`
(so `d* ∈ H₁^κ`); its contacts are `A`, `C`; `ρ₁ = ϱ_A`, `ρ₂ = ϱ_C`; its tip is
`V = C(κ) = A(0)`; its inner corner `y − w` is `q`; and `F = f − τ = −s ϱ_C`,
`G = g − τ = −s ϱ_A`. -/
theorem prop1851d :
    ContDiff ℝ 2 (aS θ ε) ∧ ContDiff ℝ 2 (bS θ ε) ∧
      aS θ ε (kap θ ε) = 1 / 2 * cos ε ∧ bS θ ε 0 = 1 / 2 ∧
      Tip.AH θ (aS θ ε) = curveA θ ε ∧ Tip.CH (bS θ ε) = curveC θ ε ∧
      (∀ t, aS θ ε t + deriv (deriv (aS θ ε)) t = rhoAK θ ε t) ∧
      (∀ t, bS θ ε t + deriv (deriv (bS θ ε)) t = rhoCK θ ε t) ∧
      curveC θ ε (kap θ ε) = curveA θ ε 0 ∧
      (∀ z : ℝ², (⟪z, e1 θ 0⟫ = aS θ ε 0 ∧ ⟪z, e2 (kap θ ε)⟫ = bS θ ε (kap θ ε)) ↔
        z = curveA θ ε 0) ∧
      (∀ t, Tip.yH θ (aS θ ε) (bS θ ε) t - wII θ t = curveQ θ ε t) ∧
      (∀ t, Tip.fH θ (aS θ ε) (bS θ ε) t - sin θ / (1 + cos θ) = -(sin θ * rhoCK θ ε t) ∧
        Tip.gH θ (aS θ ε) (bS θ ε) t - sin θ / (1 + cos θ) = -(sin θ * rhoAK θ ε t)) := by
  refine ⟨contDiff_aS h, contDiff_bS h, ?_, ?_, AH_aS h, CH_bS h,
    fun t => by rw [deriv_deriv_aS h]; ring, fun t => by rw [deriv_deriv_bS h]; ring,
    by rw [curveA, intervalIntegral.integral_same, add_zero], tip_stat h,
    fun t => by rw [yH_stat h]; abel, fun t => ⟨fH_stat h t, gH_stat h t⟩⟩
  · rw [aS_eq h, h.theta_add_kap, sin_pi_sub, cos_pi_sub, h.Ax_kap, h.Ay_kap]; ring
  · rw [bS_eq h, sin_zero, cos_zero, h.Cy_zero]; ring

end Data

end AngledSofa.Obtuse.P1851
