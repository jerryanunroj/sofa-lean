import SofaProof.ObtuseFive.GSimpleFinal

/-!
# Lemma A.2.1: crossing in the Gerver order, in general form

Lemma A.2.1 is stated for `0 < θ < π` and cuts `0 < φ < ψ ≤ θ / 2`, with the arm formulas read
regardless of whether the candidate is a cap. At a zero of the continuity residual `P` and of
the matching residual `W = N + iT`, suppose `u, v, h > 0` and
`s v P_κ > m 𝒱_T`, `u sin σ < v sin L`, `𝒱_D + (u / v) 𝒱_T < 0`.
Then `P = T = 0` locally determines `κ, φ` as functions of `ψ`, and `N` has strictly positive
derivative along this curve. In particular the zero is simple.

`lemmaA21` states and proves this in general. The residuals are the closed forms of the
repository: `T = TC`, `N = NC` (Proposition A.1.1 and `FivePhase.Partials`), and the continuity
equation `Pres` (equal to the printed `P` by `Pres_eq`). They are smooth in the cuts on the
whole plane, so `ψ₀ = θ / 2` is allowed. The initial value is `d = f(φ) - τ = s u`. At fixed
cuts it is an affine function of the paper's `κ` with positive slope `e^{kφ}`, so the
`κ`-derivatives are positive multiples of the `d`-derivatives `slopeP`, `TdOf`, `NdOf`. The
three test inequalities are homogeneous in these derivatives and read the same in either
variable. The conclusion gives a neighborhood in which every solution of `P = T = 0` (for any
initial value) lies on the curve `(Φ(ψ), ψ, D(ψ))`, with `Φ` and `D` differentiable at `ψ₀`,
and a positive derivative of `N` along the curve. The local curve comes from the implicit
function theorem (`HasStrictFDerivAt.implicitFunctionOfProdDomain`). It needs the
`C¹` smoothness of the residuals on the plane, which we prove here (`contDiffAt_TCd`).

The two instances of the paper are `lemmaA21_acute` (`0 < θ ≤ π / 2`, every common zero in the
open triangle; `FivePhase.upwardCrossing` is the consequence used for Theorem 10.5.1) and
`lemmaA21_obtuse` (`π / 2 ≤ θ < θ₂`, every Gerver-type root; this is how
`ObtuseFive.gerverCrossingTest'` enters Lemma 16.4.2).
-/

noncomputable section

namespace AngledSofa.Paper.LA21

open MeasureTheory Real intervalIntegral Set Filter Topology FivePhase

theorem contDiff_prim (k : ℝ) {r : ℝ → ℝ} (hr : Continuous r) :
    ContDiff ℝ 1 (fun y => ∫ x in (0 : ℝ)..y, exp (-(k * x)) * r x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_prim k hr, ?_⟩
  have : deriv (fun y => ∫ x in (0 : ℝ)..y, exp (-(k * x)) * r x) =
      fun y => exp (-(k * y)) * r y := funext fun y =>
    ((Continuous.integral_hasStrictDerivAt (by fun_prop) 0 y).hasDerivAt).deriv
  rw [this]; fun_prop

theorem contDiff_F0_zero (θ : ℝ) : ContDiff ℝ 1 (F0 θ 0) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_F0_zero θ, ?_⟩
  have : deriv (F0 θ 0) = fun y => cos θ / sin θ * F0 θ 0 y + 1 :=
    funext fun y => (hasDerivAt_F0 θ 0 y).deriv
  rw [this]; have := continuous_F0 θ 0; fun_prop

theorem contDiff_Bdiag (θ : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => Bcoef θ p.1 p.2 (θ - p.1)) := by
  set k := cos θ / sin θ
  have hr : Continuous fun x => exp (k * (θ - x - 0)) / (2 * sin θ) := by fun_prop
  have hR := contDiff_prim k hr
  generalize hRdef : (fun y => ∫ x in (0 : ℝ)..y, exp (-(k * x)) *
    (exp (k * (θ - x - 0)) / (2 * sin θ))) = R at hR
  have e : (fun p : ℝ × ℝ => Bcoef θ p.1 p.2 (θ - p.1)) = fun p =>
      exp (-(k * p.1)) * (exp (k * ((θ - p.1) - (θ - p.2))) * exp (k * (θ - p.2 - 0)) +
        exp (k * (θ - p.1)) * (R (θ - p.1) - R (θ - p.2))) := by
    funext p
    rw [Bcoef_eq, Bcoef, linODE_eq_prim k hr, ← hRdef]
  rw [e]
  fun_prop

theorem contDiff_Cdiag (θ : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => Ccoef θ p.1 p.2 (θ - p.1)) := by
  set k := cos θ / sin θ
  have hr : Continuous fun x => F0 θ 0 (θ - x) / (2 * sin θ) + 1 / 2 := by
    have := continuous_F0 θ 0; fun_prop
  have hR := contDiff_prim k hr
  have hF := contDiff_F0_zero θ
  have hB := contDiff_Bdiag θ
  generalize hRdef : (fun y => ∫ x in (0 : ℝ)..y, exp (-(k * x)) *
    (F0 θ 0 (θ - x) / (2 * sin θ) + 1 / 2)) = R at hR
  have e : (fun p : ℝ × ℝ => Ccoef θ p.1 p.2 (θ - p.1)) = fun p =>
      (exp (k * ((θ - p.1) - (θ - p.2))) * F0 θ 0 (θ - p.2) +
        exp (k * (θ - p.1)) * (R (θ - p.1) - R (θ - p.2))) +
      -(exp (-(k * p.1)) * F0 θ 0 p.1) * (exp (k * p.1) * Bcoef θ p.1 p.2 (θ - p.1)) := by
    funext p
    rw [Ccoef_eq, Ccoef, linODE_eq_prim k hr, ← hRdef, Bcoef_eq θ p.1, ← mul_assoc
      (exp (k * p.1)), ← exp_add]
    simp only [k, add_neg_cancel, exp_zero, one_mul]
  rw [e]
  fun_prop

theorem contDiff_F0_two (θ : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => F0 θ p.1 p.2) := by
  have hF := contDiff_F0_zero θ
  have e : (fun p : ℝ × ℝ => F0 θ p.1 p.2) = fun p =>
      F0 θ 0 p.2 - exp (cos θ / sin θ * (p.2 - p.1)) * F0 θ 0 p.1 := by
    funext p; rw [F0_split θ 0 p.1 p.2]; ring
  rw [e]
  fun_prop

theorem contDiffAt_dOf {θ : ℝ} {p₀ : ℝ × ℝ}
    (hm : sin (θ - p₀.1) - Bcoef θ p₀.1 p₀.2 (θ - p₀.1) * sin p₀.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => dOf θ p.1 p.2) p₀ := by
  have hB := (contDiff_Bdiag θ).contDiffAt (x := p₀)
  have hC := (contDiff_Cdiag θ).contDiffAt (x := p₀)
  unfold dOf
  fun_prop (disch := exact hm)

theorem contDiffAt_TCd {θ : ℝ} {p₀ : ℝ × ℝ}
    (hm : sin (θ - p₀.1) - Bcoef θ p₀.1 p₀.2 (θ - p₀.1) * sin p₀.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => TC θ p.1 p.2 (dOf θ p.1 p.2)) p₀ := by
  have hd := contDiffAt_dOf hm
  have hF := (contDiff_F0_two θ).contDiffAt (x := p₀)
  unfold TC midArm
  fun_prop

theorem contDiffAt_NCd {θ : ℝ} {p₀ : ℝ × ℝ}
    (hm : sin (θ - p₀.1) - Bcoef θ p₀.1 p₀.2 (θ - p₀.1) * sin p₀.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => NC θ p.1 p.2 (dOf θ p.1 p.2)) p₀ := by
  have hd := contDiffAt_dOf hm
  have hF := (contDiff_F0_two θ).contDiffAt (x := p₀)
  have hB := (contDiff_Bdiag θ).contDiffAt (x := p₀)
  have hC := (contDiff_Cdiag θ).contDiffAt (x := p₀)
  unfold NC midArm
  fun_prop


/-! ## The residuals in the variables `(φ, ψ, d)` -/

/-- The continuity equation (P) as a function of the cuts and of `d = f(φ) - τ = s u`:
`P = d (sin χ - B sin φ) - (C sin φ + cos χ + (1 - cos φ) / 2)`. It equals the printed
`sin χ f(φ) - sin φ f(χ) - (1 + cos φ) / 2` (`Pres_eq`). -/
def Pres (θ φ ψ d : ℝ) : ℝ := d * slopeP θ φ ψ - ObtuseFive.Pnum θ φ ψ

/-- `u = F(φ) = d / s`. -/
def uA (θ d : ℝ) : ℝ := d / sin θ
/-- `v = F(χ) = (d B(χ) + C(χ)) / s`. -/
def vA (θ φ ψ d : ℝ) : ℝ := (d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ)) / sin θ
/-- `h = 1 - F(ψ)`. -/
def hgap (θ φ ψ d : ℝ) : ℝ := 1 - midArm θ φ d ψ / sin θ
/-- `m = v sin χ + ½ u sin φ`. -/
def mA (θ φ ψ d : ℝ) : ℝ := vA θ φ ψ d * sin (θ - φ) + uA θ d * sin φ / 2

/-- The printed form of the continuity equation (P), with `f(φ) = τ + d` and
`f(χ) = τ + d B(χ) + C(χ)` (Proposition 10.2.2). -/
theorem Pres_eq {θ : ℝ} (hc : cos (θ / 2) ≠ 0) (φ ψ d : ℝ) :
    Pres θ φ ψ d = sin (θ - φ) * (tan (θ / 2) + d) -
      sin φ * (tan (θ / 2) + (d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ))) -
        (1 + cos φ) / 2 := by
  have key : tan (θ / 2) * (sin (θ - φ) - sin φ) = cos φ - cos (θ - φ) := by
    rw [tan_eq_sin_div_cos, show θ - φ = 2 * (θ / 2) - φ by ring, sin_sub, cos_sub,
      sin_two_mul, cos_two_mul]
    field_simp
    linear_combination (2 * cos (θ / 2) * cos φ) * sin_sq_add_cos_sq (θ / 2)
  rw [Pres, slopeP, ObtuseFive.Pnum]
  linear_combination -key

/-- On `φ ≤ ψ ≤ θ - ψ` the closed form `TC` is the printed `T = Im W`,
`W = ∫_ψ^χ (F(x) - 1) e^{i(x + φ)} dx - s u e^{iθ}` with `s u = d`, for every initial value. -/
theorem TC_eq_moment {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (d : ℝ) :
    TC θ φ ψ d = (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * sin (x + φ)) - d * sin θ :=
  (Tgen_eq_TC hs hφψ hψ d).symm

/-- On `φ ≤ ψ ≤ θ - ψ` the closed form `NC` is the printed `N = Re W`, for every initial
value. -/
theorem NC_eq_moment {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (d : ℝ) :
    NC θ φ ψ d = (∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * cos (x + φ)) - d * cos θ :=
  (Ngen_eq_NC hs hφψ hψ d).symm

/-- `P_d = sin χ - B sin φ`: the response of (P) to the initial value. -/
theorem hasDerivAt_Pres_d (θ φ ψ d : ℝ) :
    HasDerivAt (fun d => Pres θ φ ψ d) (slopeP θ φ ψ) d := by
  show HasDerivAt (fun d => d * slopeP θ φ ψ - ObtuseFive.Pnum θ φ ψ) _ d
  exact (((hasDerivAt_id' d).mul_const _).sub_const _).congr_deriv (one_mul _)

/-- `T_d = TdOf` (`𝒱_T` in the variable `d`). -/
theorem hasDerivAt_TC_d (θ φ ψ d : ℝ) :
    HasDerivAt (fun d => TC θ φ ψ d) (TdOf θ φ ψ) d := by
  have e : (fun d' => TC θ φ ψ d') = fun d' => TC θ φ ψ d + (d' - d) * TdOf θ φ ψ := by
    funext d'; rw [← ObtuseFive.TC_add]; ring_nf
  rw [e]
  simpa using (((hasDerivAt_id d).sub_const d).mul_const (TdOf θ φ ψ)).const_add (TC θ φ ψ d)

/-- `N_d = NdOf` (`𝒱_N` in the variable `d`). -/
theorem hasDerivAt_NC_d (θ φ ψ d : ℝ) :
    HasDerivAt (fun d => NC θ φ ψ d) (NdOf θ φ ψ) d := by
  have e : (fun d' => NC θ φ ψ d') = fun d' => NC θ φ ψ d + (d' - d) * NdOf θ φ ψ := by
    funext d'; rw [← ObtuseFive.NC_add]; ring_nf
  rw [e]
  simpa using (((hasDerivAt_id d).sub_const d).mul_const (NdOf θ φ ψ)).const_add (NC θ φ ψ d)

/-! ## Partial derivatives of the reduced residuals (closed forms, no restriction on `ψ`) -/

theorem hasDerivAt_TCd_phi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) :
    HasDerivAt (fun φ => TC θ φ ψ (dOf θ φ ψ))
      (Mf θ φ ψ / slopeP θ φ ψ * TdOf θ φ ψ + (NC θ φ ψ (dOf θ φ ψ) - bOf θ φ ψ)) φ := by
  refine (hasDerivAt_TC (ψ := ψ) (hasDerivAt_dOf hs hm)).congr_deriv ?_
  have hbr := TC_phi_bracket (θ := θ) (φ := φ) (ψ := ψ) (A := dOf θ φ ψ) hs
  rw [Mf, TdOf, bOf, ← hbr]
  unfold slopeP at hm ⊢
  field_simp
  ring

theorem hasDerivAt_NCd_phi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) :
    HasDerivAt (fun φ => NC θ φ ψ (dOf θ φ ψ))
      (Mf θ φ ψ / slopeP θ φ ψ * NdOf θ φ ψ - TC θ φ ψ (dOf θ φ ψ) -
        (dOf θ φ ψ + bOf θ φ ψ * cos θ) / sin θ) φ := by
  refine (hasDerivAt_NC_phi (ψ := ψ) hs (hasDerivAt_dOf hs hm)).congr_deriv ?_
  rw [Mf, NdOf, bOf]
  unfold slopeP at hm ⊢
  field_simp

theorem hasDerivAt_TCd_psi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) :
    HasDerivAt (fun ψ => TC θ φ ψ (dOf θ φ ψ))
      (-(hf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ) * TdOf θ φ ψ + hf θ φ ψ * BTf φ ψ) ψ := by
  refine (hasDerivAt_TC_psi (φ := φ) hs (hasDerivAt_dOf_psi hs hm)).congr_deriv ?_
  rw [hf, nf, TdOf, BTf]
  unfold slopeP at hm ⊢
  field_simp
  ring

theorem hasDerivAt_NCd_psi {θ φ ψ : ℝ} (hs : sin θ ≠ 0) (hm : slopeP θ φ ψ ≠ 0) :
    HasDerivAt (fun ψ => NC θ φ ψ (dOf θ φ ψ))
      (-(hf θ φ ψ * nf θ φ ψ / slopeP θ φ ψ) * NdOf θ φ ψ + hf θ φ ψ * BNf θ φ ψ) ψ := by
  refine (hasDerivAt_NC_psi (φ := φ) hs (hasDerivAt_dOf_psi hs hm)).congr_deriv ?_
  rw [hf, nf, NdOf, BNf]
  unfold slopeP at hm ⊢
  field_simp
  ring

/-! ## Auxiliary facts -/

theorem Pres_dOf {θ φ ψ : ℝ} (hm : slopeP θ φ ψ ≠ 0) : Pres θ φ ψ (dOf θ φ ψ) = 0 := by
  show ObtuseFive.Pnum θ φ ψ / slopeP θ φ ψ * slopeP θ φ ψ - ObtuseFive.Pnum θ φ ψ = 0
  rw [div_mul_cancel₀ _ hm, sub_self]

theorem eq_dOf_of_Pres {θ φ ψ d : ℝ} (hm : slopeP θ φ ψ ≠ 0) (h : Pres θ φ ψ d = 0) :
    d = dOf θ φ ψ := by
  have h' : d * slopeP θ φ ψ = ObtuseFive.Pnum θ φ ψ := by rw [Pres] at h; linarith
  unfold dOf
  unfold slopeP ObtuseFive.Pnum at *
  rw [eq_div_iff hm]
  linarith

/-- A linear map `ℝ → ℝ` with `L 1 ≠ 0` is invertible. -/
theorem isInvertible_of_apply_one {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have hinj : Function.Injective (L : ℝ →ₗ[ℝ] ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : L x = 0 := hx
    have e : L x = x * L 1 := by
      rw [← smul_eq_mul x (L 1), ← map_smul, smul_eq_mul, mul_one]
    rw [e] at hx'
    exact (mul_eq_zero.1 hx').resolve_right h
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x => rfl⟩

theorem clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have e : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem continuous_slopeP (θ : ℝ) : Continuous fun p : ℝ × ℝ => slopeP θ p.1 p.2 := by
  have := (contDiff_Bdiag θ).continuous
  unfold slopeP; fun_prop

/-- The reduced residual `T` on the plane of cuts, along the continuity equation. -/
def gTr (θ : ℝ) (q : ℝ × ℝ) : ℝ := TC θ q.1 q.2 (dOf θ q.1 q.2)
/-- The reduced residual `N` on the plane of cuts, along the continuity equation. -/
def gNr (θ : ℝ) (q : ℝ × ℝ) : ℝ := NC θ q.1 q.2 (dOf θ q.1 q.2)
/-- `T` in the variables `(ψ, φ)`, for the implicit function theorem. -/
def gTs (θ : ℝ) (v : ℝ × ℝ) : ℝ := gTr θ (v.2, v.1)

/-! ## Lemma A.2.1 -/

/-- **Lemma A.2.1** (Crossing in the Gerver order), in the general form of the paper: for
`0 < θ < π` and cuts `0 < φ₀ < ψ₀ ≤ θ / 2` in the Gerver order, at a common zero of the three
residuals `P`, `T`, `N` (closed forms, read regardless of whether the candidate is a cap),
suppose `u, v, h > 0` and the three test inequalities (A.1)
`s v P_κ > m 𝒱_T`, `u sin σ < v sin L`, `𝒱_D + (u / v) 𝒱_T < 0`.
Then `P = T = 0` locally determines the initial value and `φ` as differentiable functions
`D(ψ)`, `Φ(ψ)` of `ψ` (with uniqueness of the solution near `(φ₀, ψ₀)`, for every initial
value), and `N` has strictly positive derivative along this curve. In particular the zero is
simple.

The initial value is `d = f(φ) - τ = s u` instead of the paper's displacement `κ`: at fixed cuts
`d = s F₁(φ) + e^{kφ} κ` is affine in `κ` with positive slope, so each `κ`-derivative is `e^{kφ}`
times the `d`-derivative (`P_d = slopeP`, `𝒱_T = TdOf`, `𝒱_N = NdOf`, see
`hasDerivAt_Pres_d`, `hasDerivAt_TC_d`, `hasDerivAt_NC_d`), and the three homogeneous test
inequalities are the same in either variable. -/
theorem lemmaA21 {θ φ₀ ψ₀ d₀ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) (hφ : 0 < φ₀) (hφψ : φ₀ < ψ₀)
    (hψ : ψ₀ ≤ θ / 2)
    (hP : Pres θ φ₀ ψ₀ d₀ = 0) (hT : TC θ φ₀ ψ₀ d₀ = 0) (hN : NC θ φ₀ ψ₀ d₀ = 0)
    (hu : 0 < uA θ d₀) (hv : 0 < vA θ φ₀ ψ₀ d₀) (hh : 0 < hgap θ φ₀ ψ₀ d₀)
    (ht1 : mA θ φ₀ ψ₀ d₀ * TdOf θ φ₀ ψ₀ < sin θ * vA θ φ₀ ψ₀ d₀ * slopeP θ φ₀ ψ₀)
    (ht2 : uA θ d₀ * sin (φ₀ + ψ₀) < vA θ φ₀ ψ₀ d₀ * sin (θ - (φ₀ + ψ₀)))
    (ht3 : (cos θ * TdOf θ φ₀ ψ₀ - sin θ * NdOf θ φ₀ ψ₀) +
      uA θ d₀ / vA θ φ₀ ψ₀ d₀ * TdOf θ φ₀ ψ₀ < 0) :
    ∃ ε > 0, ∃ Φ D : ℝ → ℝ, Φ ψ₀ = φ₀ ∧ D ψ₀ = d₀ ∧
      DifferentiableAt ℝ Φ ψ₀ ∧ DifferentiableAt ℝ D ψ₀ ∧
      (∀ ψ, |ψ - ψ₀| < ε → Pres θ (Φ ψ) ψ (D ψ) = 0 ∧ TC θ (Φ ψ) ψ (D ψ) = 0) ∧
      (∀ φ ψ d, |φ - φ₀| < ε → |ψ - ψ₀| < ε → Pres θ φ ψ d = 0 → TC θ φ ψ d = 0 →
        φ = Φ ψ ∧ d = D ψ) ∧
      ∃ N' : ℝ, HasDerivAt (fun ψ => NC θ (Φ ψ) ψ (D ψ)) N' ψ₀ ∧ 0 < N' := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hs0 := hs.ne'
  have hp : 0 < slopeP θ φ₀ ψ₀ := by
    have := slope_pos hθ0 hθπ hφ hφψ hψ; unfold slopeP; linarith
  have hm0 : slopeP θ φ₀ ψ₀ ≠ 0 := hp.ne'
  have hd₀ : d₀ = dOf θ φ₀ ψ₀ := eq_dOf_of_Pres hm0 hP
  subst hd₀
  -- the signs, in the variables `d = s u`, `b = s v`
  have hd : 0 < dOf θ φ₀ ψ₀ := (div_pos_iff_of_pos_right hs).mp hu
  have hb : 0 < bOf θ φ₀ ψ₀ := (div_pos_iff_of_pos_right hs).mp hv
  have hhf : 0 < hf θ φ₀ ψ₀ := hh
  have hvb : vA θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = bOf θ φ₀ ψ₀ / sin θ := rfl
  have hMm : Mf θ φ₀ ψ₀ = mA θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) := by
    rw [Mf, mA, hvb, uA]; ring
  have hA : -bOf θ φ₀ ψ₀ + TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ < 0 := by
    have e : sin θ * (bOf θ φ₀ ψ₀ / sin θ) = bOf θ φ₀ ψ₀ := by field_simp
    rw [hvb, e] at ht1
    rw [hMm, mul_comm (TdOf θ φ₀ ψ₀)]
    have : mA θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) * TdOf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ < bOf θ φ₀ ψ₀ := by
      rw [div_lt_iff₀ hp]; linarith
    linarith
  have hV : (cos θ * TdOf θ φ₀ ψ₀ - sin θ * NdOf θ φ₀ ψ₀) +
      dOf θ φ₀ ψ₀ / bOf θ φ₀ ψ₀ * TdOf θ φ₀ ψ₀ < 0 := by
    have e : uA θ (dOf θ φ₀ ψ₀) / vA θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = dOf θ φ₀ ψ₀ / bOf θ φ₀ ψ₀ := by
      rw [hvb, uA]; field_simp
    rwa [e] at ht3
  have hproj : dOf θ φ₀ ψ₀ * sin (φ₀ + ψ₀) < bOf θ φ₀ ψ₀ * sin (θ - (φ₀ + ψ₀)) := by
    rw [hvb, uA] at ht2
    have := mul_lt_mul_of_pos_left ht2 hs
    have e1 : sin θ * (dOf θ φ₀ ψ₀ / sin θ * sin (φ₀ + ψ₀)) = dOf θ φ₀ ψ₀ * sin (φ₀ + ψ₀) := by
      field_simp
    have e2 : sin θ * (bOf θ φ₀ ψ₀ / sin θ * sin (θ - (φ₀ + ψ₀))) =
        bOf θ φ₀ ψ₀ * sin (θ - (φ₀ + ψ₀)) := by field_simp
    linarith
  -- the remaining signs of the proof (`B_T > sin σ / 2`, `B_D ≤ -B_T sin L / sin σ`, `κ' > 0`)
  have hsφ : 0 < sin φ₀ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hsχ : 0 < sin (θ - φ₀) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hσ0 : 0 < sin (φ₀ + ψ₀) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcψ : 0 < cos ψ₀ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hBTσ : sin (φ₀ + ψ₀) / 2 < BTf φ₀ ψ₀ := by
    have e : sin (φ₀ + ψ₀) - sin (ψ₀ - φ₀) = 2 * cos ψ₀ * sin φ₀ := by
      rw [sin_add, sin_sub]; ring
    have := mul_pos (mul_pos two_pos hcψ) hsφ
    rw [BTf]; linarith
  have hBT : 0 < BTf φ₀ ψ₀ := by linarith
  have hBD : (cos θ * BTf φ₀ ψ₀ - sin θ * BNf θ φ₀ ψ₀) * sin (φ₀ + ψ₀) +
      BTf φ₀ ψ₀ * sin (θ - (φ₀ + ψ₀)) ≤ 0 := by
    have hs2ψ : exp (cos θ / sin θ * (ψ₀ - φ₀)) * sin (φ₀ + ψ₀) ≤ sin (2 * ψ₀) := by
      have := exp_mul_sin_le hθ0 hθπ (by linarith : 0 ≤ φ₀ + ψ₀)
        (by linarith : φ₀ + ψ₀ ≤ 2 * ψ₀) (by linarith : 2 * ψ₀ ≤ θ)
      have e2 : 2 * ψ₀ - (φ₀ + ψ₀) = ψ₀ - φ₀ := by ring
      rwa [e2] at this
    rw [BTf, BNf, BD_identity θ φ₀ ψ₀]
    have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hs2ψ) hs.le
    linarith
  have hκ : 0 < Mf θ φ₀ ψ₀ * BTf φ₀ ψ₀ - bOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ := by
    have hL : 0 < sin (θ - φ₀ - ψ₀) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have hid := sin_mul_sin_identity θ φ₀ ψ₀
    have hsψ := exp_mul_sin_le hθ0 hθπ hφ.le hφψ.le (by linarith)
    have h1 : sin θ * (exp (cos θ / sin θ * (ψ₀ - φ₀)) * sin φ₀) <
        sin (θ - φ₀) * sin (φ₀ + ψ₀) := by
      linarith only [mul_le_mul_of_nonneg_left hsψ hs.le, mul_pos hsφ hL, hid]
    have h2 : bOf θ φ₀ ψ₀ * sin (θ - φ₀) / sin θ * BTf φ₀ ψ₀ ≤ Mf θ φ₀ ψ₀ * BTf φ₀ ψ₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hBT.le
      rw [Mf]
      exact div_le_div_of_nonneg_right (by linarith only [mul_pos hd hsφ]) hs.le
    have h3 : bOf θ φ₀ ψ₀ * sin (θ - φ₀) / sin θ * (sin (φ₀ + ψ₀) / 2) <
        bOf θ φ₀ ψ₀ * sin (θ - φ₀) / sin θ * BTf φ₀ ψ₀ :=
      mul_lt_mul_of_pos_left hBTσ (div_pos (mul_pos hb hsχ) hs)
    have h4 : bOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ <
        bOf θ φ₀ ψ₀ * sin (θ - φ₀) / sin θ * (sin (φ₀ + ψ₀) / 2) := by
      have h5 : exp (cos θ / sin θ * (ψ₀ - φ₀)) * sin φ₀ <
          sin (θ - φ₀) * sin (φ₀ + ψ₀) / sin θ := by
        rw [lt_div_iff₀ hs]; linarith only [h1]
      have h6 := mul_lt_mul_of_pos_left h5 hb
      have e3 : bOf θ φ₀ ψ₀ * sin (θ - φ₀) / sin θ * (sin (φ₀ + ψ₀) / 2) =
          bOf θ φ₀ ψ₀ * (sin (θ - φ₀) * sin (φ₀ + ψ₀) / sin θ) / 2 := by ring
      have e4 : bOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ =
          bOf θ φ₀ ψ₀ * (exp (cos θ / sin θ * (ψ₀ - φ₀)) * sin φ₀) / 2 := by rw [nf]; ring
      rw [e3, e4]; linarith only [h6]
    linarith only [h2, h3, h4]
  have key := ObtuseFive.crossing_algebra_gen (s := sin θ) (c := cos θ) (n := nf θ φ₀ ψ₀)
    (BN := BNf θ φ₀ ψ₀) (Nd := NdOf θ φ₀ ψ₀) (d := dOf θ φ₀ ψ₀) hs hb hhf hp hA hV hBT hσ0
    hBD hproj hκ
  -- the reduced residuals on the plane and their partial derivatives
  have hTF : HasFDerivAt (gTr θ) (fderiv ℝ (gTr θ) (φ₀, ψ₀)) (φ₀, ψ₀) :=
    (differentiableAt_TC (p₀ := (φ₀, ψ₀)) hm0).hasFDerivAt
  have hNF : HasFDerivAt (gNr θ) (fderiv ℝ (gNr θ) (φ₀, ψ₀)) (φ₀, ψ₀) :=
    (differentiableAt_NC (p₀ := (φ₀, ψ₀)) hm0).hasFDerivAt
  have hφline : HasDerivAt (fun φ : ℝ => (φ, ψ₀)) ((1 : ℝ), (0 : ℝ)) φ₀ :=
    (hasDerivAt_id φ₀).prodMk (hasDerivAt_const φ₀ ψ₀)
  have hψline : HasDerivAt (fun ψ : ℝ => (φ₀, ψ)) ((0 : ℝ), (1 : ℝ)) ψ₀ :=
    (hasDerivAt_const ψ₀ φ₀).prodMk (hasDerivAt_id ψ₀)
  have cTφ : HasDerivAt (fun φ => TC θ φ ψ₀ (dOf θ φ ψ₀))
      (fderiv ℝ (gTr θ) (φ₀, ψ₀) (1, 0)) φ₀ := by
    have := hTF.comp_hasDerivAt φ₀ hφline; exact this
  have cNφ : HasDerivAt (fun φ => NC θ φ ψ₀ (dOf θ φ ψ₀))
      (fderiv ℝ (gNr θ) (φ₀, ψ₀) (1, 0)) φ₀ := by
    have := hNF.comp_hasDerivAt φ₀ hφline; exact this
  have cTψ : HasDerivAt (fun ψ => TC θ φ₀ ψ (dOf θ φ₀ ψ))
      (fderiv ℝ (gTr θ) (φ₀, ψ₀) (0, 1)) ψ₀ := by
    have := hTF.comp_hasDerivAt ψ₀ hψline; exact this
  have cNψ : HasDerivAt (fun ψ => NC θ φ₀ ψ (dOf θ φ₀ ψ))
      (fderiv ℝ (gNr θ) (φ₀, ψ₀) (0, 1)) ψ₀ := by
    have := hNF.comp_hasDerivAt ψ₀ hψline; exact this
  have pTφ := cTφ.unique (hasDerivAt_TCd_phi hs0 hm0)
  have pNφ := cNφ.unique (hasDerivAt_NCd_phi hs0 hm0)
  have pTψ := cTψ.unique (hasDerivAt_TCd_psi hs0 hm0)
  have pNψ := cNψ.unique (hasDerivAt_NCd_psi hs0 hm0)
  rw [hN] at pTφ
  rw [hT] at pNφ
  generalize hTφd : fderiv ℝ (gTr θ) (φ₀, ψ₀) (1, 0) = Tφ at pTφ
  generalize hTψd : fderiv ℝ (gTr θ) (φ₀, ψ₀) (0, 1) = Tψ at pTψ
  generalize hNφd : fderiv ℝ (gNr θ) (φ₀, ψ₀) (1, 0) = Nφ at pNφ
  generalize hNψd : fderiv ℝ (gNr θ) (φ₀, ψ₀) (0, 1) = Nψ at pNψ
  have hTφv : Tφ = -bOf θ φ₀ ψ₀ + TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by
    rw [pTφ]; ring
  have hNφv : Nφ = -(dOf θ φ₀ ψ₀ + bOf θ φ₀ ψ₀ * cos θ) / sin θ +
      NdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by
    rw [pNφ]; ring
  have hTψv : Tψ = hf θ φ₀ ψ₀ * (BTf φ₀ ψ₀ - TdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pTψ]; ring
  have hNψv : Nψ = hf θ φ₀ ψ₀ * (BNf θ φ₀ ψ₀ - NdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pNψ]; ring
  have hTφ0 : Tφ ≠ 0 := by rw [hTφv]; exact hA.ne
  -- the implicit function theorem for `T = 0` in the variables `(ψ, φ)`
  have hfc : ContDiffAt ℝ 1 (gTs θ) (ψ₀, φ₀) :=
    (contDiffAt_TCd (p₀ := (φ₀, ψ₀)) hm0).comp (ψ₀, φ₀) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hfs : HasStrictFDerivAt (gTs θ) (fderiv ℝ (gTs θ) (ψ₀, φ₀)) (ψ₀, φ₀) :=
    hfc.hasStrictFDerivAt one_ne_zero
  have hL1 : (fderiv ℝ (gTs θ) (ψ₀, φ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = Tφ := by
    have h1 : HasDerivAt (fun φ : ℝ => gTs θ (ψ₀, φ))
        (fderiv ℝ (gTs θ) (ψ₀, φ₀) ((0 : ℝ), (1 : ℝ))) φ₀ :=
      hfs.hasFDerivAt.comp_hasDerivAt φ₀ ((hasDerivAt_const φ₀ ψ₀).prodMk (hasDerivAt_id φ₀))
    have h2 : fderiv ℝ (gTs θ) (ψ₀, φ₀) ((0 : ℝ), (1 : ℝ)) = Tφ := by
      rw [← hTφd]; exact h1.unique cTφ
    simpa using h2
  have hinv : (fderiv ℝ (gTs θ) (ψ₀, φ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    isInvertible_of_apply_one (by rw [hL1]; exact hTφ0)
  have hΦd := hfs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hE2 := hfs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hE1 := hfs.eventually_apply_implicitFunctionOfProdDomain hinv
  generalize hΦdef : hfs.implicitFunctionOfProdDomain hinv = Φ at hΦd hE1 hE2
  have hfu : gTs θ (ψ₀, φ₀) = 0 := hT
  rw [hfu] at hE1 hE2
  have hΦ0 : Φ ψ₀ = φ₀ := hE2.self_of_nhds.1 hfu
  obtain ⟨Φ', hΦh⟩ : ∃ Φ', HasDerivAt Φ Φ' ψ₀ := ⟨_, hΦd.hasFDerivAt.hasDerivAt⟩
  -- slope nonzero near the point
  have hE3 : ∀ᶠ v in 𝓝 ((ψ₀, φ₀) : ℝ × ℝ), slopeP θ v.2 v.1 ≠ 0 :=
    ((continuous_slopeP θ).comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually_ne
      hm0
  have hE4 : ∀ᶠ ψ in 𝓝 ψ₀, slopeP θ (Φ ψ) ψ ≠ 0 := by
    have hc : ContinuousAt ((fun p : ℝ × ℝ => slopeP θ p.1 p.2) ∘ fun ψ => (Φ ψ, ψ)) ψ₀ :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ => slopeP θ p.1 p.2) (f := fun ψ => (Φ ψ, ψ))
        (continuous_slopeP θ).continuousAt (hΦh.continuousAt.prodMk continuousAt_id)
    have hne : ((fun p : ℝ × ℝ => slopeP θ p.1 p.2) ∘ fun ψ => (Φ ψ, ψ)) ψ₀ ≠ 0 := by
      simp only [Function.comp_apply, hΦ0]; exact hm0
    exact hc.eventually_ne hne
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 (hE1.and hE4)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 (hE2.and hE3)
  -- the curve and the initial value along it
  have hcurve : HasDerivAt (fun ψ => (Φ ψ, ψ)) (Φ', (1 : ℝ)) ψ₀ := hΦh.prodMk (hasDerivAt_id ψ₀)
  have hdd : DifferentiableAt ℝ (fun q : ℝ × ℝ => dOf θ q.1 q.2) (Φ ψ₀, ψ₀) := by
    rw [hΦ0]; exact differentiableAt_dOf (p₀ := (φ₀, ψ₀)) hm0
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, Φ, fun ψ => dOf θ (Φ ψ) ψ, hΦ0, by simp only [hΦ0],
    hΦh.differentiableAt,
    DifferentiableAt.comp (g := fun q : ℝ × ℝ => dOf θ q.1 q.2) (f := fun ψ => (Φ ψ, ψ)) ψ₀ hdd
      hcurve.differentiableAt, ?_, ?_, ?_⟩
  · intro ψ hψ'
    have := h1 (y := ψ) (by rw [Real.dist_eq]; exact lt_of_lt_of_le hψ' (min_le_left _ _))
    exact ⟨Pres_dOf this.2, this.1⟩
  · intro φ ψ d hφ' hψ' hP' hT'
    have hv : dist ((ψ, φ) : ℝ × ℝ) (ψ₀, φ₀) < ε₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (lt_of_lt_of_le hψ' (min_le_right _ _)) (lt_of_lt_of_le hφ' (min_le_right _ _))
    obtain ⟨hiff, hsl⟩ := h2 hv
    have hdd' := eq_dOf_of_Pres hsl hP'
    subst hdd'
    have hΦψ : Φ ψ = φ := hiff.1 hT'
    refine ⟨hΦψ.symm, ?_⟩
    show dOf θ φ ψ = dOf θ (Φ ψ) ψ
    rw [hΦψ]
  · -- the derivative of `N` along the curve
    have hNc : HasDerivAt (gNr θ ∘ fun ψ => (Φ ψ, ψ)) (fderiv ℝ (gNr θ) (φ₀, ψ₀) (Φ', 1)) ψ₀ :=
      hNF.comp_hasDerivAt_of_eq ψ₀ hcurve (by rw [hΦ0])
    have hTc : HasDerivAt (gTr θ ∘ fun ψ => (Φ ψ, ψ)) (fderiv ℝ (gTr θ) (φ₀, ψ₀) (Φ', 1)) ψ₀ :=
      hTF.comp_hasDerivAt_of_eq ψ₀ hcurve (by rw [hΦ0])
    have hzero : (gTr θ ∘ fun ψ => (Φ ψ, ψ)) =ᶠ[𝓝 ψ₀] fun _ => (0 : ℝ) := hE1
    have h0 := hTc.unique ((hasDerivAt_const ψ₀ (0 : ℝ)).congr_of_eventuallyEq hzero)
    rw [clm_apply_pair, hTφd, hTψd] at h0
    have hΦ'v : Φ' = -Tψ / Tφ := by
      field_simp; linarith
    refine ⟨_, hNc, ?_⟩
    rw [clm_apply_pair, hNφd, hNψd, hΦ'v]
    have e : -Tψ / Tφ * Nφ + 1 * Nψ = (Nψ * Tφ - Nφ * Tψ) / Tφ := by
      field_simp; ring
    rw [e, hTφv, hNφv, hTψv, hNψv]
    exact key

/-! ## The two instances used in the paper -/

/-- Lemma A.2.1 with the hypotheses in the scaled variables `d = s u`, `b = s v` of the
repository (`dOf`, `bOf`, `hf`, `Mf`): the form in which `FivePhase.crossing_signs` and
`ObtuseFive.GerverCrossingTest'` state them. -/
theorem lemmaA21_of_scaled {θ φ₀ ψ₀ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) (hφ : 0 < φ₀)
    (hφψ : φ₀ < ψ₀) (hψ : ψ₀ ≤ θ / 2)
    (hT : TC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0) (hN : NC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0)
    (hd : 0 < dOf θ φ₀ ψ₀) (hb : 0 < bOf θ φ₀ ψ₀) (hh : 0 < hf θ φ₀ ψ₀)
    (hA : -bOf θ φ₀ ψ₀ + TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ < 0)
    (hproj : dOf θ φ₀ ψ₀ * sin (φ₀ + ψ₀) < bOf θ φ₀ ψ₀ * sin (θ - (φ₀ + ψ₀)))
    (hV : (cos θ * TdOf θ φ₀ ψ₀ - sin θ * NdOf θ φ₀ ψ₀) +
      dOf θ φ₀ ψ₀ / bOf θ φ₀ ψ₀ * TdOf θ φ₀ ψ₀ < 0) :
    ∃ ε > 0, ∃ Φ D : ℝ → ℝ, Φ ψ₀ = φ₀ ∧ D ψ₀ = dOf θ φ₀ ψ₀ ∧
      DifferentiableAt ℝ Φ ψ₀ ∧ DifferentiableAt ℝ D ψ₀ ∧
      (∀ ψ, |ψ - ψ₀| < ε → Pres θ (Φ ψ) ψ (D ψ) = 0 ∧ TC θ (Φ ψ) ψ (D ψ) = 0) ∧
      (∀ φ ψ d, |φ - φ₀| < ε → |ψ - ψ₀| < ε → Pres θ φ ψ d = 0 → TC θ φ ψ d = 0 →
        φ = Φ ψ ∧ d = D ψ) ∧
      ∃ N' : ℝ, HasDerivAt (fun ψ => NC θ (Φ ψ) ψ (D ψ)) N' ψ₀ ∧ 0 < N' := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hp : 0 < slopeP θ φ₀ ψ₀ := by
    have := slope_pos hθ0 hθπ hφ hφψ hψ; unfold slopeP; linarith
  have hvb : vA θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = bOf θ φ₀ ψ₀ / sin θ := rfl
  have hMm : Mf θ φ₀ ψ₀ = mA θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) := by
    rw [Mf, mA, hvb, uA]; ring
  refine lemmaA21 hθ0 hθπ hφ hφψ hψ (Pres_dOf hp.ne') hT hN (div_pos hd hs)
    (by rw [hvb]; exact div_pos hb hs) hh ?_ ?_ ?_
  · have e : sin θ * (bOf θ φ₀ ψ₀ / sin θ) = bOf θ φ₀ ψ₀ := by field_simp
    rw [hvb, e, ← hMm]
    have : TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ < bOf θ φ₀ ψ₀ := by linarith
    rw [div_lt_iff₀ hp] at this
    linarith
  · rw [hvb, uA]
    have e1 : dOf θ φ₀ ψ₀ / sin θ * sin (φ₀ + ψ₀) = dOf θ φ₀ ψ₀ * sin (φ₀ + ψ₀) / sin θ := by
      ring
    have e2 : bOf θ φ₀ ψ₀ / sin θ * sin (θ - (φ₀ + ψ₀)) =
        bOf θ φ₀ ψ₀ * sin (θ - (φ₀ + ψ₀)) / sin θ := by ring
    rw [e1, e2]
    exact div_lt_div_of_pos_right hproj hs
  · have e : uA θ (dOf θ φ₀ ψ₀) / vA θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = dOf θ φ₀ ψ₀ / bOf θ φ₀ ψ₀ := by
      rw [hvb, uA]; field_simp
    rwa [e]

/-- **Lemma A.2.1, acute instance** (Step 5 of Section A.2.1): for `0 < θ ≤ π / 2`, at every
common zero of `N` and `T` in the open triangle `0 < φ < ψ < θ / 2`, the hypotheses of
Lemma A.2.1 hold (`FivePhase.crossing_signs`, `FivePhase.projection`), hence its conclusion.
`FivePhase.upwardCrossing` is the consequence used in the proof of Theorem 10.5.1. -/
theorem lemmaA21_acute {θ φ₀ ψ₀ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 < φ₀)
    (hφψ : φ₀ < ψ₀) (hψ : ψ₀ < θ / 2) (hT0 : Tres θ φ₀ ψ₀ = 0) (hN0 : Nres θ φ₀ ψ₀ = 0) :
    ∃ ε > 0, ∃ Φ D : ℝ → ℝ, Φ ψ₀ = φ₀ ∧ D ψ₀ = dOf θ φ₀ ψ₀ ∧
      DifferentiableAt ℝ Φ ψ₀ ∧ DifferentiableAt ℝ D ψ₀ ∧
      (∀ ψ, |ψ - ψ₀| < ε → Pres θ (Φ ψ) ψ (D ψ) = 0 ∧ TC θ (Φ ψ) ψ (D ψ) = 0) ∧
      (∀ φ ψ d, |φ - φ₀| < ε → |ψ - ψ₀| < ε → Pres θ φ ψ d = 0 → TC θ φ ψ d = 0 →
        φ = Φ ψ ∧ d = D ψ) ∧
      ∃ N' : ℝ, HasDerivAt (fun ψ => NC θ (Φ ψ) ψ (D ψ)) N' ψ₀ ∧ 0 < N' := by
  have h : Tri θ φ₀ ψ₀ := ⟨hθ0, hθ, hφ, hφψ, hψ⟩
  have hs0 := h.hs.ne'
  have hψψ : ψ₀ < θ - ψ₀ := by linarith
  have hTC0 : TC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Tres_eq_TC hs0 hφψ.le hψψ.le]; exact hT0
  have hNC0 : NC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Nres_eq_NC hs0 hφψ.le hψψ.le]; exact hN0
  obtain ⟨hhpos, hMpos, hTdneg, hVD, -, -, -, hproj, -⟩ := crossing_signs h hT0 hN0
  have hm : 0 < slopeP θ φ₀ ψ₀ := h.hslope
  have hb : 0 < bOf θ φ₀ ψ₀ := h.hb
  refine lemmaA21_of_scaled hθ0 h.hθπ hφ hφψ hψ.le hTC0 hNC0 h.hd hb hhpos ?_ hproj ?_
  · have : TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hTdneg hMpos) hm
    linarith
  · have : dOf θ φ₀ ψ₀ / bOf θ φ₀ ψ₀ * TdOf θ φ₀ ψ₀ < 0 :=
      mul_neg_of_pos_of_neg (div_pos h.hd hb) hTdneg
    linarith

/-- **Lemma A.2.1, obtuse instance** (proof of Lemma 16.4.2): for `π / 2 ≤ θ < θ₂`, at every
Gerver-type root the hypotheses of Lemma A.2.1 hold (`ObtuseFive.gerver_root_facts`,
`ObtuseFive.gerver_h_pos`, `ObtuseFive.gerverCrossingTest'`), hence its conclusion. -/
theorem lemmaA21_obtuse {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    ∃ ε > 0, ∃ Φ D : ℝ → ℝ, Φ ψ = φ ∧ D ψ = dOf θ φ ψ ∧
      DifferentiableAt ℝ Φ ψ ∧ DifferentiableAt ℝ D ψ ∧
      (∀ ψ', |ψ' - ψ| < ε → Pres θ (Φ ψ') ψ' (D ψ') = 0 ∧ TC θ (Φ ψ') ψ' (D ψ') = 0) ∧
      (∀ φ' ψ' d, |φ' - φ| < ε → |ψ' - ψ| < ε → Pres θ φ' ψ' d = 0 → TC θ φ' ψ' d = 0 →
        φ' = Φ ψ' ∧ d = D ψ') ∧
      ∃ N' : ℝ, HasDerivAt (fun ψ' => NC θ (Φ ψ') ψ' (D ψ')) N' ψ ∧ 0 < N' := by
  obtain ⟨-, hN0, hT0, hd0, hb0⟩ := ObtuseFive.gerver_root_facts hθ hroot
  have hh := ObtuseFive.gerver_h_pos hθ hroot
  obtain ⟨hproj, hA, hV⟩ := ObtuseFive.gerverCrossingTest' θ hθ φ ψ lam hroot
  have hθ₁ := hθ.2.trans ObtuseFive.θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  exact lemmaA21_of_scaled (by linarith [pi_pos, hθ.1]) (by linarith [pi_pos]) hφ hφψ hψ.le
    hT0 hN0 hd0 hb0 hh hA hproj hV

end AngledSofa.Paper.LA21
