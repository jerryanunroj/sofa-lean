import SofaProof.Acute.Hallway

/-!
# Section 10.7: Guttesen's construction in our notation

This file contains the definitions of the paragraph "Guttesen's construction in our notation" of
Section 10.7 of the paper, "Comparison with Guttesen's construction".

Throughout, `0 < θ ≤ π/2`, `s = sin θ`, `c = cos θ`, `τ = tan (θ/2)`, `k = c/s`. The unit vectors
are those of the repository: `u_α(t) = u (al θ t) = (sin (θ − t), cos (θ − t))`,
`u_β(t) = u (be t) = (−sin t, cos t)`, `v_α = v (al θ t)`, `v_β = v (be t)` (Section 2.1,
`SofaProof/Acute/Setup.lean`). Guttesen's two wall normals `(−sin t, cos t)` and
`(sin (θ − t), cos (θ − t))` are `u_β(t)` and `u_α(t)`. The offset `w` of Lemma 2.4.2 is
`Acute.wθ θ t = (u_α + u_β)/(1 + c)` (`SofaProof/Acute/Hallway.lean`), and the strip
`P = {0 ≤ y ≤ 1}` is sofa-formal's `Hstrip`. The rotation by `π/2` is `J = rot (π/2)`
(`rotJ`); it is not the arc `J` of Definition 4.1.2.

## The velocity of a path

A path `q : ℝ → ℝ²` is only given on an interval, and Guttesen's paths are `C¹` on a closed
interval. We therefore take the velocity *within the domain* `D` of the path:
`q' = derivWithin q D` (`D` is an explicit argument of every quantity built from `q'`). On a
closed interval this is the one-sided derivative at the endpoints and the ordinary derivative in
the interior. All lemmas that use these quantities assume that `q` is differentiable within `D`
at the points concerned (for instance `ContDiffOn ℝ 1 q D`), so the value `0` that `derivWithin`
takes at points of non-differentiability is never used. The second derivative is
`q'' = deriv (derivWithin q D)`, used only at interior points where `derivWithin q D` is
differentiable; there it is the ordinary `q''`.

The differential equation (g:ode) is stated on an *open* interval, where `q` is `C²`, with the
ordinary derivatives `deriv q`, `deriv (deriv q)` (`PhaseODE`). A phase "on `[a, b]`" of Guttesen's
branches means: the equation on `(a, b)`, together with the continuity of `q` and `q'` on the
whole interval of the branch (`ContDiffOn ℝ 1`).

## Main definitions

* `armF`, `armG`: `f = τ − q'·u_α`, `g = τ + q'·u_β`; `bigF`, `bigG`: `F = (f − τ)/s`,
  `G = (g − τ)/s`; `cornerY`: `y = q + w`.
* `cAl`, `cBe`: `c_α = y − f v_α`, `c_β = y + g v_β`; `tailEB`, `tailED`: `E_B = c_α − u_α`,
  `E_D = c_β − u_β`.
* `wedge θ q t`: the open wedge `W_q(t)`; `sofa θ q`: Guttesen's set `S(q)`.
* `rotJ`: the rotation `J` by `π/2`; `GPhase`: the indicators `(δ_D, δ_B; δ_q) ∈ {0,1}³`;
  `matM`: the matrix `M = (1 + δ_D) u_β u_βᵀ + (1 + δ_B) u_α u_αᵀ` as a linear map;
  `odeLHS`, `PhaseODE`: equation (g:ode) on an open interval.
* `rhoAl`, `rhoBe`: the radii `ρ_α = 1 + u_α·q'' + 2 v_α·q'`, `ρ_β = 1 + u_β·q'' + 2 v_β·q'`
  (Lemma 10.7.2).
* `flipX`, `mirrorR`: `Λ = diag(−1, 1)` and the reflection `𝓡` in the vertical line through
  `q(θ/2)`; `reflPath`: `q̃(t) = 𝓡 q(θ − t)` (Lemma 10.7.5).
* `redV0`, `redVel0`, `IsReducedBranch`: the reduced branch (`θ ≤ φ*`).
* `IsFiveBranch`: the five-phase branch; `ShootC1`, `ShootC2`, `ShootC3`, `Shooting`: the
  shooting conditions (g:cond).
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-! ## The quantities of a corner path -/

/-- The arm `f = τ − q'·u_α` of a path `q` with velocity `q' = derivWithin q D`
(Section 10.7). -/
def armF (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ :=
  tan (θ / 2) - ⟪derivWithin q D t, u (al θ t)⟫

/-- The arm `g = τ + q'·u_β` of a path `q` with velocity `q' = derivWithin q D`
(Section 10.7). -/
def armG (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ :=
  tan (θ / 2) + ⟪derivWithin q D t, u (be t)⟫

/-- `F = (f − τ)/s` (Section 10.7). -/
def bigF (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ :=
  (armF θ D q t - tan (θ / 2)) / sin θ

/-- `G = (g − τ)/s` (Section 10.7). -/
def bigG (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ :=
  (armG θ D q t - tan (θ / 2)) / sin θ

/-- The outer corner `y = q + w`, with `w` of Lemma 2.4.2 (Section 10.7). -/
def cornerY (θ : ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ² := q t + wθ θ t

/-- The contact point `c_α = y − f v_α` (Section 10.7); Guttesen's envelope `A₂`. -/
def cAl (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ² :=
  cornerY θ q t - armF θ D q t • v (al θ t)

/-- The contact point `c_β = y + g v_β` (Section 10.7); Guttesen's envelope `A₁`. -/
def cBe (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ² :=
  cornerY θ q t + armG θ D q t • v (be t)

/-- The offset curve `E_B = c_α − u_α` (Section 10.7); Guttesen's envelope `B₂`. -/
def tailEB (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ² :=
  cAl θ D q t - u (al θ t)

/-- The offset curve `E_D = c_β − u_β` (Section 10.7); Guttesen's envelope `B₁`. -/
def tailED (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ² :=
  cBe θ D q t - u (be t)

/-- The open wedge at the corner,
`W_q(t) = {z : (z − q(t))·u_α(t) < 0, (z − q(t))·u_β(t) < 0}` (Section 10.7). -/
def wedge (θ : ℝ) (q : ℝ → ℝ²) (t : ℝ) : Set ℝ² :=
  {z | ⟪z - q t, u (al θ t)⟫ < 0 ∧ ⟪z - q t, u (be t)⟫ < 0}

/-- **Guttesen's sofa** (Section 10.7):
`S(q) = P ∩ ⋂_{0 ≤ t ≤ θ} ({z : (z − q(t))·u_α(t) ≤ 1, (z − q(t))·u_β(t) ≤ 1} ∖ W_q(t))`,
with `P = {0 ≤ y ≤ 1}` the strip `Hstrip`. -/
def sofa (θ : ℝ) (q : ℝ → ℝ²) : Set ℝ² :=
  Hstrip ∩ ⋂ t ∈ Icc 0 θ,
    ({z | ⟪z - q t, u (al θ t)⟫ ≤ 1 ∧ ⟪z - q t, u (be t)⟫ ≤ 1} \ wedge θ q t)

/-! ## The differential equation (g:ode) -/

/-- The rotation `J` by `π/2`, `J(x, y) = (−y, x)` (Section 10.7). -/
def rotJ (p : ℝ²) : ℝ² := rot (π / 2) p

/-- A contact phase of Guttesen: the three indicators `(δ_D, δ_B; δ_q) ∈ {0,1}³`, which record
whether `E_D`, `E_B` and `q` are exposed (Section 10.7). -/
structure GPhase where
  /-- `δ_D`: whether `E_D` is exposed. -/
  dD : Bool
  /-- `δ_B`: whether `E_B` is exposed. -/
  dB : Bool
  /-- `δ_q`: whether the inner corner `q` is exposed. -/
  dq : Bool
  deriving DecidableEq

/-- The value `0` or `1` of an indicator. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

namespace GPhase

/-- The phase `(1,0;0)` (phase I). -/
def p100 : GPhase := ⟨true, false, false⟩
/-- The phase `(1,0;1)` (phase II). -/
def p101 : GPhase := ⟨true, false, true⟩
/-- The phase `(0,0;1)` (phase III, and the reduced branch). -/
def p001 : GPhase := ⟨false, false, true⟩
/-- The phase `(0,1;1)` (phase IV). -/
def p011 : GPhase := ⟨false, true, true⟩
/-- The phase `(0,1;0)` (phase V). -/
def p010 : GPhase := ⟨false, true, false⟩

/-- The phase with `δ_D` and `δ_B` exchanged, `(δ_B, δ_D; δ_q)` (Lemma 10.7.5(c)). -/
def swap (P : GPhase) : GPhase := ⟨P.dB, P.dD, P.dq⟩

end GPhase

/-- The matrix `M = (1 + δ_D) u_β u_βᵀ + (1 + δ_B) u_α u_αᵀ` of (g:ode), as the linear map
`p ↦ (1 + δ_D)(u_β·p) u_β + (1 + δ_B)(u_α·p) u_α` (Section 10.7). -/
def matM (θ : ℝ) (P : GPhase) (t : ℝ) (p : ℝ²) : ℝ² :=
  ((1 + ind P.dD) * ⟪u (be t), p⟫) • u (be t) + ((1 + ind P.dB) * ⟪u (al θ t), p⟫) • u (al θ t)

/-- The left side `M q'' + (δ_q J − 2 M J) q' + u_α + u_β` of (g:ode) at time `t`, for velocity
`q1 = q'(t)` and acceleration `q2 = q''(t)` (Section 10.7). -/
def odeLHS (θ : ℝ) (P : GPhase) (t : ℝ) (q1 q2 : ℝ²) : ℝ² :=
  matM θ P t q2 + (ind P.dq • rotJ q1 - (2 : ℝ) • matM θ P t (rotJ q1)) + u (al θ t) + u (be t)

/-- **Equation (g:ode)** (Section 10.7) with phase `P = (δ_D, δ_B; δ_q)` on the open
interval `(a, b)`: `q` is `C²` there and
`M q'' + (δ_q J − 2 M J) q' + u_α + u_β = 0` at every `t ∈ (a, b)`. -/
def PhaseODE (θ : ℝ) (P : GPhase) (q : ℝ → ℝ²) (a b : ℝ) : Prop :=
  ContDiffOn ℝ 2 q (Ioo a b) ∧
    ∀ t ∈ Ioo a b, odeLHS θ P t (deriv q t) (deriv (deriv q) t) = 0

/-! ## The radii -/

/-- The radius `ρ_α = 1 + u_α·q'' + 2 v_α·q'` (Lemma 10.7.2), with
`q' = derivWithin q D` and `q'' = deriv (derivWithin q D)`. -/
def rhoAl (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ :=
  1 + ⟪u (al θ t), deriv (derivWithin q D) t⟫ + 2 * ⟪v (al θ t), derivWithin q D t⟫

set_option linter.unusedVariables false in
/-- The radius `ρ_β = 1 + u_β·q'' + 2 v_β·q'` (Lemma 10.7.2), with
`q' = derivWithin q D` and `q'' = deriv (derivWithin q D)`. (It does not depend on `θ`; the
argument is kept for uniformity with `rhoAl`.) -/
def rhoBe (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ :=
  1 + ⟪u (be t), deriv (derivWithin q D) t⟫ + 2 * ⟪v (be t), derivWithin q D t⟫

/-! ## The reflection -/

/-- `Λ = diag(−1, 1)`, the reflection in the vertical axis (proof of Lemma 10.7.5). -/
def flipX (p : ℝ²) : ℝ² := !₂[-p 0, p 1]

/-- The reflection `𝓡` in the vertical line through `q(θ/2)` (Section 10.7):
`𝓡(x, y) = (2 q_x(θ/2) − x, y)`. -/
def mirrorR (θ : ℝ) (q : ℝ → ℝ²) (z : ℝ²) : ℝ² := !₂[2 * q (θ / 2) 0 - z 0, z 1]

/-- The reflected path `q̃(t) = 𝓡 q(θ − t)` (Lemma 10.7.5). -/
def reflPath (θ : ℝ) (q : ℝ → ℝ²) (t : ℝ) : ℝ² := mirrorR θ q (q (θ - t))

/-! ## Guttesen's two branches -/

/-- `v₀ = (e^{θk} − s²)/(sc)` with `k = c/s` (the reduced branch, Section 10.7). It is
used for `θ ≤ φ* < π/2`, where `c > 0`. -/
def redV0 (θ : ℝ) : ℝ := (exp (θ * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ * cos θ)

/-- The initial velocity `q'(0) = (−(c/s + v₀ c)/s, v₀)` of the reduced branch
(Section 10.7). -/
def redVel0 (θ : ℝ) : ℝ² :=
  !₂[-(cos θ / sin θ + redV0 θ * cos θ) / sin θ, redV0 θ]

/-- **The reduced branch** (`θ ≤ φ*`, Section 10.7): the single phase `(0,0;1)` on
`[0, θ]`, with `q(0) = 0` and `q'(0) = (−(c/s + v₀ c)/s, v₀)`. The path is `C¹` on `[0, θ]`
(the initial velocity is the one-sided derivative at `0`) and solves (g:ode) on `(0, θ)`. -/
structure IsReducedBranch (θ : ℝ) (q : ℝ → ℝ²) : Prop where
  q0 : q 0 = 0
  c1 : ContDiffOn ℝ 1 q (Icc 0 θ)
  vel0 : HasDerivWithinAt q (redVel0 θ) (Icc 0 θ) 0
  ode : PhaseODE θ GPhase.p001 q 0 θ

/-- **The five-phase branch** (`φ* < θ ≤ π/2`, Section 10.7), with cuts
`0 < φ < ψ < θ/2` (Guttesen's `a, b`): `q(0) = 0`; `q` and `q'` are continuous on `[0, θ/2]`
(`C¹` there, with one-sided derivatives at the ends); the phases are `(1,0;0)` on `[0, φ]`,
`(1,0;1)` on `[φ, ψ]` and `(0,0;1)` on `[ψ, θ/2]` (the equation (g:ode) in the open phases); and
the second half is the mirror image, `q(θ − t) = 𝓡 q(t)` for `t ∈ [0, θ/2]`, with `𝓡` the
reflection in the vertical line through `q(θ/2)`. The initial velocity `q'(0)` is free: it is
one of the unknowns of the shooting problem. -/
structure IsFiveBranch (θ φ ψ : ℝ) (q : ℝ → ℝ²) : Prop where
  hφ : 0 < φ
  hφψ : φ < ψ
  hψ : ψ < θ / 2
  q0 : q 0 = 0
  c1 : ContDiffOn ℝ 1 q (Icc 0 (θ / 2))
  odeI : PhaseODE θ GPhase.p100 q 0 φ
  odeII : PhaseODE θ GPhase.p101 q φ ψ
  odeIII : PhaseODE θ GPhase.p001 q ψ (θ / 2)
  mirror : ∀ t ∈ Icc 0 (θ / 2), q (θ - t) = mirrorR θ q (q t)

/-- **(C1)** of (g:cond) (Section 10.7): `[c_α(0)]_y = 0`, for the half path on
`[0, θ/2]`. -/
def ShootC1 (θ : ℝ) (q : ℝ → ℝ²) : Prop := cAl θ (Icc 0 (θ / 2)) q 0 1 = 0

/-- **(C2)** of (g:cond) (Section 10.7): `[q'(θ/2)]_y = 0`, with the velocity of the
half path on `[0, θ/2]` (the left derivative at `θ/2`). -/
def ShootC2 (θ : ℝ) (q : ℝ → ℝ²) : Prop := derivWithin q (Icc 0 (θ / 2)) (θ / 2) 1 = 0

/-- **(C3)** of (g:cond) (Section 10.7): `q(φ) = 𝓡 E_D(ψ)`. -/
def ShootC3 (θ φ ψ : ℝ) (q : ℝ → ℝ²) : Prop :=
  q φ = mirrorR θ q (tailED θ (Icc 0 (θ / 2)) q ψ)

/-- **The shooting conditions (g:cond)** (Section 10.7): (C1), (C2) and (C3). -/
def Shooting (θ φ ψ : ℝ) (q : ℝ → ℝ²) : Prop :=
  ShootC1 θ q ∧ ShootC2 θ q ∧ ShootC3 θ φ ψ q

/-! ## Basic simp lemmas -/

@[simp] theorem ind_true : ind true = 1 := rfl
@[simp] theorem ind_false : ind false = 0 := rfl

@[simp] theorem rotJ_coord_zero (p : ℝ²) : rotJ p 0 = -p 1 := by simp [rotJ]
@[simp] theorem rotJ_coord_one (p : ℝ²) : rotJ p 1 = p 0 := by simp [rotJ]

@[simp] theorem flipX_coord_zero (p : ℝ²) : flipX p 0 = -p 0 := rfl
@[simp] theorem flipX_coord_one (p : ℝ²) : flipX p 1 = p 1 := rfl

@[simp] theorem mirrorR_coord_zero (θ : ℝ) (q : ℝ → ℝ²) (z : ℝ²) :
    mirrorR θ q z 0 = 2 * q (θ / 2) 0 - z 0 := rfl
@[simp] theorem mirrorR_coord_one (θ : ℝ) (q : ℝ → ℝ²) (z : ℝ²) :
    mirrorR θ q z 1 = z 1 := rfl

@[simp] theorem GPhase.swap_dD (P : GPhase) : P.swap.dD = P.dB := rfl
@[simp] theorem GPhase.swap_dB (P : GPhase) : P.swap.dB = P.dD := rfl
@[simp] theorem GPhase.swap_dq (P : GPhase) : P.swap.dq = P.dq := rfl
@[simp] theorem GPhase.swap_swap (P : GPhase) : P.swap.swap = P := rfl

end AngledSofa.Paper.G107
