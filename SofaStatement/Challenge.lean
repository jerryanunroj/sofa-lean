/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file is a modified version of `FormalConjectures/Wikipedia/MovingSofa.lean` of
google-deepmind/formal-conjectures (commit 07633450d6b53c2899c797c7a0c20e2d5666beee).
Changes: the right-angled hallway is generalized to a hallway that turns by an angle `θ`; the
ambidextrous sofa is omitted; the sofas of the paper and its main theorem are added; the file
imports only Mathlib.
-/
import Mathlib

/-!
# The moving sofa problem in a hallway that turns by an angle `θ`

The geometric definitions extend the right-angle conventions of formal-conjectures.
[paper] denotes _The Moving Sofa Problem in Angled Hallways_, cited by its printed numbers.

`AcuteParameters` and `AcuteBounds` are propositions. No witness of either is assumed
by the definitions. All choices use only the defining equations. The main statement
asserts existence and uniqueness separately.
## Conventions

* `ℝ²` is `EuclideanSpace ℝ (Fin 2)`, a point is `!₂[x, y]`.
* `θ` is the **turning angle** in the sense of [paper, Definition 1.1.1]: the first arm runs to the
  left, the second arm runs in the direction `(cos θ, -sin θ)`, and the two directions of travel
  differ by `θ`.  The interior angle of the corner is `π - θ`.
* The inner corner of the hallway is the origin and the outer corner is `(tan (θ / 2), 1)`.
-/

noncomputable section

namespace AngledSofa

open Topology MeasureTheory Real
open scoped unitInterval ENNReal

/-- The Euclidean plane (notation of formal-conjectures). -/
scoped notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The standard orientation of the plane, in which the rotation by a positive angle is
counterclockwise (`Tests.lean`, `rotation_apply_coord`).  Verbatim from formal-conjectures,
`FormalConjecturesForMathlib/Geometry/2d.lean`. -/
instance orientedPlane : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Module.Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- The plane is two-dimensional.  Verbatim from formal-conjectures. -/
instance finrankPlane : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ## The hallway [paper, Definition 1.1.1] -/

/-- The **first arm** of the hallway turning by `θ`: the half-strip
$\{(x, y) : 0 \le y \le 1,\ x \sin\theta + y \cos\theta \le 1\}$, which runs to the left.
For `θ = π / 2` it is $(-\infty, 1] \times [0, 1]$. -/
def firstArm (θ : ℝ) : Set ℝ² :=
  {!₂[x, y] | (x) (y) (_ : x * sin θ + y * cos θ ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1)}

/-- The **second arm** of the hallway turning by `θ`: the half-strip
$\{(x, y) : 0 \le x \sin\theta + y \cos\theta \le 1,\ y \le 1\}$, which runs in the direction
$(\cos\theta, -\sin\theta)$.  For `θ = π / 2` it is $[0, 1] \times (-\infty, 1]$. -/
def secondArm (θ : ℝ) : Set ℝ² :=
  {!₂[x, y] | (x) (y) (_ : 0 ≤ x * sin θ + y * cos θ ∧ x * sin θ + y * cos θ ≤ 1 ∧ y ≤ 1)}

/-- The **hallway turning by `θ`** is the union of its two arms. -/
def hallway (θ : ℝ) : Set ℝ² := firstArm θ ∪ secondArm θ

/-! ## Moving sofas and the sofa constant [paper, Definition 1.1.2] -/

/-- The group of isometries of the plane (notation of formal-conjectures). -/
scoped notation "E(2)" => ℝ² ≃ᵃⁱ[ℝ] ℝ²

/-- The topology on `E(2)`: an isometry is close to another if their values at `0` and their
linear parts are close.  Verbatim from formal-conjectures. -/
instance instTopologicalSpaceE2 : TopologicalSpace E(2) :=
  .induced (·.toAffineIsometry.toContinuousAffineMap) inferInstance

/--
A connected closed set $s$ is a **moving sofa** in the hallway turning by $\theta$, according to
a rigid motion $m : I \to \mathrm{SE}(2)$, if the sofa is initially in the first arm of the
hallway, stays in the hallway, and ends up in the second arm.
As in formal-conjectures, we use $\mathrm{E}(2)$ and rely on continuity and $m(0) = \mathrm{id}$
to ensure that $m$ is in $\mathrm{SE}(2)$.
-/
structure IsMovingSofa (θ : ℝ) (s : Set ℝ²) (m : I → E(2)) : Prop where
  isConnected : IsConnected s
  isClosed : IsClosed s
  continuous : Continuous m
  zero : m 0 = .refl ℝ ℝ²
  initial : s ⊆ firstArm θ
  subset_hallway : ∀ t, m t '' s ⊆ hallway θ
  final : m 1 '' s ⊆ secondArm θ

/-- The **sofa constant** $\mu(\theta)$ is the supremum of the areas of the moving sofas in the
hallway turning by $\theta$. -/
def sofaConstant (θ : ℝ) : ℝ≥0∞ := ⨆ (s : Set ℝ²) (_ : ∃ m, IsMovingSofa θ s m), volume s

/-! ## Sofas cut out by a moving hallway -/

/--
The rigid motion that translates by $p$ and then rotates counterclockwise by $\alpha$.
Verbatim from formal-conjectures.
-/
def rotateTranslate (α : Real.Angle) (p : ℝ²) : E(2) :=
  (AffineIsometryEquiv.vaddConst ℝ p).trans
    (EuclideanGeometry.o.rotation α).toAffineIsometryEquiv

/--
The sofa according to a rotation path $p : [0, \theta] \to \mathbb{R}^2$ is the intersection over
$\alpha \in [0, \theta]$ of hallways each translated by $p(\alpha)$ and then rotated by $\alpha$,
with the special cases that the hallway at $0$ is the first arm and the hallway at $\theta$ is
the second arm.  For `θ = π / 2` this is `sofaOfRotateTranslatePath` of formal-conjectures.
-/
def sofaOfRotateTranslatePath (θ : ℝ) (p : ℝ → ℝ²) : Set ℝ² :=
  rotateTranslate 0 (p 0) '' firstArm θ ∩
  rotateTranslate ↑θ (p θ) '' secondArm θ ∩
  ⋂ α ∈ Set.Icc 0 θ, rotateTranslate α (p α) '' hallway θ

/-! ### From arm lengths to a sofa [paper, Sections 2.4, 7 and 10.1]

Fix the sofa and move the hallway.  When the hallway has turned by `t ∈ [0, θ]`, its two outer
walls have outer unit normals `u_α = (sin (θ - t), cos (θ - t))` and `u_β = (-sin t, cos t)`, and
they meet at the outer corner `y(t)`.  The **arm lengths** `f(t)` and `g(t)` are the distances
from `y(t)` to the points where the two outer walls touch the sofa.  The outer corner moves by
[paper, (10.1)]

  `y' = (g v_α + f v_β) / sin θ`,  `v_α = (-cos (θ - t), sin (θ - t))`,  `v_β = (-cos t, -sin t)`.

All sofas below are symmetric, `g(t) = f(θ - t)`, so one function `f` describes them.
-/

/-- The **outer corner** $y(t)$ of the hallway at time $t$, seen from the sofa, for a symmetric
sofa with arm length $f$: the solution of $y' = (g\,v_\alpha + f\,v_\beta)/\sin\theta$,
$g(t) = f(\theta - t)$ [paper, (10.1)], with $y(0) = (\tan\frac\theta2, 1)$.

The paper normalizes $y(0) = (0, 1)$ instead; our sofas are the translates by
$(\tan\frac\theta2, 0)$ of those of the paper, so that at time $0$ the hallway is `hallway θ`
itself, as in formal-conjectures. -/
def outerCorner (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ² :=
  !₂[tan (θ / 2) - (∫ x in (0 : ℝ)..t, (f (θ - x) * cos (θ - x) + f x * cos x)) / sin θ,
     1 + (∫ x in (0 : ℝ)..t, (f (θ - x) * sin (θ - x) - f x * sin x)) / sin θ]

/-- The **inner corner** $q(t) = y(t) - w(t)$ of the hallway at time $t$, where
$w(t) = u_\beta - \tau v_\beta = (\tau\cos t - \sin t,\ \cos t + \tau\sin t)$ and
$\tau = \tan\frac\theta2$ [paper, Lemma 2.4.2]. -/
def innerCorner (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ² :=
  outerCorner θ f t - !₂[tan (θ / 2) * cos t - sin t, cos t + tan (θ / 2) * sin t]

/-- The rotation path of the hallway: at time $t$ the hallway is rotated by $t$ and translated
so that its outer corner $(\tan\frac\theta2, 1)$ lands on `outerCorner θ f t`
(`Tests.lean`, `rotateTranslate_pathOfArm_outerCorner`). -/
def pathOfArm (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ² :=
  EuclideanGeometry.o.rotation ↑(-t) (outerCorner θ f t) - !₂[tan (θ / 2), 1]

/-- The symmetric sofa with arm length $f$: the set cut out by the hallway as it moves along
`pathOfArm θ f`.  In the notation of [paper, Section 5] it is $K \setminus \mathcal N(K)$ for the
cap $K$ with arm lengths $f(t)$ and $f(\theta - t)$ ([paper, Theorem 5.3.6]), translated by
$(\tan\frac\theta2, 0)$. -/
def sofaOfArm (θ : ℝ) (f : ℝ → ℝ) : Set ℝ² :=
  sofaOfRotateTranslatePath θ (pathOfArm θ f)

/-! ## The one-phase sofa `S_θ`, for `θ ≤ φ*` [paper, Section 8] -/

/-- The arm length of the one-phase cap $K_\theta$ [paper, Section 8.4]:
$f_\theta(t) = \dfrac{e^{t\cot\theta} - 1 + \cos\theta}{\sin\theta\cos\theta}$. -/
def onePhaseArm (θ t : ℝ) : ℝ :=
  (exp (cos θ / sin θ * t) - 1 + cos θ) / (sin θ * cos θ)

/-- The **one-phase sofa** $S_\theta = K_\theta \setminus \mathcal N(K_\theta)$
[paper, Proposition 8.4.1, Theorem 8.1.3]. -/
def onePhaseSofa (θ : ℝ) : Set ℝ² := sofaOfArm θ (onePhaseArm θ)

/-- $A_1(\theta) = \dfrac{e^{\theta\cot\theta} - \sin^2\theta}{\sin\theta\cos^2\theta}
- \dfrac{\theta}{\cos\theta}$, the area of the one-phase sofa [paper, Main Theorem]. -/
def A₁ (θ : ℝ) : ℝ :=
  (exp (θ * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ * cos θ ^ 2) - θ / cos θ

/-! ## The critical angle `φ*` [paper, Lemma 8.6.1] -/

/-- The equation of the critical angle: `x` is a zero in $(0, \pi/2)$ of
$\zeta(x) = x \cot x - \ln(1 + 2\cos x - \cos^2 x)$. -/
def PhiStarSpec (x : ℝ) : Prop :=
  0 < x ∧ x < π / 2 ∧ x * (cos x / sin x) - log (1 + 2 * cos x - cos x ^ 2) = 0

/-- The **critical angle** $\varphi^* = 1.2026766\ldots = 68.90829\ldots^\circ$. -/
def φStar : ℝ := Classical.epsilon PhiStarSpec

/-! ## The five-phase sofa `G_θ`, for `φ* < θ ≤ π / 2` [paper, Section 10]

The five-phase cap with phase angles `0 < φ < ψ < θ / 2` is the symmetric cap whose arm length
`f` solves, with `g(t) = f(θ - t)`, `s = sin θ`, `c = cos θ`, `τ = tan (θ / 2)`,
`F = (f - τ) / s` and `G = (g - τ) / s` [paper, (10.1) and Definition 10.2.1]:

  `f' = (g + c f) / s - ρ_α`,   `f(0) = 1 / s`,

  phase            | I: `[0, φ]` | II, III: `[φ, θ - ψ]` | IV: `[θ - ψ, θ - φ]` | V: `[θ - φ, θ]`
  `ρ_α`            | `0`         | `G`                   | `(1 + G) / 2`        | `1 / 2`
  `ρ_β`            | `1 / 2`     | `(1 + F) / 2`, `F`    | `F`                  | `0`

[paper, Proposition 10.2.2] solves these equations in closed form.  The printed formulas for phases
II to IV divide by `cos θ` and are singular at `θ = π / 2`; here the same solutions are written
by variation of constants, which is valid for every `θ` (`Tests.lean` proves that the functions
below satisfy the differential equations above, and that `fMid` is the printed closed form
when `cos θ ≠ 0`).
-/

/-- `linODE k r t₀ a` is the solution of the linear differential equation `f' = k * f + r` with
`f t₀ = a` (`Tests.lean`, `linODE_self` and `hasDerivAt_linODE`). -/
def linODE (k : ℝ) (r : ℝ → ℝ) (t₀ a t : ℝ) : ℝ :=
  exp (k * (t - t₀)) * a + ∫ x in t₀..t, exp (k * (t - x)) * r x

/-- The arm length in phase I [paper, Proposition 10.2.2]:
$f(t) = \dfrac{1 + \cos t}{2\sin\theta} + \lambda \sin t$.  It solves `f' = (g + c f) / s`,
`g' = 1 / 2 - (f + c g) / s`, `f(0) = 1 / s`, where `g = gI`; `lam` is the free constant. -/
def fI (θ lam t : ℝ) : ℝ :=
  (1 + cos t) / (2 * sin θ) + lam * sin t

/-- The other arm length in phase I, $g = \sin\theta\, f' - \cos\theta\, f$:
$g(t) = -\dfrac{\sin t}{2} - \dfrac{\cos\theta\,(1 + \cos t)}{2\sin\theta}
+ \lambda\sin(\theta - t)$.  By symmetry, $f(t) = g_{\mathrm I}(\theta - t)$ in phase V. -/
def gI (θ lam t : ℝ) : ℝ :=
  -sin t / 2 - cos θ * (1 + cos t) / (2 * sin θ) + lam * sin (θ - t)

/-- The arm length in phases II and III: the solution of `f' = k f + τ / s`, `k = cot θ`, that
continues `fI` at `t = φ` (there `ρ_α = G`, so `f' = (g + c f) / s - (g - τ) / s`). -/
def fMid (θ φ lam t : ℝ) : ℝ :=
  linODE (cos θ / sin θ) (fun _ => tan (θ / 2) / sin θ) φ (fI θ lam φ) t

/-- The arm length in phase IV: the solution of `f' = k f + (g + τ) / (2 s) - 1 / 2` that
continues `fMid` at `t = θ - ψ` (there `ρ_α = (1 + G) / 2`).  In this phase
`g t = f (θ - t) = fMid (θ - t)`, because `θ - t ∈ [φ, ψ]` lies in phase II. -/
def fIV (θ φ ψ lam t : ℝ) : ℝ :=
  linODE (cos θ / sin θ)
    (fun x => (fMid θ φ lam (θ - x) + tan (θ / 2)) / (2 * sin θ) - 1 / 2)
    (θ - ψ) (fMid θ φ lam (θ - ψ)) t

/-- The arm length $f$ of the **five-phase cap** with phase angles $\varphi < \psi$ and phase-I
constant $\lambda$ [paper, Definition 10.2.1 and Proposition 10.2.2]. -/
def fivePhaseArm (θ φ ψ lam t : ℝ) : ℝ :=
  if t ≤ φ then fI θ lam t
  else if t ≤ θ - ψ then fMid θ φ lam t
  else if t ≤ θ - φ then fIV θ φ ψ lam t
  else gI θ lam (θ - t)

/-- The **tail point** $E_B(t) = c_\alpha(t) - u_\alpha(t) = y(t) - f(t)\,v_\alpha(t) -
u_\alpha(t)$: the point of the inner wall with normal $u_\alpha$ opposite to the contact point
$c_\alpha(t)$ [paper, Definition 10.2.3]. -/
def tailB (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ² :=
  outerCorner θ f t - !₂[sin (θ - t) - f t * cos (θ - t), cos (θ - t) + f t * sin (θ - t)]

/-- The scalar junction and the two coordinates of the matching equation. -/
def gerverTypeMatch (θ φ ψ lam : ℝ) : Prop :=
  fIV θ φ ψ lam (θ - φ) = gI θ lam φ ∧
  innerCorner θ (fivePhaseArm θ φ ψ lam) φ = tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ)

/-- The full cut domain of [paper, Proposition 10.5.2]. No sign tests on the arms. -/
def GerverTypeRoot (θ φ ψ lam : ℝ) : Prop :=
  0 < φ ∧ φ < ψ ∧ ψ < θ / 2 ∧ gerverTypeMatch θ φ ψ lam

/--
The equations for the constants $\varphi$, $\psi$, $\lambda$ of the five-phase sofa, in the
style of `ABφθSpec` of formal-conjectures.  With $f$ the five-phase arm length:

* $0 < \varphi < \psi < \theta/2$ [paper, Definition 10.2.1];
* $\tau \le f(\varphi)$ and $\tau \le f(\theta - \varphi)$, the analogues of `0 ≤ A` and
  `0 ≤ B` in `ABφθSpec` (at `θ = π / 2`, `A = f φ - 1` and `B = f (π / 2 - φ) - 1`); they hold
  for the sofa of the paper by [paper, Lemma 10.6.1];
* $f$ is continuous at $\theta - \varphi$, which fixes $\lambda$ [paper, Proposition 10.2.2]
  (continuity at $\varphi$ and at $\theta - \psi$ is built into `fMid` and `fIV`);
* the **matching equation** $q(\varphi) = E_B(\theta - \psi)$ [paper, (10.3)]: the core of the path
  of the inner corner starts where the tail ends.
-/
def FivePhaseSpec (θ φ ψ lam : ℝ) : Prop :=
  0 < φ ∧ φ < ψ ∧ ψ < θ / 2 ∧
  tan (θ / 2) ≤ fivePhaseArm θ φ ψ lam φ ∧
  tan (θ / 2) ≤ fivePhaseArm θ φ ψ lam (θ - φ) ∧
  gerverTypeMatch θ φ ψ lam

theorem FivePhaseSpec.root {θ φ ψ lam : ℝ} (h : FivePhaseSpec θ φ ψ lam) :
    GerverTypeRoot θ φ ψ lam :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

/-- The **five-phase sofa** with constants $\varphi$, $\psi$, $\lambda$
[paper, Definition 10.2.3]. -/
def fivePhaseSofa (θ φ ψ lam : ℝ) : Set ℝ² := sofaOfArm θ (fivePhaseArm θ φ ψ lam)

/-- All three coordinates are determined by the matching and continuity equations. -/
def acuteTriple (θ : ℝ) (c : ℝ × ℝ × ℝ) : Prop := GerverTypeRoot θ c.1 c.2.1 c.2.2

/-- A total selector. Its defining predicate contains no area or motion assertion. -/
def fivePhaseConstants (θ : ℝ) : ℝ × ℝ × ℝ := Classical.epsilon (acuteTriple θ)

/-- **The sofa $G_\theta$** of the paper: the one-phase sofa $S_\theta$ for $\theta \le \varphi^*$
and the five-phase sofa for $\varphi^* < \theta \le \pi/2$.  At $\theta = \pi/2$ it is Gerver's
sofa. -/
def G (θ : ℝ) : Set ℝ² :=
  if θ ≤ φStar then onePhaseSofa θ
  else fivePhaseSofa θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
    (fivePhaseConstants θ).2.2

/-- Parameter claims in the acute and right-angle range, including the strict root domain. -/
structure AcuteParameters : Prop where
  phiUnique : ∃! x : ℝ, PhiStarSpec x
  fiveUnique : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∃! c, acuteTriple θ c
  admissible : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam,
    GerverTypeRoot θ φ ψ lam → FivePhaseSpec θ φ ψ lam

theorem phiStarSpec_φStar (p : AcuteParameters) : PhiStarSpec φStar :=
  Classical.epsilon_spec p.phiUnique.exists

theorem φStar_pos (p : AcuteParameters) : 0 < φStar := (phiStarSpec_φStar p).1

theorem φStar_lt_pi_div_two (p : AcuteParameters) : φStar < π / 2 :=
  (phiStarSpec_φStar p).2.1

theorem PhiStarSpec.eq_φStar {x : ℝ} (h : PhiStarSpec x) (p : AcuteParameters) : x = φStar :=
  p.phiUnique.unique h (phiStarSpec_φStar p)

theorem fivePhaseSpec_fivePhaseConstants (p : AcuteParameters) {θ : ℝ}
    (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    FivePhaseSpec θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 :=
  p.admissible θ h₀ h₁ _ _ _ (Classical.epsilon_spec (p.fiveUnique θ h₀ h₁).exists)

theorem FivePhaseSpec.eq_fivePhaseConstants {θ φ ψ lam : ℝ} (h : FivePhaseSpec θ φ ψ lam)
    (p : AcuteParameters) (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    (φ, ψ, lam) = fivePhaseConstants θ :=
  (p.fiveUnique θ h₀ h₁).unique h.root (fivePhaseSpec_fivePhaseConstants p h₀ h₁).root

/-- Separate mathematical inputs to the assembly proof. Existence of parameters
is already part of the statement, independently of the value of the supremum. -/
structure AcuteBounds : Prop where
  one : ∀ θ : ℝ, 0 < θ → θ ≤ φStar →
    (∃ m, IsMovingSofa θ (onePhaseSofa θ) m) ∧
    volume (onePhaseSofa θ) = ENNReal.ofReal (A₁ θ) ∧
    sofaConstant θ = ENNReal.ofReal (A₁ θ)
  five : ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 →
    ∃ φ ψ lam, FivePhaseSpec θ φ ψ lam ∧
      (∃ m, IsMovingSofa θ (fivePhaseSofa θ φ ψ lam) m) ∧
      sofaConstant θ = volume (fivePhaseSofa θ φ ψ lam)

theorem G_optimal (p : AcuteParameters) (b : AcuteBounds) {θ : ℝ}
    (h₀ : 0 < θ) (h₁ : θ ≤ π / 2) :
    (∃ m, IsMovingSofa θ (G θ) m) ∧ sofaConstant θ = volume (G θ) := by
  by_cases h : θ ≤ φStar
  · rw [G, if_pos h]
    obtain ⟨hm, ha, hv⟩ := b.one θ h₀ h
    exact ⟨hm, hv.trans ha.symm⟩
  · obtain ⟨φ, ψ, lam, hs, hm, hv⟩ := b.five θ (not_le.mp h) h₁
    rw [G, if_neg h, ← hs.eq_fivePhaseConstants p (not_le.mp h) h₁]
    exact ⟨hm, hv⟩

theorem sofaConstant_eq_volume_G (p : AcuteParameters) (b : AcuteBounds) {θ : ℝ}
    (h₀ : 0 < θ) (h₁ : θ ≤ π / 2) : sofaConstant θ = volume (G θ) :=
  (G_optimal p b h₀ h₁).2

theorem isMovingSofa_G (p : AcuteParameters) (b : AcuteBounds) {θ : ℝ}
    (h₀ : 0 < θ) (h₁ : θ ≤ π / 2) : ∃ m, IsMovingSofa θ (G θ) m :=
  (G_optimal p b h₀ h₁).1

end AngledSofa
