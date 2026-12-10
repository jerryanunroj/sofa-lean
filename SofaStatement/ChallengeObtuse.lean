import SofaStatement.Challenge

/-!
# Obtuse angles

The selectors below use the matching equations alone. The paper [paper]
uses the interval with endpoints `arccos (-1/3)` and `arccos (-4/5)`.
`ObtuseParameters` states the root and phase-order assertions, and `ObtuseBounds`
lists the geometric and area assertions used to assemble the conclusion.
-/

noncomputable section

namespace AngledSofa

open Topology MeasureTheory Real
open scoped unitInterval ENNReal

/-! ## The teardrop [paper, Section 14.1]

The teardrop is described in its own frame: it lies in the strip `|y| ≤ 1 / 2`, its tip is the
origin, and it extends to the left.  Its boundary consists of two arcs `A` and `C` from the tip,
with radii of curvature `ρA` and `ρC`, two horizontal edges, and the path `q` of the inner
corner of the hallway.  With `γ = π - θ`, the parameter `t` runs over `[0, γ]`.
-/

namespace Teardrop

/-- $\hat\sigma = \sqrt{4 - \cos^2\theta}$. -/
def sigmaHat (θ : ℝ) : ℝ := sqrt (4 - cos θ ^ 2)

/-- The frequency $\nu = \hat\sigma / \sin\theta$. -/
def ν (θ : ℝ) : ℝ := sigmaHat θ / sin θ

/-- $\chi = \sqrt{(2 + \cos\theta)/(2 - \cos\theta)}$. -/
def χ (θ : ℝ) : ℝ := sqrt ((2 + cos θ) / (2 - cos θ))

/-- $X = (\pi - \theta)\,\hat\sigma / (2\sin\theta)$. -/
def X (θ : ℝ) : ℝ := (π - θ) * sigmaHat θ / (2 * sin θ)

/-- $m = \dfrac{-3\cos\theta}{2\,(2 + \cos\theta)\sin^2\theta\,(\cos X + \chi\sin X)}$. -/
def m (θ : ℝ) : ℝ :=
  -3 * cos θ / (2 * (2 + cos θ) * sin θ ^ 2 * (cos (X θ) + χ θ * sin (X θ)))

/-- The radius of curvature of the arc `A` [paper, Definition 14.1.2]:
$\varrho_A(t) = \dfrac1{2 + \cos\theta} + m\,(\cos\nu\tau + \chi\sin\nu\tau)$ with
$\tau = t - \frac{\pi - \theta}2$. -/
def ρA (θ t : ℝ) : ℝ :=
  1 / (2 + cos θ) +
    m θ * (cos (ν θ * (t - (π - θ) / 2)) + χ θ * sin (ν θ * (t - (π - θ) / 2)))

/-- The radius of curvature of the arc `C`: $\varrho_C(t) = \varrho_A(\pi - \theta - t)$. -/
def ρC (θ t : ℝ) : ℝ := ρA θ (π - θ - t)

/-- The arc $A(t) = \int_0^t \varrho_A\,v_1$, with $v_1(x) = (\cos(\theta + x), \sin(\theta + x))$. -/
def A (θ t : ℝ) : ℝ² :=
  !₂[∫ x in (0 : ℝ)..t, ρA θ x * cos (θ + x), ∫ x in (0 : ℝ)..t, ρA θ x * sin (θ + x)]

/-- The arc $C(t) = -\int_t^{\pi - \theta} \varrho_C\,v_2$, with $v_2(x) = (\cos x, \sin x)$. -/
def C (θ t : ℝ) : ℝ² :=
  !₂[-∫ x in t..(π - θ), ρC θ x * cos x, -∫ x in t..(π - θ), ρC θ x * sin x]

/-- The path of the inner corner: $q(t) = q_0 - (A(t) - A(0)) - (C(t) - C(0))$, with
$q_0 = \big(-\frac{2 - \cos\theta}{2\sin\theta}, \frac12\big)$ and $A(0) = 0$. -/
def q (θ t : ℝ) : ℝ² :=
  !₂[-(2 - cos θ) / (2 * sin θ), 1 / 2] - A θ t - (C θ t - C θ 0)

end Teardrop

/-- The **teardrop** $T_\theta$ [paper, Definition 14.1.2]: the region bounded by the path `q`, the
arcs `C` and `A`, and the two horizontal edges that join them.  This region is convex
[paper, Lemma 14.2.5], so it is the convex hull of the three curves. -/
def teardrop (θ : ℝ) : Set ℝ² :=
  convexHull ℝ (Teardrop.A θ '' Set.Icc 0 (π - θ) ∪ Teardrop.C θ '' Set.Icc 0 (π - θ) ∪
    Teardrop.q θ '' Set.Icc 0 (π - θ))

/-- The area of the teardrop [paper, Theorem 14.1.3, in an equivalent form]:
$\mathsf T(\theta) = \dfrac{\pi - \theta}{2 + c} + \dfrac{(2 + c)(1 - 2c)\hat\sigma\cos X +
(4 - 4c - c^2 - 2c^3)\sin X}{4s\,(2 + c)\,(\hat\sigma\cos X + (2 + c)\sin X)}$,
with $c = \cos\theta$, $s = \sin\theta$. -/
def Tarea (θ : ℝ) : ℝ :=
  (π - θ) / (2 + cos θ) +
    ((2 + cos θ) * (1 - 2 * cos θ) * Teardrop.sigmaHat θ * cos (Teardrop.X θ) +
        (4 - 4 * cos θ - cos θ ^ 2 - 2 * cos θ ^ 3) * sin (Teardrop.X θ)) /
      (4 * sin θ * (2 + cos θ) *
        (Teardrop.sigmaHat θ * cos (Teardrop.X θ) + (2 + cos θ) * sin (Teardrop.X θ)))

/-! ## The middle phase [paper, Section 13.4]

In the middle phase of the sofas `G_θ` for `θ > θ₁ = 93.75…°` both inner walls and the inner
corner touch the sofa: `ρ_α = (1 + G) / 2` and `ρ_β = (1 + F) / 2`.  The arm length then solves
a linear system with rates `± κ₃`, where `κ₃² = (4 c² - 1) / (4 s²)` changes sign at `θ = 120°`.
The paper writes the solution with the functions `C₀ = cosh κ₃ ξ`, `S₁ = sinh κ₃ ξ / κ₃` and
`C₂ = (cosh κ₃ ξ - 1) / κ₃²`, read as entire functions of `κ₃²`.  Here `C₀` is defined by cases
and `S₁`, `C₂` by integration, which is valid for every sign of `κ₃²`, also `κ₃ = 0`.
-/

/-- $\kappa_3^2 = \dfrac{4\cos^2\theta - 1}{4\sin^2\theta}$; negative for $\theta < 120^\circ$. -/
def kappa3Sq (θ : ℝ) : ℝ := (4 * cos θ ^ 2 - 1) / (4 * sin θ ^ 2)

/-- $K_0 = \dfrac{c\,(1 - c)(\frac12 - c)}{2 s^3}$. -/
def K₀ (θ : ℝ) : ℝ := cos θ * (1 - cos θ) * (1 / 2 - cos θ) / (2 * sin θ ^ 3)

/-- $C_0(\xi) = \cosh\kappa_3\xi$, which is $\cos|\kappa_3|\xi$ when $\kappa_3^2 < 0$. -/
def C₀ (θ ξ : ℝ) : ℝ :=
  if 0 ≤ kappa3Sq θ then cosh (sqrt (kappa3Sq θ) * ξ) else cos (sqrt (-kappa3Sq θ) * ξ)

/-- $S_1(\xi) = \sinh(\kappa_3\xi)/\kappa_3 = \int_0^\xi C_0$. -/
def S₁ (θ ξ : ℝ) : ℝ := ∫ x in (0 : ℝ)..ξ, C₀ θ x

/-- $C_2(\xi) = (\cosh\kappa_3\xi - 1)/\kappa_3^2 = \int_0^\xi S_1$. -/
def C₂ (θ ξ : ℝ) : ℝ := ∫ x in (0 : ℝ)..ξ, S₁ θ x

/-- The arm length in the middle phase [paper, Definitions 13.4.3 and 13.5.1]:
$f = p_c + D\,C_2(\xi) + \dfrac{sD}{c - \frac12}S_1(\xi)$, $\xi = t - \frac\theta2$, with
$p_c = (P_2 - K_0C_2(h))/C_0(h)$ and $D = (\kappa_3^2P_2 + K_0)/C_0(h)$.  It is the solution of
`f' = (g + c f) / s - ρ_α`, `ρ_α = (1 + G) / 2`, `g(ξ) = f(-ξ)`, whose even part takes the value
`P₂` at `ξ = ± h`. -/
def armMiddle (θ h P₂ ξ : ℝ) : ℝ :=
  (P₂ - K₀ θ * C₂ θ h) / C₀ θ h + (kappa3Sq θ * P₂ + K₀ θ) / C₀ θ h * C₂ θ ξ +
    sin θ * ((kappa3Sq θ * P₂ + K₀ θ) / C₀ θ h) / (cos θ - 1 / 2) * S₁ θ ξ

/-! ## The three-phase sofa, for `θ₂ ≤ θ ≤ θc` [paper, Section 13.4] -/

/-- The phase-I constant of the three-phase sofa: $\lambda = \dfrac{1 - 2c - \cos t_1}{2s\sin t_1}$,
chosen so that $f_{\mathrm I}(t_1) = \tau$ (the matching equation $E_\alpha(t_1) = q(t_1)$). -/
def lam3 (θ t₁ : ℝ) : ℝ := (1 - 2 * cos θ - cos t₁) / (2 * sin θ * sin t₁)

/-- The arm length of the **three-phase cap** with switching angle $t_1$
[paper, Definition 13.4.3]: phase I on $[0, t_1]$, the middle phase on $[t_1, \theta - t_1]$ with
$h = \frac\theta2 - t_1$ and $P_2 = (\tau + g_{\mathrm I}(t_1))/2$, and the mirror image of
phase I on $[\theta - t_1, \theta]$. -/
def threePhaseArm (θ t₁ t : ℝ) : ℝ :=
  if t ≤ t₁ then fI θ (lam3 θ t₁) t
  else if t ≤ θ - t₁ then
    armMiddle θ (θ / 2 - t₁) ((tan (θ / 2) + gI θ (lam3 θ t₁) t₁) / 2) (t - θ / 2)
  else gI θ (lam3 θ t₁) (θ - t)

/-- The equation for the switching angle $t_1$ of the three-phase sofa
[paper, Definition 13.4.3, (13.11)]: $0 < t_1 < \theta/2$ and, with $\gamma_1 = g_{\mathrm I}(t_1)$
and $h = \frac\theta2 - t_1$,
$(\gamma_1 - \tau)\,s\,C_0(h) - S_1(h)\big[(c + \tfrac12)(\tau + \gamma_1) + \tau - s\big] = 0$.
It says that the arm length is continuous at $t_1$. -/
def ThreePhaseSpec (θ t₁ : ℝ) : Prop :=
  0 < t₁ ∧ t₁ < θ / 2 ∧
  (gI θ (lam3 θ t₁) t₁ - tan (θ / 2)) * sin θ * C₀ θ (θ / 2 - t₁) -
    S₁ θ (θ / 2 - t₁) *
      ((cos θ + 1 / 2) * (tan (θ / 2) + gI θ (lam3 θ t₁) t₁) + tan (θ / 2) - sin θ) = 0

/-- The analytic range in [paper, Theorem 13.6.1]. -/
def threePhaseRange : Set ℝ := Set.Icc (arccos (-(1 / 3))) (arccos (-(4 / 5)))

/-- The switching angle is selected solely by its equation. -/
def threePhaseAngle (θ : ℝ) : ℝ := Classical.epsilon (ThreePhaseSpec θ)

/-- The **three-phase sofa** with switching angle $t_1$ [paper, Theorem 13.4.5]. -/
def threePhaseSofa (θ t₁ : ℝ) : Set ℝ² := sofaOfArm θ (threePhaseArm θ t₁)

/-- The area of the three-phase sofa [paper, (13.4)]: $\int_0^\theta \rho_\beta\,(1 + \cos t)\,dt$
with $\rho_\beta = \frac12$ on $[0, t_1)$, $\frac{1 + F}2$ on $[t_1, \theta - t_1]$ and $0$
afterward, where $F = (f - \tau)/s$. -/
def threePhaseArea (θ t₁ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..t₁, 1 / 2 * (1 + cos t)) +
    ∫ t in t₁..(θ - t₁),
      (1 + (threePhaseArm θ t₁ t - tan (θ / 2)) / sin θ) / 2 * (1 + cos t)

/-! ## The angle `θ₂` [paper, Theorem 13.6.1] -/

/-- The equation of $\theta_2$: the angle of $I_3$ at which $G(t_1) = 1$, that is
$g_{\mathrm I}(t_1) - \tau = s$.  Below it the three-phase sofa is replaced by the five-phase
sofa. -/
def Theta2Spec (x : ℝ) : Prop :=
  x ∈ threePhaseRange ∧
    ∃ t₁, ThreePhaseSpec x t₁ ∧ gI x (lam3 x t₁) t₁ - tan (x / 2) = sin x

/-- $\theta_2 = 109.7212381120508\ldots^\circ$. -/
def θ₂ : ℝ := Classical.epsilon Theta2Spec

/-! ## The five-phase sofa, for `π / 2 < θ < θ₂` [paper, Section 13.5]

The phase angles are `0 < φ < ψ < θ - φ`.  If `ψ < θ / 2` (*Gerver type*, `θ < θ₁`) the phases
are those of `Challenge.lean`, and the arm length and the spec are `fivePhaseArm` and
`FivePhaseSpec`.  If `ψ ≥ θ / 2` (*obtuse type*) the phases are
`[0, φ]`, `[φ, θ - ψ]`, `[θ - ψ, ψ]`, `[ψ, θ - φ]`, `[θ - φ, θ]`, and the middle one is the
middle phase above.
-/

/-- The other arm length in phase II: the solution of `g' = -k g + A₀ - f / (2 s)`,
`A₀ = 1 / 2 - τ / (2 s)`, with `f = fMid`, that continues `gI` at `φ` [paper, (13.14), (13.15)]
(there `ρ_β = (1 + F) / 2`). -/
def gII (θ φ lam t : ℝ) : ℝ :=
  linODE (-(cos θ / sin θ))
    (fun x => 1 / 2 - tan (θ / 2) / (2 * sin θ) - fMid θ φ lam x / (2 * sin θ))
    φ (gI θ lam φ) t

/-- The arm length of the five-phase cap of obtuse type [paper, Definition 13.5.1], with
$h = \psi - \frac\theta2$ and $P_2 = (f_2 + g_2)/2$, $f_2 = f(\theta - \psi)$,
$g_2 = g(\theta - \psi)$. -/
def obtuseTypeArm (θ φ ψ lam t : ℝ) : ℝ :=
  if t ≤ φ then fI θ lam t
  else if t ≤ θ - ψ then fMid θ φ lam t
  else if t ≤ ψ then
    armMiddle θ (ψ - θ / 2) ((fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) / 2) (t - θ / 2)
  else if t ≤ θ - φ then gII θ φ lam (θ - t)
  else gI θ lam (θ - t)

/-- The junction and matching equations for the second order of the cuts. -/
def obtuseTypeMatch (θ φ ψ lam : ℝ) : Prop :=
  (fMid θ φ lam (θ - ψ) - gII θ φ lam (θ - ψ)) * sin θ * C₀ θ (ψ - θ / 2) +
    S₁ θ (ψ - θ / 2) *
      ((cos θ + 1 / 2) * (fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) + tan (θ / 2) - sin θ)
    = 0 ∧
  innerCorner θ (obtuseTypeArm θ φ ψ lam) φ = tailB θ (obtuseTypeArm θ φ ψ lam) (θ - ψ)

/-- The positive-length domain includes the collapsed middle phase at θ₁. -/
def ObtuseTypeRoot (θ φ ψ lam : ℝ) : Prop :=
  0 < φ ∧ θ / 2 ≤ ψ ∧ ψ < θ - φ ∧ obtuseTypeMatch θ φ ψ lam

/--
The equations for the constants of the five-phase sofa of obtuse type
[paper, Definition 13.5.1]:

* $0 < \varphi$ and $\theta/2 \le \psi < \theta - \varphi$.  The last inequality is strict, as
  in the paper ($L = \theta - \psi - \varphi > 0$): for $\psi = \theta - \varphi$ the equations
  below are those of the three-phase sofa (`TestsObtuse.lean`,
  `ThreePhaseSpec.obtuseTypeSpec_equations`), which is not a five-phase sofa;
* $\tau \le f(\varphi)$ and $\tau \le f(\theta - \varphi)$, as in `FivePhaseSpec`; for the sofa of
  the paper, $F(\varphi) > 0$ and $G(\varphi) > 1$ ([paper, Remark 13.5.5(ii)]);
* the junction equation (J$_{\rm O}$), which says that $f$ is continuous at $\theta - \psi$ and
  at $\psi$:
  $(f_2 - g_2)\,s\,C_0(h) + S_1(h)\big[(c + \tfrac12)(f_2 + g_2) + \tau - s\big] = 0$;
* the matching equation $q(\varphi) = E_\alpha(\theta - \psi)$ (equations (R), (I) of [paper, Definition 13.5.1]).
-/
def ObtuseTypeSpec (θ φ ψ lam : ℝ) : Prop :=
  0 < φ ∧ θ / 2 ≤ ψ ∧ ψ < θ - φ ∧
  tan (θ / 2) ≤ obtuseTypeArm θ φ ψ lam φ ∧
  tan (θ / 2) ≤ obtuseTypeArm θ φ ψ lam (θ - φ) ∧
  obtuseTypeMatch θ φ ψ lam

theorem ObtuseTypeSpec.root {θ φ ψ lam : ℝ} (h : ObtuseTypeSpec θ φ ψ lam) :
    ObtuseTypeRoot θ φ ψ lam :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

/-- The arm length of the five-phase cap, of either type. -/
def obtuseFivePhaseArm (θ φ ψ lam t : ℝ) : ℝ :=
  if ψ < θ / 2 then fivePhaseArm θ φ ψ lam t else obtuseTypeArm θ φ ψ lam t

/-- The equations for the constants $\varphi$, $\psi$, $\lambda$ of the five-phase sofa:
`FivePhaseSpec` (Gerver type, $\psi < \theta/2$) or `ObtuseTypeSpec` (obtuse type,
$\psi \ge \theta/2$). -/
def ObtuseFivePhaseSpec (θ φ ψ lam : ℝ) : Prop :=
  FivePhaseSpec θ φ ψ lam ∨ ObtuseTypeSpec θ φ ψ lam

/-- The **five-phase sofa** for an obtuse angle [paper, Theorem 13.5.4]. -/
def obtuseFivePhaseSofa (θ φ ψ lam : ℝ) : Set ℝ² := sofaOfArm θ (obtuseFivePhaseArm θ φ ψ lam)

/-! ## Five-phase solutions and the two transitions -/

/-- Either order of the cuts on the full domain of [paper, Theorem 13.6.3].
The unknowns are the cuts and the phase-I constant. The arm signs are conclusions. -/
def obtuseTriple (θ : ℝ) (c : ℝ × ℝ × ℝ) : Prop :=
  GerverTypeRoot θ c.1 c.2.1 c.2.2 ∨ ObtuseTypeRoot θ c.1 c.2.1 c.2.2

theorem ObtuseFivePhaseSpec.root {θ φ ψ lam : ℝ} (h : ObtuseFivePhaseSpec θ φ ψ lam) :
    obtuseTriple θ (φ, ψ, lam) :=
  h.imp FivePhaseSpec.root ObtuseTypeSpec.root

def obtuseFivePhaseConstants (θ : ℝ) : ℝ × ℝ × ℝ :=
  Classical.epsilon (obtuseTriple θ)

/-- The continuous family starts at the acute right-angle solution. -/
def IsGerverBranch (b : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContinuousOn b (Set.Ico (π / 2) θ₂) ∧ b (π / 2) = fivePhaseConstants (π / 2) ∧
    ∀ θ ∈ Set.Ico (π / 2) θ₂, ObtuseFivePhaseSpec θ (b θ).1 (b θ).2.1 (b θ).2.2

/-- The two middle cuts meet at the midpoint of the turn. -/
def Theta1Spec (x : ℝ) : Prop :=
  π / 2 < x ∧ x < θ₂ ∧ (obtuseFivePhaseConstants x).2.1 = x / 2

def θ₁ : ℝ := Classical.epsilon Theta1Spec

/-- **The sofa $G_\theta$**, for $\pi/2 < \theta \le \theta_c$: the five-phase sofa on the Gerver
branch for $\theta < \theta_2$ and the three-phase sofa for $\theta \ge \theta_2$. -/
def Gobtuse (θ : ℝ) : Set ℝ² :=
  if θ < θ₂ then
    obtuseFivePhaseSofa θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
      (obtuseFivePhaseConstants θ).2.2
  else threePhaseSofa θ (threePhaseAngle θ)

/-! ## The crossing angle `θc` [paper, Theorem 13.6.5] -/

/-- Use the analytic area expressions over the full three-phase matching range. -/
def ThetaCSpec (x : ℝ) : Prop :=
  x ∈ threePhaseRange ∧ ∃ t₁, ThreePhaseSpec x t₁ ∧ threePhaseArea x t₁ = Tarea x

def θc : ℝ := Classical.epsilon ThetaCSpec

/-- These assertions are conclusions of the formal statement. In particular the
middle-phase transition and the strict ordering cannot be lost to an empty interval. -/
structure ObtuseParameters : Prop where
  threeUnique : ∀ θ ∈ threePhaseRange, ∃! t₁, ThreePhaseSpec θ t₁
  secondUnique : ∃! x, Theta2Spec x
  fiveUnique : ∀ θ ∈ Set.Ico (π / 2) θ₂, ∃! c, obtuseTriple θ c
  branch : IsGerverBranch obtuseFivePhaseConstants
  firstUnique : ∃! x, Theta1Spec x
  before : ∀ θ ∈ Set.Ico (π / 2) θ₁, (obtuseFivePhaseConstants θ).2.1 < θ / 2
  after : ∀ θ ∈ Set.Ioo θ₁ θ₂, θ / 2 < (obtuseFivePhaseConstants θ).2.1
  crossingUnique : ∃! x, ThetaCSpec x
  order : π / 2 < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θc ∧ θc < π

theorem theta1Spec_θ₁ (p : ObtuseParameters) : Theta1Spec θ₁ :=
  Classical.epsilon_spec p.firstUnique.exists

theorem theta2Spec_θ₂ (p : ObtuseParameters) : Theta2Spec θ₂ :=
  Classical.epsilon_spec p.secondUnique.exists

theorem thetaCSpec_θc (p : ObtuseParameters) : ThetaCSpec θc :=
  Classical.epsilon_spec p.crossingUnique.exists

theorem pi_div_two_lt_θ₂ (p : ObtuseParameters) : π / 2 < θ₂ :=
  p.order.1.trans p.order.2.1

theorem θ₂_lt_θc (p : ObtuseParameters) : θ₂ < θc := p.order.2.2.1

theorem pi_div_two_lt_θc (p : ObtuseParameters) : π / 2 < θc :=
  (pi_div_two_lt_θ₂ p).trans (θ₂_lt_θc p)

theorem θc_lt_pi (p : ObtuseParameters) : θc < π := p.order.2.2.2

theorem IsGerverBranch.eqOn {b b' : ℝ → ℝ × ℝ × ℝ} (hb : IsGerverBranch b)
    (hb' : IsGerverBranch b') (p : ObtuseParameters) :
    Set.EqOn b b' (Set.Ico (π / 2) θ₂) :=
  fun θ h => (p.fiveUnique θ h).unique (hb.2.2 θ h).root (hb'.2.2 θ h).root

theorem mem_threePhaseRange_of_mem_Icc (p : ObtuseParameters) {θ : ℝ}
    (h₀ : θ₂ ≤ θ) (h₁ : θ ≤ θc) : θ ∈ threePhaseRange :=
  ⟨(theta2Spec_θ₂ p).1.1.trans h₀, h₁.trans (thetaCSpec_θc p).1.2⟩

theorem threePhaseSpec_threePhaseAngle (p : ObtuseParameters) {θ : ℝ}
    (h : θ ∈ threePhaseRange) : ThreePhaseSpec θ (threePhaseAngle θ) :=
  Classical.epsilon_spec (p.threeUnique θ h).exists

theorem ThreePhaseSpec.eq_threePhaseAngle {θ t₁ : ℝ} (h : ThreePhaseSpec θ t₁)
    (p : ObtuseParameters) (hθ : θ ∈ threePhaseRange) : t₁ = threePhaseAngle θ :=
  (p.threeUnique θ hθ).unique h (threePhaseSpec_threePhaseAngle p hθ)

theorem Gobtuse_of_lt {θ : ℝ} (h : θ < θ₂) :
    Gobtuse θ = obtuseFivePhaseSofa θ (obtuseFivePhaseConstants θ).1
      (obtuseFivePhaseConstants θ).2.1 (obtuseFivePhaseConstants θ).2.2 := if_pos h

theorem Gobtuse_of_le {θ : ℝ} (h : θ₂ ≤ θ) :
    Gobtuse θ = threePhaseSofa θ (threePhaseAngle θ) := if_neg (not_lt.mpr h)

/-- The teardrop is defined with its tip at the origin. This translate starts in the first arm. -/
def placedTeardrop (θ : ℝ) : Set ℝ² :=
  (fun z : ℝ² => z + !₂[0, 1 / 2]) '' teardrop θ

structure ObtuseBounds : Prop where
  tearMoves : ∀ θ : ℝ, π / 2 ≤ θ → θ < π → ∃ m, IsMovingSofa θ (placedTeardrop θ) m
  tearArea : ∀ θ : ℝ, π / 2 ≤ θ → θ < π → volume (teardrop θ) = ENNReal.ofReal (Tarea θ)
  five : ∀ b, IsGerverBranch b → ∀ θ : ℝ, π / 2 < θ → θ < θ₂ →
    (∃ m, IsMovingSofa θ (obtuseFivePhaseSofa θ (b θ).1 (b θ).2.1 (b θ).2.2) m) ∧
    sofaConstant θ = volume (obtuseFivePhaseSofa θ (b θ).1 (b θ).2.1 (b θ).2.2)
  three : ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ →
    (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
    volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) ∧
    sofaConstant θ = volume (threePhaseSofa θ t₁)
  tearOptimal : ∀ θ : ℝ, θc ≤ θ → θ < π → sofaConstant θ = volume (teardrop θ)

theorem Gobtuse_optimal (p : ObtuseParameters) (b : ObtuseBounds) {θ : ℝ}
    (h₀ : π / 2 < θ) (h₁ : θ ≤ θc) :
    (∃ m, IsMovingSofa θ (Gobtuse θ) m) ∧ sofaConstant θ = volume (Gobtuse θ) := by
  by_cases h : θ < θ₂
  · rw [Gobtuse_of_lt h]
    exact b.five _ p.branch θ h₀ h
  · have h' := not_lt.mp h
    have hs := threePhaseSpec_threePhaseAngle p (mem_threePhaseRange_of_mem_Icc p h' h₁)
    rw [Gobtuse_of_le h']
    obtain ⟨hm, -, hv⟩ := b.three θ _ h' h₁ hs
    exact ⟨hm, hv⟩

theorem volume_Gobtuse_θc (p : ObtuseParameters) (b : ObtuseBounds) :
    volume (Gobtuse θc) = volume (teardrop θc) := by
  obtain ⟨hmem, t₁, hspec, harea⟩ := thetaCSpec_θc p
  have h := (θ₂_lt_θc p).le
  rw [Gobtuse_of_le h, ← hspec.eq_threePhaseAngle p hmem, (b.three _ _ h le_rfl hspec).2.1,
    harea, b.tearArea θc (pi_div_two_lt_θc p).le (θc_lt_pi p)]

end AngledSofa
