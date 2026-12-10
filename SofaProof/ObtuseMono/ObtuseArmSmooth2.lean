import SofaProof.ObtuseMono.ObtuseArmSmooth1
import SofaProof.ObtuseMono.FiveAnti
import SofaProof.ThreePhase.G3Mono

/-!
# The phase formulas of the obtuse five-phase arm

On the branch `π/2 < θ < θ₂` the arm `armO θ = obtuseFivePhaseArm θ φ ψ λ` is, at every time,
one of six phase formulas `armQ j (p, t)` in the parameters `p = (θ, φ, ψ, λ)`:

* Gerver type (`ψ < θ/2`, Definition 13.2.3 with the five phases of Section 13.5): `f_I`,
  `f_mid` (phases II–III), `f_IV`, and `g_I(θ - t)` (phase V);
* obtuse type (`ψ ≥ θ/2`, [paper, Definition 13.5.1]): `f_I`, `f_mid`, the middle phase
  `armMiddle` on `[θ - ψ, ψ]`, `g_II(θ - t)` and `g_I(θ - t)`.

Each phase formula is `C¹` in `(p, t)` on `π/3 < θ < 2π/3` (the middle phase where
`C₀(ψ - θ/2) ≠ 0`), by the parametric smoothness lemmas of `ObtuseFive/RootSmooth.lean`
(`contDiffAt_armQ`).  The arm is the selection `armQ (phO θ t) (gamO θ, t)` for the phase index
`phO` (`armO_eq_phase`), with `gamO θ = (θ, c(θ))`.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology ObtuseFive

/-- The parameter space `(θ, φ, ψ, λ)`. -/
abbrev ParO := ℝ × ℝ × ℝ × ℝ

/-- The six phase formulas of the obtuse five-phase arm, in `z = ((θ, φ, ψ, λ), t)`. -/
def armQ : Fin 6 → ParO × ℝ → ℝ
  | 0 => fun z => fI z.1.1 z.1.2.2.2 z.2
  | 1 => fun z => fMid z.1.1 z.1.2.1 z.1.2.2.2 z.2
  | 2 => fun z => fIV z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2
  | 3 => fun z => gI z.1.1 z.1.2.2.2 (z.1.1 - z.2)
  | 4 => fun z => armMiddle z.1.1 (z.1.2.2.1 - z.1.1 / 2)
      ((fMid z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1) +
        gII z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1)) / 2) (z.2 - z.1.1 / 2)
  | 5 => fun z => gII z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.2)

/-- The phase formulas at the reflected time `θ - t`. -/
def armQR (j : Fin 6) (z : ParO × ℝ) : ℝ := armQ j (z.1, z.1.1 - z.2)

/-- The open set of `(p, t)` with `π/3 < θ < 2π/3`. -/
def SQ : Set (ParO × ℝ) := {z | z.1.1 ∈ AngW}

theorem isOpen_SQ : IsOpen SQ := isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)

theorem cos_lt_half_W {θ : ℝ} (h : θ ∈ AngW) : cos θ < 1 / 2 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π / 3) (y := θ) (by positivity)
    (by linarith [h.2, pi_pos]) h.1
  rwa [Real.cos_pi_div_three] at this

section Smooth

local notation "cdq" => ContDiffOn ℝ 1

private theorem q1 : cdq (fun z : ParO × ℝ => z.1.1) SQ := by fun_prop
private theorem q2 : cdq (fun z : ParO × ℝ => z.1.2.1) SQ := by fun_prop
private theorem q3 : cdq (fun z : ParO × ℝ => z.1.2.2.1) SQ := by fun_prop
private theorem q4 : cdq (fun z : ParO × ℝ => z.1.2.2.2) SQ := by fun_prop
private theorem q5 : cdq (fun z : ParO × ℝ => z.2) SQ := by fun_prop
private theorem qW : ∀ z ∈ SQ, z.1.1 ∈ AngW := fun _ hz => hz

theorem contDiffOn_armQ_ne4 (j : Fin 6) (hj : j ≠ 4) : cdq (armQ j) SQ := by
  fin_cases j
  · exact cd_fI q1 qW q4 q5
  · exact cd_fMid isOpen_SQ q1 qW q2 q4 q5
  · exact cd_fIV isOpen_SQ q1 qW q2 q3 q4 q5
  · exact cd_gI q1 qW q4 (q1.sub q5)
  · exact absurd rfl hj
  · exact cd_gII isOpen_SQ q1 qW q2 q4 (q1.sub q5)

theorem contDiffOn_C₂_SQ {ξ : ParO × ℝ → ℝ} (hξ : cdq ξ SQ) :
    cdq (fun z => C₂ z.1.1 (ξ z)) SQ := by
  have hS1 : ContDiffOn ℝ 1 (fun w : (ParO × ℝ) × ℝ => S₁ w.1.1.1 w.2) (SQ ×ˢ univ) := by
    have h1 : cdq (fun w : (ParO × ℝ) × ℝ => w.1.1.1) (SQ ×ˢ univ) := by fun_prop
    exact cd_S₁ h1 (fun w hw => hw.1) contDiffOn_snd
  exact contDiffOn_integral_param isOpen_SQ hS1 contDiffOn_const hξ

theorem contDiffOn_K₀_SQ : cdq (fun z : ParO × ℝ => K₀ z.1.1) SQ := by
  unfold K₀
  exact (((cd_cos q1).mul (contDiffOn_const.sub (cd_cos q1))).mul
    (contDiffOn_const.sub (cd_cos q1))).div (contDiffOn_const.mul ((cd_sin q1).pow 3))
    fun z hz => by have := sin_pos_W (qW z hz); positivity

theorem contDiffOn_kappa_SQ : cdq (fun z : ParO × ℝ => kappa3Sq z.1.1) SQ := by
  unfold kappa3Sq
  exact ((contDiffOn_const.mul ((cd_cos q1).pow 2)).sub contDiffOn_const).div
    (contDiffOn_const.mul ((cd_sin q1).pow 2))
    fun z hz => by have := sin_pos_W (qW z hz); positivity

/-- **The phase formulas are `C¹`** at a point with `π/3 < θ < 2π/3` and `C₀(ψ - θ/2) ≠ 0`. -/
theorem contDiffAt_armQ (j : Fin 6) {z : ParO × ℝ} (hz : z.1.1 ∈ AngW)
    (hC : C₀ z.1.1 (z.1.2.2.1 - z.1.1 / 2) ≠ 0) : ContDiffAt ℝ 1 (armQ j) z := by
  have hzS : SQ ∈ 𝓝 z := isOpen_SQ.mem_nhds hz
  by_cases hj : j = 4
  · subst hj
    have hh : cdq (fun z : ParO × ℝ => z.1.2.2.1 - z.1.1 / 2) SQ := q3.sub (q1.div_const 2)
    have hξ : cdq (fun z : ParO × ℝ => z.2 - z.1.1 / 2) SQ := q5.sub (q1.div_const 2)
    have hP : cdq (fun z : ParO × ℝ => (fMid z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1) +
        gII z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1)) / 2) SQ :=
      ((cd_fMid isOpen_SQ q1 qW q2 q4 (q1.sub q3)).add
        (cd_gII isOpen_SQ q1 qW q2 q4 (q1.sub q3))).div_const 2
    have a := fun {g : ParO × ℝ → ℝ} (h : cdq g SQ) => h.contDiffAt hzS
    have hC0 := a (cd_C₀ q1 qW hh)
    have hD := ((a contDiffOn_kappa_SQ).mul (a hP)).add (a contDiffOn_K₀_SQ)
    have hc12 : cos z.1.1 - 1 / 2 ≠ 0 := by linarith [cos_lt_half_W hz]
    show ContDiffAt ℝ 1 (fun z : ParO × ℝ =>
      ((fMid z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1) +
          gII z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1)) / 2 -
          K₀ z.1.1 * C₂ z.1.1 (z.1.2.2.1 - z.1.1 / 2)) / C₀ z.1.1 (z.1.2.2.1 - z.1.1 / 2) +
        (kappa3Sq z.1.1 * ((fMid z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1) +
          gII z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1)) / 2) + K₀ z.1.1) /
          C₀ z.1.1 (z.1.2.2.1 - z.1.1 / 2) * C₂ z.1.1 (z.2 - z.1.1 / 2) +
        sin z.1.1 * ((kappa3Sq z.1.1 * ((fMid z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1) +
          gII z.1.1 z.1.2.1 z.1.2.2.2 (z.1.1 - z.1.2.2.1)) / 2) + K₀ z.1.1) /
          C₀ z.1.1 (z.1.2.2.1 - z.1.1 / 2)) / (cos z.1.1 - 1 / 2) *
          S₁ z.1.1 (z.2 - z.1.1 / 2)) z
    exact ((((a hP).sub ((a contDiffOn_K₀_SQ).mul (a (contDiffOn_C₂_SQ hh)))).div hC0 hC).add
      ((hD.div hC0 hC).mul (a (contDiffOn_C₂_SQ hξ)))).add
      ((((a (cd_sin q1)).mul (hD.div hC0 hC)).div ((a (cd_cos q1)).sub contDiffAt_const)
        hc12).mul (a (cd_S₁ q1 qW hξ)))
  · exact (contDiffOn_armQ_ne4 j hj).contDiffAt hzS

theorem contDiffAt_armQR (j : Fin 6) {z : ParO × ℝ} (hz : z.1.1 ∈ AngW)
    (hC : C₀ z.1.1 (z.1.2.2.1 - z.1.1 / 2) ≠ 0) : ContDiffAt ℝ 1 (armQR j) z :=
  (contDiffAt_armQ j (z := (z.1, z.1.1 - z.2)) hz hC).comp z
    (f := fun z : ParO × ℝ => (z.1, z.1.1 - z.2)) (by fun_prop)

end Smooth

/-! ## The selection -/

/-- The family `γ(θ) = (θ, c(θ))`. -/
def gamO (θ : ℝ) : ParO := (θ, obtuseFivePhaseConstants θ)

/-- The phase of time `x` for the Gerver type. -/
def phG (θ x : ℝ) : Fin 6 :=
  if x ≤ (obtuseFivePhaseConstants θ).1 then 0
  else if x ≤ θ - (obtuseFivePhaseConstants θ).2.1 then 1
  else if x ≤ θ - (obtuseFivePhaseConstants θ).1 then 2 else 3

/-- The phase of time `x` for the obtuse type. -/
def phT (θ x : ℝ) : Fin 6 :=
  if x ≤ (obtuseFivePhaseConstants θ).1 then 0
  else if x ≤ θ - (obtuseFivePhaseConstants θ).2.1 then 1
  else if x ≤ (obtuseFivePhaseConstants θ).2.1 then 4
  else if x ≤ θ - (obtuseFivePhaseConstants θ).1 then 5 else 3

/-- The phase of time `x` at angle `θ`. -/
def phO (θ x : ℝ) : Fin 6 :=
  if (obtuseFivePhaseConstants θ).2.1 < θ / 2 then phG θ x else phT θ x

/-- **The arm is a selection of the phase formulas.** -/
theorem armO_eq_phase (θ x : ℝ) : armO θ x = armQ (phO θ x) (gamO θ, x) := by
  unfold armO obtuseFivePhaseArm phO
  split_ifs with h
  · unfold fivePhaseArm phG; split_ifs <;> rfl
  · unfold obtuseTypeArm phT; split_ifs <;> rfl

theorem armO_refl_eq_phase (θ x : ℝ) :
    armO θ (θ - x) = armQR (phO θ (θ - x)) (gamO θ, x) :=
  armO_eq_phase θ (θ - x)

/-- `C₀(ψ - θ/2) > 0` along the branch. -/
theorem C₀_branch_pos (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (hθ : θ ∈ Ioo (π / 2) θ₂) :
    0 < C₀ θ ((obtuseFivePhaseConstants θ).2.1 - θ / 2) := by
  have OS := oSetup_branch po hfv hθ
  refine ThreePhaseMatch.C₀_pos_abs hθ.1 OS.hπ ?_
  rw [abs_lt]
  constructor <;> linarith [OS.hφ, OS.hφψ, OS.hψχ, OS.hπ]

end AngledSofa.ObtuseMono
