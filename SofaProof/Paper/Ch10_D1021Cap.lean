import SofaProof.Paper.Ch10_P1052
import SofaProof.Paper.Ch07_L714

/-!
# Definition 10.2.1 at the level of the cap

**Definition 10.2.1 (Five-phase data).** Let `0 < φ < ψ < θ/2`. A cap is five-phase with
parameters `(φ, ψ)` if the contacts are continuous and piecewise `C¹`, using the limits from inside
the turn at the two endpoints, and there are no end edges, so `f(0) = g(θ) = 1/s`. We require the
tabulated densities in the interiors of the five phases (`F = (f − τ)/s`, `G = (g − τ)/s`).

`Paper.FiveArms` (`Ch10_P1022.lean`) formalizes this definition through the arms only. Here we
define the cap-level notion and derive the arm data from it.

## Conventions

* Chapter 10 works at `0 < θ ≤ π/2`; a cap is a θ-cap, `Acute.IsCapθ θ θ K`.
* The contacts on `[0, θ]` are `c_α(t) = v⁺_K(α(t))`, `c_β(t) = v⁺_K(β(t))` for `t < θ` and
  `v⁻_K(·)` at `t = θ` (`fiveContactA`, `fiveContactB`): `v⁺` is right-continuous and its left
  limit is `v⁻` (sofa-formal's Theorem 2.1.3), so these are exactly the values "using the limits
  from inside the turn at the two endpoints", and continuity of the contacts on `[0, θ]` means
  continuity on the open turn. (At `t = 0` and `t = θ` the top edge `e_K(π/2)` lies outside the
  turn, so the inside limits matter.)
* The arms are `f = (y − c_α) · v_α` and `g = (c_β − y) · v_β` (`fiveArmF`, `fiveArmG`), i.e.
  `c_α = y − f v_α`, `c_β = y + g v_β` (Section 10.1); on `[0, θ)` they are `f⁺`, `g⁺`
  (`Acute.armFp`, `Acute.armGp`), at `θ` they are `f⁻(θ)`, `g⁻(θ)`.
* "`σ_K` has density `ρ_α` on the phase `(a, b)`" (`PhaseDensity K α ρ_α a b`):
  `σ_K((α(u), α(x)]) = ∫_u^x ρ_α` for `a < u ≤ x < b` (`σ_K` is sofa-formal's `sigmaK`, which is
  finite on bounded sets, so the identity in `ℝ` is the identity of measures on `α((a, b))`);
  likewise for `β`. These are the radii of curvature `ρ_α`, `ρ_β` in the variable `t` (Section
  10.1).
* "Piecewise `C¹`" is recorded as: `C¹` on `(0, θ)` off a finite set. It is implied by the printed
  clause and is not used: the arm equations follow from the densities alone.

## Main statements

* `IsFivePhaseCap θ φ ψ K`: Definition 10.2.1 for a θ-cap `K`.
* `fiveArms_of_isFivePhaseCap`: the arms of a five-phase cap satisfy `FiveArms θ φ ψ f g` (the arm
  ODE (10.1) with the density table), by Lemma 7.1.4 (`lem714_df`, `lem714_dg`) and the
  fundamental theorem of calculus (`d1021_phase`).
* `prop1022_cap`, `prop1022_cap_arms`: Proposition 10.2.2 for five-phase caps.
* `lemma1061_cap`: Lemma 10.6.1 for five-phase caps.
* `prop1052_cap'`: the prescribed-cuts part of Proposition 10.5.2 for five-phase caps (uniqueness
  of the arms, `f(φ), f(θ − φ) > τ`, monotonicity). The cap itself is unique up to a horizontal
  translation (`prop1052_cap_translate`, `Ch10_T1064Cap.lean`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology FivePhase FiveSofa
open scoped RealInnerProductSpace

/-- The contact `c_α(t)` of a θ-cap on `[0, θ]`, with the limit from inside the turn at the
endpoints: `v⁺_K(α(t))` for `t < θ` and `v⁻_K(α(θ))` at `t = θ`. -/
def fiveContactA (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  if t < θ then vtxP K (Acute.al θ t) else vtxM K (Acute.al θ t)

/-- The contact `c_β(t)` of a θ-cap on `[0, θ]`, with the limit from inside the turn at the
endpoints: `v⁺_K(β(t))` for `t < θ` and `v⁻_K(β(θ))` at `t = θ`. -/
def fiveContactB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  if t < θ then vtxP K (Acute.be t) else vtxM K (Acute.be t)

/-- The arm `f(t) = (y(t) − c_α(t)) · v_α(t)` of a θ-cap (`c_α = y − f v_α`). -/
def fiveArmF (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  ⟪Acute.outerC θ K t - fiveContactA θ K t, v (Acute.al θ t)⟫

/-- The arm `g(t) = (c_β(t) − y(t)) · v_β(t)` of a θ-cap (`c_β = y + g v_β`). -/
def fiveArmG (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ :=
  ⟪fiveContactB θ K t - Acute.outerC θ K t, v (Acute.be t)⟫

/-- `σ_K` has density `ρ` (in the time variable, through the normal map `γ`) on the open
interval `(a, b)`: `σ_K((γ(u), γ(x)]) = ∫_u^x ρ` for `a < u ≤ x < b`. -/
def PhaseDensity (K : Set ℝ²) (γ ρ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u x : ℝ, a < u → u ≤ x → x < b → (sigmaK K (Ioc (γ u) (γ x))).toReal = ∫ t in u..x, ρ t

theorem fiveArmF_of_lt {θ t : ℝ} (K : Set ℝ²) (ht : t < θ) :
    fiveArmF θ K t = Acute.armFp θ K t := by
  simp only [fiveArmF, fiveContactA, if_pos ht]; rfl

theorem fiveArmG_of_lt {θ t : ℝ} (K : Set ℝ²) (ht : t < θ) :
    fiveArmG θ K t = Acute.armGp θ K t := by
  simp only [fiveArmG, fiveContactB, if_pos ht]; rfl

theorem fiveArmF_self (θ : ℝ) (K : Set ℝ²) : fiveArmF θ K θ = Acute.armFm θ K θ := by
  simp only [fiveArmF, fiveContactA, lt_irrefl, if_false]; rfl

theorem fiveArmG_self (θ : ℝ) (K : Set ℝ²) : fiveArmG θ K θ = Acute.armGm θ K θ := by
  simp only [fiveArmG, fiveContactB, lt_irrefl, if_false]; rfl

/-- If `f(x) − f(u) = ∫_u^x F` on `(a, b)` with `F` continuous there, then `f' = F` there. -/
theorem d1021_hasDerivAt_of_integral {f F : ℝ → ℝ} {a b : ℝ} (hF : ContinuousOn F (Ioo a b))
    (hid : ∀ u x, a < u → u ≤ x → x < b → f x - f u = ∫ t in u..x, F t) :
    ∀ t ∈ Ioo a b, HasDerivAt f (F t) t := by
  intro t ht
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hD : HasDerivAt (fun x => ∫ s in t..x, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hF.mono (Set.ordConnected_Ioo.uIcc_subset ht ht)).intervalIntegrable)
      (hF.stronglyMeasurableAtFilter hopen t ht) (hF.continuousAt (hopen.mem_nhds ht))
  have heq : (fun x => f t + ∫ s in t..x, F s) =ᶠ[𝓝 t] f := by
    filter_upwards [hopen.mem_nhds ht] with x hx
    rcases le_total t x with h | h
    · have := hid t x ht.1 h hx.2; linarith
    · have := hid x t hx.1 h ht.2
      rw [intervalIntegral.integral_symm]; linarith
  exact (hD.const_add (f t)).congr_of_eventuallyEq heq.symm

/-- **Lemmas 7.1.1 and 7.1.4 on an open phase**: if the arms are continuous on `[0, θ]` and
`σ_K` has densities `ρ_α`, `ρ_β` (continuous) on the phase `(a, b) ⊆ (0, θ)`, then the arms are
differentiable there with `f' = (g + c f)/s − ρ_α`, `g' = ρ_β − (f + c g)/s` (equation (10.1)). -/
theorem d1021_phase {θ : ℝ} {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty)
    (hs : sin θ ≠ 0) {a b : ℝ} (hb : b ≤ θ) (ha : 0 ≤ a)
    (cf : ContinuousOn (fiveArmF θ K) (Icc 0 θ)) (cg : ContinuousOn (fiveArmG θ K) (Icc 0 θ))
    {ra rb : ℝ → ℝ} (hra : ContinuousOn ra (Ioo a b)) (hrb : ContinuousOn rb (Ioo a b))
    (da : PhaseDensity K (Acute.al θ) ra a b) (db : PhaseDensity K Acute.be rb a b) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (fiveArmF θ K)
        ((fiveArmG θ K t + cos θ * fiveArmF θ K t) / sin θ - ra t) t ∧
      HasDerivAt (fiveArmG θ K)
        (rb t - (fiveArmF θ K t + cos θ * fiveArmG θ K t) / sin θ) t := by
  have hsub : Ioo a b ⊆ Icc 0 θ := fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  have cf' := cf.mono hsub
  have cg' := cg.mono hsub
  have hcF : ContinuousOn (fun t => (fiveArmG θ K t + cos θ * fiveArmF θ K t) / sin θ) (Ioo a b) :=
    (cg'.add (continuousOn_const.mul cf')).div_const _
  have hcG : ContinuousOn (fun t => (fiveArmF θ K t + cos θ * fiveArmG θ K t) / sin θ) (Ioo a b) :=
    (cf'.add (continuousOn_const.mul cg')).div_const _
  have hU : ∀ {u x : ℝ}, a < u → u ≤ x → x < b → uIcc u x ⊆ Ioo a b := by
    intro u x hu hux hx r hr
    rw [uIcc_of_le hux] at hr
    exact ⟨hu.trans_le hr.1, hr.2.trans_lt hx⟩
  have hlt : ∀ {r : ℝ}, r ∈ Ioo a b → r < θ := fun hr => hr.2.trans_le hb
  intro t ht
  constructor
  · refine d1021_hasDerivAt_of_integral (hcF.sub hra) (fun u x hu hux hx => ?_) t ht
    have hI := hU hu hux hx
    simp only [Pi.sub_apply]
    rw [fiveArmF_of_lt K (hlt ⟨hu.trans_le hux, hx⟩), fiveArmF_of_lt K (hlt ⟨hu, hux.trans_lt hx⟩),
      lem714_df hK hne hs hux, da u x hu hux hx,
      intervalIntegral.integral_sub ((hcF.mono hI).intervalIntegrable) ((hra.mono hI).intervalIntegrable)]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    simp only [fiveArmF_of_lt K (hlt (hI hr)), fiveArmG_of_lt K (hlt (hI hr))]
  · refine d1021_hasDerivAt_of_integral (hrb.sub hcG) (fun u x hu hux hx => ?_) t ht
    have hI := hU hu hux hx
    simp only [Pi.sub_apply]
    rw [fiveArmG_of_lt K (hlt ⟨hu.trans_le hux, hx⟩), fiveArmG_of_lt K (hlt ⟨hu, hux.trans_lt hx⟩),
      lem714_dg hK hne hs hux, db u x hu hux hx,
      intervalIntegral.integral_sub ((hrb.mono hI).intervalIntegrable) ((hcG.mono hI).intervalIntegrable)]
    have : ∫ t in u..x, (fiveArmF θ K t + cos θ * fiveArmG θ K t) / sin θ =
        ∫ t in u..x, (Acute.armFp θ K t + cos θ * Acute.armGp θ K t) / sin θ :=
      intervalIntegral.integral_congr fun r hr => by
        simp only [fiveArmF_of_lt K (hlt (hI hr)), fiveArmG_of_lt K (hlt (hI hr))]
    rw [this]; ring

/-- **Definition 10.2.1** (Five-phase data), at the level of the cap. In the range `0 < θ ≤ π/2`
of Chapter 10, with `0 < φ < ψ < θ/2`, a θ-cap `K` (`IsCapθ θ θ K`) is *five-phase with
parameters `(φ, ψ)`* if

* the contacts `c_α`, `c_β` (`fiveContactA`, `fiveContactB`, using the limits from inside the turn
  at `t = 0, θ`) are continuous on `[0, θ]` and piecewise `C¹` (`C¹` on `(0, θ)` off a finite set;
  this clause is not used below);
* there are no end edges: `f(0) = g(θ) = 1/s` (`fiveArmF`, `fiveArmG`);
* in the interior of each of the five phases, `σ_K` has the tabulated densities (`PhaseDensity`,
  in the time variable through `α` and `β`), where `F = (f − τ)/s`, `G = (g − τ)/s`:

  phase | I `(0, φ)` | II `(φ, ψ)` | III `(ψ, θ − ψ)` | IV `(θ − ψ, θ − φ)` | V `(θ − φ, θ)`
  `ρ_α` | `0`        | `G`         | `G`              | `(1 + G)/2`          | `1/2`
  `ρ_β` | `1/2`      | `(1 + F)/2` | `F`              | `F`                  | `0`
-/
structure IsFivePhaseCap (θ φ ψ : ℝ) (K : Set ℝ²) : Prop where
  h0 : 0 < θ
  h1 : θ ≤ π / 2
  hφ : 0 < φ
  hφψ : φ < ψ
  hψ : ψ < θ / 2
  cap : Acute.IsCapθ θ θ K
  contA : ContinuousOn (fiveContactA θ K) (Icc 0 θ)
  contB : ContinuousOn (fiveContactB θ K) (Icc 0 θ)
  pwC1 : ∃ Z : Set ℝ, Z.Finite ∧ ContDiffOn ℝ 1 (fiveContactA θ K) (Ioo 0 θ \ Z) ∧
    ContDiffOn ℝ 1 (fiveContactB θ K) (Ioo 0 θ \ Z)
  f0 : fiveArmF θ K 0 = 1 / sin θ
  gθ : fiveArmG θ K θ = 1 / sin θ
  dI : PhaseDensity K (Acute.al θ) (fun _ => 0) 0 φ ∧ PhaseDensity K Acute.be (fun _ => 1 / 2) 0 φ
  dII : PhaseDensity K (Acute.al θ) (fun t => (fiveArmG θ K t - tan (θ / 2)) / sin θ) φ ψ ∧
    PhaseDensity K Acute.be (fun t => (1 + (fiveArmF θ K t - tan (θ / 2)) / sin θ) / 2) φ ψ
  dIII : PhaseDensity K (Acute.al θ) (fun t => (fiveArmG θ K t - tan (θ / 2)) / sin θ) ψ (θ - ψ) ∧
    PhaseDensity K Acute.be (fun t => (fiveArmF θ K t - tan (θ / 2)) / sin θ) ψ (θ - ψ)
  dIV : PhaseDensity K (Acute.al θ) (fun t => (1 + (fiveArmG θ K t - tan (θ / 2)) / sin θ) / 2)
      (θ - ψ) (θ - φ) ∧
    PhaseDensity K Acute.be (fun t => (fiveArmF θ K t - tan (θ / 2)) / sin θ) (θ - ψ) (θ - φ)
  dV : PhaseDensity K (Acute.al θ) (fun _ => 1 / 2) (θ - φ) θ ∧
    PhaseDensity K Acute.be (fun _ => 0) (θ - φ) θ

namespace IsFivePhaseCap

variable {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K)
include hK

theorem sin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hK.h0 (by linarith [hK.h1, pi_pos])

theorem continuousOn_armF : ContinuousOn (fiveArmF θ K) (Icc 0 θ) :=
  ((Acute.SideLimit.continuous_outerC' hK.cap.isCompact hK.cap.nonempty θ).continuousOn.sub
    hK.contA).inner ((continuous_v.comp (by unfold Acute.al; fun_prop)).continuousOn)

theorem continuousOn_armG : ContinuousOn (fiveArmG θ K) (Icc 0 θ) :=
  (hK.contB.sub (Acute.SideLimit.continuous_outerC' hK.cap.isCompact hK.cap.nonempty
    θ).continuousOn).inner ((continuous_v.comp (by unfold Acute.be; fun_prop)).continuousOn)

end IsFivePhaseCap

/-- **Definition 10.2.1 → arm data.** The arms `(f, g)` of a five-phase cap satisfy the arm
equations (10.1) with the density table in every open phase (Lemmas 7.1.1 and 7.1.4), i.e.
`FiveArms θ φ ψ f g`. -/
theorem fiveArms_of_isFivePhaseCap {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K) :
    FiveArms θ φ ψ (fiveArmF θ K) (fiveArmG θ K) := by
  have hs := hK.sin_pos
  have cf := hK.continuousOn_armF
  have cg := hK.continuousOn_armG
  have hφ := hK.hφ
  have hφψ := hK.hφψ
  have hψ := hK.hψ
  have h0 := hK.h0
  have P := fun {a b : ℝ} (hb : b ≤ θ) (ha : 0 ≤ a) {ra rb : ℝ → ℝ} (hra : ContinuousOn ra (Ioo a b))
      (hrb : ContinuousOn rb (Ioo a b)) (da : PhaseDensity K (Acute.al θ) ra a b)
      (db : PhaseDensity K Acute.be rb a b) =>
    d1021_phase hK.cap.isCompact hK.cap.nonempty hs.ne' hb ha cf cg hra hrb da db
  have cF : ∀ {a b : ℝ}, 0 ≤ a → b ≤ θ →
      ContinuousOn (fun t => (fiveArmF θ K t - tan (θ / 2)) / sin θ) (Ioo a b) :=
    fun ha hb => ((cf.mono fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩).sub
      continuousOn_const).div_const _
  have cG : ∀ {a b : ℝ}, 0 ≤ a → b ≤ θ →
      ContinuousOn (fun t => (fiveArmG θ K t - tan (θ / 2)) / sin θ) (Ioo a b) :=
    fun ha hb => ((cg.mono fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩).sub
      continuousOn_const).div_const _
  refine ⟨hK.h0, hK.h1, hφ, hφψ, hψ, cf, cg, hK.f0, hK.gθ, ?_, ?_, ?_, ?_, ?_⟩
  · exact P (by linarith) le_rfl continuousOn_const continuousOn_const hK.dI.1 hK.dI.2
  · exact P (by linarith) hφ.le (cG hφ.le (by linarith))
      ((continuousOn_const.add (cF hφ.le (by linarith))).div_const _) hK.dII.1 hK.dII.2
  · exact P (by linarith) (by linarith) (cG (by linarith) (by linarith))
      (cF (by linarith) (by linarith)) hK.dIII.1 hK.dIII.2
  · exact P (by linarith) (by linarith)
      ((continuousOn_const.add (cG (by linarith) (by linarith))).div_const _)
      (cF (by linarith) (by linarith)) hK.dIV.1 hK.dIV.2
  · exact P le_rfl (by linarith) continuousOn_const continuousOn_const hK.dV.1 hK.dV.2

/-- **Proposition 10.2.2** (Arm propagation), for five-phase *caps*: the arms `f`, `g` of every
five-phase cap `K` with parameters `(φ, ψ)` satisfy `g(t) = f(θ − t)`, and are given by the five
printed formulas with the two continuity equations, `λ = lamOf θ φ ψ`, and
`f = fivePhaseArm θ φ ψ λ` on `[0, θ]` (`prop1022` through `fiveArms_of_isFivePhaseCap`). -/
theorem prop1022_cap {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K) :
    (∀ t ∈ Icc 0 θ, fiveArmG θ K t = fiveArmF θ K (θ - t)) ∧
    ∃ lam κ : ℝ, p1022Fm θ κ 0 = 1 / sin θ + κ ∧
      (∀ t ∈ Icc 0 φ, fiveArmF θ K t = (1 + cos t) / (2 * sin θ) + lam * sin t ∧
        fiveArmG θ K t = sin θ * deriv (fI θ lam) t - cos θ * fI θ lam t) ∧
      (∀ t ∈ Icc φ (θ - ψ), fiveArmF θ K t = p1022Fm θ κ t) ∧
      (∀ t ∈ Icc (θ - ψ) (θ - φ), fiveArmF θ K t = p1022Fm θ κ t + p1022Delta θ ψ κ (t - θ + ψ)) ∧
      (∀ t ∈ Icc (θ - φ) θ,
        fiveArmF θ K t = sin θ * deriv (fI θ lam) (θ - t) - cos θ * fI θ lam (θ - t)) ∧
      p1022Fm θ κ φ = fI θ lam φ ∧
      p1022Fm θ κ (θ - φ) + p1022Delta θ ψ κ (ψ - φ) = gI θ lam φ ∧
      lam = lamOf θ φ ψ ∧
      (∀ t ∈ Icc 0 θ, fiveArmF θ K t = fivePhaseArm θ φ ψ lam t) :=
  prop1022 (fiveArms_of_isFivePhaseCap hK)

/-- **Proposition 10.2.2**, the arms of a five-phase cap are determined by the cuts: on `[0, θ]`,
`f = fivePhaseArm θ φ ψ (lamOf θ φ ψ)` and `g(t) = f(θ − t)`. -/
theorem prop1022_cap_arms {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K) :
    ∀ t ∈ Icc 0 θ, fiveArmF θ K t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) t ∧
      fiveArmG θ K t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) (θ - t) :=
  (prop1022_existsUnique hK.h0 hK.h1 hK.hφ hK.hφψ hK.hψ).2 _ _ (fiveArms_of_isFivePhaseCap hK)

/-- **Lemma 10.6.1** (Monotonicity of the arm length), for every five-phase cap `K`: `f` is
strictly increasing and `g` strictly decreasing on `[0, θ]`; `f, g ≥ 1/s ≥ τ`, strictly above
`τ` on `(0, θ)`; (S1) `ρ_α, ρ_β ≥ 0`; and (S2): if `F(ψ) ≤ 1` then `G ≤ 1` on phase IV (so
`1 − ρ_α ≥ 0` there) and `F ≤ 1` on phase II. The radii are those of the five-phase arm,
`ρ_α = rhoA θ φ ψ λ`, `ρ_β(t) = ρ_α(θ − t)`, `λ = lam1 θ g` (`= lamOf θ φ ψ`). -/
theorem lemma1061_cap {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K) :
    StrictMonoOn (fiveArmF θ K) (Icc 0 θ) ∧ StrictAntiOn (fiveArmG θ K) (Icc 0 θ) ∧
    (∀ t ∈ Icc 0 θ, 1 / sin θ ≤ fiveArmF θ K t ∧ 1 / sin θ ≤ fiveArmG θ K t) ∧
    tan (θ / 2) ≤ 1 / sin θ ∧
    (∀ t ∈ Ioo 0 θ, tan (θ / 2) < fiveArmF θ K t ∧ tan (θ / 2) < fiveArmG θ K t) ∧
    (∀ t ∈ Icc 0 θ, 0 ≤ rhoA θ φ ψ (lam1 θ (fiveArmG θ K)) t ∧
      0 ≤ rhoA θ φ ψ (lam1 θ (fiveArmG θ K)) (θ - t)) ∧
    ((fiveArmF θ K ψ - tan (θ / 2)) / sin θ ≤ 1 →
      (∀ t ∈ Icc (θ - ψ) (θ - φ), (fiveArmG θ K t - tan (θ / 2)) / sin θ ≤ 1 ∧
        fiveArmG θ K t ≤ tan (θ / 2) + sin θ ∧
        0 ≤ 1 - rhoA θ φ ψ (lam1 θ (fiveArmG θ K)) t) ∧
      (∀ t ∈ Icc φ ψ, (fiveArmF θ K t - tan (θ / 2)) / sin θ ≤ 1 ∧
        fiveArmF θ K t ≤ tan (θ / 2) + sin θ)) :=
  lemma1061_fiveArms (fiveArms_of_isFivePhaseCap hK)

/-- **Proposition 10.5.2** (Uniqueness), the cap statements for prescribed cuts, for five-phase
*caps* (`0 < θ ≤ π/2`, `0 < φ < ψ < θ/2`): any two five-phase caps with parameters `(φ, ψ)` have
the same arms on `[0, θ]`, namely `f = fivePhaseArm θ φ ψ (lamOf θ φ ψ)`, `g(t) = f(θ − t)`, and
every five-phase cap has `f(φ) > τ`, `f(θ − φ) > τ` and `f` strictly increasing on `[φ, θ − φ]`.
(That the cap itself is determined up to a horizontal translation, i.e. uniquely once `y(0)` is
fixed, is `prop1052_cap_translate`.) -/
theorem prop1052_cap' {θ φ ψ : ℝ} :
    (∀ K K' : Set ℝ², IsFivePhaseCap θ φ ψ K → IsFivePhaseCap θ φ ψ K' →
      ∀ t ∈ Icc 0 θ, fiveArmF θ K t = fiveArmF θ K' t ∧ fiveArmG θ K t = fiveArmG θ K' t) ∧
    (∀ K : Set ℝ², IsFivePhaseCap θ φ ψ K →
      (∀ t ∈ Icc 0 θ, fiveArmF θ K t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) t ∧
        fiveArmG θ K t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) (θ - t)) ∧
      tan (θ / 2) < fiveArmF θ K φ ∧ tan (θ / 2) < fiveArmF θ K (θ - φ) ∧
      StrictMonoOn (fiveArmF θ K) (Icc φ (θ - φ))) := by
  refine ⟨fun K K' hK hK' t ht => ?_, fun K hK => ⟨prop1022_cap_arms hK, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := prop1022_cap_arms hK t ht
    obtain ⟨h3, h4⟩ := prop1022_cap_arms hK' t ht
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · exact (prop1052_fiveCap hK.h0 hK.h1 hK.hφ hK.hφψ hK.hψ).2.2 _ _ (fiveArms_of_isFivePhaseCap hK)

end AngledSofa.Paper
