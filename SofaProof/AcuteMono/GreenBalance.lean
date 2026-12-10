import SofaProof.AcuteMono.Reduce

/-!
# The balance step of the variation formula (Lemma 9.6.7 and eq:balanced-area-I)

Lemma 9.6.7 ("Area variation at balanced contacts") reduces the derivative of the area of the
five-phase sofa along the family `c(θ)` to an integral over the times `t` of the variation fields
of the curves of the boundary (`greenRHS` below):

`μ'(θ) = 2 ∫_φ^θ ρ_α (Ẏ·u_α - f) - M' - ∫_0^ψ (1 - ρ_β) Ẏ·u_β`
`        - ∫_I ((G u_α + F u_β)·Ẏ - τ G) - ∫_{θ-ψ}^θ (1 - ρ_α) (Ẏ·u_α - f)`,

where `Ẏ = (Ẏ₁, Ẏ₂)` is the variation, at fixed `t`, of the outer corner `y(t)`,
`u_α = (sin (θ - t), cos (θ - t))`, `u_β = (-sin t, cos t)`, `ρ_β(t) = ρ_α(θ - t)`, and `M'` is
the variation of `M = y₁(0) + y₁(θ)`. The terms are, in order, the variations of the cap, of
`M`, of the `D`-tail, of the reversed core and of the `B`-tail of `fivePhaseArea`; the endpoint
terms cancel (the heights at the ends are fixed, and the junctions match).

This file proves the second half of the argument: by the balance of Theorem 10.3.3
(`ρ_α = G 1_I + (1 - ρ_α) 1_{[θ-ψ, θ]}` and `ρ_β = F 1_I + (1 - ρ_β) 1_{[0, ψ]}`) the
coefficients of `Ẏ` cancel, after the reflection `t ↦ θ - t` of the cap (the outer corner
satisfies `y₁(θ - t) = M - y₁(t)` and `y₂(θ - t) = y₂(t)` for every angle, so the variation
does too), and the result is `-s ∫_I F G` (eq:balanced-area-I) (`greenRHS_eq`). The `Ẏ` are
arbitrary continuous functions satisfying the reflected relations; nothing else about them is
used.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory intervalIntegral FivePhase FiveSofa

/-- `Ẏ·u_α` at time `t`. -/
def dotA (θ : ℝ) (Y₁ Y₂ : ℝ → ℝ) (t : ℝ) : ℝ := Y₁ t * sin (θ - t) + Y₂ t * cos (θ - t)

/-- `Ẏ·u_β` at time `t`. -/
def dotB (Y₁ Y₂ : ℝ → ℝ) (t : ℝ) : ℝ := -(Y₁ t * sin t) + Y₂ t * cos t

/-- The variation of the area given by Lemma 9.6.7, in terms of the variation `(Y₁, Y₂)` of
the outer corner at fixed time and the variation `M` of `y₁(0) + y₁(θ)`. -/
def greenRHS (θ φ ψ lam : ℝ) (Y₁ Y₂ : ℝ → ℝ) (M : ℝ) : ℝ :=
  2 * (∫ t in φ..θ, rhoA θ φ ψ lam t * (dotA θ Y₁ Y₂ t - fivePhaseArm θ φ ψ lam t)) - M -
    (∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) * dotB Y₁ Y₂ t) -
    (∫ t in φ..θ - φ, (Ga θ (fivePhaseArm θ φ ψ lam) t * dotA θ Y₁ Y₂ t +
      Fa θ (fivePhaseArm θ φ ψ lam) t * dotB Y₁ Y₂ t -
      tan (θ / 2) * Ga θ (fivePhaseArm θ φ ψ lam) t)) -
    ∫ t in θ - ψ..θ, (1 - rhoA θ φ ψ lam t) * (dotA θ Y₁ Y₂ t - fivePhaseArm θ φ ψ lam t)

theorem integral_congr_Ioc' {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioc a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x :=
  integral_congr_ae (Eventually.of_forall fun x hx => h x (by rwa [uIoc_of_le hab] at hx))

theorem integral_congr_Ioo' {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hxb hx
  rw [uIoc_of_le hab] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

section GB

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam
local notation "ρ" => rhoA θ φ ψ lam

theorem ii_rho {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun t => ρ t * k t) volume a b :=
  S.intervalIntegrable_rhoA_mul hk a b

theorem ii_one_sub_rho {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun t => (1 - ρ t) * k t) volume a b :=
  S.intervalIntegrable_one_sub_rhoA_mul hk a b

theorem ii_rhoB {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun t => ρ (θ - t) * k t) volume a b := by
  have := (ii_rho S (k := fun x => k (θ - x)) (by fun_prop) (θ - a) (θ - b)).comp_sub_left θ
  simpa only [sub_sub_cancel] using this

theorem ii_one_sub_rhoB {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun t => (1 - ρ (θ - t)) * k t) volume a b := by
  have := (ii_one_sub_rho S (k := fun x => k (θ - x)) (by fun_prop) (θ - a) (θ - b)).comp_sub_left θ
  simpa only [sub_sub_cancel] using this

theorem ii_cont {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) : IntervalIntegrable k volume a b :=
  hk.intervalIntegrable a b

/-- **The balance on the `α`-side** (Theorem 10.3.3): `ρ_α = G 1_I + (1 - ρ_α) 1_{[θ-ψ,θ]}` on
`[φ, θ]`, integrated against a continuous function. -/
theorem balance_alpha {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ t in φ..θ, ρ t * h t =
      (∫ t in φ..θ - φ, Ga θ 𝔣 t * h t) + ∫ t in θ - ψ..θ, (1 - ρ t) * h t := by
  have hG : Continuous fun t => Ga θ 𝔣 t * h t := (continuous_Ga S.hf).mul hh
  have e1 : ∫ t in φ..θ, ρ t * h t = (∫ t in φ..θ - ψ, ρ t * h t) +
      (∫ t in θ - ψ..θ - φ, ρ t * h t) + ∫ t in θ - φ..θ, ρ t * h t := by
    rw [integral_add_adjacent_intervals ((ii_rho S) hh _ _) ((ii_rho S) hh _ _),
      integral_add_adjacent_intervals ((ii_rho S) hh _ _) ((ii_rho S) hh _ _)]
  have e2 : ∫ t in φ..θ - φ, Ga θ 𝔣 t * h t =
      (∫ t in φ..θ - ψ, Ga θ 𝔣 t * h t) + ∫ t in θ - ψ..θ - φ, Ga θ 𝔣 t * h t :=
    (integral_add_adjacent_intervals (hG.intervalIntegrable _ _)
      (hG.intervalIntegrable _ _)).symm
  have e3 : ∫ t in θ - ψ..θ, (1 - ρ t) * h t =
      (∫ t in θ - ψ..θ - φ, (1 - ρ t) * h t) + ∫ t in θ - φ..θ, (1 - ρ t) * h t :=
    (integral_add_adjacent_intervals ((ii_one_sub_rho S) hh _ _)
      ((ii_one_sub_rho S) hh _ _)).symm
  have c1 : ∫ t in φ..θ - ψ, ρ t * h t = ∫ t in φ..θ - ψ, Ga θ 𝔣 t * h t :=
    integral_congr_Ioc' S.φ_lt_θψ.le fun x hx => by
      rw [rhoA, if_neg (not_le.mpr hx.1), if_pos hx.2]
  have c2 : ∫ t in θ - ψ..θ - φ, ρ t * h t =
      (∫ t in θ - ψ..θ - φ, Ga θ 𝔣 t * h t) + ∫ t in θ - ψ..θ - φ, (1 - ρ t) * h t := by
    rw [← intervalIntegral.integral_add (hG.intervalIntegrable _ _) ((ii_one_sub_rho S) hh _ _)]
    refine integral_congr_Ioc' S.θψ_lt_θφ.le fun x hx => ?_
    have hφx : ¬ x ≤ φ := not_le.mpr (by linarith [hx.1, S.φ_lt_θψ])
    simp only [rhoA, if_neg hφx, if_neg (not_le.mpr hx.1), if_pos hx.2]
    ring
  have c3 : ∫ t in θ - φ..θ, ρ t * h t = ∫ t in θ - φ..θ, (1 - ρ t) * h t :=
    integral_congr_Ioc' (by linarith [S.φpos]) fun x hx => by
      have h1 : ¬ x ≤ φ := not_le.mpr (by linarith [hx.1, S.φ_lt_θφ])
      have h2 : ¬ x ≤ θ - ψ := not_le.mpr (by linarith [hx.1, S.θψ_lt_θφ])
      simp only [rhoA, if_neg h1, if_neg h2, if_neg (not_le.mpr hx.1)]
      ring
  linarith

/-- **The balance on the `β`-side** (Theorem 10.3.3): `ρ_β = F 1_I + (1 - ρ_β) 1_{[0,ψ]}` on
`[0, θ - φ]`, with `ρ_β(t) = ρ_α(θ - t)`. -/
theorem balance_beta {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ t in (0 : ℝ)..θ - φ, ρ (θ - t) * h t =
      (∫ t in (0 : ℝ)..ψ, (1 - ρ (θ - t)) * h t) + ∫ t in φ..θ - φ, Fa θ 𝔣 t * h t := by
  have hF : Continuous fun t => Fa θ 𝔣 t * h t := (continuous_Fa S.hf).mul hh
  have hψ := S.ψ_le
  have e1 : ∫ t in (0 : ℝ)..θ - φ, ρ (θ - t) * h t = (∫ t in (0 : ℝ)..φ, ρ (θ - t) * h t) +
      (∫ t in φ..ψ, ρ (θ - t) * h t) + ∫ t in ψ..θ - φ, ρ (θ - t) * h t := by
    rw [integral_add_adjacent_intervals ((ii_rhoB S) hh _ _) ((ii_rhoB S) hh _ _),
      integral_add_adjacent_intervals ((ii_rhoB S) hh _ _) ((ii_rhoB S) hh _ _)]
  have e2 : ∫ t in (0 : ℝ)..ψ, (1 - ρ (θ - t)) * h t =
      (∫ t in (0 : ℝ)..φ, (1 - ρ (θ - t)) * h t) + ∫ t in φ..ψ, (1 - ρ (θ - t)) * h t :=
    (integral_add_adjacent_intervals ((ii_one_sub_rhoB S) hh _ _)
      ((ii_one_sub_rhoB S) hh _ _)).symm
  have e3 : ∫ t in φ..θ - φ, Fa θ 𝔣 t * h t =
      (∫ t in φ..ψ, Fa θ 𝔣 t * h t) + ∫ t in ψ..θ - φ, Fa θ 𝔣 t * h t :=
    (integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)).symm
  have hGF : ∀ x, Ga θ 𝔣 (θ - x) = Fa θ 𝔣 x := fun x => by rw [Ga_eq, sub_sub_cancel]
  have c1 : ∫ t in (0 : ℝ)..φ, ρ (θ - t) * h t = ∫ t in (0 : ℝ)..φ, (1 - ρ (θ - t)) * h t :=
    integral_congr_Ioo' S.φpos.le fun x hx => by
      have h1 : ¬ θ - x ≤ φ := not_le.mpr (by linarith [hx.2, S.φ_lt_θφ])
      have h2 : ¬ θ - x ≤ θ - ψ := not_le.mpr (by linarith [hx.2, S.φψ])
      have h3 : ¬ θ - x ≤ θ - φ := not_le.mpr (by linarith [hx.2])
      simp only [rhoA, if_neg h1, if_neg h2, if_neg h3]
      ring
  have c2 : ∫ t in φ..ψ, ρ (θ - t) * h t =
      (∫ t in φ..ψ, (1 - ρ (θ - t)) * h t) + ∫ t in φ..ψ, Fa θ 𝔣 t * h t := by
    rw [← intervalIntegral.integral_add ((ii_one_sub_rhoB S) hh _ _) (hF.intervalIntegrable _ _)]
    refine integral_congr_Ioo' S.φψ.le fun x hx => ?_
    have h1 : ¬ θ - x ≤ φ := not_le.mpr (by linarith [hx.2, S.φ_lt_θψ])
    have h2 : ¬ θ - x ≤ θ - ψ := not_le.mpr (by linarith [hx.2])
    have h3 : θ - x ≤ θ - φ := by linarith [hx.1]
    simp only [rhoA, if_neg h1, if_neg h2, if_pos h3, hGF]
    ring
  have c3 : ∫ t in ψ..θ - φ, ρ (θ - t) * h t = ∫ t in ψ..θ - φ, Fa θ 𝔣 t * h t :=
    integral_congr_Ioo' (by linarith [S.φ_lt_θψ]) fun x hx => by
      have h1 : ¬ θ - x ≤ φ := not_le.mpr (by linarith [hx.2])
      have h2 : θ - x ≤ θ - ψ := by linarith [hx.1]
      simp only [rhoA, if_neg h1, if_pos h2, hGF]
  linarith

/-- The height of the cap: `∫_φ^θ ρ_α(t) sin (θ - t) dt = c_α(θ)₂ - c_α(φ)₂ = 1`. -/
theorem integral_rho_sin : ∫ t in φ..θ, ρ t * sin (θ - t) = 1 := by
  rw [integral_eq_sub_of_deriv_off (breaks_countable θ φ ψ) (continuous_Ca2 S.hf)
    (fun x hx => S.hasDerivAt_Ca2 hx) (ii_rho S (k := fun x => sin (θ - x)) (by fun_prop) _ _),
    S.Ca2_self, S.Ca2_phi, sub_zero]

/-- The reflection `t ↦ θ - t` of an integral over `[φ, θ]`. -/
theorem integral_reflect (k : ℝ → ℝ) :
    ∫ t in φ..θ, k t = ∫ t in (0 : ℝ)..θ - φ, k (θ - t) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => k t) θ, sub_sub_cancel, sub_zero]

/-- **The variation formula from the balance** (eq:balanced-area-I): for any continuous
variation `(Y₁, Y₂)` of the outer corner that respects the reflection symmetry of the family,
the variation of Lemma 9.6.7 equals `-s ∫_I F G`. -/
theorem greenRHS_eq {Y₁ Y₂ : ℝ → ℝ} {M : ℝ} (h₁ : Continuous Y₁) (h₂ : Continuous Y₂)
    (hsym₁ : ∀ t ∈ Icc 0 θ, Y₁ (θ - t) +
      (-(𝔣 (θ - (θ - t)) * cos (θ - (θ - t)) + 𝔣 (θ - t) * cos (θ - t)) / sin θ) = M - Y₁ t)
    (hsym₂ : ∀ t ∈ Icc 0 θ, Y₂ (θ - t) +
      ((𝔣 (θ - (θ - t)) * sin (θ - (θ - t)) - 𝔣 (θ - t) * sin (θ - t)) / sin θ) = Y₂ t) :
    greenRHS θ φ ψ lam Y₁ Y₂ M = -sin θ * ∫ t in φ..θ - φ, Fa θ 𝔣 t * Ga θ 𝔣 t := by
  have hs := S.hs.ne'
  have hf := S.hf
  have hP : Continuous (dotA θ Y₁ Y₂) := by unfold dotA; fun_prop
  have hQ : Continuous (dotB Y₁ Y₂) := by unfold dotB; fun_prop
  have hG := continuous_Ga (θ := θ) hf
  have hF := continuous_Fa (θ := θ) hf
  -- the pieces
  set RP := ∫ t in φ..θ, ρ t * dotA θ Y₁ Y₂ t
  set Rf := ∫ t in φ..θ, ρ t * 𝔣 t
  set Tp := ∫ t in θ - ψ..θ, (1 - ρ t) * dotA θ Y₁ Y₂ t
  set Tf := ∫ t in θ - ψ..θ, (1 - ρ t) * 𝔣 t
  set IGP := ∫ t in φ..θ - φ, Ga θ 𝔣 t * dotA θ Y₁ Y₂ t
  set IGf := ∫ t in φ..θ - φ, Ga θ 𝔣 t * 𝔣 t
  set IFQ := ∫ t in φ..θ - φ, Fa θ 𝔣 t * dotB Y₁ Y₂ t
  set IG := ∫ t in φ..θ - φ, Ga θ 𝔣 t
  set D := ∫ t in (0 : ℝ)..ψ, (1 - ρ (θ - t)) * dotB Y₁ Y₂ t
  set B := ∫ t in (0 : ℝ)..θ - φ, ρ (θ - t) * dotB Y₁ Y₂ t
  -- linearity
  have l1 : ∫ t in φ..θ, ρ t * (dotA θ Y₁ Y₂ t - 𝔣 t) = RP - Rf := by
    rw [← intervalIntegral.integral_sub ((ii_rho S) hP _ _) ((ii_rho S) hf _ _)]; congr 1; ext t; ring
  have l2 : ∫ t in θ - ψ..θ, (1 - ρ t) * (dotA θ Y₁ Y₂ t - 𝔣 t) = Tp - Tf := by
    rw [← intervalIntegral.integral_sub ((ii_one_sub_rho S) hP _ _) ((ii_one_sub_rho S) hf _ _)]; congr 1; ext t; ring
  have l3 : ∫ t in φ..θ - φ, (Ga θ 𝔣 t * dotA θ Y₁ Y₂ t + Fa θ 𝔣 t * dotB Y₁ Y₂ t -
      tan (θ / 2) * Ga θ 𝔣 t) = IGP + IFQ - tan (θ / 2) * IG := by
    have i1 : IntervalIntegrable (fun t => Ga θ 𝔣 t * dotA θ Y₁ Y₂ t) volume φ (θ - φ) :=
      (hG.mul hP).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => Fa θ 𝔣 t * dotB Y₁ Y₂ t) volume φ (θ - φ) :=
      (hF.mul hQ).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => tan (θ / 2) * Ga θ 𝔣 t) volume φ (θ - φ) :=
      (continuous_const.mul hG).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
  -- the balance
  have bP := (balance_alpha S) hP
  have bf := (balance_alpha S) hf
  have bQ := (balance_beta S) hQ
  -- the reflection of the cap
  have hrefl : ∀ t ∈ uIcc 0 (θ - φ), ρ (θ - t) * dotA θ Y₁ Y₂ (θ - t) =
      ρ (θ - t) * dotB Y₁ Y₂ t + M * (ρ (θ - t) * sin t) + ρ (θ - t) * 𝔣 (θ - t) := by
    intro t ht
    rw [uIcc_of_le (by linarith [S.φ_lt_θφ, S.φpos])] at ht
    have ht' : t ∈ Icc 0 θ := ⟨ht.1, by linarith [ht.2, S.φpos]⟩
    have e1 := hsym₁ t ht'
    have e2 := hsym₂ t ht'
    rw [sub_sub_cancel] at e1 e2
    have hY1 : Y₁ (θ - t) = M - Y₁ t - (-(𝔣 t * cos t + 𝔣 (θ - t) * cos (θ - t)) / sin θ) := by
      linarith
    have hY2 : Y₂ (θ - t) = Y₂ t - (𝔣 t * sin t - 𝔣 (θ - t) * sin (θ - t)) / sin θ := by
      linarith
    have hsθ : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
      rw [← sin_add, sub_add_cancel]
    simp only [dotA, dotB, sub_sub_cancel, hY1, hY2]
    field_simp
    rw [hsθ]
    ring
  have hRP : RP = B + M + Rf := by
    have e := (integral_reflect S) (fun t => ρ t * dotA θ Y₁ Y₂ t)
    rw [integral_congr hrefl] at e
    have i1 := (ii_rhoB S) hQ 0 (θ - φ)
    have i2 : IntervalIntegrable (fun t => M * (ρ (θ - t) * sin t)) volume 0 (θ - φ) :=
      ((ii_rhoB S) continuous_sin 0 (θ - φ)).const_mul M
    have i3 := ii_rhoB S (k := fun t => 𝔣 (θ - t)) (by fun_prop) 0 (θ - φ)
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at e
    have hsin : ∫ t in (0 : ℝ)..θ - φ, ρ (θ - t) * sin t = 1 := by
      rw [← (integral_rho_sin S), (integral_reflect S) (fun t => ρ t * sin (θ - t))]
      simp only [sub_sub_cancel]
    have hf' : ∫ t in (0 : ℝ)..θ - φ, ρ (θ - t) * 𝔣 (θ - t) = Rf :=
      ((integral_reflect S) (fun t => ρ t * 𝔣 t)).symm
    rw [hsin, hf'] at e
    linarith
  -- the target
  have htarget : -sin θ * ∫ t in φ..θ - φ, Fa θ 𝔣 t * Ga θ 𝔣 t = -IGf + tan (θ / 2) * IG := by
    have : ∀ t, sin θ * (Fa θ 𝔣 t * Ga θ 𝔣 t) = Ga θ 𝔣 t * 𝔣 t - tan (θ / 2) * Ga θ 𝔣 t := by
      intro t; simp only [Fa]; field_simp
    rw [neg_mul, ← intervalIntegral.integral_const_mul]
    simp_rw [this]
    have i1 : IntervalIntegrable (fun t => Ga θ 𝔣 t * 𝔣 t) volume φ (θ - φ) :=
      (hG.mul hf).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => tan (θ / 2) * Ga θ 𝔣 t) volume φ (θ - φ) :=
      (continuous_const.mul hG).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i3, intervalIntegral.integral_const_mul]
    ring
  rw [greenRHS, l1, l2, l3, htarget]
  linarith

end GB

end AngledSofa.AcuteMono
