import SofaProof.Paper.ChA_P11

/-!
# Proposition A.1.1: real analyticity of the two moments

The last sentence of Proposition A.1.1 says that the residual and the phase equation (the two
moments `N`, `T`) are affine in `κ` and real analytic in the angles, including at `θ = π/2`
and at vanishing phase lengths. Affinity is `propA11_affine` (`Paper/ChA_P11.lean`). Here we
prove analyticity.

The proof writes every ingredient in closed form through the entire function
`ex(z) = (e^z − 1)/z` (`exA`, defined as the slope of `exp` at `0`, so that `ex(0) = 1`), as the
paper does with `E_α(t) = t ex(αt)`:
* `F₀(y) = (y − φ) ex(k(y − φ))` (`F0_eq_exA`);
* `B(χ) = e^{kℓ} e^{k(θ−ψ−φ)} + ℓ ex(2kℓ)/(2s)` (`Bcoef_chi`);
* `C(χ) = e^{kℓ} F₀(θ − ψ) + F₀(ψ)²/(4s) + F₀(ψ)/2` (`Ccoef_chi`).

These identities hold for all real angles, with no case split at `k = 0`. The moments
`N = NC(θ, φ, ψ, dOf)` and `T = TC(θ, φ, ψ, dOf)` (`NanA`, `TanA`) are therefore real
analytic in `(θ, φ, ψ)` on the set `UA` where they are defined: `sin θ ≠ 0`, and the
denominator `sin χ − B(χ) sin φ` of the continuity equation (P) is nonzero. `UA` is open
(`isOpen_UA`). It contains `θ = π/2` (`k = 0`) and every point with vanishing first phase length
`φ = 0` and `0 < θ < π` (`mem_UA_of_phi_zero`). On the cut region
`φ ≤ ψ ≤ θ − ψ`, `NanA` and `TanA` equal the residuals `Nres` and `Tres` of Section 10.5
(`Nres_eq_NanA`, `Tres_eq_TanA`). For a fixed offset `d`, the moments are analytic wherever
`sin θ ≠ 0` (`analyticAt_NC`, `analyticAt_TC`).
-/

noncomputable section

namespace AngledSofa.Paper.PA11

open Real Set Filter Topology FivePhase

/-! ## The entire function `ex` -/

/-- `ex(z) = (e^z − 1)/z`, with `ex(0) = 1`: the slope of `exp` at `0`. -/
def exA : ℝ → ℝ := dslope Real.exp 0

theorem exA_zero : exA 0 = 1 := by
  simp [exA, dslope_same, Real.deriv_exp]

theorem mul_exA (z : ℝ) : z * exA z = Real.exp z - 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [exA, dslope_of_ne _ hz, slope_def_field, sub_zero, Real.exp_zero]
    field_simp

theorem analyticAt_exA (z : ℝ) : AnalyticAt ℝ exA z := by
  rcases eq_or_ne z 0 with rfl | hz
  · obtain ⟨p, hp⟩ := (analyticAt_rexp (x := (0 : ℝ)))
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have h : AnalyticAt ℝ (fun w => (Real.exp w - 1) / w) z :=
      (analyticAt_rexp.sub analyticAt_const).div analyticAt_id hz
    refine h.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [exA, dslope_of_ne _ hw, slope_def_field, sub_zero, Real.exp_zero]

@[fun_prop]
theorem analyticAt_exA_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => exA (f y)) x :=
  (analyticAt_exA _).comp hf

@[fun_prop]
theorem analyticAt_fst_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F × G} {x : E} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => (f y).1) x :=
  analyticAt_fst.comp hf

@[fun_prop]
theorem analyticAt_snd_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F × G} {x : E} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => (f y).2) x :=
  analyticAt_snd.comp hf

@[fun_prop]
theorem analyticAt_sin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => Real.sin (f y)) x :=
  Real.analyticAt_sin.comp hf

@[fun_prop]
theorem analyticAt_cos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => Real.cos (f y)) x :=
  Real.analyticAt_cos.comp hf

/-! ## Closed forms without division by `k` -/

/-- `∫_0^L e^{αu} du = L ex(αL)` for every real `α`. -/
theorem integral_exp_eq_exA (α L : ℝ) :
    (∫ u in (0 : ℝ)..L, Real.exp (α * u)) = L * exA (α * L) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [exA_zero]
  · have hder : ∀ u ∈ uIcc 0 L, HasDerivAt (fun u => Real.exp (α * u) / α)
        (Real.exp (α * u)) u := by
      intro u _
      refine ((((hasDerivAt_id' u).const_mul α).exp).div_const α).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun u => Real.exp (α * u)).intervalIntegrable _ _)]
    have h := mul_exA (α * L)
    simp only [mul_zero, Real.exp_zero]
    field_simp
    linear_combination -h

/-- `F₀(y) = (y − φ) ex(k(y − φ))`. -/
theorem F0_eq_exA (θ φ y : ℝ) :
    F0 θ φ y = (y - φ) * exA (Real.cos θ / Real.sin θ * (y - φ)) := by
  have hk := mul_F0 θ φ y
  have he := mul_exA (Real.cos θ / Real.sin θ * (y - φ))
  rcases eq_or_ne (Real.cos θ / Real.sin θ) 0 with h0 | h0
  · rw [F0, linODE_def, h0]; simp [exA_zero]
  · apply mul_left_cancel₀ h0
    rw [hk]
    linear_combination (-1 : ℝ) * he

/-- `B(χ) = e^{kℓ} e^{k(θ−ψ−φ)} + ℓ ex(2kℓ)/(2s)`. -/
theorem Bcoef_chi (θ φ ψ : ℝ) :
    Bcoef θ φ ψ (θ - φ) =
      Real.exp (Real.cos θ / Real.sin θ * (ψ - φ)) *
          Real.exp (Real.cos θ / Real.sin θ * (θ - ψ - φ)) +
        (ψ - φ) * exA (2 * (Real.cos θ / Real.sin θ) * (ψ - φ)) / (2 * Real.sin θ) := by
  set k := Real.cos θ / Real.sin θ with hk
  rw [Bcoef, linODE_def]
  have e1 : (∫ x in θ - ψ..θ - φ, Real.exp (k * (θ - φ - x)) *
      (fun x => Real.exp (k * (θ - x - φ)) / (2 * Real.sin θ)) x) =
      ∫ x in θ - ψ..θ - φ, (fun u => Real.exp (2 * k * u) / (2 * Real.sin θ)) (θ - φ - x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only
    rw [mul_div_assoc', ← Real.exp_add]
    ring_nf
  rw [e1, intervalIntegral.integral_comp_sub_left (fun u => Real.exp (2 * k * u) / (2 * Real.sin θ)),
    intervalIntegral.integral_div, sub_self, show θ - φ - (θ - ψ) = ψ - φ by ring,
    integral_exp_eq_exA]

/-- `C(χ) = e^{kℓ} F₀(θ − ψ) + F₀(ψ)²/(4s) + F₀(ψ)/2`. -/
theorem Ccoef_chi (θ φ ψ : ℝ) :
    Ccoef θ φ ψ (θ - φ) =
      Real.exp (Real.cos θ / Real.sin θ * (ψ - φ)) * F0 θ φ (θ - ψ) +
        F0 θ φ ψ ^ 2 / (4 * Real.sin θ) + F0 θ φ ψ / 2 := by
  set k := Real.cos θ / Real.sin θ with hk
  set G : ℝ → ℝ := fun u => F0 θ φ (φ + u) with hG
  rw [Ccoef, linODE_def]
  have e1 : (∫ x in θ - ψ..θ - φ, Real.exp (k * (θ - φ - x)) *
      (fun x => F0 θ φ (θ - x) / (2 * Real.sin θ) + 1 / 2) x) =
      ∫ x in θ - ψ..θ - φ, (fun u => Real.exp (k * u) * G u / (2 * Real.sin θ) +
        Real.exp (k * u) / 2) (θ - φ - x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hG]
    rw [show φ + (θ - φ - x) = θ - x by ring]
    ring
  rw [e1, intervalIntegral.integral_comp_sub_left
    (fun u => Real.exp (k * u) * G u / (2 * Real.sin θ) + Real.exp (k * u) / 2),
    sub_self, show θ - φ - (θ - ψ) = ψ - φ by ring]
  have hGd : ∀ u, HasDerivAt G (k * G u + 1) u := by
    intro u
    have := (hasDerivAt_F0 θ φ (φ + u)).comp u ((hasDerivAt_id' u).const_add φ)
    simp only [mul_one] at this
    exact this
  have hexp : ∀ u, Real.exp (k * u) = k * G u + 1 := by
    intro u
    have := mul_F0 θ φ (φ + u)
    simp only [hG]
    rw [this, show φ + u - φ = u by ring]; ring
  have hint1 : (∫ u in (0 : ℝ)..ψ - φ, Real.exp (k * u) * G u) = G (ψ - φ) ^ 2 / 2 := by
    have hder : ∀ u ∈ uIcc 0 (ψ - φ), HasDerivAt (fun u => G u ^ 2 / 2)
        (Real.exp (k * u) * G u) u := by
      intro u _
      refine (((hGd u).pow 2).div_const 2).congr_deriv ?_
      rw [hexp]; norm_num; ring
    have hc : Continuous G := (continuous_F0 θ φ).comp (continuous_const.add continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun u => Real.exp (k * u) * G u).intervalIntegrable _ _)]
    simp [hG, F0_self]
  have hc : Continuous G := (continuous_F0 θ φ).comp (continuous_const.add continuous_id)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_div, intervalIntegral.integral_div,
    hint1, integral_exp_eq_exA, ← F0_eq_exA]
  · have hGl : G (ψ - φ) = F0 θ φ ψ := by
      simp only [hG]; rw [show φ + (ψ - φ) = ψ by ring]
    rw [hGl]
    ring
  · exact (by fun_prop : Continuous fun u =>
      Real.exp (k * u) * G u / (2 * Real.sin θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun u => Real.exp (k * u) / 2).intervalIntegrable _ _

/-! ## Analyticity of the two moments -/

/-- The moment `N` at the offset fixed by (P), as a function of `(θ, φ, ψ)`. -/
def NanA (p : ℝ × ℝ × ℝ) : ℝ := NC p.1 p.2.1 p.2.2 (dOf p.1 p.2.1 p.2.2)

/-- The moment `T` at the offset fixed by (P), as a function of `(θ, φ, ψ)`. -/
def TanA (p : ℝ × ℝ × ℝ) : ℝ := TC p.1 p.2.1 p.2.2 (dOf p.1 p.2.1 p.2.2)

/-- The denominator `sin χ − B(χ) sin φ` of the continuity equation (P). -/
def denA (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sin (p.1 - p.2.1) - Bcoef p.1 p.2.1 p.2.2 (p.1 - p.2.1) * Real.sin p.2.1

/-- The set where the formula is defined: `sin θ ≠ 0` and the denominator of (P) is nonzero. -/
def UA : Set (ℝ × ℝ × ℝ) := {p | Real.sin p.1 ≠ 0 ∧ denA p ≠ 0}

theorem Nres_eq_NanA {θ φ ψ : ℝ} (hs : Real.sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    Nres θ φ ψ = NanA (θ, φ, ψ) :=
  Nres_eq_NC hs hφψ hψ

theorem Tres_eq_TanA {θ φ ψ : ℝ} (hs : Real.sin θ ≠ 0) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) :
    Tres θ φ ψ = TanA (θ, φ, ψ) :=
  Tres_eq_TC hs hφψ hψ

/-- For a fixed offset `d`, the moment `N` is real analytic in `(θ, φ, ψ)` wherever
`sin θ ≠ 0`. -/
theorem analyticAt_NC (d : ℝ) {p : ℝ × ℝ × ℝ} (hs : Real.sin p.1 ≠ 0) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => NC p.1 p.2.1 p.2.2 d) p := by
  have h2 : 2 * Real.sin p.1 ≠ 0 := mul_ne_zero two_ne_zero hs
  have h4 : 4 * Real.sin p.1 ≠ 0 := mul_ne_zero four_ne_zero hs
  simp only [NC, midArm, Bcoef_chi, Ccoef_chi, F0_eq_exA]
  fun_prop (disch := first | assumption | norm_num)

/-- For a fixed offset `d`, the moment `T` is real analytic in `(θ, φ, ψ)` wherever
`sin θ ≠ 0`. -/
theorem analyticAt_TC (d : ℝ) {p : ℝ × ℝ × ℝ} (hs : Real.sin p.1 ≠ 0) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => TC p.1 p.2.1 p.2.2 d) p := by
  simp only [TC, midArm, F0_eq_exA]
  fun_prop (disch := first | assumption | norm_num)

theorem analyticAt_denA {p : ℝ × ℝ × ℝ} (hs : Real.sin p.1 ≠ 0) : AnalyticAt ℝ denA p := by
  have h2 : 2 * Real.sin p.1 ≠ 0 := mul_ne_zero two_ne_zero hs
  unfold denA
  simp only [Bcoef_chi]
  fun_prop (disch := first | assumption | norm_num)

theorem analyticAt_dOf {p : ℝ × ℝ × ℝ} (hp : p ∈ UA) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => dOf p.1 p.2.1 p.2.2) p := by
  obtain ⟨hs, hd⟩ := hp
  have h2 : 2 * Real.sin p.1 ≠ 0 := mul_ne_zero two_ne_zero hs
  have h4 : 4 * Real.sin p.1 ≠ 0 := mul_ne_zero four_ne_zero hs
  have hd' := hd
  simp only [denA, Bcoef_chi] at hd'
  simp only [dOf, Bcoef_chi, Ccoef_chi, F0_eq_exA]
  fun_prop (disch := first | assumption | norm_num)

/-- **Proposition A.1.1**, analyticity: the moment `N` (at the offset fixed by the continuity
equation) is real analytic in the angles `(θ, φ, ψ)` on the set `UA` where it is defined. -/
theorem analyticOnNhd_NanA : AnalyticOnNhd ℝ NanA UA := by
  intro p hp
  have hd := analyticAt_dOf hp
  obtain ⟨hs, -⟩ := hp
  have h2 : 2 * Real.sin p.1 ≠ 0 := mul_ne_zero two_ne_zero hs
  have h4 : 4 * Real.sin p.1 ≠ 0 := mul_ne_zero four_ne_zero hs
  unfold NanA
  simp only [NC, midArm, Bcoef_chi, Ccoef_chi, F0_eq_exA]
  fun_prop (disch := first | assumption | norm_num)

/-- **Proposition A.1.1**, analyticity: the moment `T` (at the offset fixed by the continuity
equation) is real analytic in the angles `(θ, φ, ψ)` on the set `UA` where it is defined. -/
theorem analyticOnNhd_TanA : AnalyticOnNhd ℝ TanA UA := by
  intro p hp
  have hd := analyticAt_dOf hp
  obtain ⟨hs, -⟩ := hp
  unfold TanA
  simp only [TC, midArm, F0_eq_exA]
  fun_prop (disch := first | assumption | norm_num)

/-- The domain `UA` is open. -/
theorem isOpen_UA : IsOpen UA := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨hs, hd⟩ := hp
  have h1 : ∀ᶠ q in 𝓝 p, Real.sin q.1 ≠ 0 :=
    ((Real.continuous_sin.comp continuous_fst).continuousAt).eventually_ne hs
  have h2 : ∀ᶠ q in 𝓝 p, denA q ≠ 0 := (analyticAt_denA hs).continuousAt.eventually_ne hd
  filter_upwards [h1, h2] with q hq1 hq2
  exact ⟨hq1, hq2⟩

/-- `UA` contains `θ = π/2` (where `k = cot θ = 0`) whenever the denominator of (P) is nonzero,
and every point with vanishing first cut `φ = 0` and `0 < θ < π`. -/
theorem mem_UA_of_phi_zero {θ ψ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : (θ, 0, ψ) ∈ UA := by
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne'
  refine ⟨hs, ?_⟩
  simp only [denA, sub_zero, Real.sin_zero, mul_zero]
  exact hs

/-- **Proposition A.1.1**, the last sentence, in one statement: on the open set `UA`, which
contains `θ = π/2` and the points with `φ = 0`, the moments `N`, `T` at the offset fixed by (P)
are real analytic in `(θ, φ, ψ)`; on the cut region `φ ≤ ψ ≤ θ − ψ` they are the residuals of
Section 10.5; and for each offset `d` the residuals are affine in `d`. -/
theorem propA11_analytic :
    IsOpen UA ∧ AnalyticOnNhd ℝ NanA UA ∧ AnalyticOnNhd ℝ TanA UA ∧
      (∀ θ φ ψ : ℝ, Real.sin θ ≠ 0 → φ ≤ ψ → ψ ≤ θ - ψ →
        Nres θ φ ψ = NanA (θ, φ, ψ) ∧ Tres θ φ ψ = TanA (θ, φ, ψ)) ∧
      (∀ θ φ ψ d : ℝ, Real.sin θ ≠ 0 → φ ≤ ψ → ψ ≤ θ - ψ →
        NresD θ φ ψ d = NresD θ φ ψ 0 + d * (NresD θ φ ψ 1 - NresD θ φ ψ 0) ∧
        TresD θ φ ψ d = TresD θ φ ψ 0 + d * (TresD θ φ ψ 1 - TresD θ φ ψ 0)) :=
  ⟨isOpen_UA, analyticOnNhd_NanA, analyticOnNhd_TanA,
    fun _ _ _ hs h1 h2 => ⟨Nres_eq_NanA hs h1 h2, Tres_eq_TanA hs h1 h2⟩,
    fun _ _ _ d hs h1 h2 => propA11_affine hs h1 h2 d⟩

end AngledSofa.Paper.PA11
