import SofaProof.Obtuse.PatternI.S1961Defs
import Sofa.CurveArea

/-!
# The kinematic equations (19.5): the general identities

For the arm-length functions `F`, `G` of (19.4), with `s = sin θ`, `c = cos θ`,

* `sF = q · v_α − a'`, `sG = b' − q · v_β`, where `a(t) = h_K(α(t))`, `b(t) = h_K(β(t))`,
  `a' = e⁻_K ∘ α` and `b' = e⁺_K ∘ β`;
* `q · v_α = ((b − 1) − (a − 1)c)/s` and `q · v_β = ((b − 1)c − (a − 1))/s` (Lemma 2.4.2).

The kinematic equations (19.5) (Section 19.1, by Lemmas 7.1.1 and 7.1.4) are
`sF' = 1 + G + cF − ρ_α` and `sG' = −1 − F − cG + ρ_β`. We prove them in integrated form, with
no derivative of `F` or `G`. The ingredients are:

* `h_K(y) − h_K(x) = ∫_x^y e⁺_K` (`h_K` is Lipschitz with derivative `e⁺_K` off the countably
  many atoms of `σ_K`), and `e⁻_K = e⁺_K` off those atoms;
* `σ_K((x, y]) = e⁺_K(y) − e⁺_K(x) + ∫_x^y h_K` and `σ_K([x, y)) = e⁻_K(y) − e⁻_K(x) + ∫_x^y h_K`
  (the definition of `σ_K` as the Lebesgue–Stieltjes measure of `e⁺_K + ∫ h_K`);
* where `σ_K` is absolutely continuous, `σ_K(S) = ∫_S ρ` for its density `ρ`;
* the pointwise identities `1 + G + cF = a + (b' − c a')/s` and
  `−1 − F − cG = (a' − c b')/s − b`, which use `s² + c² = 1`.

Then, if `∫_x^y ρ_α = a'(y) − a'(x) + ∫_x^y a` (`hρ` in `armF_eq_add_integral`), the integrated
form of the first equation follows by integrating each term; likewise for `G`.

## Main statements

* `armF_eq_add_integral`, `armG_eq_add_integral`: (19.5) in integrated form on `[x, y]`, given
  the density identity for `ρ_α` (respectively `ρ_β`) on `[x, y]`.
* `integral_rhoAl_eq`, `integral_rhoBe_eq`: the density identities, where `σ_K` is absolutely
  continuous on a set containing `α([x, y))` (respectively `β((x, y])`).
* `continuousOn_armF_of`, `continuousOn_armG_of`: continuity from the integrated form.
* `intervalIntegrable_rhoAl`, `intervalIntegrable_rhoBe`: `ρ_α`, `ρ_β` are integrable on every
  bounded interval (for every compact nonempty `K`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.Arms

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {K : Set ℝ²}

/-! ## The surface area measure on intervals -/

/-- The left limit of the generating function of `σ_K` is `e⁻_K + ∫_0 h_K`. -/
theorem leftLim_arcSF (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    Function.leftLim (arcSF hK hne) t = edgeMin K t + ∫ s in (0 : ℝ)..t, supportFn K s := by
  refine leftLim_eq_of_tendsto ?_
  have h := tendsto_arcFn_nhdsLT hK hne t
  have he : arcFn K t - edgeLength K t = edgeMin K t + ∫ s in (0 : ℝ)..t, supportFn K s := by
    rw [arcFn, inner_vtxP_v, ← edgeMax_sub_edgeMin]; ring
  rw [he] at h
  exact h

/-- `σ_K([x, y)) = e⁻_K(y) − e⁻_K(x) + ∫_x^y h_K`. -/
theorem sigmaK_Ico_toReal (hK : IsCompact K) (hne : K.Nonempty) {x y : ℝ} (hxy : x ≤ y) :
    (sigmaK K (Ico x y)).toReal = edgeMin K y - edgeMin K x + ∫ s in x..y, supportFn K s := by
  have hmono := (arcSF hK hne).mono.leftLim hxy
  rw [sigmaK_eq hK hne, StieltjesFunction.measure_Ico, ENNReal.toReal_ofReal (by linarith),
    leftLim_arcSF, leftLim_arcSF,
    ← intervalIntegral.integral_interval_sub_left (integrable_supportFn hK hne 0 y)
      (integrable_supportFn hK hne 0 x)]
  ring

/-- `σ_K((x, y]) = e⁺_K(y) − e⁺_K(x) + ∫_x^y h_K`. -/
theorem sigmaK_Ioc_toReal' (hK : IsCompact K) (hne : K.Nonempty) {x y : ℝ} (hxy : x ≤ y) :
    (sigmaK K (Ioc x y)).toReal = edgeMax K y - edgeMax K x + ∫ s in x..y, supportFn K s := by
  rw [sigmaK_Ioc_toReal hK hne hxy, arcFn_sub hK hne, inner_vtxP_v, inner_vtxP_v]

/-! ## The support function and the vertices -/

/-- `h_K(y) − h_K(x) = ∫_x^y e⁺_K`. -/
theorem integral_edgeMax (hK : IsCompact K) (hne : K.Nonempty) (x y : ℝ) :
    ∫ s in x..y, edgeMax K s = supportFn K y - supportFn K x := by
  rw [← (absolutelyContinuousOnInterval_supportFn hK hne x y).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_deriv_supportFn hK hne] with s hs _
  exact hs.symm

/-- `e⁻_K = e⁺_K` off the countably many atoms of `σ_K`, after any translation. -/
theorem ae_edgeMin_eq (hK : IsCompact K) (hne : K.Nonempty) (c : ℝ) :
    ∀ᵐ x : ℝ, edgeMin K (x + c) = edgeMax K (x + c) := by
  have hc : {x : ℝ | edgeLength K (x + c) ≠ 0}.Countable :=
    (countable_edgeLength_ne_zero hK hne).preimage (add_left_injective c)
  filter_upwards [hc.ae_notMem volume] with x hx
  have h0 : edgeLength K (x + c) = 0 := by simpa using hx
  rw [edgeLength, sub_eq_zero] at h0
  exact h0.symm

theorem intervalIntegrable_edgeMax_comp (hK : IsCompact K) (hne : K.Nonempty) (c x y : ℝ) :
    IntervalIntegrable (fun s => edgeMax K (s + c)) volume x y := by
  obtain ⟨R, _, hR⟩ := exists_radius hK hne
  exact intervalIntegrable_of_bdd ((measurable_edgeMax hK hne).comp (measurable_add_const c))
    (fun t => abs_edgeMax_le hK hne hR (t + c)) x y

theorem intervalIntegrable_supportFn_comp (hK : IsCompact K) (hne : K.Nonempty) (c x y : ℝ) :
    IntervalIntegrable (fun s => supportFn K (s + c)) volume x y :=
  ((continuous_supportFn hK hne).comp (continuous_add_const c)).intervalIntegrable x y

/-- `∫_x^y e⁺_K(s + c) ds = h_K(y + c) − h_K(x + c)`. -/
theorem integral_edgeMax_comp (hK : IsCompact K) (hne : K.Nonempty) (c x y : ℝ) :
    ∫ s in x..y, edgeMax K (s + c) = supportFn K (y + c) - supportFn K (x + c) := by
  rw [intervalIntegral.integral_comp_add_right (fun s => edgeMax K s) c, integral_edgeMax hK hne]

/-! ## Densities -/

/-- The density `ρ = dσ_K/dt`, as a real function. -/
def dens (K : Set ℝ²) (x : ℝ) : ℝ := ((sigmaK K).rnDeriv volume x).toReal

theorem rhoAl_eq (θ : ℝ) (K : Set ℝ²) (x : ℝ) : rhoAl θ K x = dens K (x + (π / 2 - θ)) := rfl

theorem rhoBe_eq (K : Set ℝ²) (x : ℝ) : rhoBe K x = dens K (x + π / 2) := rfl

/-- The density of `σ_K` is integrable on every bounded interval. -/
theorem intervalIntegrable_dens (hK : IsCompact K) (hne : K.Nonempty) (x y : ℝ) :
    IntervalIntegrable (dens K) volume x y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this y x (le_of_not_ge hxy)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
  exact ((Measure.setLIntegral_rnDeriv_le _).trans_lt (sigmaK_Ioc_ne_top hK hne x y).lt_top).ne

theorem intervalIntegrable_dens_comp (hK : IsCompact K) (hne : K.Nonempty) (c x y : ℝ) :
    IntervalIntegrable (fun s => dens K (s + c)) volume x y := by
  have h := (intervalIntegrable_dens hK hne (x + c) (y + c)).comp_add_right c
  simpa using h

theorem intervalIntegrable_rhoAl (θ : ℝ) (hK : IsCompact K) (hne : K.Nonempty) (x y : ℝ) :
    IntervalIntegrable (rhoAl θ K) volume x y :=
  intervalIntegrable_dens_comp hK hne _ x y

theorem intervalIntegrable_rhoBe (hK : IsCompact K) (hne : K.Nonempty) (x y : ℝ) :
    IntervalIntegrable (rhoBe K) volume x y :=
  intervalIntegrable_dens_comp hK hne _ x y

/-- Where `σ_K` is absolutely continuous, it is the integral of its density. -/
theorem setLIntegral_rnDeriv_eq {T S : Set ℝ} (hT : MeasurableSet T)
    (hac : (sigmaK K).restrict T ≪ volume) (hS : MeasurableSet S) (hST : S ⊆ T) :
    ∫⁻ x in S, (sigmaK K).rnDeriv volume x = sigmaK K S := by
  have h1 := Measure.setLIntegral_rnDeriv' hac hS
  rw [Measure.restrict_apply hS, inter_eq_left.2 hST] at h1
  rw [← h1]
  refine setLIntegral_congr_fun_ae hS ?_
  filter_upwards [Measure.rnDeriv_restrict (sigmaK K) volume hT] with x hx hxS
  rw [hx, indicator_of_mem (hST hxS)]

/-- Where `σ_K` is absolutely continuous, `∫_x^y ρ = σ_K(S)` for `S` a.e. equal to `(x, y]`. -/
theorem integral_dens_eq {T S : Set ℝ} (hT : MeasurableSet T)
    (hac : (sigmaK K).restrict T ≪ volume) (hS : MeasurableSet S) (hST : S ⊆ T) {x y : ℝ}
    (hxy : x ≤ y) (hSae : S =ᵐ[volume] Ioc x y) :
    ∫ s in x..y, dens K s = (sigmaK K S).toReal := by
  unfold dens
  rw [intervalIntegral.integral_of_le hxy,
    integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)),
    ← setLIntegral_congr hSae, setLIntegral_rnDeriv_eq hT hac hS hST]

variable {θ : ℝ}

/-- **The density identity for `ρ_α`**: if `σ_K` is absolutely continuous on a set containing
`α([x, y))`, then `∫_x^y ρ_α = a'(y) − a'(x) + ∫_x^y a`, with `a' = e⁻_K ∘ α`. -/
theorem integral_rhoAl_eq (hK : IsCompact K) (hne : K.Nonempty) {T : Set ℝ} (hT : MeasurableSet T)
    (hac : (sigmaK K).restrict T ≪ volume) {x y : ℝ} (hxy : x ≤ y)
    (hST : Ico (al θ x) (al θ y) ⊆ T) :
    ∫ s in x..y, rhoAl θ K s =
      edgeMin K (al θ y) - edgeMin K (al θ x) + ∫ s in x..y, supportFn K (al θ s) := by
  have h1 : ∫ s in x..y, rhoAl θ K s = ∫ s in al θ x..al θ y, dens K s :=
    intervalIntegral.integral_comp_add_right (dens K) (π / 2 - θ)
  have h2 : ∫ s in x..y, supportFn K (al θ s) = ∫ s in al θ x..al θ y, supportFn K s :=
    intervalIntegral.integral_comp_add_right (supportFn K) (π / 2 - θ)
  have hle : al θ x ≤ al θ y := by simp only [al]; linarith
  rw [h1, h2, integral_dens_eq hT hac measurableSet_Ico hST hle Ico_ae_eq_Ioc,
    sigmaK_Ico_toReal hK hne hle]

/-- **The density identity for `ρ_β`**: if `σ_K` is absolutely continuous on a set containing
`β((x, y])`, then `∫_x^y ρ_β = b'(y) − b'(x) + ∫_x^y b`, with `b' = e⁺_K ∘ β`. -/
theorem integral_rhoBe_eq (hK : IsCompact K) (hne : K.Nonempty) {T : Set ℝ} (hT : MeasurableSet T)
    (hac : (sigmaK K).restrict T ≪ volume) {x y : ℝ} (hxy : x ≤ y)
    (hST : Ioc (be x) (be y) ⊆ T) :
    ∫ s in x..y, rhoBe K s =
      edgeMax K (be y) - edgeMax K (be x) + ∫ s in x..y, supportFn K (be s) := by
  have h1 : ∫ s in x..y, rhoBe K s = ∫ s in be x..be y, dens K s :=
    intervalIntegral.integral_comp_add_right (dens K) (π / 2)
  have h2 : ∫ s in x..y, supportFn K (be s) = ∫ s in be x..be y, supportFn K s :=
    intervalIntegral.integral_comp_add_right (supportFn K) (π / 2)
  have hle : be x ≤ be y := by simp only [be]; linarith
  rw [h1, h2, integral_dens_eq hT hac measurableSet_Ioc hST hle (ae_eq_refl _),
    sigmaK_Ioc_toReal' hK hne hle]

/-! ## The arms in terms of the support function -/

/-- `p · v_α = (p · u_β − (p · u_α) c)/s`. -/
theorem inner_v_al_eq (hs : sin θ ≠ 0) (p : ℝ²) (t : ℝ) :
    ⟪p, v (al θ t)⟫ = (⟪p, u (be t)⟫ - ⟪p, u (al θ t)⟫ * cos θ) / sin θ := by
  conv_lhs => rw [← cornerAt_inner (t := t) hs p]
  exact inner_cornerAt_v_al hs _ _

/-- `p · v_β = ((p · u_β) c − p · u_α)/s`. -/
theorem inner_v_be_eq (hs : sin θ ≠ 0) (p : ℝ²) (t : ℝ) :
    ⟪p, v (be t)⟫ = (⟪p, u (be t)⟫ * cos θ - ⟪p, u (al θ t)⟫) / sin θ := by
  conv_lhs => rw [← cornerAt_inner (t := t) hs p]
  exact inner_cornerAt_v_be hs _ _

/-- `sF = ((b − 1) − (a − 1)c)/s − a'`. -/
theorem armF_eq (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    armF θ K t = (((supportFn K (be t) - 1) - (supportFn K (al θ t) - 1) * cos θ) / sin θ
      - edgeMin K (al θ t)) / sin θ := by
  rw [armF, inner_v_al_eq hs, inner_innerC_u_al hs hc, inner_innerC_u_be hs hc]

/-- `sG = b' − ((b − 1)c − (a − 1))/s`. -/
theorem armG_eq (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    armG θ K t = (edgeMax K (be t)
      - ((supportFn K (be t) - 1) * cos θ - (supportFn K (al θ t) - 1)) / sin θ) / sin θ := by
  rw [armG, inner_v_be_eq hs, inner_innerC_u_al hs hc, inner_innerC_u_be hs hc]

/-- The pointwise identity `1 + G + cF = a + (b' − c a')/s`. -/
theorem one_add_armG_add (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    1 + armG θ K t + cos θ * armF θ K t = supportFn K (al θ t)
      + (edgeMax K (be t) - cos θ * edgeMin K (al θ t)) / sin θ := by
  rw [armF_eq hs hc, armG_eq hs hc]
  field_simp
  linear_combination (1 - supportFn K (al θ t)) * sin_sq_add_cos_sq θ

/-- The pointwise identity `−1 − F − cG = (a' − c b')/s − b`. -/
theorem neg_one_sub_armF_sub (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    -1 - armF θ K t - cos θ * armG θ K t =
      (edgeMin K (al θ t) - cos θ * edgeMax K (be t)) / sin θ - supportFn K (be t) := by
  rw [armF_eq hs hc, armG_eq hs hc]
  field_simp
  linear_combination (supportFn K (be t) - 1) * sin_sq_add_cos_sq θ

/-! ## The integrands of (19.5) -/

/-- The integrand of the first equation of (19.5), `(1 + G + cF − ρ_α)/s`. -/
def intF (θ : ℝ) (K : Set ℝ²) (x : ℝ) : ℝ :=
  (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ

/-- The integrand of the second equation of (19.5), `(−1 − F − cG + ρ_β)/s`. -/
def intG (θ : ℝ) (K : Set ℝ²) (x : ℝ) : ℝ :=
  (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ

/-- `intF` off the atoms: `(a + (b' − c a')/s − ρ_α)/s` with `a' = e⁺_K ∘ α`. -/
def intF' (θ : ℝ) (K : Set ℝ²) (x : ℝ) : ℝ :=
  (supportFn K (al θ x) + (edgeMax K (be x) - cos θ * edgeMax K (al θ x)) / sin θ
    - rhoAl θ K x) / sin θ

/-- `intG` off the atoms: `((a' − c b')/s − b + ρ_β)/s` with `a' = e⁺_K ∘ α`. -/
def intG' (θ : ℝ) (K : Set ℝ²) (x : ℝ) : ℝ :=
  ((edgeMax K (al θ x) - cos θ * edgeMax K (be x)) / sin θ - supportFn K (be x)
    + rhoBe K x) / sin θ

theorem ae_intF_eq (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) :
    ∀ᵐ x : ℝ, intF θ K x = intF' θ K x := by
  filter_upwards [ae_edgeMin_eq hK hne (π / 2 - θ)] with x hx
  have hx' : edgeMin K (al θ x) = edgeMax K (al θ x) := hx
  rw [intF, intF', one_add_armG_add hs hc, hx']

theorem ae_intG_eq (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) :
    ∀ᵐ x : ℝ, intG θ K x = intG' θ K x := by
  filter_upwards [ae_edgeMin_eq hK hne (π / 2 - θ)] with x hx
  have hx' : edgeMin K (al θ x) = edgeMax K (al θ x) := hx
  have e : -1 - armF θ K x - cos θ * armG θ K x + rhoBe K x =
      (-1 - armF θ K x - cos θ * armG θ K x) + rhoBe K x := by ring
  rw [intG, intG', e, neg_one_sub_armF_sub hs hc, hx']

theorem integral_intF_eq (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) (x y : ℝ) :
    ∫ s in x..y, intF θ K s = ∫ s in x..y, intF' θ K s :=
  intervalIntegral.integral_congr_ae ((ae_intF_eq hK hne hs hc).mono fun _ h _ => h)

theorem integral_intG_eq (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) (x y : ℝ) :
    ∫ s in x..y, intG θ K s = ∫ s in x..y, intG' θ K s :=
  intervalIntegral.integral_congr_ae ((ae_intG_eq hK hne hs hc).mono fun _ h _ => h)

theorem intervalIntegrable_intF' (θ : ℝ) (hK : IsCompact K) (hne : K.Nonempty) (x y : ℝ) :
    IntervalIntegrable (intF' θ K) volume x y := by
  have iA : IntervalIntegrable (fun s => supportFn K (al θ s)) volume x y :=
    intervalIntegrable_supportFn_comp hK hne (π / 2 - θ) x y
  have iB : IntervalIntegrable (fun s => edgeMax K (be s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2) x y
  have iA' : IntervalIntegrable (fun s => edgeMax K (al θ s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2 - θ) x y
  have iρ := intervalIntegrable_rhoAl θ hK hne x y
  exact ((iA.add ((iB.sub (iA'.const_mul (cos θ))).div_const (sin θ))).sub iρ).div_const _

theorem intervalIntegrable_intG' (θ : ℝ) (hK : IsCompact K) (hne : K.Nonempty) (x y : ℝ) :
    IntervalIntegrable (intG' θ K) volume x y := by
  have iB : IntervalIntegrable (fun s => supportFn K (be s)) volume x y :=
    intervalIntegrable_supportFn_comp hK hne (π / 2) x y
  have iB' : IntervalIntegrable (fun s => edgeMax K (be s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2) x y
  have iA' : IntervalIntegrable (fun s => edgeMax K (al θ s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2 - θ) x y
  have iρ := intervalIntegrable_rhoBe hK hne x y
  exact ((((iA'.sub (iB'.const_mul (cos θ))).div_const (sin θ)).sub iB).add iρ).div_const _

/-! ## (19.5) in integrated form -/

/-- **The first kinematic equation (19.5)** in integrated form on `[x, y]`, given the density
identity `∫_x^y ρ_α = a'(y) − a'(x) + ∫_x^y a`. -/
theorem armF_eq_add_integral (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) {x y : ℝ}
    (hρ : ∫ s in x..y, rhoAl θ K s =
      edgeMin K (al θ y) - edgeMin K (al θ x) + ∫ s in x..y, supportFn K (al θ s)) :
    armF θ K y = armF θ K x + ∫ s in x..y, intF θ K s := by
  have iA : IntervalIntegrable (fun s => supportFn K (al θ s)) volume x y :=
    intervalIntegrable_supportFn_comp hK hne (π / 2 - θ) x y
  have iB : IntervalIntegrable (fun s => edgeMax K (be s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2) x y
  have iA' : IntervalIntegrable (fun s => edgeMax K (al θ s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2 - θ) x y
  have iρ := intervalIntegrable_rhoAl θ hK hne x y
  have hB : ∫ s in x..y, edgeMax K (be s) = supportFn K (be y) - supportFn K (be x) :=
    integral_edgeMax_comp hK hne (π / 2) x y
  have hA : ∫ s in x..y, edgeMax K (al θ s) = supportFn K (al θ y) - supportFn K (al θ x) :=
    integral_edgeMax_comp hK hne (π / 2 - θ) x y
  have hI : ∫ s in x..y, intF' θ K s = ((∫ s in x..y, supportFn K (al θ s))
      + ((∫ s in x..y, edgeMax K (be s)) - cos θ * ∫ s in x..y, edgeMax K (al θ s)) / sin θ
      - ∫ s in x..y, rhoAl θ K s) / sin θ := by
    simp only [intF']
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (iA.add ((iB.sub (iA'.const_mul (cos θ))).div_const (sin θ))) iρ,
      intervalIntegral.integral_add iA ((iB.sub (iA'.const_mul (cos θ))).div_const (sin θ)),
      intervalIntegral.integral_div, intervalIntegral.integral_sub iB (iA'.const_mul (cos θ)),
      intervalIntegral.integral_const_mul]
  rw [integral_intF_eq hK hne hs hc, hI, hB, hA, hρ, armF_eq hs hc, armF_eq hs hc]
  field_simp
  ring

/-- **The second kinematic equation (19.5)** in integrated form on `[x, y]`, given the density
identity `∫_x^y ρ_β = b'(y) − b'(x) + ∫_x^y b`. -/
theorem armG_eq_add_integral (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) {x y : ℝ}
    (hρ : ∫ s in x..y, rhoBe K s =
      edgeMax K (be y) - edgeMax K (be x) + ∫ s in x..y, supportFn K (be s)) :
    armG θ K y = armG θ K x + ∫ s in x..y, intG θ K s := by
  have iB : IntervalIntegrable (fun s => supportFn K (be s)) volume x y :=
    intervalIntegrable_supportFn_comp hK hne (π / 2) x y
  have iB' : IntervalIntegrable (fun s => edgeMax K (be s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2) x y
  have iA' : IntervalIntegrable (fun s => edgeMax K (al θ s)) volume x y :=
    intervalIntegrable_edgeMax_comp hK hne (π / 2 - θ) x y
  have iρ := intervalIntegrable_rhoBe hK hne x y
  have hB : ∫ s in x..y, edgeMax K (be s) = supportFn K (be y) - supportFn K (be x) :=
    integral_edgeMax_comp hK hne (π / 2) x y
  have hA : ∫ s in x..y, edgeMax K (al θ s) = supportFn K (al θ y) - supportFn K (al θ x) :=
    integral_edgeMax_comp hK hne (π / 2 - θ) x y
  have hI : ∫ s in x..y, intG' θ K s = (((∫ s in x..y, edgeMax K (al θ s))
      - cos θ * ∫ s in x..y, edgeMax K (be s)) / sin θ - (∫ s in x..y, supportFn K (be s))
      + ∫ s in x..y, rhoBe K s) / sin θ := by
    simp only [intG']
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (((iA'.sub (iB'.const_mul (cos θ))).div_const (sin θ)).sub iB) iρ,
      intervalIntegral.integral_sub ((iA'.sub (iB'.const_mul (cos θ))).div_const (sin θ)) iB,
      intervalIntegral.integral_div, intervalIntegral.integral_sub iA' (iB'.const_mul (cos θ)),
      intervalIntegral.integral_const_mul]
  rw [integral_intG_eq hK hne hs hc, hI, hB, hA, hρ, armG_eq hs hc, armG_eq hs hc]
  field_simp
  ring

/-! ## Continuity -/

/-- If `F = F(x₀) + ∫_{x₀} (19.5)` on `S`, then `F` is continuous on `S`. -/
theorem continuousOn_armF_of (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) {S : Set ℝ} {x₀ : ℝ}
    (h : ∀ y ∈ S, armF θ K y = armF θ K x₀ + ∫ s in x₀..y, intF θ K s) :
    ContinuousOn (armF θ K) S := by
  have hcont : Continuous fun y => armF θ K x₀ + ∫ s in x₀..y, intF' θ K s :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (intervalIntegrable_intF' θ hK hne) x₀)
  refine hcont.continuousOn.congr fun y hy => ?_
  rw [h y hy, integral_intF_eq hK hne hs hc]

/-- If `G = G(x₀) + ∫_{x₀} (19.5)` on `S`, then `G` is continuous on `S`. -/
theorem continuousOn_armG_of (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) {S : Set ℝ} {x₀ : ℝ}
    (h : ∀ y ∈ S, armG θ K y = armG θ K x₀ + ∫ s in x₀..y, intG θ K s) :
    ContinuousOn (armG θ K) S := by
  have hcont : Continuous fun y => armG θ K x₀ + ∫ s in x₀..y, intG' θ K s :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (intervalIntegrable_intG' θ hK hne) x₀)
  refine hcont.continuousOn.congr fun y hy => ?_
  rw [h y hy, integral_intG_eq hK hne hs hc]

end AngledSofa.Obtuse.PatternI.C2076.Arms
