import SofaProof.Obtuse.PatternI.S1959Fix
import SofaProof.Obtuse.PatternI.S1957Wall
import SofaProof.Obtuse.PatternI.C2087L2
import SofaProof.Obtuse.PatternI.C2076Thm2042Main
import SofaProof.Obtuse.PatternI.S1959Cor1953
import SofaProof.Obtuse.PatternI.S1911Contact
import SofaProof.Obtuse.PatternI.S1911Lem1911
import SofaProof.Obtuse.PatternI.S1961PhiG

/-!
# The two chords of the fixed-cut step of Proposition 19.5.9

We prove `ChordE1959 θ φ` (the paragraphs "A chord on the left" and "A chord on the right" in
the proof of **Proposition 19.5.9**) for `π/2 < θ ≤ θc`: if `φ < φ_F` and
`h₀ = −cos(θ − φ) > 0`, then `E = V_R − u_α(φ) ∈ K`; and its mirror.

Following the paper, we exhibit points of `K` on either side of `E` at height `h₀`:

* on the left, the segment from the foot `X_α(φ)` (on the cut line, at height `0`) to the
  contact `c_β(φ)`, which lies strictly on the negative side of the cut line, since
  `A_{c_β(φ)}(φ) = c − s²G(φ) < 0`, and has height `1 − ∫_0^φ ρ_β sin ≥ cos φ > h₀`, because
  `ρ_β ≤ 1` on `[0, φ]` by (19.15). (The paper uses the end `T_L` of the top edge instead of
  `c_β(φ)`; either point works.)
* on the right, the segment from `V_R` to the contact `c_α(t₁)` with `t₁ = φ + π/2`, whose
  normal `u_α(t₁) = v_α(φ)` is parallel to the cut; its height is
  `1 − ∫_{t₁}^θ ρ_α(x) sin(θ − x) dx ≥ 1 − (1 − cos(θ − t₁))/s > h₀`, since `ρ_α ≤ 1/s` on
  `[t₁, θ]` by the reflection of (19.15).

The heights of the contacts come from Lemma 20.8.1 (`C2087L.lem2081_F`, `C2087L.lem2081_G`)
and the expressions of `q₂` through the contacts (`C2087L.cornerH_eq_vtxM`,
`C2087L.cornerH_eq_vtxP`). The bound (19.15) uses the refined law (K2), and on the zero set of
an arm the vanishing of its derivative (`C2076.ae_deriv_eq_zero_of_eq_zero`) with the
kinematics (19.5).

## Main statements

* `S1959Step.ae_rhoAl_le`, `S1959Step.ae_rhoBe_le`: the first bound of (19.15) and its
  reflection.
* `S1959Step.armG_bound`, `S1959Step.armF_bound`: the second bound of (19.15),
  `sG sin t ≤ 1 + cos t`, and its reflection.
* `S1959Step.vtxP_be_height`, `S1959Step.vtxM_al_height`: the heights of the contacts.
* `S1959Step.mem_of_two_chords`: the convexity step.
* `chordE1959 : ∀ θ, π/2 < θ → θ ≤ θc → ChordE1959 θ (phiG θ)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace S1959Step

variable {θ φ : ℝ} {K : Set ℝ²}

/-! ## Elementary facts -/

lemma inner_uu (a b : ℝ) : ⟪u a, u b⟫ = cos (a - b) := by
  rw [inner_eq]; simp only [u_coord_zero, u_coord_one]; rw [cos_sub]

lemma inner_vu (a b : ℝ) : ⟪v a, u b⟫ = sin (b - a) := by
  rw [inner_eq]; simp only [v_coord_zero, v_coord_one, u_coord_zero, u_coord_one]
  rw [sin_sub]; ring

lemma v_add_pi_div_two (x : ℝ) : v (x + π / 2) = -u x := by
  ext i; fin_cases i <;> simp [cos_add_pi_div_two, sin_add_pi_div_two]

lemma lawPlus_le_max_one (G : ℝ) : lawPlus G ≤ max 1 G := by
  unfold lawPlus
  have h1 : max G 0 ≤ max 1 G :=
    max_le (le_max_right _ _) (zero_le_one.trans (le_max_left _ _))
  have h2 : (1 : ℝ) ≤ max 1 G := le_max_left _ _
  exact max_le h1 (by linarith)

/-- `1 + cos x < sin x` for `π/2 < x < π` (that is, `cot(x/2) < 1`). -/
lemma one_add_cos_lt_sin {x : ℝ} (h1 : π / 2 < x) (h2 : x < π) : 1 + cos x < sin x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2
  have hc : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
  have hsc := sin_sq_add_cos_sq x
  by_contra h
  push Not at h
  have hc1 : -1 < cos x := by nlinarith
  nlinarith [mul_pos hs hs]

/-- The numerical step of the right chord: for `0 < ε < π/6` and `s > 2/3`,
`sin ε ≤ 1 − (1 − cos ε)/s`. -/
lemma num_chord {s ε : ℝ} (hs : 2 / 3 < s) (hε0 : 0 < ε) (hε6 : ε < π / 6) :
    sin ε ≤ 1 - s⁻¹ * (1 - cos ε) := by
  have hsε : sin ε < 1 / 2 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hε6
    rwa [sin_pi_div_six] at this
  have hsε0 : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hcε0 : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
  have hcε1 : cos ε ≤ 1 := cos_le_one ε
  have hsc := sin_sq_add_cos_sq ε
  have h1 : 1 - cos ε ≤ sin ε ^ 2 := by nlinarith
  have hs0 : 0 < s := by linarith
  have hinv : s⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hs0 (by norm_num)]; linarith
  have h2 : s⁻¹ * (1 - cos ε) ≤ 3 / 2 * sin ε ^ 2 := by
    have : 0 ≤ 1 - cos ε := by linarith
    have hi0 : 0 < s⁻¹ := inv_pos.2 hs0
    nlinarith [mul_le_mul_of_nonneg_left h1 hi0.le]
  nlinarith

/-! ## The bound (19.15) -/

/-- The first bound of **(19.15)**, reflected: where `F ≥ 0`, `ρ_α ≤ max(1, G)` almost
everywhere. (Where `F > 0` this is the refined law (K2); on the zero set of `F` the derivative
of `F` vanishes a.e., so (19.5) gives `ρ_α = 1 + G`, and (K2) gives `G ≤ −1/3`.) -/
theorem ae_rhoAl_le (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsStructuredMax θ K) :
    ∀ᵐ x, x ∈ Icc 0 θ → 0 ≤ armF θ K x → rhoAl θ K x ≤ max 1 (armG θ K x) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hz := C2076.ae_deriv_eq_zero_of_eq_zero (S1957.kinF hθ1 hθπ hK.regular).2
  filter_upwards [hK.law_al, hz, S1957.ae_ne_pt 0, S1957.ae_ne_pt θ] with x hlaw hzx hx0 hxθ
    hxI hF
  obtain ⟨-, h2, h3⟩ := hlaw hxI
  rcases hF.lt_or_eq with hF | hF
  · exact (h2 hF).trans (lawPlus_le_max_one _)
  · have hxo : x ∈ Ioo 0 θ := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), lt_of_le_of_ne hxI.2 hxθ⟩
    have hG := h3 hF.symm
    have hf := hzx hxo hF.symm
    unfold S1957.fF at hf
    rw [div_eq_zero_iff] at hf
    rcases hf with hf | hf
    · rw [← hF, mul_zero] at hf
      have : (1 : ℝ) ≤ max 1 (armG θ K x) := le_max_left _ _
      linarith
    · exact absurd hf hs.ne'

/-- The first bound of **(19.15)**: where `G ≥ 0`, `ρ_β ≤ max(1, F)` almost everywhere. -/
theorem ae_rhoBe_le (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsStructuredMax θ K) :
    ∀ᵐ x, x ∈ Icc 0 θ → 0 ≤ armG θ K x → rhoBe K x ≤ max 1 (armF θ K x) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hz := C2076.ae_deriv_eq_zero_of_eq_zero (S1957.kinG hθ1 hθπ hK.regular).2
  filter_upwards [hK.law_be, hz, S1957.ae_ne_pt 0, S1957.ae_ne_pt θ] with x hlaw hzx hx0 hxθ
    hxI hG
  obtain ⟨-, h2, h3⟩ := hlaw hxI
  rcases hG.lt_or_eq with hG | hG
  · exact (h2 hG).trans (lawPlus_le_max_one _)
  · have hxo : x ∈ Ioo 0 θ := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), lt_of_le_of_ne hxI.2 hxθ⟩
    have hF := h3 hG.symm
    have hf := hzx hxo hG.symm
    unfold S1957.fG at hf
    rw [div_eq_zero_iff] at hf
    rcases hf with hf | hf
    · rw [← hG, mul_zero] at hf
      have : (1 : ℝ) ≤ max 1 (armF θ K x) := le_max_left _ _
      linarith
    · exact absurd hf hs.ne'

/-- The second bound of **(19.15)**: `sG sin t ≤ 1 + cos t`, from `q₂ ≤ 1` (Corollary 19.5.3
with (K5)) and the height `h_β ≥ 0` of the contact `c_β(t)`. -/
theorem armG_bound (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsStructuredMax θ K)
    (h53 : Cor1953 θ) {x : ℝ} (hx : x ∈ Icc 0 θ) :
    sin θ * armG θ K x * sin x ≤ 1 + cos x := by
  have hs := C2076.sin_ne_zero_of_obtuse hθ1 hθπ
  have hc := C2076.one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  have hC := hK.regular.isCap
  have e := C2087L.cornerH_eq_vtxP hs hc K x
  have hq := h53 K hC hK.regular.grounded hK.top x hx
  have hv := (hC.subset (vtxP_mem hC.isCompact hC.nonempty (be x))).1
  linarith

/-- The second bound of **(19.15)**, reflected: `sF sin(θ − t) ≤ 1 + cos(θ − t)`. -/
theorem armF_bound (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsStructuredMax θ K)
    (h53 : Cor1953 θ) {x : ℝ} (hx : x ∈ Icc 0 θ) :
    sin θ * armF θ K x * sin (θ - x) ≤ 1 + cos (θ - x) := by
  have hs := C2076.sin_ne_zero_of_obtuse hθ1 hθπ
  have hc := C2076.one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  have hC := hK.regular.isCap
  have e := C2087L.cornerH_eq_vtxM hs hc K x
  have hq := h53 K hC hK.regular.grounded hK.top x hx
  have hv := (hC.subset (vtxM_mem hC.isCompact hC.nonempty (al θ x))).1
  linarith

/-! ## The contacts and their heights -/

/-- `c_β(t) = q + u_β + sG v_β`. -/
theorem vtxP_be_eq (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    vtxP K (be t) = innerC θ K t + u (be t) + (sin θ * armG θ K t) • v (be t) := by
  have hB := inner_innerC_u_be hs hc K t
  have hG : sin θ * armG θ K t = edgeMax K (be t) - ⟪innerC θ K t, v (be t)⟫ := by
    unfold armG; field_simp
  rw [hG]
  unfold vtxP
  rw [show supportFn K (be t) = ⟪innerC θ K t, u (be t)⟫ + 1 by linarith]
  have hsc := sin_sq_add_cos_sq (be t)
  ext i; fin_cases i
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, Fin.zero_eta, Fin.isValue]
    linear_combination (innerC θ K t 0) * hsc
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, Fin.mk_one, Fin.isValue]
    linear_combination (innerC θ K t 1) * hsc

/-- `c_α(t) = q + u_α − sF v_α`. -/
theorem vtxM_al_eq (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    vtxM K (al θ t) = innerC θ K t + u (al θ t) - (sin θ * armF θ K t) • v (al θ t) := by
  have hA := inner_innerC_u_al hs hc K t
  have hF : sin θ * armF θ K t = ⟪innerC θ K t, v (al θ t)⟫ - edgeMin K (al θ t) := by
    unfold armF; field_simp
  rw [hF]
  unfold vtxM
  rw [show supportFn K (al θ t) = ⟪innerC θ K t, u (al θ t)⟫ + 1 by linarith]
  have hsc := sin_sq_add_cos_sq (al θ t)
  ext i; fin_cases i
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, Fin.zero_eta, Fin.isValue]
    linear_combination (innerC θ K t 0) * hsc
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, Fin.mk_one, Fin.isValue]
    linear_combination (innerC θ K t 1) * hsc

/-- The height of the contact `c_β(t)`: `1 − ∫_0^t ρ_β(r) sin r dr` (Lemma 20.8.1). -/
theorem vtxP_be_height (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {t : ℝ}
    (ht : t ∈ Icc 0 θ) :
    vtxP K (be t) 1 = 1 - ∫ r in (0 : ℝ)..t, sin r * rhoBe K r := by
  have hs := C2076.sin_ne_zero_of_obtuse hθ1 hθπ
  have hc := C2076.one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  obtain ⟨hFc, hGc, -, hρb, -, hGk⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have e1 := C2087L.cornerH_eq_vtxP hs hc K t
  have e2 := C2087L.lem2081_G (by linarith [pi_pos]) hθπ hK hFc hGc hρb hGk t ht
  have hρt : IntervalIntegrable (rhoBe K) volume 0 t :=
    hρb.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (by linarith [pi_pos])]
                     exact Icc_subset_Icc le_rfl ht.2)
  have hi1 : IntervalIntegrable (fun r => sin r) volume 0 t :=
    continuous_sin.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun r => sin r * rhoBe K r) volume 0 t :=
    hρt.continuousOn_mul continuous_sin.continuousOn
  have e3 : ∫ r in (0 : ℝ)..t, sin r * (1 - rhoBe K r) =
      (∫ r in (0 : ℝ)..t, sin r) - ∫ r in (0 : ℝ)..t, sin r * rhoBe K r := by
    rw [← intervalIntegral.integral_sub hi1 hi2]; congr 1; funext r; ring
  have e4 : ∫ r in (0 : ℝ)..t, sin r = 1 - cos t := by rw [integral_sin, cos_zero]
  linarith

/-- The height of the contact `c_α(t)`: `1 − ∫_t^θ ρ_α(r) sin(θ − r) dr` (Lemma 20.8.1). -/
theorem vtxM_al_height (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {t : ℝ}
    (ht : t ∈ Icc 0 θ) :
    vtxM K (al θ t) 1 = 1 - ∫ r in t..θ, sin (θ - r) * rhoAl θ K r := by
  have hs := C2076.sin_ne_zero_of_obtuse hθ1 hθπ
  have hc := C2076.one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  obtain ⟨hFc, hGc, hρa, -, hFk, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have e1 := C2087L.cornerH_eq_vtxM hs hc K t
  have e2 := C2087L.lem2081_F (by linarith [pi_pos]) hθπ hK hFc hGc hρa hFk t ht
  have hρt : IntervalIntegrable (rhoAl θ K) volume t θ :=
    hρa.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le (by linarith [pi_pos])]
                     exact Icc_subset_Icc ht.1 le_rfl)
  have hcs : Continuous fun r : ℝ => sin (θ - r) := by fun_prop
  have hi1 : IntervalIntegrable (fun r => sin (θ - r)) volume t θ := hcs.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun r => sin (θ - r) * rhoAl θ K r) volume t θ :=
    hρt.continuousOn_mul hcs.continuousOn
  have e3 : ∫ r in t..θ, sin (θ - r) * (1 - rhoAl θ K r) =
      (∫ r in t..θ, sin (θ - r)) - ∫ r in t..θ, sin (θ - r) * rhoAl θ K r := by
    rw [← intervalIntegral.integral_sub hi1 hi2]; congr 1; funext r; ring
  have e4 : ∫ r in t..θ, sin (θ - r) = 1 - cos (θ - t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => sin x) θ, integral_sin, sub_self,
      cos_zero]
  linarith

/-- A lower bound for the height of `c_β(t)` from `ρ_β ≤ M` on `[0, t]`. -/
theorem vtxP_be_height_ge (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {t M : ℝ} (ht : t ∈ Icc 0 θ) (hρ : ∀ᵐ x, x ∈ Icc 0 t → rhoBe K x ≤ M) :
    1 - M * (1 - cos t) ≤ vtxP K (be t) 1 := by
  rw [vtxP_be_height hθ1 hθπ hK ht]
  obtain ⟨-, -, -, hρb, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have hρt : IntervalIntegrable (rhoBe K) volume 0 t :=
    hρb.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (by linarith [pi_pos])]
                     exact Icc_subset_Icc le_rfl ht.2)
  have hle : ∫ r in (0 : ℝ)..t, sin r * rhoBe K r ≤ ∫ r in (0 : ℝ)..t, sin r * M := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1
      (hρt.continuousOn_mul continuous_sin.continuousOn)
      ((continuous_sin.mul continuous_const).intervalIntegrable _ _) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hρ] with x hx hxI
    have : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hxI.1 (by linarith [hxI.2, ht.2])
    exact mul_le_mul_of_nonneg_left (hx hxI) this
  have e : ∫ r in (0 : ℝ)..t, sin r * M = M * (1 - cos t) := by
    rw [intervalIntegral.integral_mul_const, integral_sin, cos_zero]; ring
  linarith

/-- A lower bound for the height of `c_α(t)` from `ρ_α ≤ M` on `[t, θ]`. -/
theorem vtxM_al_height_ge (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {t M : ℝ} (ht : t ∈ Icc 0 θ) (hρ : ∀ᵐ x, x ∈ Icc t θ → rhoAl θ K x ≤ M) :
    1 - M * (1 - cos (θ - t)) ≤ vtxM K (al θ t) 1 := by
  rw [vtxM_al_height hθ1 hθπ hK ht]
  obtain ⟨-, -, hρa, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have hρt : IntervalIntegrable (rhoAl θ K) volume t θ :=
    hρa.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le (by linarith [pi_pos])]
                     exact Icc_subset_Icc ht.1 le_rfl)
  have hcs : Continuous fun r : ℝ => sin (θ - r) := by fun_prop
  have hle : ∫ r in t..θ, sin (θ - r) * rhoAl θ K r ≤ ∫ r in t..θ, sin (θ - r) * M := by
    refine intervalIntegral.integral_mono_ae_restrict ht.2
      (hρt.continuousOn_mul hcs.continuousOn)
      ((hcs.mul continuous_const).intervalIntegrable _ _) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hρ] with x hx hxI
    have : 0 ≤ sin (θ - x) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hxI.2]) (by linarith [hxI.1, ht.1, pi_pos])
    exact mul_le_mul_of_nonneg_left (hx hxI) this
  have e : ∫ r in t..θ, sin (θ - r) * M = M * (1 - cos (θ - t)) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun x => sin x) θ, integral_sin, sub_self,
      cos_zero]; ring
  linarith

/-! ## The convexity step -/

/-- **The two chords.** Let `X, T` and `Y, P` be points of a convex set `K`, with `X, Y` on the
floor and `T, P` at least as high as `E`, where `E₂ > 0`. If `X, T` lie weakly on the
`n`-negative side of `E` and `Y, P` weakly on its `m`-positive side, where `n₀, m₀ > 0`, then
the segments `[X, T]` and `[Y, P]` meet the horizontal line through `E` on either side of `E`,
so `E ∈ K`. -/
theorem mem_of_two_chords (hKc : Convex ℝ K) {X T Y P E n m : ℝ²}
    (hX : X ∈ K) (hT : T ∈ K) (hY : Y ∈ K) (hP : P ∈ K)
    (hX1 : X 1 = 0) (hY1 : Y 1 = 0) (hE : 0 < E 1) (hTE : E 1 ≤ T 1) (hPE : E 1 ≤ P 1)
    (hn : 0 < n 0) (hm : 0 < m 0)
    (hXn : ⟪X, n⟫ ≤ ⟪E, n⟫) (hTn : ⟪T, n⟫ ≤ ⟪E, n⟫)
    (hYm : ⟪E, m⟫ ≤ ⟪Y, m⟫) (hPm : ⟪E, m⟫ ≤ ⟪P, m⟫) : E ∈ K := by
  have hT0 : 0 < T 1 := lt_of_lt_of_le hE hTE
  have hP0 : 0 < P 1 := lt_of_lt_of_le hE hPE
  set a := E 1 / T 1 with ha
  set b := E 1 / P 1 with hb
  have ha0 : 0 ≤ a := div_nonneg hE.le hT0.le
  have ha1 : a ≤ 1 := (div_le_one hT0).2 hTE
  have hb0 : 0 ≤ b := div_nonneg hE.le hP0.le
  have hb1 : b ≤ 1 := (div_le_one hP0).2 hPE
  set L := (1 - a) • X + a • T with hL
  set R := (1 - b) • Y + b • P with hR
  have hLK : L ∈ K := hKc hX hT (by linarith) ha0 (by ring)
  have hRK : R ∈ K := hKc hY hP (by linarith) hb0 (by ring)
  have hL1 : L 1 = E 1 := by
    simp only [hL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hX1, ha]
    field_simp; ring
  have hR1 : R 1 = E 1 := by
    simp only [hR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hY1, hb]
    field_simp; ring
  have hLn : ⟪L, n⟫ ≤ ⟪E, n⟫ := by
    rw [hL, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hXn (by linarith : (0 : ℝ) ≤ 1 - a),
      mul_le_mul_of_nonneg_left hTn ha0]
  have hRm : ⟪E, m⟫ ≤ ⟪R, m⟫ := by
    rw [hR, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hYm (by linarith : (0 : ℝ) ≤ 1 - b),
      mul_le_mul_of_nonneg_left hPm hb0]
  rw [inner_eq, inner_eq, hL1] at hLn
  rw [inner_eq, inner_eq, hR1] at hRm
  have hL0 : L 0 ≤ E 0 := by nlinarith
  have hR0 : E 0 ≤ R 0 := by nlinarith
  rcases eq_or_lt_of_le (hL0.trans hR0) with h | h
  · have hEL : E = L := by
      ext i; fin_cases i
      · show E 0 = L 0; linarith
      · show E 1 = L 1; exact hL1.symm
    rw [hEL]; exact hLK
  · set μ := (E 0 - L 0) / (R 0 - L 0) with hμ
    have hd : 0 < R 0 - L 0 := by linarith
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hd.le
    have hμ1 : μ ≤ 1 := (div_le_one hd).2 (by linarith)
    have hmem := hKc hLK hRK (by linarith : (0 : ℝ) ≤ 1 - μ) hμ0 (by ring)
    convert hmem using 1
    ext i; fin_cases i
    · show E 0 = ((1 - μ) • L + μ • R) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hμ]
      field_simp; ring
    · show E 1 = ((1 - μ) • L + μ • R) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL1, hR1]; ring

/-! ## The two chords of Proposition 19.5.9 -/

theorem theta_lt_pi_of_le (hθc : θ ≤ θc) : θ < π :=
  hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)

/-- The angle remaining at the cut: if `h₀ = −cos(θ − φ) > 0`, then `ε = θ − φ − π/2` has
`0 < ε < π/6` and `h₀ = sin ε` (proof of Proposition 19.5.9, with Lemma 19.5.5). -/
lemma eps_facts (hθπ : θ < π) (hφ : PhiGFacts1959 θ φ) (h0 : 0 < -cos (θ - φ)) :
    0 < θ - φ - π / 2 ∧ θ - φ - π / 2 < π / 6 ∧ -cos (θ - φ) = sin (θ - φ - π / 2) := by
  obtain ⟨hφ0, hφm, -, hδ, -⟩ := hφ
  have hπ2 : π / 2 < θ - φ := by
    by_contra h
    push Not at h
    have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show θ - φ = (θ - φ - π / 2) + π / 2 by ring, cos_add_pi_div_two]
  ring_nf

/-- **A chord on the left and a chord on the right** (proof of Proposition 19.5.9), on the
`α`-side: `V_R − u_α(φ) ∈ K`. -/
theorem chord_al (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) (hφ : PhiGFacts1959 θ φ)
    (hK : IsStructuredMax θ K) {φF χG : ℝ} (hZ : ZerosI θ K φF χG)
    (hφF : φ < φF) (h0 : 0 < -cos (θ - φ)) : vRI K - u (al θ φ) ∈ K := by
  have hθπ : θ < π := theta_lt_pi_of_le hθc
  have hs23 : 2 / 3 < sin θ := two_thirds_lt_sin two_thirds_lt_sin_θc hθ1 hθc
  have hs0 : 0 < sin θ := by linarith
  obtain ⟨hε0, hε6, hh0⟩ := eps_facts hθπ hφ h0
  obtain ⟨hφ0, hφm, -, -, -⟩ := hφ
  have hC := hK.regular.isCap
  have hKc := hC.isCompact
  have hKne := hC.nonempty
  have hg := hK.regular.grounded
  have hsn := C2076.sin_ne_zero_of_obtuse hθ1 hθπ
  have hcn := C2076.one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  have h53 := cor1953 hθ1 hθc
  have h54b : Lem1954b θ := lem1954b_of hθ1 hθπ (lem1911 θ hθ1 hθc) (contactV1954 θ hθ1 hθc)
  obtain ⟨hcR, -⟩ := contactV1954 θ hθ1 hθc K hK φF χG hZ
  have hcφ : ⟪vRI K, u (al θ φ)⟫ = supportFn K (al θ φ) :=
    hcR φ ⟨hφ0.le, le_max_of_le_left hφF.le⟩
  have hφF2 : φF ≤ θ / 2 := hZ.1
  have hχG2 : θ / 2 ≤ χG := hZ.2.1
  set ε := θ - φ - π / 2 with hε
  have hsφ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the point `E`
  have hE1 : (vRI K - u (al θ φ)) 1 = sin ε := by
    simp only [PiLp.sub_apply, vRI_one, u_coord_one, sin_al]; linarith
  have hEu : ⟪vRI K - u (al θ φ), u (al θ φ)⟫ = supportFn K (al θ φ) - 1 := by
    rw [inner_sub_left, inner_u_self59, hcφ]
  -- the foot of the cut
  have hX : footAl θ K φ ∈ K := (feet_mem hθ1 hθπ h54b hK hφ0 (by linarith)).1
  have hX1 : footAl θ K φ 1 = 0 := by
    simp only [footAl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, cos_al]
    unfold cornerH; field_simp; ring
  have hXu : ⟪footAl θ K φ, u (al θ φ)⟫ = supportFn K (al θ φ) - 1 := by
    unfold footAl
    rw [inner_sub_left, real_inner_smul_left, inner_v_u, inner_innerC_u_al hsn hcn]; simp
  -- the contact `c_β(φ)`
  have hTK : vtxP K (be φ) ∈ K := vtxP_mem hKc hKne _
  have hTu : ⟪vtxP K (be φ), u (al θ φ)⟫ ≤ supportFn K (al θ φ) - 1 := by
    rw [vtxP_be_eq hsn hcn, inner_add_left, inner_add_left, real_inner_smul_left,
      inner_innerC_u_al hsn hcn, inner_uu, inner_vu]
    have e1 : be φ - al θ φ = θ := by simp only [be, al]; ring
    have e2 : al θ φ - be φ = -θ := by simp only [be, al]; ring
    rw [e1, e2, sin_neg]
    have hG := hZ.armG_nonneg ⟨hφ0.le, by linarith⟩ (by linarith)
    have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hs0.le hG) hs0.le]
  have hT1 : sin ε ≤ vtxP K (be φ) 1 := by
    have hρ : ∀ᵐ x, x ∈ Icc 0 φ → rhoBe K x ≤ 1 := by
      filter_upwards [ae_rhoBe_le hθ1 hθπ hK] with x hx hxI
      have hxI' : x ∈ Icc 0 θ := ⟨hxI.1, by linarith [hxI.2]⟩
      have hG := hZ.armG_nonneg hxI' (by linarith [hxI.2])
      have hF := hZ.armF_neg hxI.1 (by linarith [hxI.2])
      have := hx hxI' hG
      exact this.trans (max_le le_rfl (hF.le.trans zero_le_one))
    have h := vtxP_be_height_ge hθ1 hθπ hK.regular ⟨hφ0.le, by linarith⟩ hρ
    have hcos : sin ε < cos φ := by
      rw [← cos_pi_div_two_sub]
      exact cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith) (by linarith)
    linarith
  -- the contact `c_α(t₁)`, `t₁ = φ + π/2`
  have ht1 : φ + π / 2 ∈ Icc 0 θ := ⟨by linarith [pi_pos], by linarith⟩
  have hPK : vtxM K (al θ (φ + π / 2)) ∈ K := vtxM_mem hKc hKne _
  have hal1 : al θ (φ + π / 2) = al θ φ + π / 2 := by simp only [al]; ring
  have hPm : ⟪vRI K - u (al θ φ), v (al θ φ)⟫ ≤ ⟪vtxM K (al θ (φ + π / 2)), v (al θ φ)⟫ := by
    rw [inner_sub_left, inner_u_v, sub_zero, ← u_add_pi_div_two, ← hal1, inner_vtxM_u]
    exact le_supportFn hKc (vRI_mem hKc hg) _
  have hYm : ⟪vRI K - u (al θ φ), v (al θ φ)⟫ ≤ ⟪vRI K, v (al θ φ)⟫ := by
    rw [inner_sub_left, inner_u_v, sub_zero]
  have hP1 : sin ε ≤ vtxM K (al θ (φ + π / 2)) 1 := by
    have hρ : ∀ᵐ x, x ∈ Icc (φ + π / 2) θ → rhoAl θ K x ≤ (sin θ)⁻¹ := by
      filter_upwards [ae_rhoAl_le hθ1 hθπ hK] with x hx hxI
      have hxI' : x ∈ Icc 0 θ := ⟨by linarith [hxI.1, pi_pos], hxI.2⟩
      have hF := hZ.armF_nonneg hxI' (by linarith [hxI.1, pi_pos])
      have hb := armG_bound hθ1 hθπ hK h53 hxI'
      have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [hxI.1, pi_pos])
        (by linarith [hxI.2])
      have hlt := one_add_cos_lt_sin (x := x) (by linarith [hxI.1]) (by linarith [hxI.2])
      have hG : armG θ K x ≤ (sin θ)⁻¹ := by
        have h1 : armG θ K x * sin θ ≤ 1 := by
          by_contra h
          push Not at h
          nlinarith [mul_lt_mul_of_pos_right h hsx]
        rw [← one_div]; exact (le_div_iff₀ hs0).2 h1
      have h1 : (1 : ℝ) ≤ (sin θ)⁻¹ := by
        rw [le_inv_comm₀ one_pos hs0, inv_one]; exact sin_le_one θ
      exact (hx hxI' hF).trans (max_le h1 hG)
    have h := vtxM_al_height_ge hθ1 hθπ hK.regular ht1 hρ
    rw [show θ - (φ + π / 2) = ε by rw [hε]; ring] at h
    have := num_chord hs23 hε0 hε6
    linarith
  refine mem_of_two_chords hC.convex hX hTK (vRI_mem hKc hg) hPK hX1 (vRI_one K)
    (by rw [hE1]; exact sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos]))
    (by rw [hE1]; exact hT1) (by rw [hE1]; exact hP1)
    (n := u (al θ φ)) (m := v (al θ φ)) ?_ ?_ (by rw [hXu, hEu]) (by rw [hEu]; exact hTu)
    hYm hPm
  · rw [u_coord_zero, cos_al]; exact hsφ
  · rw [v_coord_zero, sin_al]; linarith

/-- **A chord on the left and a chord on the right** (proof of Proposition 19.5.9), on the
`β`-side (the mirror image): `V_L − u_β(θ − φ) ∈ K`. -/
theorem chord_be (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) (hφ : PhiGFacts1959 θ φ)
    (hK : IsStructuredMax θ K) {φF χG : ℝ} (hZ : ZerosI θ K φF χG)
    (hχG : χG < θ - φ) (h0 : 0 < -cos (θ - φ)) : vLI K - u (be (θ - φ)) ∈ K := by
  have hθπ : θ < π := theta_lt_pi_of_le hθc
  have hs23 : 2 / 3 < sin θ := two_thirds_lt_sin two_thirds_lt_sin_θc hθ1 hθc
  have hs0 : 0 < sin θ := by linarith
  obtain ⟨hε0, hε6, hh0⟩ := eps_facts hθπ hφ h0
  obtain ⟨hφ0, hφm, -, -, -⟩ := hφ
  have hC := hK.regular.isCap
  have hKc := hC.isCompact
  have hKne := hC.nonempty
  have hg := hK.regular.grounded
  have hsn := C2076.sin_ne_zero_of_obtuse hθ1 hθπ
  have hcn := C2076.one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  have h53 := cor1953 hθ1 hθc
  have h54b : Lem1954b θ := lem1954b_of hθ1 hθπ (lem1911 θ hθ1 hθc) (contactV1954 θ hθ1 hθc)
  obtain ⟨-, hcL⟩ := contactV1954 θ hθ1 hθc K hK φF χG hZ
  have hφF2 : φF ≤ θ / 2 := hZ.1
  have hχG2 : θ / 2 ≤ χG := hZ.2.1
  set χ := θ - φ with hχ
  set ε := θ - φ - π / 2 with hε
  have hcχ : ⟪vLI K, u (be χ)⟫ = supportFn K (be χ) :=
    hcL χ ⟨min_le_of_left_le hχG.le, by linarith⟩
  have hsχ : 0 < sin χ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the point `E`
  have hE1 : (vLI K - u (be χ)) 1 = sin ε := by
    simp only [PiLp.sub_apply, vLI_one, u_coord_one, sin_be]; linarith
  have hEu : ⟪vLI K - u (be χ), u (be χ)⟫ = supportFn K (be χ) - 1 := by
    rw [inner_sub_left, inner_u_self59, hcχ]
  -- the foot of the cut
  have hX : footBe θ K χ ∈ K := (feet_mem hθ1 hθπ h54b hK (r := χ) (by linarith) (by linarith)).2
  have hX1 : footBe θ K χ 1 = 0 := by
    have hsn' : sin χ ≠ 0 := hsχ.ne'
    simp only [footBe, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, cos_be]
    unfold cornerH; field_simp; ring
  have hXu : ⟪footBe θ K χ, u (be χ)⟫ = supportFn K (be χ) - 1 := by
    unfold footBe
    rw [inner_add_left, real_inner_smul_left, inner_v_u, inner_innerC_u_be hsn hcn]; simp
  -- the contact `c_α(χ)`
  have hTK : vtxM K (al θ χ) ∈ K := vtxM_mem hKc hKne _
  have hTu : ⟪vtxM K (al θ χ), u (be χ)⟫ ≤ supportFn K (be χ) - 1 := by
    rw [vtxM_al_eq hsn hcn, inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_innerC_u_be hsn hcn, inner_uu, inner_vu]
    have e1 : be χ - al θ χ = θ := by simp only [be, al]; ring
    have e2 : al θ χ - be χ = -θ := by simp only [be, al]; ring
    rw [e1, e2, cos_neg]
    have hF := hZ.armF_nonneg (x := χ) ⟨by linarith, by linarith⟩ (by linarith)
    have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hs0.le hF) hs0.le]
  have hT1 : sin ε ≤ vtxM K (al θ χ) 1 := by
    have hρ : ∀ᵐ x, x ∈ Icc χ θ → rhoAl θ K x ≤ 1 := by
      filter_upwards [ae_rhoAl_le hθ1 hθπ hK] with x hx hxI
      have hxI' : x ∈ Icc 0 θ := ⟨by linarith [hxI.1], hxI.2⟩
      have hF := hZ.armF_nonneg hxI' (by linarith [hxI.1])
      have hG := hZ.armG_neg hxI.2 (by linarith [hxI.1])
      exact (hx hxI' hF).trans (max_le le_rfl (hG.le.trans zero_le_one))
    have h := vtxM_al_height_ge hθ1 hθπ hK.regular ⟨by linarith, by linarith⟩ hρ
    rw [show θ - χ = φ by rw [hχ]; ring] at h
    have hcos : sin ε < cos φ := by
      rw [← cos_pi_div_two_sub]
      exact cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith) (by linarith)
    linarith
  -- the contact `c_β(ε)`, with `u_β(ε) = −v_β(χ)`
  have hεI : ε ∈ Icc 0 θ := ⟨hε0.le, by linarith⟩
  have hPK : vtxP K (be ε) ∈ K := vtxP_mem hKc hKne _
  have hbe : be χ = be ε + π / 2 := by simp only [be, hχ, hε]; ring
  have hPn : ⟪vtxP K (be ε), v (be χ)⟫ ≤ ⟪vLI K - u (be χ), v (be χ)⟫ := by
    rw [inner_sub_left, inner_u_v, sub_zero, hbe, v_add_pi_div_two, inner_neg_right,
      inner_neg_right, inner_vtxP_u, neg_le_neg_iff]
    exact le_supportFn hKc (vLI_mem hKc hg) _
  have hYn : ⟪vLI K, v (be χ)⟫ ≤ ⟪vLI K - u (be χ), v (be χ)⟫ := by
    rw [inner_sub_left, inner_u_v, sub_zero]
  have hP1 : sin ε ≤ vtxP K (be ε) 1 := by
    have hρ : ∀ᵐ x, x ∈ Icc 0 ε → rhoBe K x ≤ (sin θ)⁻¹ := by
      filter_upwards [ae_rhoBe_le hθ1 hθπ hK] with x hx hxI
      have hxI' : x ∈ Icc 0 θ := ⟨hxI.1, by linarith [hxI.2]⟩
      have hG := hZ.armG_nonneg hxI' (by linarith [hxI.2, pi_pos])
      have hb := armF_bound hθ1 hθπ hK h53 hxI'
      have hsx : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith [hxI.2, pi_pos])
        (by linarith [hxI.1])
      have hlt := one_add_cos_lt_sin (x := θ - x) (by linarith [hxI.2]) (by linarith [hxI.1])
      have hF : armF θ K x ≤ (sin θ)⁻¹ := by
        have h1 : armF θ K x * sin θ ≤ 1 := by
          by_contra h
          push Not at h
          nlinarith [mul_lt_mul_of_pos_right h hsx]
        rw [← one_div]; exact (le_div_iff₀ hs0).2 h1
      have h1 : (1 : ℝ) ≤ (sin θ)⁻¹ := by
        rw [le_inv_comm₀ one_pos hs0, inv_one]; exact sin_le_one θ
      exact (hx hxI' hG).trans (max_le h1 hF)
    have h := vtxP_be_height_ge hθ1 hθπ hK.regular hεI hρ
    have := num_chord hs23 hε0 hε6
    linarith
  refine mem_of_two_chords hC.convex (vLI_mem hKc hg) hPK hX hTK (vLI_one K) hX1
    (by rw [hE1]; exact sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos]))
    (by rw [hE1]; exact hP1) (by rw [hE1]; exact hT1)
    (n := v (be χ)) (m := -u (be χ)) ?_ ?_ hYn hPn ?_ ?_
  · rw [v_coord_zero, sin_be]; linarith
  · rw [PiLp.neg_apply, u_coord_zero, cos_be]; linarith
  · rw [inner_neg_right, inner_neg_right, hXu, hEu]
  · rw [inner_neg_right, inner_neg_right, hEu, neg_le_neg_iff]; exact hTu

/-- **The two chords of the fixed-cut step of Proposition 19.5.9**, at every cut `φ` with the
facts of Lemma 19.5.5. -/
theorem chordE1959_of (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) : ChordE1959 θ φ := by
  intro hφ K hK φF χG hZ
  exact ⟨fun h1 h2 => chord_al hθ1 hθc hφ hK hZ h1 h2,
    fun h1 h2 => chord_be hθ1 hθc hφ hK hZ h1 h2⟩

end S1959Step

/-- **The two chords of the fixed-cut step of Proposition 19.5.9** ("A chord on the left",
"A chord on the right"), at the reference cut `φ_G`. -/
theorem chordE1959 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ChordE1959 θ (phiG θ) :=
  fun _ h1 h2 => S1959Step.chordE1959_of h1 h2

end AngledSofa.Obtuse.PatternI
