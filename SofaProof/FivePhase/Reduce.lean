import SofaProof.FivePhase.Admissible

/-!
# The reduced matching equation (Proposition 10.2.4)

For `0 < θ ≤ π / 2` and cuts `0 < φ < ψ < θ / 2` we prove that `gerverTypeMatch θ φ ψ lam`
is equivalent to the system of the paper:

* the continuity equation (P) of Remark 10.2.5, which fixes `lam = lamOf θ φ ψ`
  (`junction_iff`); this is the statement of Proposition 10.5.2 that the five-phase cap with
  prescribed cuts exists and is unique;
* the two real moments (I) and (R) of Proposition 10.2.4 (`matching_iff`):

  `(I) ∫_φ^{θ-ψ} (G - 1) sin (t - φ) dt = 0`,
  `(R) ∫_φ^{θ-ψ} (G - 1) cos (t - φ) dt = f(φ) - τ`,

  where `G(t) = (f(θ - t) - τ) / sin θ` (`armG`) and `f` is the five-phase arm.

The proof follows Proposition 10.2.4: on phases II–III the tail point `E_B = tailB` has
velocity `(G - 1) v_α` (`hasDerivAt_tailB_fst`, `hasDerivAt_tailB_snd`), and
`q - E_B = (f - τ) v_α` (`innerCorner_sub_tailB_fst`, `innerCorner_sub_tailB_snd`).

## Main results

* `gerverTypeMatch_iff`: `gerverTypeMatch θ φ ψ lam ↔ lam = lamOf θ φ ψ ∧ (I) ∧ (R)`.
* `existsUnique_acuteTriple_iff`: the `fiveUnique` clause at `θ` is equivalent to the unique
  solvability of (I), (R) in the open triangle `0 < φ < ψ < θ / 2`.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Topology

/-! ## Continuity of the arm -/

/-- The five-phase arm is continuous as soon as it is continuous at `θ - φ`. -/
theorem continuous_fivePhaseArm {θ φ ψ lam : ℝ} (hφψ : φ ≤ ψ) (hψ : φ + ψ ≤ θ)
    (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) : Continuous (fivePhaseArm θ φ ψ lam) := by
  have hfI : Continuous (fI θ lam) := by unfold fI; fun_prop
  have hgI : Continuous fun t => gI θ lam (θ - t) := by unfold gI; fun_prop
  have hfIV : Continuous (fIV θ φ ψ lam) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fIV θ φ ψ lam t).continuousAt
  unfold fivePhaseArm
  refine Continuous.if_le hfI ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_fMid θ φ lam) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le hfIV hgI continuous_id continuous_const ?_
      intro t ht
      have ht' : t = θ - φ := ht
      rw [ht', hJ]
      congr 1
      ring
    · intro t ht
      have ht' : t = θ - ψ := ht
      rw [ht', if_pos (by linarith), fIV_self]
  · intro t ht
    have ht' : t = φ := ht
    rw [ht', if_pos (by linarith), fMid_self]

/-! ## The continuity equation (P) -/

/-- The phase-I constant fixed by continuity at `θ - φ` (Remark 10.2.5, (P)). -/
def lamOf (θ φ ψ : ℝ) : ℝ :=
  (tan (θ / 2) +
      (Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2) /
        (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) -
      (1 + cos φ) / (2 * sin θ)) / sin φ

/-- The defect of continuity at `θ - φ`, times `sin φ`, in the offset `d = f(φ) - τ`. -/
theorem sin_mul_junction_defect {θ φ ψ lam : ℝ} (hs : sin θ ≠ 0) :
    sin φ * (fIV θ φ ψ lam (θ - φ) - gI θ lam φ) =
      (Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2) -
        (fI θ lam φ - tan (θ / 2)) * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) := by
  have h1 := fIV_sub_tan_half hs φ ψ lam (θ - φ)
  have h2 := sin_mul_fI_sub hs lam φ
  have h3 := tan_half_mul_sin_sub hs φ
  linear_combination sin φ * h1 + h2 + h3

/-- **Proposition 10.5.2, first statement**: for prescribed cuts the continuity equation has
exactly one solution `lam = lamOf θ φ ψ`. -/
theorem junction_iff {θ φ ψ lam : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    fIV θ φ ψ lam (θ - φ) = gI θ lam φ ↔ lam = lamOf θ φ ψ := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hπ
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hm := slope_pos hθ₀ hπ hφ hφψ hψ.le
  have hD := sin_mul_junction_defect (φ := φ) (ψ := ψ) (lam := lam) hs.ne'
  have hm0 : sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ ≠ 0 := by linarith
  have hlam : lam = lamOf θ φ ψ ↔ fI θ lam φ - tan (θ / 2) =
      (Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2) /
        (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) := by
    rw [lamOf, eq_div_iff hsφ.ne', fI]
    constructor <;> intro h <;> linarith
  rw [hlam, eq_div_iff hm0]
  constructor
  · intro hJ
    rw [hJ, sub_self, mul_zero] at hD
    linarith
  · intro h
    have h' : sin φ * (fIV θ φ ψ lam (θ - φ) - gI θ lam φ) = 0 := by rw [hD, h]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hsφ.ne')

/-! ## The tail point and its velocity -/

/-- `G(t) = (g(t) - τ) / sin θ` with `g(t) = f(θ - t)` (Definition 10.2.1). -/
def armG (θ φ ψ lam t : ℝ) : ℝ :=
  (fivePhaseArm θ φ ψ lam (θ - t) - tan (θ / 2)) / sin θ

/-- The moment (I) of Proposition 10.2.4. -/
def momentI (θ φ ψ lam : ℝ) : ℝ :=
  ∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * sin (t - φ)

/-- The moment (R) of Proposition 10.2.4, as a residual. -/
def momentR (θ φ ψ lam : ℝ) : ℝ :=
  (∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * cos (t - φ)) - (fI θ lam φ - tan (θ / 2))

theorem tailB_fst (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    tailB θ f t 0 = outerCorner θ f t 0 - (sin (θ - t) - f t * cos (θ - t)) := by
  simp [tailB]

theorem tailB_snd (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    tailB θ f t 1 = outerCorner θ f t 1 - (cos (θ - t) + f t * sin (θ - t)) := by
  simp [tailB]

theorem innerCorner_fst (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    innerCorner θ f t 0 = outerCorner θ f t 0 - (tan (θ / 2) * cos t - sin t) := by
  simp [innerCorner]

theorem innerCorner_snd (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    innerCorner θ f t 1 = outerCorner θ f t 1 - (cos t + tan (θ / 2) * sin t) := by
  simp [innerCorner]

/-- `q - E_B = (f - τ) v_α`, first coordinate (proof of Proposition 10.2.4). -/
theorem innerCorner_sub_tailB_fst {θ : ℝ} (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    innerCorner θ f t 0 - tailB θ f t 0 = (f t - tan (θ / 2)) * -cos (θ - t) := by
  rw [innerCorner_fst, tailB_fst, tan_half_eq hs, sin_sub, cos_sub]
  field_simp
  linear_combination (cos t) * sin_sq_add_cos_sq θ

/-- `q - E_B = (f - τ) v_α`, second coordinate. -/
theorem innerCorner_sub_tailB_snd {θ : ℝ} (hs : sin θ ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    innerCorner θ f t 1 - tailB θ f t 1 = (f t - tan (θ / 2)) * sin (θ - t) := by
  rw [innerCorner_snd, tailB_snd, tan_half_eq hs, sin_sub, cos_sub]
  field_simp
  linear_combination (sin t) * sin_sq_add_cos_sq θ

/-- **The tail velocity** `E_B' = (G - 1) v_α` on phases II–III, first coordinate: wherever
`f' = k f + τ / s` (that is, `ρ_α = G`). -/
theorem hasDerivAt_tailB_fst {θ : ℝ} (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    {t f' : ℝ} (hd : HasDerivAt f f' t)
    (hode : f' = cos θ / sin θ * f t + tan (θ / 2) / sin θ) :
    HasDerivAt (fun t => tailB θ f t 0)
      (((f (θ - t) - tan (θ / 2)) / sin θ - 1) * -cos (θ - t)) t := by
  have h1 := hasDerivAt_outerCorner_fst θ hf t
  have h2 : HasDerivAt (fun t => sin (θ - t)) (cos (θ - t) * -1) t :=
    ((hasDerivAt_id' t).const_sub θ).sin
  have h3 : HasDerivAt (fun t => cos (θ - t)) (-sin (θ - t) * -1) t :=
    ((hasDerivAt_id' t).const_sub θ).cos
  have h := h1.sub (h2.sub (hd.mul h3))
  have e : (fun t => tailB θ f t 0) =
      fun t => outerCorner θ f t 0 - (sin (θ - t) - f t * cos (θ - t)) := by
    funext t; exact tailB_fst θ f t
  rw [e]
  refine h.congr_deriv ?_
  rw [hode]
  have hc : cos t = cos θ * cos (θ - t) + sin θ * sin (θ - t) := by
    rw [← cos_sub]; ring_nf
  rw [hc]
  field_simp
  ring

/-- The tail velocity, second coordinate. -/
theorem hasDerivAt_tailB_snd {θ : ℝ} (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    {t f' : ℝ} (hd : HasDerivAt f f' t)
    (hode : f' = cos θ / sin θ * f t + tan (θ / 2) / sin θ) :
    HasDerivAt (fun t => tailB θ f t 1)
      (((f (θ - t) - tan (θ / 2)) / sin θ - 1) * sin (θ - t)) t := by
  have h1 := hasDerivAt_outerCorner_snd θ hf t
  have h2 : HasDerivAt (fun t => sin (θ - t)) (cos (θ - t) * -1) t :=
    ((hasDerivAt_id' t).const_sub θ).sin
  have h3 : HasDerivAt (fun t => cos (θ - t)) (-sin (θ - t) * -1) t :=
    ((hasDerivAt_id' t).const_sub θ).cos
  have h := h1.sub (h3.add (hd.mul h2))
  have e : (fun t => tailB θ f t 1) =
      fun t => outerCorner θ f t 1 - (cos (θ - t) + f t * sin (θ - t)) := by
    funext t; exact tailB_snd θ f t
  rw [e]
  refine h.congr_deriv ?_
  rw [hode]
  have hc : sin t = sin θ * cos (θ - t) - cos θ * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  rw [hc]
  field_simp
  ring

/-! ## The matching equation -/

section Matching

variable {θ φ ψ lam : ℝ}

/-- On phases II–III the five-phase arm has derivative `k f + τ / s`. -/
theorem hasDerivAt_fivePhaseArm_mid {t : ℝ} (h₁ : φ < t) (h₂ : t < θ - ψ) :
    HasDerivAt (fivePhaseArm θ φ ψ lam)
      (cos θ / sin θ * fivePhaseArm θ φ ψ lam t + tan (θ / 2) / sin θ) t := by
  have hev : fMid θ φ lam =ᶠ[𝓝 t] fivePhaseArm θ φ ψ lam :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds h₁ h₂)
      fun x hx => (fivePhaseArm_of_mid hx.1 hx.2.le).symm
  rw [fivePhaseArm_of_mid h₁ h₂.le]
  exact (hasDerivAt_fMid θ φ lam t).congr_of_eventuallyEq hev.symm

/-- The two coordinates of `E_B(θ - ψ) - E_B(φ) = ∫_φ^{θ-ψ} (G - 1) v_α`. -/
theorem tailB_sub_tailB (hs : sin θ ≠ 0) (hφψ : φ + ψ ≤ θ)
    (hf : Continuous (fivePhaseArm θ φ ψ lam)) :
    tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ) 0 - tailB θ (fivePhaseArm θ φ ψ lam) φ 0 =
        ∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * -cos (θ - t) ∧
      tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ) 1 - tailB θ (fivePhaseArm θ φ ψ lam) φ 1 =
        ∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * sin (θ - t) := by
  have hc0 : Continuous fun t => tailB θ (fivePhaseArm θ φ ψ lam) t 0 := by
    have : Continuous fun t => outerCorner θ (fivePhaseArm θ φ ψ lam) t 0 :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_fst θ hf t).continuousAt
    simp only [tailB_fst]; fun_prop
  have hc1 : Continuous fun t => tailB θ (fivePhaseArm θ φ ψ lam) t 1 := by
    have : Continuous fun t => outerCorner θ (fivePhaseArm θ φ ψ lam) t 1 :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_snd θ hf t).continuousAt
    simp only [tailB_snd]; fun_prop
  have hG : Continuous (armG θ φ ψ lam) := by unfold armG; fun_prop
  constructor
  · symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc0.continuousOn
      (fun t ht => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact hasDerivAt_tailB_fst hs hf (hasDerivAt_fivePhaseArm_mid ht.1 ht.2) rfl
  · symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc1.continuousOn
      (fun t ht => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact hasDerivAt_tailB_snd hs hf (hasDerivAt_fivePhaseArm_mid ht.1 ht.2) rfl

/-- `(I)` in terms of the two coordinates of `∫ (G - 1) v_α`. -/
theorem momentI_eq (hf : Continuous (fivePhaseArm θ φ ψ lam)) :
    momentI θ φ ψ lam =
      -sin (θ - φ) * (∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * -cos (θ - t)) -
        cos (θ - φ) * ∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * sin (θ - t) := by
  have hG : Continuous (armG θ φ ψ lam) := by unfold armG; fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), momentI]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : sin (t - φ) = sin (θ - φ) * cos (θ - t) - cos (θ - φ) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  simp only [e]
  ring

/-- `(R)` in terms of the two coordinates of `∫ (G - 1) v_α`. -/
theorem momentR_eq (hf : Continuous (fivePhaseArm θ φ ψ lam)) :
    momentR θ φ ψ lam =
      (-cos (θ - φ) * (∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * -cos (θ - t)) +
        sin (θ - φ) * ∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * sin (θ - t)) -
        (fI θ lam φ - tan (θ / 2)) := by
  have hG : Continuous (armG θ φ ψ lam) := by unfold armG; fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), momentR]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : cos (t - φ) = cos (θ - φ) * cos (θ - t) + sin (θ - φ) * sin (θ - t) := by
    rw [← cos_sub]; ring_nf
  simp only [e]
  ring

/-- **Proposition 10.2.4 (Reduced matching equation)**: when the arm is continuous, the
matching equation `q(φ) = E_B(θ - ψ)` (10.3) is equivalent to the moments (I) and (R). -/
theorem matching_iff (hs : sin θ ≠ 0) (hφψ : φ + ψ ≤ θ)
    (hf : Continuous (fivePhaseArm θ φ ψ lam)) :
    innerCorner θ (fivePhaseArm θ φ ψ lam) φ = tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ) ↔
      momentI θ φ ψ lam = 0 ∧ momentR θ φ ψ lam = 0 := by
  obtain ⟨h0, h1⟩ := tailB_sub_tailB hs hφψ hf
  have q0 := innerCorner_sub_tailB_fst hs (fivePhaseArm θ φ ψ lam) φ
  have q1 := innerCorner_sub_tailB_snd hs (fivePhaseArm θ φ ψ lam) φ
  rw [fivePhaseArm_of_le le_rfl] at q0 q1
  rw [momentI_eq hf, momentR_eq hf]
  set M1 := ∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * -cos (θ - t)
  set M2 := ∫ t in φ..θ - ψ, (armG θ φ ψ lam t - 1) * sin (θ - t)
  set d := fI θ lam φ - tan (θ / 2)
  have hsc := sin_sq_add_cos_sq (θ - φ)
  constructor
  · intro h
    have e0 := congrArg (· 0) h
    have e1 := congrArg (· 1) h
    simp only at e0 e1
    constructor
    · linear_combination (-sin (θ - φ)) * (-h0 + q0 - e0) - cos (θ - φ) * (-h1 + q1 - e1)
    · linear_combination (-cos (θ - φ)) * (-h0 + q0 - e0) + sin (θ - φ) * (-h1 + q1 - e1) +
        d * hsc
  · rintro ⟨hI, hR⟩
    ext i
    fin_cases i
    · change innerCorner θ (fivePhaseArm θ φ ψ lam) φ 0 = tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ) 0
      linear_combination q0 - h0 + sin (θ - φ) * hI + cos (θ - φ) * hR + M1 * hsc
    · change innerCorner θ (fivePhaseArm θ φ ψ lam) φ 1 = tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ) 1
      linear_combination q1 - h1 + cos (θ - φ) * hI - sin (θ - φ) * hR + M2 * hsc

/-- **The five-phase system** (Proposition 10.2.4 and Remark 10.2.5): for `0 < θ ≤ π / 2`
and cuts `0 < φ < ψ < θ / 2`, `gerverTypeMatch` is (P), (I) and (R). -/
theorem gerverTypeMatch_iff (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ < θ / 2) :
    gerverTypeMatch θ φ ψ lam ↔
      lam = lamOf θ φ ψ ∧ momentI θ φ ψ lam = 0 ∧ momentR θ φ ψ lam = 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])).ne'
  constructor
  · rintro ⟨hJ, hM⟩
    exact ⟨(junction_iff hθ₀ hθ hφ hφψ hψ).mp hJ,
      (matching_iff hs (by linarith) (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mp hM⟩
  · rintro ⟨hl, hM⟩
    have hJ := (junction_iff hθ₀ hθ hφ hφψ hψ).mpr hl
    exact ⟨hJ,
      (matching_iff hs (by linarith) (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mpr hM⟩

end Matching

/-- The cut equations: `(φ, ψ)` lies in the open triangle and solves (I) and (R) with the
constant of (P). -/
def CutSystem (θ φ ψ : ℝ) : Prop :=
  0 < φ ∧ φ < ψ ∧ ψ < θ / 2 ∧
    momentI θ φ ψ (lamOf θ φ ψ) = 0 ∧ momentR θ φ ψ (lamOf θ φ ψ) = 0

theorem acuteTriple_iff {θ : ℝ} (hθ : θ ≤ π / 2) (c : ℝ × ℝ × ℝ) :
    acuteTriple θ c ↔ CutSystem θ c.1 c.2.1 ∧ c.2.2 = lamOf θ c.1 c.2.1 := by
  constructor
  · rintro ⟨hφ, hφψ, hψ, hM⟩
    obtain ⟨hl, hI, hR⟩ := (gerverTypeMatch_iff (by linarith) hθ hφ hφψ hψ).mp hM
    rw [hl] at hI hR
    exact ⟨⟨hφ, hφψ, hψ, hI, hR⟩, hl⟩
  · rintro ⟨⟨hφ, hφψ, hψ, hI, hR⟩, hl⟩
    refine ⟨hφ, hφψ, hψ, (gerverTypeMatch_iff (by linarith) hθ hφ hφψ hψ).mpr ⟨hl, ?_, ?_⟩⟩
    · rw [hl]; exact hI
    · rw [hl]; exact hR

/-- **The `fiveUnique` clause at `θ` is the unique solvability of the cut equations.** -/
theorem existsUnique_acuteTriple_iff {θ : ℝ} (hθ : θ ≤ π / 2) :
    (∃! c, acuteTriple θ c) ↔ ∃! p : ℝ × ℝ, CutSystem θ p.1 p.2 := by
  constructor
  · rintro ⟨c, hc, hu⟩
    obtain ⟨hcs, -⟩ := (acuteTriple_iff hθ c).mp hc
    refine ⟨(c.1, c.2.1), hcs, fun p hp => ?_⟩
    have := hu (p.1, p.2, lamOf θ p.1 p.2) ((acuteTriple_iff hθ _).mpr ⟨hp, rfl⟩)
    rw [← this]
  · rintro ⟨p, hp, hu⟩
    refine ⟨(p.1, p.2, lamOf θ p.1 p.2), (acuteTriple_iff hθ _).mpr ⟨hp, rfl⟩, fun c hc => ?_⟩
    obtain ⟨hcs, hl⟩ := (acuteTriple_iff hθ c).mp hc
    have := hu (c.1, c.2.1) hcs
    subst this
    ext <;> simp [hl]

end AngledSofa.FivePhase
