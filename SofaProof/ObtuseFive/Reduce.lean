import SofaProof.FivePhase.Continuity
import SofaStatement.TestsObtuse

/-!
# Reduction of the five-phase equations for obtuse angles (Section 16.1)

The reduction of `FivePhase/Reduce.lean` (Proposition 10.2.4, Remark 10.2.5) was stated for
`θ ≤ π / 2`, but its proof uses only `0 < θ < π` (the slope inequality (A.5),
`FivePhase.slope_pos`, holds for `θ < π`).  We record the versions for `0 < θ < π`:

* `junction_iff'`, `gerverTypeMatch_iff'`: the Gerver-type system is `lam = lamOf θ φ ψ`
  together with the moments (I), (R);
* `gerverTypeRoot_iff`: a Gerver-type root is a zero of the rotated residuals `Nres`, `Tres`
  in the open triangle `0 < φ < ψ < θ / 2`, with `lam = lamOf θ φ ψ`.

We also prove that the two systems of the spec agree on the interface `ψ = θ / 2`
(the opening paragraph of Section 16.4, "The two junction equations agree when `ψ = H*`"):

* `fIV_reflect_sub_gII`: the reflected phase-IV arm and the arm `gII` solve the same linear
  equation, so their difference is `e^{-k (x - φ)}` times the junction defect;
* `gerverTypeMatch_half_iff`: at `ψ = θ / 2`, `gerverTypeMatch ↔ obtuseTypeMatch`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open MeasureTheory Real intervalIntegral Topology Set
open AngledSofa.FivePhase

/-! ## The Gerver-type system for `0 < θ < π` -/

/-- **Proposition 10.5.2, first statement, for `0 < θ < π`**: for prescribed cuts the continuity
equation (P) has exactly one solution `lam = lamOf θ φ ψ`. -/
theorem junction_iff' {θ φ ψ lam : ℝ} (hθ₀ : 0 < θ) (hπ : θ < π) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ ≤ θ / 2) :
    fIV θ φ ψ lam (θ - φ) = gI θ lam φ ↔ lam = lamOf θ φ ψ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hπ
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hm := slope_pos hθ₀ hπ hφ hφψ hψ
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

/-- **The Gerver-type system for `0 < θ < π`** (Proposition 10.2.4 and Remark 10.2.5). -/
theorem gerverTypeMatch_iff' {θ φ ψ lam : ℝ} (hθ₀ : 0 < θ) (hπ : θ < π) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    gerverTypeMatch θ φ ψ lam ↔
      lam = lamOf θ φ ψ ∧ momentI θ φ ψ lam = 0 ∧ momentR θ φ ψ lam = 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ₀ hπ).ne'
  constructor
  · rintro ⟨hJ, hM⟩
    exact ⟨(junction_iff' hθ₀ hπ hφ hφψ hψ.le).mp hJ,
      (matching_iff hs (by linarith) (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mp hM⟩
  · rintro ⟨hl, hM⟩
    have hJ := (junction_iff' hθ₀ hπ hφ hφψ hψ.le).mpr hl
    exact ⟨hJ,
      (matching_iff hs (by linarith) (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mpr hM⟩

/-- **A Gerver-type root is a zero of the rotated residuals** (Section 10.5, for `0 < θ < π`):
`GerverTypeRoot θ φ ψ lam` holds iff `(φ, ψ)` lies in the open triangle, `N = T = 0`, and
`lam = lamOf θ φ ψ`. -/
theorem gerverTypeRoot_iff {θ φ ψ lam : ℝ} (hθ₀ : 0 < θ) (hπ : θ < π) :
    GerverTypeRoot θ φ ψ lam ↔
      (0 < φ ∧ φ < ψ ∧ ψ < θ / 2 ∧ Nres θ φ ψ = 0 ∧ Tres θ φ ψ = 0) ∧ lam = lamOf θ φ ψ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ₀ hπ).ne'
  have hsc := sin_sq_add_cos_sq θ
  constructor
  · rintro ⟨hφ, hφψ, hψ, hM⟩
    obtain ⟨hl, hI, hR⟩ := (gerverTypeMatch_iff' hθ₀ hπ hφ hφψ hψ).mp hM
    have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφ (by linarith)).ne'
    obtain ⟨hN, hT⟩ := Nres_Tres_eq hs hφψ (by linarith) hsφ
    rw [hl] at hI hR
    refine ⟨⟨hφ, hφψ, hψ, ?_, ?_⟩, hl⟩
    · rw [hN, hI, hR]; ring
    · rw [hT, hI, hR]; ring
  · rintro ⟨⟨hφ, hφψ, hψ, hN0, hT0⟩, hl⟩
    have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφ (by linarith)).ne'
    obtain ⟨hN, hT⟩ := Nres_Tres_eq hs hφψ (by linarith) hsφ
    refine ⟨hφ, hφψ, hψ, (gerverTypeMatch_iff' hθ₀ hπ hφ hφψ hψ).mpr ⟨hl, ?_, ?_⟩⟩
    · rw [hl]
      linear_combination (-sin θ) * hN + cos θ * hT + sin θ * hN0 - cos θ * hT0 -
        momentI θ φ ψ (lamOf θ φ ψ) * hsc
    · rw [hl]
      linear_combination (-cos θ) * hN - sin θ * hT + cos θ * hN0 + sin θ * hT0 -
        momentR θ φ ψ (lamOf θ φ ψ) * hsc

/-! ## The two junctions agree on the interface `ψ = θ / 2` -/

/-- **The reflected arm and `gII` solve the same equation** (Section 16.1, "Eliminating the
matching equations": `Y(x) - X(d + L - x) = e^{k (x - d)} [Y(d) - U]`).  For every `ψ`,
`fIV(θ - x) - gII(x) = e^{-k (x - φ)} (fIV(θ - φ) - gI(φ))`. -/
theorem fIV_reflect_sub_gII (θ φ ψ lam x : ℝ) :
    fIV θ φ ψ lam (θ - x) - gII θ φ lam x =
      exp (-(cos θ / sin θ) * (x - φ)) * (fIV θ φ ψ lam (θ - φ) - gI θ lam φ) := by
  set E : ℝ → ℝ := fun x =>
    exp (cos θ / sin θ * (x - φ)) * (fIV θ φ ψ lam (θ - x) - gII θ φ lam x) with hEdef
  have hE : ∀ x, HasDerivAt E 0 x := by
    intro x
    have h1 : HasDerivAt (fun x => exp (cos θ / sin θ * (x - φ)))
        (exp (cos θ / sin θ * (x - φ)) * (cos θ / sin θ)) x := by
      have := ((hasDerivAt_id x).sub_const φ).const_mul (cos θ / sin θ)
      simpa using this.exp
    have h2 := (hasDerivAt_fIV θ φ ψ lam (θ - x)).comp_const_sub θ x
    have h3 := hasDerivAt_gII θ φ lam x
    have h4 := h1.mul (h2.sub h3)
    rw [hEdef]
    refine h4.congr_deriv ?_
    simp only [Pi.sub_apply, sub_sub_cancel]
    ring
  have hconst : ∀ x, E x = E φ := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hE y).differentiableAt)
      (fun y => (hE y).deriv) x φ
  have hEφ : E φ = fIV θ φ ψ lam (θ - φ) - gI θ lam φ := by
    simp only [E, sub_self, mul_zero, exp_zero, one_mul, gII_self]
  have hx := hconst x
  rw [hEφ] at hx
  simp only [E] at hx
  have hexp : exp (-(cos θ / sin θ) * (x - φ)) * exp (cos θ / sin θ * (x - φ)) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  calc fIV θ φ ψ lam (θ - x) - gII θ φ lam x
      = exp (-(cos θ / sin θ) * (x - φ)) * (exp (cos θ / sin θ * (x - φ)) *
          (fIV θ φ ψ lam (θ - x) - gII θ φ lam x)) := by
        rw [← mul_assoc, hexp, one_mul]
    _ = _ := by rw [hx]

/-- The obtuse junction at `ψ = θ / 2` says `fMid(θ / 2) = gII(θ / 2)`. -/
theorem obtuseJunction_half_iff {θ φ lam : ℝ} (hs : sin θ ≠ 0) :
    ((fMid θ φ lam (θ - θ / 2) - gII θ φ lam (θ - θ / 2)) * sin θ * C₀ θ (θ / 2 - θ / 2) +
      S₁ θ (θ / 2 - θ / 2) *
        ((cos θ + 1 / 2) * (fMid θ φ lam (θ - θ / 2) + gII θ φ lam (θ - θ / 2)) +
          tan (θ / 2) - sin θ) = 0) ↔
      fMid θ φ lam (θ / 2) = gII θ φ lam (θ / 2) := by
  have hC : C₀ θ (θ / 2 - θ / 2) = 1 := by
    rw [sub_self, C₀]; split_ifs <;> simp
  have hS : S₁ θ (θ / 2 - θ / 2) = 0 := by rw [sub_self, S₁]; simp
  have hh : θ - θ / 2 = θ / 2 := by ring
  rw [hC, hS, hh, zero_mul, add_zero, mul_one]
  constructor
  · intro h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hs)
  · intro h; rw [h, sub_self, zero_mul]

/-- At `ψ = θ / 2` the two junctions are equivalent. -/
theorem junction_half_iff {θ φ lam : ℝ} :
    fIV θ φ (θ / 2) lam (θ - φ) = gI θ lam φ ↔ fMid θ φ lam (θ / 2) = gII θ φ lam (θ / 2) := by
  have h := fIV_reflect_sub_gII θ φ (θ / 2) lam (θ / 2)
  have hh : θ - θ / 2 = θ / 2 := by ring
  have hself : fIV θ φ (θ / 2) lam (θ - θ / 2) = fMid θ φ lam (θ - θ / 2) := fIV_self _ _ _ _
  rw [hh] at hself h
  rw [hself] at h
  have hpos : 0 < exp (-(cos θ / sin θ) * (θ / 2 - φ)) := exp_pos _
  constructor
  · intro hJ
    rw [hJ, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h
  · intro hJ
    rw [hJ, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hpos.ne')

/-- Under the junction the two arms coincide at `ψ = θ / 2`. -/
theorem fivePhaseArm_half_eq {θ φ lam : ℝ}
    (hJ : fIV θ φ (θ / 2) lam (θ - φ) = gI θ lam φ) :
    fivePhaseArm θ φ (θ / 2) lam = obtuseTypeArm θ φ (θ / 2) lam := by
  have hh : θ - θ / 2 = θ / 2 := by ring
  funext t
  unfold fivePhaseArm obtuseTypeArm
  rw [hh]
  by_cases h1 : t ≤ φ
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : t ≤ θ / 2
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2, if_neg h2]
  by_cases h3 : t ≤ θ - φ
  · rw [if_pos h3, if_pos h3]
    have := fIV_reflect_sub_gII θ φ (θ / 2) lam (θ - t)
    rw [hJ, sub_self, mul_zero, sub_sub_cancel] at this
    exact sub_eq_zero.mp this
  · rw [if_neg h3, if_neg h3]

/-- **The two systems agree on the interface** `ψ = θ / 2` (Section 16.4: "The two junction
equations agree when `ψ = H*`"). -/
theorem gerverTypeMatch_half_iff {θ φ lam : ℝ} (hs : sin θ ≠ 0) :
    gerverTypeMatch θ φ (θ / 2) lam ↔ obtuseTypeMatch θ φ (θ / 2) lam := by
  unfold gerverTypeMatch obtuseTypeMatch
  rw [obtuseJunction_half_iff hs]
  constructor
  · rintro ⟨hJ, hM⟩
    refine ⟨junction_half_iff.mp hJ, ?_⟩
    rwa [← fivePhaseArm_half_eq hJ]
  · rintro ⟨hJ, hM⟩
    have hJ' := junction_half_iff.mpr hJ
    refine ⟨hJ', ?_⟩
    rwa [fivePhaseArm_half_eq hJ']


/-! ## The matching equation for a general arm (Proposition 10.2.4) -/

/-- **The reduced matching equation for any continuous arm** (Proposition 10.2.4): if `f` is
continuous and `f' = k f + τ / s` on `(φ, b)`, then `q(φ) = E_B(b)` is equivalent to the moments
`(I) ∫_φ^b (G - 1) sin (t - φ) = 0` and `(R) ∫_φ^b (G - 1) cos (t - φ) = f(φ) - τ`, with
`G(t) = (f(θ - t) - τ) / s`. -/
theorem matching_iff_gen {θ φ b : ℝ} {f : ℝ → ℝ} (hs : sin θ ≠ 0) (hφb : φ ≤ b)
    (hf : Continuous f)
    (hode : ∀ t ∈ Ioo φ b, HasDerivAt f (cos θ / sin θ * f t + tan (θ / 2) / sin θ) t) :
    innerCorner θ f φ = tailB θ f b ↔
      (∫ t in φ..b, ((f (θ - t) - tan (θ / 2)) / sin θ - 1) * sin (t - φ)) = 0 ∧
      (∫ t in φ..b, ((f (θ - t) - tan (θ / 2)) / sin θ - 1) * cos (t - φ)) -
        (f φ - tan (θ / 2)) = 0 := by
  set G : ℝ → ℝ := fun t => (f (θ - t) - tan (θ / 2)) / sin θ with hGdef
  have hG : Continuous G := by rw [hGdef]; fun_prop
  have hc0 : Continuous fun t => tailB θ f t 0 := by
    have : Continuous fun t => outerCorner θ f t 0 :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_fst θ hf t).continuousAt
    simp only [tailB_fst]; fun_prop
  have hc1 : Continuous fun t => tailB θ f t 1 := by
    have : Continuous fun t => outerCorner θ f t 1 :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_outerCorner_snd θ hf t).continuousAt
    simp only [tailB_snd]; fun_prop
  have h0 : tailB θ f b 0 - tailB θ f φ 0 = ∫ t in φ..b, (G t - 1) * -cos (θ - t) := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφb hc0.continuousOn
      (fun t ht => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact hasDerivAt_tailB_fst hs hf (hode t ht) rfl
  have h1 : tailB θ f b 1 - tailB θ f φ 1 = ∫ t in φ..b, (G t - 1) * sin (θ - t) := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφb hc1.continuousOn
      (fun t ht => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact hasDerivAt_tailB_snd hs hf (hode t ht) rfl
  have hI : (∫ t in φ..b, (G t - 1) * sin (t - φ)) =
      -sin (θ - φ) * (∫ t in φ..b, (G t - 1) * -cos (θ - t)) -
        cos (θ - φ) * ∫ t in φ..b, (G t - 1) * sin (θ - t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : sin (t - φ) = sin (θ - φ) * cos (θ - t) - cos (θ - φ) * sin (θ - t) := by
      rw [← sin_sub]; ring_nf
    simp only [e]
    ring
  have hR : (∫ t in φ..b, (G t - 1) * cos (t - φ)) =
      -cos (θ - φ) * (∫ t in φ..b, (G t - 1) * -cos (θ - t)) +
        sin (θ - φ) * ∫ t in φ..b, (G t - 1) * sin (θ - t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : cos (t - φ) = cos (θ - φ) * cos (θ - t) + sin (θ - φ) * sin (θ - t) := by
      rw [← cos_sub]; ring_nf
    simp only [e]
    ring
  have q0 := innerCorner_sub_tailB_fst hs f φ
  have q1 := innerCorner_sub_tailB_snd hs f φ
  change innerCorner θ f φ = tailB θ f b ↔
    (∫ t in φ..b, (G t - 1) * sin (t - φ)) = 0 ∧
      (∫ t in φ..b, (G t - 1) * cos (t - φ)) - (f φ - tan (θ / 2)) = 0
  rw [hI, hR]
  set M1 := ∫ t in φ..b, (G t - 1) * -cos (θ - t)
  set M2 := ∫ t in φ..b, (G t - 1) * sin (θ - t)
  set d := f φ - tan (θ / 2)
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
  · rintro ⟨hI0, hR0⟩
    ext i
    fin_cases i
    · change innerCorner θ f φ 0 = tailB θ f b 0
      linear_combination q0 - h0 + sin (θ - φ) * hI0 + cos (θ - φ) * hR0 + M1 * hsc
    · change innerCorner θ f φ 1 = tailB θ f b 1
      linear_combination q1 - h1 + cos (θ - φ) * hI0 - sin (θ - φ) * hR0 + M2 * hsc

/-! ## The obtuse-type system (Section 16.1, `d = L`) -/

/-- The obtuse junction (J_O) of `obtuseTypeMatch`. -/
def junctionO (θ φ ψ lam : ℝ) : Prop :=
  (fMid θ φ lam (θ - ψ) - gII θ φ lam (θ - ψ)) * sin θ * C₀ θ (ψ - θ / 2) +
    S₁ θ (ψ - θ / 2) *
      ((cos θ + 1 / 2) * (fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) + tan (θ / 2) - sin θ)
    = 0

/-- The sine moment (I) of the obtuse type: it involves only the arm `g = gII` of phase II on
`[φ, θ - ψ]`, the interval of length `L` in the notation of Section 16.1. -/
def momentIO (θ φ ψ lam : ℝ) : ℝ :=
  ∫ t in φ..θ - ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * sin (t - φ)

/-- The cosine moment (R) of the obtuse type, as a residual. -/
def momentRO (θ φ ψ lam : ℝ) : ℝ :=
  (∫ t in φ..θ - ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * cos (t - φ)) -
    (fI θ lam φ - tan (θ / 2))

theorem cos_ne_half_of {θ : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π) : cos θ ≠ 1 / 2 := by
  have := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  intro h; linarith

/-- Under (J_O) the obtuse-type arm is continuous ([paper, Lemma 13.5.2]). -/
theorem continuous_obtuseTypeArm {θ φ ψ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π)
    (h0 : 0 ≤ φ) (h1 : θ / 2 ≤ ψ) (h2 : φ ≤ θ - ψ) (hJ : junctionO θ φ ψ lam) :
    Continuous (obtuseTypeArm θ φ ψ lam) := by
  have hφ : φ ≤ θ / 2 := by linarith
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁).ne'
  have hC : C₀ θ (ψ - θ / 2) ≠ 0 :=
    (C₀_pos hθ₁ (by rw [abs_le]; constructor <;> linarith)).ne'
  obtain ⟨hl, hr⟩ := armMiddle_of_junction hs (cos_ne_half_of hθ₀ hθ₁) hC hJ
  have hfI : Continuous (fI θ lam) := by unfold fI; fun_prop
  have hgI : Continuous fun t => gI θ lam (θ - t) := by unfold gI; fun_prop
  have hgII : Continuous fun t => gII θ φ lam (θ - t) :=
    (continuous_gII θ φ lam).comp (continuous_const.sub continuous_id)
  have hmid : Continuous fun t =>
      armMiddle θ (ψ - θ / 2) ((fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) / 2) (t - θ / 2) :=
    (continuous_armMiddle _ _ _).comp (continuous_id.sub continuous_const)
  unfold obtuseTypeArm
  refine Continuous.if_le hfI ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (continuous_fMid θ φ lam) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le hmid ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le hgII hgI continuous_id continuous_const ?_
        intro t ht'
        have ht'' : t = θ - φ := ht'
        rw [ht'', show θ - (θ - φ) = φ by ring, gII_self]
      · intro t ht'
        have ht'' : t = ψ := ht'
        rw [ht'', if_pos (by linarith), hr]
    · intro t ht'
      have ht'' : t = θ - ψ := ht'
      rw [ht'', if_pos (by linarith), show θ - ψ - θ / 2 = -(ψ - θ / 2) by ring, hl]
  · intro t ht'
    have ht'' : t = φ := ht'
    rw [ht'', if_pos (by linarith), fMid_self]

/-- On `[φ, θ - ψ]` the reflected obtuse-type arm is `gII`. -/
theorem obtuseTypeArm_reflect {θ φ ψ lam t : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π)
    (h0 : 0 ≤ φ) (h3 : φ < θ / 2) (h1 : θ / 2 ≤ ψ) (hJ : junctionO θ φ ψ lam) (ht₁ : φ ≤ t) (ht₂ : t ≤ θ - ψ) :
    obtuseTypeArm θ φ ψ lam (θ - t) = gII θ φ lam t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁).ne'
  have hψ : ψ ≤ θ := by linarith
  have hC : C₀ θ (ψ - θ / 2) ≠ 0 :=
    (C₀_pos hθ₁ (by rw [abs_le]; constructor <;> linarith)).ne'
  obtain ⟨hl, hr⟩ := armMiddle_of_junction hs (cos_ne_half_of hθ₀ hθ₁) hC hJ
  unfold obtuseTypeArm
  rw [if_neg (by linarith)]
  by_cases hA : θ - t ≤ θ - ψ
  · -- only possible at `t = θ - ψ = ψ = θ / 2`
    have ht : t = θ - ψ := by linarith
    have hψ2 : ψ - θ / 2 = 0 := by linarith
    rw [if_pos hA, ht, sub_sub_cancel]
    rw [hψ2] at hl hr
    rw [neg_zero] at hl
    have e : ψ = θ - ψ := by linarith
    have e2 : fMid θ φ lam ψ = fMid θ φ lam (θ - ψ) := by rw [← e]
    rw [e2, ← hl, hr]
  rw [if_neg hA]
  by_cases hB : θ - t ≤ ψ
  · have ht : t = θ - ψ := by linarith
    rw [if_pos hB, ht, show θ - (θ - ψ) - θ / 2 = ψ - θ / 2 by ring, hr]
  · rw [if_neg hB, if_pos (by linarith), sub_sub_cancel]

/-- **The obtuse-type system** (Section 16.1): for `π/2 ≤ θ < π` and `θ / 2 ≤ ψ ≤ θ - φ`,
`obtuseTypeMatch` is the junction (J_O) together with the two moments of the phase-II arm
`gII` over `[φ, θ - ψ]`. -/
theorem obtuseTypeMatch_iff {θ φ ψ lam : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < π)
    (h0 : 0 ≤ φ) (h3 : φ < θ / 2) (h1 : θ / 2 ≤ ψ) (h2 : φ ≤ θ - ψ) :
    obtuseTypeMatch θ φ ψ lam ↔
      junctionO θ φ ψ lam ∧ momentIO θ φ ψ lam = 0 ∧ momentRO θ φ ψ lam = 0 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ₁).ne'
  have key : ∀ hJ : junctionO θ φ ψ lam,
      (innerCorner θ (obtuseTypeArm θ φ ψ lam) φ = tailB θ (obtuseTypeArm θ φ ψ lam) (θ - ψ) ↔
        momentIO θ φ ψ lam = 0 ∧ momentRO θ φ ψ lam = 0) := by
    intro hJ
    have hf := continuous_obtuseTypeArm hθ₀ hθ₁ h0 h1 h2 hJ
    have hode : ∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (obtuseTypeArm θ φ ψ lam)
        (cos θ / sin θ * obtuseTypeArm θ φ ψ lam t + tan (θ / 2) / sin θ) t := by
      intro t ht
      have hev : fMid θ φ lam =ᶠ[𝓝 t] obtuseTypeArm θ φ ψ lam :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun x hx => by
          unfold obtuseTypeArm; rw [if_neg (not_le.mpr hx.1), if_pos hx.2.le]
      have e : obtuseTypeArm θ φ ψ lam t = fMid θ φ lam t := hev.eq_of_nhds.symm
      rw [e]
      exact (hasDerivAt_fMid θ φ lam t).congr_of_eventuallyEq hev.symm
    rw [matching_iff_gen hs h2 hf hode]
    have hφ : obtuseTypeArm θ φ ψ lam φ = fI θ lam φ := by
      unfold obtuseTypeArm; rw [if_pos le_rfl]
    have hI : (∫ t in φ..θ - ψ,
        ((obtuseTypeArm θ φ ψ lam (θ - t) - tan (θ / 2)) / sin θ - 1) * sin (t - φ)) =
        momentIO θ φ ψ lam := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le h2] at ht
      simp only [obtuseTypeArm_reflect hθ₀ hθ₁ h0 h3 h1 hJ ht.1 ht.2]
    have hR : (∫ t in φ..θ - ψ,
        ((obtuseTypeArm θ φ ψ lam (θ - t) - tan (θ / 2)) / sin θ - 1) * cos (t - φ)) =
        ∫ t in φ..θ - ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * cos (t - φ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le h2] at ht
      simp only [obtuseTypeArm_reflect hθ₀ hθ₁ h0 h3 h1 hJ ht.1 ht.2]
    rw [hI, hR, hφ]
    rfl
  constructor
  · rintro ⟨hJ, hM⟩
    exact ⟨hJ, (key hJ).mp hM⟩
  · rintro ⟨hJ, hM⟩
    exact ⟨hJ, (key hJ).mpr hM⟩

end AngledSofa.ObtuseFive
