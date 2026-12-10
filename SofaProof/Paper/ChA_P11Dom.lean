import SofaProof.Paper.ChA_P11An

/-!
# Proposition A.1.1: the domain of analyticity contains the closed triangle

`Paper/ChA_P11An.lean` proves that the moments `N`, `T` (at the offset fixed by the continuity
equation (P)) are real analytic on the open set
`UA = {sin θ ≠ 0 ∧ sin χ − B(χ) sin φ ≠ 0}`. Here we show that `UA` contains the whole region
where the residuals of Section 10.5 are used, vanishing phase lengths included.

We use the paper's estimate (A.5) for the response `P_κ`, in the proof of Lemma A.2.1:
`s · (sin χ − B(χ) sin φ) = ∫_0^{θ−2φ} e^{kt} sin(φ+t) dt − (sin φ / 4) ∫_0^{2ℓ} e^{kt} dt
  ≥ (3/4) ∫_0^{θ−2φ} e^{kt} sin(φ+t) dt`,
with `s = sin θ`, `k = cot θ`, `ℓ = ψ − φ`, `χ = θ − φ` (`s_mul_denA`, `denA_pos`). The left
side is `s e^{−kφ} P_κ` in the paper's notation.

**Results.**
* `denA_pos`: for `0 < θ < π`, `0 ≤ φ ≤ ψ`, `2ψ ≤ θ` and `2φ < θ`, the denominator
  `sin χ − B(χ) sin φ` is positive. This holds for either sign of `k`, so it covers
  `θ = π/2` and the obtuse side as well.
* `denA_corner`: at the single corner `φ = ψ = θ/2` of the triangle the denominator vanishes,
  for every `θ`. There all three middle phase lengths are zero (`ℓ = 0` and `θ − 2ψ = 0`).
* `mem_UA_iff`: on the closed triangle `0 < θ < π`, `0 ≤ φ ≤ ψ ≤ θ − ψ`, a point lies in `UA`
  if and only if it is not that corner.
* `analyticAt_NanA_of_tri`, `analyticAt_TanA_of_tri`: `NanA`, `TanA` are real analytic at
  every point of the closed triangle other than the corner. This includes `θ = π/2`, the
  edge `φ = 0`, the diagonal `φ = ψ` (`ℓ = 0`) and the edge `ψ = θ/2` (for `φ < θ/2`).
  At these points `NanA = Nres` and `TanA = Tres` (`Nres_eq_NanA`, `Tres_eq_TanA`).

The corner is not used in the paper's argument. The open triangle of Section A.2.1 is
`0 < φ < ψ < θ/2`, and the estimates for the crossing are made for `φ + ψ ≤ θ/2`, where
`2φ ≤ θ/2 < θ`.
-/

noncomputable section

namespace AngledSofa.Paper.PA11

open Real Set Filter Topology FivePhase

/-- The paper's identity for the response:
`s (sin χ − B(χ) sin φ) = ∫_0^{θ−2φ} e^{kt} sin(φ+t) dt − (sin φ/4) ∫_0^{2ℓ} e^{kt} dt`. -/
theorem s_mul_denA {θ φ ψ : ℝ} (hs : Real.sin θ ≠ 0) :
    Real.sin θ * denA (θ, φ, ψ) =
      (∫ t in (0 : ℝ)..θ - 2 * φ,
          Real.exp (Real.cos θ / Real.sin θ * t) * Real.sin (φ + t)) -
        Real.sin φ / 4 *
          ∫ t in (0 : ℝ)..2 * (ψ - φ), Real.exp (Real.cos θ / Real.sin θ * t) := by
  set k := Real.cos θ / Real.sin θ with hk
  set s := Real.sin θ with hsd
  have hder : ∀ t ∈ uIcc 0 (θ - 2 * φ),
      HasDerivAt (fun t => -(s * (Real.exp (k * t) * Real.sin (θ - φ - t))))
        (Real.exp (k * t) * Real.sin (φ + t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => Real.exp (k * t)) (Real.exp (k * t) * k) t := by
      simpa using ((hasDerivAt_id' t).const_mul k).exp
    have h2 : HasDerivAt (fun t => Real.sin (θ - φ - t)) (Real.cos (θ - φ - t) * (-1)) t := by
      simpa using ((hasDerivAt_id' t).const_sub (θ - φ)).sin
    refine ((h1.mul h2).const_mul s).neg.congr_deriv ?_
    rw [show φ + t = θ - (θ - φ - t) by ring, Real.sin_sub (θ) (θ - φ - t), hk]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun t => Real.exp (k * t) * Real.sin (φ + t)).intervalIntegrable
        _ _),
    integral_exp_eq_exA, denA]
  simp only [Bcoef_chi]
  rw [← hk, ← hsd, ← Real.exp_add, show k * (ψ - φ) + k * (θ - ψ - φ) = k * (θ - 2 * φ) by ring,
    show k * (2 * (ψ - φ)) = 2 * k * (ψ - φ) by ring,
    show θ - φ - (θ - 2 * φ) = φ by ring]
  simp only [mul_zero, Real.exp_zero, sub_zero, one_mul]
  field_simp
  ring

/-- **The denominator of (P) is positive** on the closed triangle `0 ≤ φ ≤ ψ ≤ θ/2` minus
the corner `φ = ψ = θ/2`, for every `0 < θ < π` (estimate (A.5)). -/
theorem denA_pos {θ φ ψ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ)
    (hψ : 2 * ψ ≤ θ) (hφθ : 2 * φ < θ) : 0 < denA (θ, φ, ψ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hsm := s_mul_denA (φ := φ) (ψ := ψ) hs.ne'
  set k := Real.cos θ / Real.sin θ
  set M := θ - 2 * φ with hM
  have hM0 : 0 < M := by rw [hM]; linarith
  have hl : 0 ≤ 2 * (ψ - φ) := by linarith
  have hlM : 2 * (ψ - φ) ≤ M := by rw [hM]; linarith
  have hpi := Real.pi_pos
  have hsinφ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ (by linarith)
  set J := ∫ t in (0 : ℝ)..M, Real.exp (k * t) * Real.sin (φ + t) with hJ
  set E := ∫ t in (0 : ℝ)..2 * (ψ - φ), Real.exp (k * t) with hE
  set E' := ∫ t in (0 : ℝ)..M, Real.exp (k * t) with hE'
  have hcont : Continuous fun t => Real.exp (k * t) := by fun_prop
  -- `E ≤ E'`
  have hEE : E ≤ E' := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * (ψ - φ)))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (2 * (ψ - φ)) M)
    have hnn : 0 ≤ ∫ t in 2 * (ψ - φ)..M, Real.exp (k * t) :=
      intervalIntegral.integral_nonneg hlM fun t _ => (Real.exp_pos _).le
    rw [hE, hE', ← hsplit]
    linarith
  -- `sin φ · E' ≤ J`
  have hEJ : Real.sin φ * E' ≤ J := by
    rw [hE', ← intervalIntegral.integral_const_mul, hJ]
    refine intervalIntegral.integral_mono_on hM0.le
      ((by fun_prop : Continuous fun t => Real.sin φ * Real.exp (k * t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t =>
        Real.exp (k * t) * Real.sin (φ + t)).intervalIntegrable _ _) fun t ht => ?_
    have hle : Real.sin φ ≤ Real.sin (φ + t) := by
      have hd := Real.sin_sub_sin (φ + t) φ
      have ha : 0 ≤ Real.sin ((φ + t - φ) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
      have hb : 0 ≤ Real.cos ((φ + t + φ) / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith [mul_nonneg ha hb]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  -- `J > 0`
  have hJpos : 0 < J := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun t =>
        Real.exp (k * t) * Real.sin (φ + t)).intervalIntegrable _ _) (fun t ht => ?_) hM0
    exact mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
  have h3 : Real.sin φ * E ≤ Real.sin φ * E' := mul_le_mul_of_nonneg_left hEE hsinφ
  have hpos : 0 < Real.sin θ * denA (θ, φ, ψ) := by
    rw [hsm]
    have : Real.sin φ / 4 * E = (Real.sin φ * E) / 4 := by ring
    rw [this]
    linarith
  exact (mul_pos_iff_of_pos_left hs).1 hpos

/-- At the corner `φ = ψ = θ/2` of the triangle the denominator of (P) vanishes, for every
`θ`: there `ℓ = 0`, `θ − 2ψ = 0`, `B(χ) = 1` and `χ = φ`. -/
theorem denA_corner (θ : ℝ) : denA (θ, θ / 2, θ / 2) = 0 := by
  simp only [denA, Bcoef_chi]
  rw [show θ / 2 - θ / 2 = (0 : ℝ) by ring, show θ - θ / 2 - θ / 2 = (0 : ℝ) by ring,
    show θ - θ / 2 = θ / 2 by ring]
  simp

/-- On the closed triangle `0 < θ < π`, `0 ≤ φ ≤ ψ ≤ θ − ψ`, the domain `UA` of the
analyticity statement is exactly the triangle minus the corner `φ = ψ = θ/2`. -/
theorem mem_UA_iff {θ φ ψ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ)
    (hψ : ψ ≤ θ - ψ) : (θ, φ, ψ) ∈ UA ↔ ¬ (φ = ψ ∧ ψ = θ - ψ) := by
  constructor
  · rintro ⟨-, hd⟩ ⟨h2, h3⟩
    apply hd
    have hψ2 : ψ = θ / 2 := by linarith
    rw [h2, hψ2]
    exact denA_corner θ
  · intro hc
    have hφθ : 2 * φ < θ := by
      by_contra h
      exact hc ⟨by linarith, by linarith⟩
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi h0 h1).ne',
      (denA_pos h0 h1 hφ hφψ (by linarith) hφθ).ne'⟩

/-- **Proposition A.1.1**, analyticity on the whole domain of Section 10.5: for `0 < θ < π`
(in particular `θ = π/2`) and `0 ≤ φ ≤ ψ ≤ θ − ψ`, except at the corner `φ = ψ = θ/2`, the
moment `N` is real analytic at `(θ, φ, ψ)`, and equals the residual `Nres` there. Vanishing
phase lengths `φ = 0`, `ℓ = ψ − φ = 0` and `θ − 2ψ = 0` are included. -/
theorem analyticAt_NanA_of_tri {θ φ ψ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hφ : 0 ≤ φ)
    (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (hc : ¬ (φ = ψ ∧ ψ = θ - ψ)) :
    AnalyticAt ℝ NanA (θ, φ, ψ) ∧ Nres θ φ ψ = NanA (θ, φ, ψ) :=
  ⟨analyticOnNhd_NanA _ ((mem_UA_iff h0 h1 hφ hφψ hψ).2 hc),
    Nres_eq_NanA (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne' hφψ hψ⟩

/-- **Proposition A.1.1**, analyticity on the whole domain of Section 10.5: for `0 < θ < π`
and `0 ≤ φ ≤ ψ ≤ θ − ψ`, except at the corner `φ = ψ = θ/2`, the moment `T` is real analytic
at `(θ, φ, ψ)`, and equals the residual `Tres` there. -/
theorem analyticAt_TanA_of_tri {θ φ ψ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hφ : 0 ≤ φ)
    (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ - ψ) (hc : ¬ (φ = ψ ∧ ψ = θ - ψ)) :
    AnalyticAt ℝ TanA (θ, φ, ψ) ∧ Tres θ φ ψ = TanA (θ, φ, ψ) :=
  ⟨analyticOnNhd_TanA _ ((mem_UA_iff h0 h1 hφ hφψ hψ).2 hc),
    Tres_eq_TanA (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne' hφψ hψ⟩

end AngledSofa.Paper.PA11
