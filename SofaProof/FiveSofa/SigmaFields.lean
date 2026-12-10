import SofaProof.FiveSofa.ObtuseMoves

/-!
# Reductions of the fields of `SigmaData` to conditions on the arm

For any continuous arm `f` and `0 < θ < π` (none of this uses `θ < π / 2`):

* `junction_of_matching`: the matching equation `q(φ) = E_B(θ - ψ)` of the specification gives
  the junction `E_D(ψ) = q(θ - φ)` by reflection (Lemma 13.5.2, "Matching");
* `Q2_sub_ED2`: `q₂ - (E_D)₂ = s G sin t`, since `E_D = q + s G v_β`
  (Lemma 13.2.4(c)); so `ED_below` follows from `G > 0` on the open tail;
* `strictMonoOn_Q2_of`: `q₂' = G sin (θ - t) - F sin t` (Lemma 13.2.4(b)); so the apex height
  rises on `[0, θ / 2]` when `F sin t < G sin (θ - t)` on `(0, θ / 2)` (Section 16.5,
  "The swept niche");
* `hasDerivAt_ED1_of`, `hasDerivAt_ED2_of`: `E_D' = (1 - ρ_β) u_t` wherever the arm equation
  holds at the reflected time (Lemma 13.2.4(c)).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase

variable {θ : ℝ} {f : ℝ → ℝ}

theorem match1_of {φ ψ : ℝ} (h : innerCorner θ f φ = tailB θ f (θ - ψ)) :
    Q1 θ f φ = EB1 θ f (θ - ψ) := by
  have := congrArg (fun p => p 0) h
  simp only [innerCorner_fst, tailB_fst] at this
  simp only [Q1, EB1, Ca1, Y1]; linarith

theorem match2_of {φ ψ : ℝ} (h : innerCorner θ f φ = tailB θ f (θ - ψ)) :
    Q2 θ f φ = EB2 θ f (θ - ψ) := by
  have := congrArg (fun p => p 1) h
  simp only [innerCorner_snd, tailB_snd] at this
  simp only [Q2, EB2, Ca2, Y2]; linarith

/-- The junction `E_D(ψ) = q(θ - φ)`, from the matching equation by reflection. -/
theorem junction_of_matching (hs : sin θ ≠ 0) (hf : Continuous f) {φ ψ : ℝ}
    (h : innerCorner θ f φ = tailB θ f (θ - ψ)) :
    ED1 θ f ψ = Q1 θ f (θ - φ) ∧ ED2 θ f ψ = Q2 θ f (θ - φ) := by
  constructor
  · rw [ED1_eq hf, ← match1_of h, Q1_sub hs hf]
  · rw [ED2_eq hf, ← match2_of h, Q2_sub hs hf]

/-- `q₂ - (E_D)₂ = s G sin t`. -/
theorem Q2_sub_ED2 (hs : sin θ ≠ 0) (t : ℝ) :
    Q2 θ f t - ED2 θ f t = sin θ * Ga θ f t * sin t := by
  simp only [Q2, ED2, Cb2, Ga]
  field_simp
  ring

/-- The apex height rises on `[0, θ / 2]` when `F sin t < G sin (θ - t)` inside. -/
theorem strictMonoOn_Q2_of (hs : sin θ ≠ 0) (hf : Continuous f)
    (h : ∀ t ∈ Ioo 0 (θ / 2), Fa θ f t * sin t < Ga θ f t * sin (θ - t)) :
    StrictMonoOn (Q2 θ f) (Icc 0 (θ / 2)) :=
  strictMonoOn_Icc_of_deriv (continuous_Q2 hf).continuousOn
    (fun t _ => hasDerivAt_Q2 hs hf t) fun t ht => by linarith [h t ht]

/-- **Velocity of the `D`-tail** (Lemma 13.2.4(c)): if the arm equation
`f' = (g + c f) / s - ρ_α` holds at `θ - t`, with `ρ_β(t) = ρ_α(θ - t) = ρ`, then
`(E_D)₂' = (1 - ρ) sin t`. -/
theorem hasDerivAt_ED2_of (hs : sin θ ≠ 0) (hf : Continuous f) {t ρ : ℝ}
    (hd : HasDerivAt f ((f t + cos θ * f (θ - t)) / sin θ - ρ) (θ - t)) :
    HasDerivAt (ED2 θ f) ((1 - ρ) * sin t) t := by
  have hg : HasDerivAt (fun x => f (θ - x)) (-((f t + cos θ * f (θ - t)) / sin θ - ρ)) t := by
    exact hd.comp_const_sub θ t
  have h := ((hasDerivAt_Y2 (θ := θ) hf t).sub (hg.mul (hasDerivAt_sin t))).sub
    (hasDerivAt_cos t)
  have e : ED2 θ f = fun x => Y2 θ f x - f (θ - x) * sin x - cos x := by
    funext x; simp [ED2, Cb2]
  rw [e]
  refine h.congr_deriv ?_
  have : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
  rw [this]
  field_simp
  ring

/-- **Velocity of the `D`-tail**, first coordinate: `(E_D)₁' = (1 - ρ) cos t`. -/
theorem hasDerivAt_ED1_of (hs : sin θ ≠ 0) (hf : Continuous f) {t ρ : ℝ}
    (hd : HasDerivAt f ((f t + cos θ * f (θ - t)) / sin θ - ρ) (θ - t)) :
    HasDerivAt (ED1 θ f) ((1 - ρ) * cos t) t := by
  have hg : HasDerivAt (fun x => f (θ - x)) (-((f t + cos θ * f (θ - t)) / sin θ - ρ)) t := by
    exact hd.comp_const_sub θ t
  have h := ((hasDerivAt_Y1 (θ := θ) hf t).sub (hg.mul (hasDerivAt_cos t))).add
    (hasDerivAt_sin t)
  have e : ED1 θ f = fun x => Y1 θ f x - f (θ - x) * cos x + sin x := by
    funext x; simp [ED1, Cb1]
  rw [e]
  refine h.congr_deriv ?_
  have : cos (θ - t) = cos θ * cos t + sin θ * sin t := cos_sub θ t
  rw [this]
  field_simp
  ring

end FiveSofa

end AngledSofa
