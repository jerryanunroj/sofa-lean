import SofaProof.Paper.Ch10_L1062
import SofaProof.Paper.Ch10_L1061
import SofaProof.AcuteMono.RA.Clearance

/-!
# Theorem 10.6.4: validity, wedges avoid the niche boundary

**Theorem 10.6.4 (Validity: wedges avoid the niche boundary).** Let `K` be a five-phase cap
solving (10.3). Let `Σ` be the curve made of the D-tail `E_D|[0,ψ]`, the core `q|[φ,θ−φ]` and the
B-tail `E_B|[θ−ψ,θ]`. Then:
(a) `F(ψ) < 1`, so (S2) follows from Lemma 10.6.1.
(b) (Gerver's clearance.) `Γ(t) := (q(θ − φ) − q(t)) · u_β(t) ≥ 0` for `t ∈ [ψ, θ − φ]`.
Explicitly, `Γ(t) = ∫_ψ^t sin(t − x)(1 − F(x)) dx`.
(c) For every `t ∈ [0, θ − φ]` and every point `p` of the D-tail or of `q|[t,θ−φ]`,
`(p − q(t)) · u_β(t) ≥ 0`, so `p ∉ W_K(t)`. By mirror symmetry, the same holds for every
`t ∈ [φ, θ]` and every point of the B-tail or of `q|[φ,t]`, with `u_α(t)`.
(d) Every open wedge misses `Σ`.

## Formalization

The five-phase cap solving (10.3) in the acute range of Chapter 10 is `FiveSofa.RA.Setup θ φ ψ lam`
(`0 < θ ≤ π/2`, `0 < φ < ψ < θ/2`, the junction and the matching `q(φ) = E_B(θ − ψ)`), with arm
`f = fivePhaseArm θ φ ψ lam`. As in the printed proof, the phase table, the matching and
Lemma 10.6.1 give all the hypotheses of Lemma 10.6.2 (`hyp1062_of_RA`; the arm derivative off the
phase boundaries is `armDeriv5`, and `ρ_β(r) = ρ_α(θ − r)`, `rhoBeta_armDeriv5`). Then:
* (a) is (10.4) from `Paper.lemma1062`, and the (S2) bounds are the conditional clause of
  `Paper.lemma1061_cuts`;
* (b) is (10.5) from `Paper.lemma1062`;
* (c), first wall: the D-tail is Lemma 10.6.2 (i); the core `q|[t, θ − φ]` is Lemma 8.5.1 on all of
  `[t, θ − φ]` (`clearanceB_Q_RA`), with `F, G > 0` and `F/G` increasing on the open turn
  (Lemma 10.6.1); the mirror wall is `FiveSofa.RA.Setup.avalEB_ge_all` and
  `FiveSofa.RA.Setup.avalQ_ge`;
* (d) is `FiveSofa.RA.Setup.not_inWedge_ED`, `not_inWedge_Q` and `not_inWedge_EB` (which use the
  acute form of Lemma 10.6.3).

`B_p(t)` is `clearanceB` (Lemma 10.6.2's file) and `(p − q(t)) · u_α(t) = aval t p + 1`. The main
statement is `Paper.theorem1064`.
-/
noncomputable section

namespace AngledSofa.Paper

open Real Set MeasureTheory Filter Topology FiveSofa Ch13

/-- The derivative of the five-phase arm off the phase boundaries, from the arm equation (10.1):
`f' = (g + c f)/s − ρ_α` (`FiveSofa.RA.Setup.hasDerivAt_arm`). -/
def armDeriv5 (θ φ ψ lam t : ℝ) : ℝ :=
  (fivePhaseArm θ φ ψ lam (θ - t) + cos θ * fivePhaseArm θ φ ψ lam t) / sin θ - rhoA θ φ ψ lam t

theorem rhoBeta_armDeriv5 (θ φ ψ lam r : ℝ) :
    rhoBeta θ (fivePhaseArm θ φ ψ lam) (armDeriv5 θ φ ψ lam) r = rhoA θ φ ψ lam (θ - r) := by
  simp only [rhoBeta, armDeriv5, sub_sub_cancel]; ring

/-- The acute five-phase cap (`FiveSofa.RA.Setup`: `0 < θ ≤ π/2`, the cuts, the junction and the
matching (10.3)) satisfies all the hypotheses of Lemma 10.6.2. -/
theorem hyp1062_of_RA {θ φ ψ lam : ℝ} (S : RA.Setup θ φ ψ lam) :
    Hyp1062 θ φ ψ (fivePhaseArm θ φ ψ lam) (armDeriv5 θ φ ψ lam) (breaks θ φ ψ) := by
  have hφ := S.φpos
  have hφψ := S.φψ
  have hψ := S.ψθ
  have h1 := S.h1
  have hf := S.continuous_arm
  have hs := S.hs
  have hθπ : θ < π := by linarith [pi_pos]
  refine
    { h0 := S.h0, hπ := hθπ, hφ := hφ, hφψ := hφψ, hψχ := by linarith,
      hL := by linarith, hf := hf, hS := breaks_countable θ φ ψ,
      hd := fun r hr => S.hasDerivAt_arm hr.2,
      hi := ?_, match1 := ?_, match2 := ?_, mono := ?_, rho1 := ?_, rho2 := ?_, rho3 := ?_ }
  · have hc : Continuous fun t => (fivePhaseArm θ φ ψ lam (θ - t) +
        cos θ * fivePhaseArm θ φ ψ lam t) / sin θ := by fun_prop
    exact (hc.intervalIntegrable 0 θ).sub (S.intervalIntegrable_rhoA 0 θ)
  · have e1 := ED1_eq (θ := θ) hf ψ
    have e3 := Q1_sub hs.ne' hf φ
    have m := S.match1
    linarith
  · have e1 := ED2_eq (θ := θ) hf ψ
    have e3 := Q2_sub hs.ne' hf φ
    have m := S.match2
    linarith
  · intro x hx y hy hxy
    exact S.Fa_lt ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      hxy
  · intro r hr _
    rw [rhoBeta_armDeriv5, rhoA, if_neg (by linarith [hr.2]), if_neg (by linarith [hr.2]),
      if_neg (by linarith [hr.2])]
  · intro r hr _
    rw [rhoBeta_armDeriv5, rhoA, if_neg (by linarith [hr.2]), if_neg (by linarith [hr.2]),
      if_pos (by linarith [hr.1]), Ga_eq, sub_sub_cancel]
  · intro r hr _
    rw [rhoBeta_armDeriv5, rhoA, if_neg (by linarith [hr.2]), if_pos (by linarith [hr.1]), Ga_eq,
      sub_sub_cancel]

theorem not_inWedge_of_clearanceB {θ : ℝ} {f : ℝ → ℝ} {t x y : ℝ}
    (h : 0 ≤ clearanceB θ f t x y) : ¬ InWedge θ f t x y := by
  rintro ⟨-, hb⟩; rw [clearanceB_eq] at h; linarith

theorem not_inWedge_of_aval {θ : ℝ} {f : ℝ → ℝ} {t x y : ℝ} (h : 0 ≤ aval θ f t x y + 1) :
    ¬ InWedge θ f t x y := by
  rintro ⟨ha, -⟩; linarith

section T1064

variable {θ φ ψ lam : ℝ} (S : RA.Setup θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- The core part of Theorem 10.6.4 (c): for `t ∈ [0, θ − φ]`, `B_{q(x)}(t) ≥ 0` for every
`x ∈ [t, θ − φ]`, by Lemma 8.5.1 on all of `[t, θ − φ]` (`F, G > 0` and `F/G` increasing on the
whole open turn, Lemma 10.6.1). -/
theorem clearanceB_Q_RA {t x : ℝ} (ht : t ∈ Icc 0 (θ - φ)) (hx : x ∈ Icc t (θ - φ)) :
    0 ≤ clearanceB θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x) := by
  have H := hyp1062_of_RA S
  have hφχ : φ ≤ θ - φ := S.φ_lt_θφ.le
  have hb := (H.part_ii ht ⟨max_le ht.2 hφχ, le_rfl⟩).1
  have hself : clearanceB θ 𝔣 t (Q1 θ 𝔣 t) (Q2 θ 𝔣 t) = 0 := by simp [clearanceB]
  rcases eq_or_lt_of_le hx.1 with e | e
  · rw [← e, hself]
  rcases eq_or_lt_of_le hx.2 with e' | e'
  · rw [e']; exact hb
  have hab : t < θ - φ := e.trans e'
  have hmem : ∀ z ∈ Ioo t (θ - φ), z ∈ Icc 0 θ := fun z hz =>
    ⟨by linarith [hz.1, ht.1], by linarith [hz.2, S.φpos]⟩
  have hFpos : ∀ z ∈ Ioo t (θ - φ), 0 < Fa θ 𝔣 z := fun z hz =>
    S.Fa_pos (hmem z hz) (by linarith [hz.1, ht.1])
  have hGpos : ∀ z ∈ Ioo t (θ - φ), 0 < Ga θ 𝔣 z := fun z hz =>
    S.Ga_pos (hmem z hz) (by linarith [hz.2, S.φpos])
  have hFG : MonotoneOn (fun z => Fa θ 𝔣 z / Ga θ 𝔣 z) (Ioo t (θ - φ)) := by
    intro z₁ hz₁ z₂ hz₂ hz
    exact div_le_div₀ (hFpos z₂ hz₂).le (S.Fa_le (hmem z₁ hz₁) (hmem z₂ hz₂) hz) (hGpos z₂ hz₂)
      (S.Ga_le (hmem z₁ hz₁) (hmem z₂ hz₂) hz)
  have key := lemma851 S.h0 (by linarith [S.h1, pi_pos]) ht.1 le_rfl hab H.χθ
    (continuous_qPt S.hs.ne' S.continuous_arm).continuousOn
    (fun z _ => ⟨1, one_pos, hasDerivAt_qPt S.hs.ne' S.continuous_arm z⟩) hFpos hGpos hFG x ⟨e, e'⟩
  rw [clearanceB_eq_inner] at hb hself ⊢
  have hk := le_min (sub_nonneg.1 hself.ge) (sub_nonneg.1 hb)
  linarith

/-- **Theorem 10.6.4 (Validity: wedges avoid the niche boundary)**, for the acute five-phase cap
solving (10.3) (`FiveSofa.RA.Setup`: `0 < θ ≤ π/2`, `0 < φ < ψ < θ/2`, the junction and the
matching). Here `Σ` is `E_D|[0, ψ] ∪ q|[φ, θ − φ] ∪ E_B|[θ − ψ, θ]`, `B_p(t) = (p − q(t)) · u_β(t)`
is `clearanceB` and `(p − q(t)) · u_α(t) = aval t p + 1`.
(a) `F(ψ) < 1`, and the (S2) bounds of Lemma 10.6.1 follow.
(b) Gerver's clearance: `Γ(t) = (q(θ − φ) − q(t)) · u_β(t) = ∫_ψ^t sin(t − x)(1 − F(x)) dx ≥ 0`
on `[ψ, θ − φ]`.
(c) For `t ∈ [0, θ − φ]` and `p` on the D-tail or on `q|[t, θ − φ]`, `B_p(t) ≥ 0`, so `p ∉ W(t)`;
mirror: for `t ∈ [φ, θ]` and `p` on the B-tail or on `q|[φ, t]`, `(p − q(t)) · u_α(t) ≥ 0`.
(d) Every open wedge misses `Σ`. -/
theorem theorem1064 :
    -- (a)
    (Fa θ 𝔣 ψ < 1 ∧
      (∀ t ∈ Icc (θ - ψ) (θ - φ), Ga θ 𝔣 t ≤ 1 ∧ 𝔣 (θ - t) ≤ tan (θ / 2) + sin θ ∧
        0 ≤ 1 - rhoA θ φ ψ lam t) ∧
      (∀ t ∈ Icc φ ψ, Fa θ 𝔣 t ≤ 1 ∧ 𝔣 t ≤ tan (θ / 2) + sin θ)) ∧
    -- (b)
    (∀ t ∈ Icc ψ (θ - φ),
      clearanceB θ 𝔣 t (Q1 θ 𝔣 (θ - φ)) (Q2 θ 𝔣 (θ - φ)) =
        ∫ x in ψ..t, sin (t - x) * (1 - Fa θ 𝔣 x) ∧
      0 ≤ ∫ x in ψ..t, sin (t - x) * (1 - Fa θ 𝔣 x)) ∧
    -- (c)
    (∀ t ∈ Icc 0 (θ - φ),
      (∀ x ∈ Icc 0 ψ, 0 ≤ clearanceB θ 𝔣 t (ED1 θ 𝔣 x) (ED2 θ 𝔣 x) ∧
        ¬ InWedge θ 𝔣 t (ED1 θ 𝔣 x) (ED2 θ 𝔣 x)) ∧
      (∀ x ∈ Icc t (θ - φ), 0 ≤ clearanceB θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x) ∧
        ¬ InWedge θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x))) ∧
    (∀ t ∈ Icc φ θ,
      (∀ x ∈ Icc (θ - ψ) θ, 0 ≤ aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x) + 1 ∧
        ¬ InWedge θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x)) ∧
      (∀ x ∈ Icc φ t, 0 ≤ aval θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x) + 1 ∧
        ¬ InWedge θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x))) ∧
    -- (d)
    (∀ t ∈ Icc 0 θ,
      (∀ x ∈ Icc 0 ψ, ¬ InWedge θ 𝔣 t (ED1 θ 𝔣 x) (ED2 θ 𝔣 x)) ∧
      (∀ x ∈ Icc φ (θ - φ), ¬ InWedge θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x)) ∧
      (∀ x ∈ Icc (θ - ψ) θ, ¬ InWedge θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x))) := by
  have H := hyp1062_of_RA S
  obtain ⟨hsg, hΓ, hΓpos, hi, -⟩ := lemma1062 H
  refine ⟨⟨hsg.1, (lemma1061_cuts S.h0 S.h1 S.φpos S.φψ S.ψθ S.junction).2.2.2.2.2 hsg.1.le⟩,
    fun t ht => ⟨hΓ t ht, ?_⟩, fun t ht => ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun t ht => ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun t ht => ⟨fun x hx => S.not_inWedge_ED hx ht, fun x hx => S.not_inWedge_Q hx ht,
      fun x hx => S.not_inWedge_EB hx ht⟩⟩
  · rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e, intervalIntegral.integral_same]
    rcases eq_or_lt_of_le ht.2 with e' | e'
    · rw [e']; exact H.gamma_chi.ge
    · exact (hΓpos t ⟨e, e'⟩).le
  · have := (hi t ht x hx).1
    exact ⟨this, not_inWedge_of_clearanceB this⟩
  · have := clearanceB_Q_RA S ht hx
    exact ⟨this, not_inWedge_of_clearanceB this⟩
  · have := S.avalEB_ge_all ht hx
    exact ⟨by linarith, not_inWedge_of_aval (by linarith)⟩
  · have := S.avalQ_ge ht hx
    exact ⟨by linarith, not_inWedge_of_aval (by linarith)⟩

end T1064

end AngledSofa.Paper
