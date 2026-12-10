import SofaProof.Paper.Ch10_P1031G
import SofaProof.Paper.Ch10_P1022

/-!
# Lemma 10.6.1: monotonicity of the arm length

**Lemma 10.6.1 (Monotonicity of the arm length).** For every five-phase cap, `f` is strictly
increasing on `[0, θ]`. In particular `f, g ≥ 1/s ≥ τ`, strictly above `τ` in the open interval,
giving (S1). If `F(ψ) ≤ 1` then `G ≤ 1` on phase IV, giving (S2).

## Formalization

Chapter 10 works at `0 < θ ≤ π/2`. A five-phase cap with cuts `0 < φ < ψ < θ/2` has the arm
`f = fivePhaseArm θ φ ψ lam` of Proposition 10.2.2 (phases I, II–III, IV, V), with
`g(t) = f(θ − t)`,
`F = (f − τ)/s` (`FiveSofa.Fa`) and `G = (g − τ)/s` (`FiveSofa.Ga`). The constant `lam` is fixed by
the continuity of the arm at `θ − φ` (the junction `f_IV(θ − φ) = g_I(φ)`). The matching equation
(10.3) is *not* assumed: as printed, the lemma holds for every five-phase cap, matched or not.

* `Paper.lemma1061`: the lemma under `FiveSofa.RA.Setup.NoMatch θ φ ψ lam` (`0 < θ ≤ π/2`, the cuts,
  continuity, and the arm bounds `τ ≤ f(φ)`, `τ ≤ g(φ)`; the paper's proof also starts from the sign
  of the two arms at the first junction).
* `Paper.lemma1061_cuts`: the same with only `0 < θ ≤ π/2`, the cuts `0 < φ < ψ < θ/2` and the
  continuity of the arm; the arm bounds are then automatic (`FivePhase.tan_half_lt_of_junction`,
  through `FiveSofa.RA.Setup.NoMatch.of_junction`).

The conclusions, in order: `f` strictly increasing on `[0, θ]`; `f(t), g(t) ≥ 1/s` on `[0, θ]`;
`1/s ≥ τ`; `f, g > τ` on `(0, θ)`; (S1): `ρ_α, ρ_β ≥ 0` (`ρ_β(t) = ρ_α(θ − t)`); and (S2): if
`F(ψ) ≤ 1`, then `G ≤ 1` on phase IV `[θ − ψ, θ − φ]` (equivalently `g ≤ τ + s`, so
`1 − ρ_α ≥ 0` there), and by symmetry `F ≤ 1` on phase II `[φ, ψ]`.

* `Paper.lemma1061_fiveArms`: the lemma as printed, "for every five-phase cap": for any arms
  `(f, g)` with `Paper.FiveArms θ φ ψ f g` (Definition 10.2.1 through the arm equations (10.1),
  no symmetry assumed). By Proposition 10.2.2 (`Paper.prop1022`) such a cap has
  `g(t) = f(θ − t)` and `f = fivePhaseArm θ φ ψ λ` on `[0, θ]` with the continuity equation, so the
  previous form applies. The conclusions are stated for `f` and `g` themselves.

The strict monotonicity is `FiveSofa.RA.Setup.NoMatch.strictMonoOn_arm`
(`Paper/Ch10_P1031G.lean`), which needs neither `θ < π/2` nor the matching equation.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set FivePhase FiveSofa

/-- **Lemma 10.6.1** (Monotonicity of the arm length), for a five-phase cap with prescribed cuts
(no matching equation). -/
theorem lemma1061 {θ φ ψ lam : ℝ} (S : RA.Setup.NoMatch θ φ ψ lam) :
    StrictMonoOn (fivePhaseArm θ φ ψ lam) (Icc 0 θ) ∧
    (∀ t ∈ Icc 0 θ, 1 / sin θ ≤ fivePhaseArm θ φ ψ lam t ∧
      1 / sin θ ≤ fivePhaseArm θ φ ψ lam (θ - t)) ∧
    tan (θ / 2) ≤ 1 / sin θ ∧
    (∀ t ∈ Ioo 0 θ, tan (θ / 2) < fivePhaseArm θ φ ψ lam t ∧
      tan (θ / 2) < fivePhaseArm θ φ ψ lam (θ - t)) ∧
    (∀ t ∈ Icc 0 θ, 0 ≤ rhoA θ φ ψ lam t ∧ 0 ≤ rhoA θ φ ψ lam (θ - t)) ∧
    (Fa θ (fivePhaseArm θ φ ψ lam) ψ ≤ 1 →
      (∀ t ∈ Icc (θ - ψ) (θ - φ), Ga θ (fivePhaseArm θ φ ψ lam) t ≤ 1 ∧
        fivePhaseArm θ φ ψ lam (θ - t) ≤ tan (θ / 2) + sin θ ∧
        0 ≤ 1 - rhoA θ φ ψ lam t) ∧
      (∀ t ∈ Icc φ ψ, Fa θ (fivePhaseArm θ φ ψ lam) t ≤ 1 ∧
        fivePhaseArm θ φ ψ lam t ≤ tan (θ / 2) + sin θ)) := by
  have hs := S.hs
  have hmono := S.strictMonoOn_arm
  have hθ : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, S.h0.le⟩
  have hge : ∀ t ∈ Icc 0 θ, 1 / sin θ ≤ fivePhaseArm θ φ ψ lam t := fun t ht => by
    have := hmono.monotoneOn hθ ht ht.1
    rwa [S.arm_zero] at this
  -- `F ≤ F(ψ)` on `[φ, ψ]`
  have hFle : ∀ t ∈ Icc φ ψ, Fa θ (fivePhaseArm θ φ ψ lam) t ≤ Fa θ (fivePhaseArm θ φ ψ lam) ψ :=
    fun t ht => by
      have h1 : t ∈ Icc 0 θ := ⟨by linarith [ht.1, S.φpos], by linarith [ht.2, S.ψθ, S.h0]⟩
      have h2 : ψ ∈ Icc 0 θ := ⟨by linarith [S.φpos, S.φψ], by linarith [S.ψθ, S.h0]⟩
      have := hmono.monotoneOn h1 h2 ht.2
      exact div_le_div_of_nonneg_right (by linarith) hs.le
  refine ⟨hmono, fun t ht => ⟨hge t ht, hge (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
    S.tau_le_inv, fun t ht => ⟨S.tau_lt_arm (Ioo_subset_Icc_self ht) ht.1,
      S.tau_lt_arm_sub (Ioo_subset_Icc_self ht) ht.2⟩,
    fun t ht => ⟨S.rhoA_nonneg ht, S.rhoA_nonneg ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
    fun hψ => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · have hG : Ga θ (fivePhaseArm θ φ ψ lam) t ≤ 1 := by
      rw [Ga_eq]
      exact (hFle (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans hψ
    refine ⟨hG, ?_, ?_⟩
    · rw [Ga, div_le_one hs] at hG; linarith
    · have hlt : θ - ψ < t ∨ θ - ψ = t := (lt_or_eq_of_le ht.1)
      unfold rhoA
      rcases hlt with h | h
      · rw [if_neg (by linarith [S.φ_lt_θψ]), if_neg (not_le.mpr h), if_pos ht.2]; linarith
      · rw [if_neg (by linarith [S.φ_lt_θψ]), if_pos h.ge]; linarith
  · have hF := (hFle t ht).trans hψ
    refine ⟨hF, ?_⟩
    rw [Fa, div_le_one hs] at hF; linarith

/-- **Lemma 10.6.1** for every cut pair `0 < φ < ψ < θ/2` at `0 < θ ≤ π/2`, with the constant `lam`
fixed by the continuity of the arm at `θ − φ`; no matching equation and no arm bound is assumed. -/
theorem lemma1061_cuts {θ φ ψ lam : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) :
    StrictMonoOn (fivePhaseArm θ φ ψ lam) (Icc 0 θ) ∧
    (∀ t ∈ Icc 0 θ, 1 / sin θ ≤ fivePhaseArm θ φ ψ lam t ∧
      1 / sin θ ≤ fivePhaseArm θ φ ψ lam (θ - t)) ∧
    tan (θ / 2) ≤ 1 / sin θ ∧
    (∀ t ∈ Ioo 0 θ, tan (θ / 2) < fivePhaseArm θ φ ψ lam t ∧
      tan (θ / 2) < fivePhaseArm θ φ ψ lam (θ - t)) ∧
    (∀ t ∈ Icc 0 θ, 0 ≤ rhoA θ φ ψ lam t ∧ 0 ≤ rhoA θ φ ψ lam (θ - t)) ∧
    (Fa θ (fivePhaseArm θ φ ψ lam) ψ ≤ 1 →
      (∀ t ∈ Icc (θ - ψ) (θ - φ), Ga θ (fivePhaseArm θ φ ψ lam) t ≤ 1 ∧
        fivePhaseArm θ φ ψ lam (θ - t) ≤ tan (θ / 2) + sin θ ∧
        0 ≤ 1 - rhoA θ φ ψ lam t) ∧
      (∀ t ∈ Icc φ ψ, Fa θ (fivePhaseArm θ φ ψ lam) t ≤ 1 ∧
        fivePhaseArm θ φ ψ lam t ≤ tan (θ / 2) + sin θ)) :=
  lemma1061 (RA.Setup.NoMatch.of_junction hθ0 hθ1 hφ hφψ hψ hJ)

/-- **Lemma 10.6.1** for every cut pair, with `lam = FivePhase.lamOf θ φ ψ`, the unique constant
making the arm continuous (`FivePhase.junction_iff`). -/
theorem lemma1061_lamOf {θ φ ψ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    StrictMonoOn (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) (Icc 0 θ) :=
  (lemma1061_cuts hθ0 hθ1 hφ hφψ hψ
    ((junction_iff hθ0 hθ1 hφ hφψ hψ).2 rfl)).1

/-- **Lemma 10.6.1** (Monotonicity of the arm length), as printed: for every five-phase cap
(`FiveArms θ φ ψ f g`, `0 < θ ≤ π/2`, `0 < φ < ψ < θ/2`), `f` is strictly increasing on `[0, θ]`
(and `g` strictly decreasing); `f, g ≥ 1/s ≥ τ`, strictly above `τ` in the open interval, so the
densities of the phase table are nonnegative (S1); and if `F(ψ) ≤ 1` then `G ≤ 1` (that is,
`g ≤ τ + s`, so `1 − ρ_α ≥ 0`) on phase IV, and `F ≤ 1` on phase II (S2). Here `λ = lam1 θ g`
is the phase-I constant and `rhoA θ φ ψ λ` is `ρ_α` of the table (`ρ_β(t) = ρ_α(θ − t)`). -/
theorem lemma1061_fiveArms {θ φ ψ : ℝ} {f g : ℝ → ℝ} (A : FiveArms θ φ ψ f g) :
    StrictMonoOn f (Icc 0 θ) ∧ StrictAntiOn g (Icc 0 θ) ∧
    (∀ t ∈ Icc 0 θ, 1 / sin θ ≤ f t ∧ 1 / sin θ ≤ g t) ∧
    tan (θ / 2) ≤ 1 / sin θ ∧
    (∀ t ∈ Ioo 0 θ, tan (θ / 2) < f t ∧ tan (θ / 2) < g t) ∧
    (∀ t ∈ Icc 0 θ, 0 ≤ rhoA θ φ ψ (lam1 θ g) t ∧ 0 ≤ rhoA θ φ ψ (lam1 θ g) (θ - t)) ∧
    ((f ψ - tan (θ / 2)) / sin θ ≤ 1 →
      (∀ t ∈ Icc (θ - ψ) (θ - φ), (g t - tan (θ / 2)) / sin θ ≤ 1 ∧
        g t ≤ tan (θ / 2) + sin θ ∧ 0 ≤ 1 - rhoA θ φ ψ (lam1 θ g) t) ∧
      (∀ t ∈ Icc φ ψ, (f t - tan (θ / 2)) / sin θ ≤ 1 ∧ f t ≤ tan (θ / 2) + sin θ)) := by
  have hE := A.eq_arm
  have hsym := A.symm
  obtain ⟨hmono, hge, hτ, hlt, hρ, hS2⟩ :=
    lemma1061_cuts A.h0 A.h1 A.hφ A.hφψ A.hψ A.junction
  set F := fivePhaseArm θ φ ψ (lam1 θ g)
  have mem : ∀ {t : ℝ}, t ∈ Icc 0 θ → θ - t ∈ Icc 0 θ := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg : ∀ t ∈ Icc 0 θ, g t = F (θ - t) := fun t ht => (hsym t ht).trans (hE _ (mem ht))
  have hψ : ψ ∈ Icc 0 θ := ⟨by linarith [A.hφ, A.hφψ], by linarith [A.hψ, A.h0]⟩
  have hfmono : StrictMonoOn f (Icc 0 θ) := hmono.congr fun t ht => (hE t ht).symm
  refine ⟨hfmono, fun x hx y hy hxy => ?_, fun t ht => ?_, hτ, fun t ht => ?_, hρ,
    fun hF => ?_⟩
  · rw [hsym x hx, hsym y hy]
    exact hfmono (mem hy) (mem hx) (by linarith)
  · rw [hE t ht, hg t ht]; exact hge t ht
  · have ht' := Ioo_subset_Icc_self ht
    rw [hE t ht', hg t ht']; exact hlt t ht
  · rw [hE ψ hψ] at hF
    obtain ⟨h1, h2⟩ := hS2 hF
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have ht' : t ∈ Icc 0 θ := ⟨by linarith [ht.1, A.hψ, A.h0], by linarith [ht.2, A.hφ]⟩
      obtain ⟨a, b, c⟩ := h1 t ht
      rw [hg t ht']
      exact ⟨a, b, c⟩
    · have ht' : t ∈ Icc 0 θ := ⟨by linarith [ht.1, A.hφ], by linarith [ht.2, A.hψ, A.h0]⟩
      rw [hE t ht']
      exact h2 t ht

end AngledSofa.Paper
