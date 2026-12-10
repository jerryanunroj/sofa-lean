import SofaProof.AcuteMono.ConstDiff
import SofaProof.AcuteMono.CutsZero
import SofaProof.Paper.Ch10Thm1051Bounds
import SofaProof.Paper.Ch13_T1363AnIngr
import SofaProof.ObtuseFive.GSimpleFinal
import SofaProof.ObtuseFive.Assembly
import SofaProof.Assembly

/-!
# Theorem 10.5.1: the solution is real analytic in `θ`

**Theorem 10.5.1 (Existence).** For `φ* < θ ≤ π/2` there is a real-analytic solution `(φ, ψ)` of
(M*) and (P) with `0 < φ < ψ`, tending to `(0, 0)` as `θ ↓ φ*`. It satisfies
`sφ ≤ ψ²/4 (1 − c − 2ψ/3) ≤ (1 − c)³/12`, `sφ < (1 − c)/16`, and `ψ + φ < θ/2` (V1).

The repository proves the existence and uniqueness of the root (`acuteParameters`), the limit
(`AcuteMono.cutsTendToZero`), the bounds (`Acute.thm1051Bounds`) and differentiability of the
branch on the open interval (`AcuteMono.differentiableOn_fivePhaseConstants`). This file proves
the real analyticity, on the whole range `(φ*, π/2]`, of the solution
`θ ↦ fivePhaseConstants θ = (φ, ψ, λ)` (the cuts and the phase-I constant `λ = lamOf θ φ ψ` of
(P)), and collects the printed statement.

## Method

* **Interior points `φ* < θ₀ < π/2`.** The rotated residuals `(N, T)` of Section 10.5 have the
  elementary closed forms `NE`, `TE` (`AcuteMono/ClosedForms.lean`), which are `C^ω`
  (`reg_contDiffAt_Eres`; the `⊤` there is `ω`), and their Jacobian in `(φ, ψ)` is invertible
  at the solution (`jacobian_ne`, Proposition 10.5.2). The analytic implicit function theorem
  (`ContDiffAt.implicitFunction` with `n = ω`) gives an analytic branch, which is the solution by
  the uniqueness of the root (`AcuteParameters.fiveUnique`). This is the argument of
  `AcuteMono.differentiableAt_fivePhaseConstants` with `ω` in place of `C¹`.
* **The endpoint `θ₀ = π/2`.** The closed forms divide by `cos θ`, so we use the Gerver system
  `PhiG = (junction, moment (I), moment (R))` in `(φ, ψ, λ)`, which is real analytic on the strip
  `π/3 < θ < 2π/3` (`T1363An.an_PhiG`), with invertible partial Jacobian at every Gerver root over
  `[π/2, θ₂)` (`ObtuseFive.gerverSimple`, Lemma 16.4.2). The implicit function is analytic in a
  full neighborhood of `π/2`, and on its left half it is the solution, again by uniqueness. So the
  solution extends analytically across `π/2`.

## Main statements

* `theorem1051_analyticAt`: `fivePhaseConstants` is analytic at every `θ ∈ (φ*, π/2)`.
* `theorem1051_local_model`: at every `θ₀ ∈ (φ*, π/2]` there is a function analytic at `θ₀` that
  equals `fivePhaseConstants` on a left neighborhood `(θ₀ − δ, θ₀]` (on a full neighborhood
  if `θ₀ < π/2`).
* `theorem1051_analyticOn`: `AnalyticOn ℝ fivePhaseConstants (Ioc φStar (π/2))`.
* `theorem1051`: **Theorem 10.5.1** as printed: the solution is a root in the open triangle,
  real analytic on `(φ*, π/2]`, tends to `(0, 0)` as `θ ↓ φ*`, and satisfies the bounds and (V1).
-/

noncomputable section

namespace AngledSofa.Paper.T1051A

open Real Set Filter Topology FivePhase AngledSofa.ObtuseFive AngledSofa.AcuteMono
open scoped ContDiff

local notation "E3" => ℝ × ℝ × ℝ

theorem t1051a_omega_ne_zero : (ω : WithTop ℕ∞) ≠ 0 := by decide

/-- The solution at `θ`, for `φ* < θ ≤ π/2`, is a root. -/
theorem t1051a_spec {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    acuteTriple θ (fivePhaseConstants θ) :=
  Classical.epsilon_spec (acuteParameters.fiveUnique θ h₀ h₁).exists

/-! ## Interior points -/

/-- **Local analytic model at an interior point** `φ* < θ₀ < π/2`: an analytic implicit function
of the closed-form residuals `(NE, TE)` coincides with `fivePhaseConstants` near `θ₀`. -/
theorem t1051a_local_open {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    ∃ g : ℝ → E3, AnalyticAt ℝ g θ₀ ∧ fivePhaseConstants =ᶠ[𝓝 θ₀] g := by
  obtain ⟨hu, hN0, hT0, -⟩ := cut_constants acuteParameters h₀ h₁
  set φ₀ := (fivePhaseConstants θ₀).1
  set ψ₀ := (fivePhaseConstants θ₀).2.1
  set u : ℝ × ℝ × ℝ := (θ₀, (φ₀, ψ₀)) with hudef
  have hC : ContDiffAt ℝ ω Eres u := reg_contDiffAt_Eres hu
  have hEs : HasStrictFDerivAt Eres (fderiv ℝ Eres u) u :=
    hC.hasStrictFDerivAt t1051a_omega_ne_zero
  set L := fderiv ℝ Eres u ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) with hL
  have hEp : HasFDerivAt (fun p : ℝ × ℝ => Eres (θ₀, p)) L (φ₀, ψ₀) :=
    hEs.hasFDerivAt.comp (φ₀, ψ₀) (hasFDerivAt_prodMk_right θ₀ (φ₀, ψ₀))
  have hloc : ∀ᶠ p : ℝ × ℝ in 𝓝 (φ₀, ψ₀), ((θ₀, p) : ℝ × ℝ × ℝ) ∈ Reg :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := (φ₀, ψ₀))).preimage_mem_nhds
      (isOpen_Reg.mem_nhds hu)
  obtain ⟨hNF, hTF, hdet⟩ := jacobian_ne hu.1 h₁.le hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2 hT0 hN0
  have hN1 : HasFDerivAt (fun q : ℝ × ℝ => Nres θ₀ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L) (φ₀, ψ₀) := by
    refine hEp.fst.congr_of_eventuallyEq ?_
    filter_upwards [hloc] with p hp
    exact (reg_Nres_eq hp)
  have hT1 : HasFDerivAt (fun q : ℝ × ℝ => Tres θ₀ q.1 q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) (φ₀, ψ₀) := by
    refine hEp.snd.congr_of_eventuallyEq ?_
    filter_upwards [hloc] with p hp
    exact (reg_Tres_eq hp)
  have eN := hNF.unique hN1
  have eT := hTF.unique hT1
  rw [eN, eT] at hdet
  have hinv : L.IsInvertible := isInvertible_of_det (by simpa using hdet)
  -- the analytic implicit function
  obtain ⟨g, hgA, hgE, hg0⟩ : ∃ g : ℝ → ℝ × ℝ, AnalyticAt ℝ g θ₀ ∧
      (∀ᶠ x in 𝓝 θ₀, Eres (x, g x) = Eres u) ∧ g θ₀ = (φ₀, ψ₀) :=
    ⟨_, (hC.contDiffAt_implicitFunction t1051a_omega_ne_zero hinv).analyticAt,
      hC.eventually_apply_implicitFunction t1051a_omega_ne_zero hinv,
      hC.implicitFunction_apply_self t1051a_omega_ne_zero hinv⟩
  have hgc : ContinuousAt (fun θ => ((θ, g θ) : ℝ × ℝ × ℝ)) θ₀ :=
    continuousAt_id.prodMk hgA.continuousAt
  have hgR : ∀ᶠ θ in 𝓝 θ₀, ((θ, g θ) : ℝ × ℝ × ℝ) ∈ Reg := by
    apply hgc.preimage_mem_nhds
    show Reg ∈ 𝓝 (θ₀, g θ₀)
    rw [hg0]
    exact isOpen_Reg.mem_nhds hu
  have hEu : Eres u = 0 := by
    rw [Eres, ← (reg_Nres_eq hu), ← (reg_Tres_eq hu), hN0, hT0]; rfl
  have hφ : ∀ᶠ θ in 𝓝 θ₀, φStar < θ := lt_mem_nhds h₀
  have heq : fivePhaseConstants =ᶠ[𝓝 θ₀]
      fun θ => ((g θ).1, (g θ).2, lamE θ (g θ).1 (g θ).2) := by
    filter_upwards [hgR, hgE, hφ] with θ hR hE hθ
    rw [hEu] at hE
    have hN : Nres θ (g θ).1 (g θ).2 = 0 := by
      rw [(reg_Nres_eq hR)]; exact congrArg Prod.fst hE
    have hT : Tres θ (g θ).1 (g θ).2 = 0 := by
      rw [(reg_Tres_eq hR)]; exact congrArg Prod.snd hE
    have hcs : CutSystem θ (g θ).1 (g θ).2 :=
      (cutSystem_iff hR.1 hR.2.1.le _ _).2 ⟨hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, hN, hT⟩
    have hat : acuteTriple θ ((g θ).1, (g θ).2, lamOf θ (g θ).1 (g θ).2) :=
      (acuteTriple_iff hR.2.1.le _).2 ⟨hcs, rfl⟩
    have := (acuteParameters.fiveUnique θ hθ hR.2.1.le).unique
      (acuteTriple_constants acuteParameters hθ hR.2.1) hat
    rw [this, lamOf_eq (reg_sin_ne hR) (reg_cos_ne hR)]
  refine ⟨_, ?_, heq⟩
  have hlam : AnalyticAt ℝ (fun θ => lamE θ (g θ).1 (g θ).2) θ₀ := by
    have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => lamE q.1 q.2.1 q.2.2) (θ₀, g θ₀) := by
      rw [hg0]; exact (reg_contDiffAt_lamE hu).analyticAt
    have h2 : AnalyticAt ℝ (fun θ => ((θ, g θ) : ℝ × ℝ × ℝ)) θ₀ := analyticAt_id.prod hgA
    have h3 : AnalyticAt ℝ ((fun q : ℝ × ℝ × ℝ => lamE q.1 q.2.1 q.2.2) ∘
        fun θ => ((θ, g θ) : ℝ × ℝ × ℝ)) θ₀ :=
      AnalyticAt.comp (f := fun θ => ((θ, g θ) : ℝ × ℝ × ℝ)) (x := θ₀) h1 h2
    exact h3
  exact (analyticAt_fst.comp hgA).prod ((analyticAt_snd.comp hgA).prod hlam)

/-- **Theorem 10.5.1** (real analyticity at interior points): `fivePhaseConstants` is real
analytic at every `θ ∈ (φ*, π/2)`. -/
theorem theorem1051_analyticAt {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ < π / 2) :
    AnalyticAt ℝ fivePhaseConstants θ := by
  obtain ⟨g, hg, he⟩ := t1051a_local_open h₀ h₁
  exact hg.congr he.symm

/-! ## The endpoint `θ = π/2` -/

/-- A zero of the Gerver system `PhiG` in the open triangle is a Gerver-type root, for every
`0 < θ < π` (the reverse direction of `obtuseTriple_iff_G_icc`, whose proof uses only
`0 < θ < π`). -/
theorem t1051a_root_of_PhiG {θ : ℝ} {c : E3} (hθ0 : 0 < θ) (hπ : θ < π) (hc : (θ, c) ∈ ΩG)
    (h : PhiG (θ, c) = 0) : GerverTypeRoot θ c.1 c.2.1 c.2.2 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hφψ, hψ⟩ := hc
  simp only at hφ hφψ hψ ⊢
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hπ).ne'
  obtain ⟨hJ0, hI, hR⟩ := phiG_eq_zero_iff.mp h
  have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := sub_eq_zero.mp hJ0
  obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hJ
  exact ⟨hφ, hφψ, hψ, hJ, (matching_iff hs (by linarith)
    (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mpr ⟨e1 ▸ hI, e2 ▸ hR⟩⟩

/-- A Gerver-type root is a zero of the Gerver system `PhiG`, for every `0 < θ < π`. -/
theorem t1051a_PhiG_of_root {θ : ℝ} {c : E3} (hθ0 : 0 < θ) (hπ : θ < π)
    (h : GerverTypeRoot θ c.1 c.2.1 c.2.2) : PhiG (θ, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hφψ, hψ, hJ, hM⟩ := h
  simp only at hφ hφψ hψ hJ hM
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hπ).ne'
  have hm := (matching_iff hs (by linarith)
    (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mp hM
  obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hJ
  exact phiG_eq_zero_iff.mpr ⟨sub_eq_zero.mpr hJ, e1 ▸ hm.1, e2 ▸ hm.2⟩

/-- **Local analytic model at `π/2`**: a function analytic at `π/2` (an implicit function of
the Gerver system) that equals `fivePhaseConstants` on a left neighborhood `(π/2 − δ, π/2]`. -/
theorem t1051a_local_end :
    ∃ g : ℝ → E3, AnalyticAt ℝ g (π / 2) ∧
      ∀ᶠ y in 𝓝 (π / 2), y ≤ π / 2 → fivePhaseConstants y = g y := by
  have hpi := pi_pos
  have hφ2 : φStar < π / 2 := φStar_lt_pi_div_two acuteParameters
  set c₀ := fivePhaseConstants (π / 2) with hc₀
  have hroot : GerverTypeRoot (π / 2) c₀.1 c₀.2.1 c₀.2.2 := t1051a_spec hφ2 le_rfl
  have hW : π / 2 ∈ AngW := ⟨by linarith, by linarith⟩
  set u : ℝ × E3 := (π / 2, c₀) with hudef
  have hC : ContDiffAt ℝ ω PhiG u := (T1363An.an_PhiG u hW).contDiffAt
  have hinv : (fderiv ℝ PhiG u ∘L ContinuousLinearMap.inr ℝ ℝ E3).IsInvertible :=
    isInvertible_of_det_ne (gerverSimple (π / 2) ⟨le_rfl, pi_div_two_lt_θ₂'⟩ c₀ hroot)
  obtain ⟨g, hgA, hgE, hg0⟩ : ∃ g : ℝ → E3, AnalyticAt ℝ g (π / 2) ∧
      (∀ᶠ x in 𝓝 (π / 2), PhiG (x, g x) = PhiG u) ∧ g (π / 2) = c₀ :=
    ⟨_, (hC.contDiffAt_implicitFunction t1051a_omega_ne_zero hinv).analyticAt,
      hC.eventually_apply_implicitFunction t1051a_omega_ne_zero hinv,
      hC.implicitFunction_apply_self t1051a_omega_ne_zero hinv⟩
  have hu0 : PhiG u = 0 := t1051a_PhiG_of_root (by linarith) (by linarith) hroot
  have hΩ : u ∈ ΩG := ⟨hroot.1, hroot.2.1, hroot.2.2.1⟩
  have hgc : ContinuousAt (fun θ => ((θ, g θ) : ℝ × E3)) (π / 2) :=
    continuousAt_id.prodMk hgA.continuousAt
  have hgΩ : ∀ᶠ θ in 𝓝 (π / 2), ((θ, g θ) : ℝ × E3) ∈ ΩG := by
    apply hgc.preimage_mem_nhds
    show ΩG ∈ 𝓝 (π / 2, g (π / 2))
    rw [hg0]
    exact isOpen_ΩG.mem_nhds hΩ
  refine ⟨g, hgA, ?_⟩
  filter_upwards [hgΩ, hgE, lt_mem_nhds hφ2] with y hΩy hEy hy hy1
  rw [hu0] at hEy
  have hy0 : 0 < y := (φStar_pos acuteParameters).trans hy
  have hr := t1051a_root_of_PhiG hy0 (by linarith) hΩy hEy
  have hat : acuteTriple y (g y) := hr
  exact (acuteParameters.fiveUnique y hy hy1).unique (t1051a_spec hy hy1) hat

/-- **Theorem 10.5.1** (real analyticity, local form): at every `θ₀ ∈ (φ*, π/2]` there is a
function `g` analytic at `θ₀` with `fivePhaseConstants = g` on a left neighborhood of `θ₀`
(intersected with `(−∞, π/2]`), and on a full neighborhood of `θ₀` if `θ₀ < π/2`. In
particular the solution extends analytically across `π/2`. -/
theorem theorem1051_local_model {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ ≤ π / 2) :
    ∃ g : ℝ → E3, AnalyticAt ℝ g θ₀ ∧
      ∀ᶠ y in 𝓝 θ₀, y ≤ π / 2 → fivePhaseConstants y = g y := by
  rcases eq_or_lt_of_le h₁ with e | e
  · subst e; exact t1051a_local_end
  · obtain ⟨g, hg, he⟩ := t1051a_local_open h₀ e
    exact ⟨g, hg, he.mono fun y hy _ => hy⟩

/-- **Theorem 10.5.1** (real analyticity on the whole range): `fivePhaseConstants` is real
analytic on `(φ*, π/2]` (`AnalyticOn`: at every point it has a power series converging to it on
the range; at interior points it is `AnalyticAt`, `theorem1051_analyticAt`). -/
theorem theorem1051_analyticOn : AnalyticOn ℝ fivePhaseConstants (Ioc φStar (π / 2)) := by
  intro θ₀ hθ
  obtain ⟨g, hg, he⟩ := theorem1051_local_model hθ.1 hθ.2
  have he' : fivePhaseConstants =ᶠ[𝓝[Ioc φStar (π / 2)] θ₀] g := by
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with y h1 h2
    exact h1 h2.2
  exact hg.analyticWithinAt.congr_of_eventuallyEq he' (he.self_of_nhds hθ.2)

/-- **Theorem 10.5.1 (Existence)**, as printed. For `φ* < θ ≤ π/2` the solution
`(φ, ψ, λ) = fivePhaseConstants θ` solves (M*) and (P) (it is a Gerver-type root: the junction (P)
and the matching equation, equivalent to (M*) by Proposition 10.2.4), with `0 < φ < ψ`; it is real
analytic in `θ` on `(φ*, π/2]` (and at every interior point); the cuts tend to `(0, 0)` as
`θ ↓ φ*`; and it satisfies `sφ ≤ ψ²/4 (1 − c − 2ψ/3) ≤ (1 − c)³/12`, `sφ < (1 − c)/16` and
(V1) `ψ + φ < θ/2`. -/
theorem theorem1051 :
    (∀ θ, φStar < θ → θ ≤ π / 2 →
      GerverTypeRoot θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (fivePhaseConstants θ).2.2 ∧
      sin θ * (fivePhaseConstants θ).1 ≤
        (fivePhaseConstants θ).2.1 ^ 2 / 4 * (1 - cos θ - 2 * (fivePhaseConstants θ).2.1 / 3) ∧
      (fivePhaseConstants θ).2.1 ^ 2 / 4 * (1 - cos θ - 2 * (fivePhaseConstants θ).2.1 / 3) ≤
        (1 - cos θ) ^ 3 / 12 ∧
      sin θ * (fivePhaseConstants θ).1 < (1 - cos θ) / 16 ∧
      (fivePhaseConstants θ).2.1 + (fivePhaseConstants θ).1 < θ / 2) ∧
    AnalyticOn ℝ fivePhaseConstants (Ioc φStar (π / 2)) ∧
    (∀ θ ∈ Ioo φStar (π / 2), AnalyticAt ℝ fivePhaseConstants θ) ∧
    Tendsto (fun θ => ((fivePhaseConstants θ).1, (fivePhaseConstants θ).2.1)) (𝓝[>] φStar)
      (𝓝 (0, 0)) := by
  refine ⟨fun θ h₀ h₁ => ?_, theorem1051_analyticOn, fun θ h => theorem1051_analyticAt h.1 h.2,
    cutsTendToZero⟩
  obtain ⟨φ, ψ, lam, hr, b1, b2, b3, b4⟩ := Acute.thm1051Bounds θ h₀ h₁
  have hat : acuteTriple θ (φ, ψ, lam) := hr
  have he := (acuteParameters.fiveUnique θ h₀ h₁).unique (t1051a_spec h₀ h₁) hat
  rw [he]
  exact ⟨hr, b1, b2, b3, b4⟩

end AngledSofa.Paper.T1051A
