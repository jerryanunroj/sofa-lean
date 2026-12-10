import SofaProof.Acute.Conc96Core
import SofaProof.Acute.Arms

/-!
# Lemma 9.1.2 (Minkowski combinations act affinely)

**Lemma 9.1.2.** Under Minkowski combinations `K_λ = (1 − λ) A + λ B`, the following vary
affinely: the support function `h_K`, the face endpoints `v^±_K(φ)` at each fixed normal, and
the measure `σ_K`. For caps the same holds for `a = h_K ∘ α`, `b = h_K ∘ β`, the outer corner
`y_K`, the inner corner `q_K`, the contacts `c^±_α = v^±_K(α(t))`, `c^±_β = v^±_K(β(t))`, and
the arms `f^±`, `g^±`.

Here `mix l A B = (1 − l) • A + l • B` (sofa-formal's `Sofa.mix`). The statement holds for all
compact nonempty `A, B`, not only for caps, and for every `θ`. The pieces for `h_K`, `v^±_K`
and `σ_K` are sofa-formal's `Sofa.supportFn_mix`, `Sofa.vtxP_mix`, `Sofa.vtxM_mix` and
`Sofa.sigmaK_mix`. Those for `y_K`, `q_K`, `f⁺` and `g⁺` are `Acute.Conc96.outerC_mix`,
`innerC_mix`, `armFp_mix` and `armGp_mix`. The arms `f⁻`, `g⁻` are added here.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ : ℝ} {A B : Set ℝ²}

section Mix

variable (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty)
  {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
include hA hAne hB hBne hl0 hl1

/-- `f⁻(t) = (y(t) − c⁻_α(t)) · v_α` is affine along Minkowski segments. -/
theorem lemma912_armFm (t : ℝ) :
    Acute.armFm θ (mix l A B) t = (1 - l) * Acute.armFm θ A t + l * Acute.armFm θ B t := by
  simp only [Acute.armFm, Acute.Conc96.outerC_mix hA hAne hB hBne hl0 hl1,
    vtxM_mix hA hAne hB hBne hl0 hl1, inner_sub_left, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- `g⁻(t) = (c⁻_β(t) − y(t)) · v_β` is affine along Minkowski segments. -/
theorem lemma912_armGm (t : ℝ) :
    Acute.armGm θ (mix l A B) t = (1 - l) * Acute.armGm θ A t + l * Acute.armGm θ B t := by
  simp only [Acute.armGm, Acute.Conc96.outerC_mix hA hAne hB hBne hl0 hl1,
    vtxM_mix hA hAne hB hBne hl0 hl1, inner_sub_left, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- **Lemma 9.1.2.** For compact nonempty `A, B` and `0 ≤ λ ≤ 1`, with `K_λ = mix λ A B`:
`h_K`, `v^±_K(φ)` and `σ_K` are affine in `λ`, and so are `a`, `b`, `y_K`, `q_K`, the
contacts `c^±_α`, `c^±_β` and the arms `f^±`, `g^±`. -/
theorem lemma912 :
    (∀ φ, supportFn (mix l A B) φ = (1 - l) * supportFn A φ + l * supportFn B φ) ∧
    (∀ φ, vtxP (mix l A B) φ = (1 - l) • vtxP A φ + l • vtxP B φ) ∧
    (∀ φ, vtxM (mix l A B) φ = (1 - l) • vtxM A φ + l • vtxM B φ) ∧
    sigmaK (mix l A B) = ENNReal.ofReal (1 - l) • sigmaK A + ENNReal.ofReal l • sigmaK B ∧
    (∀ t, supportFn (mix l A B) (Acute.al θ t) =
      (1 - l) * supportFn A (Acute.al θ t) + l * supportFn B (Acute.al θ t)) ∧
    (∀ t, supportFn (mix l A B) (Acute.be t) =
      (1 - l) * supportFn A (Acute.be t) + l * supportFn B (Acute.be t)) ∧
    (∀ t, Acute.outerC θ (mix l A B) t =
      (1 - l) • Acute.outerC θ A t + l • Acute.outerC θ B t) ∧
    (∀ t, Acute.innerC θ (mix l A B) t =
      (1 - l) • Acute.innerC θ A t + l • Acute.innerC θ B t) ∧
    (∀ t, vtxP (mix l A B) (Acute.al θ t) =
      (1 - l) • vtxP A (Acute.al θ t) + l • vtxP B (Acute.al θ t)) ∧
    (∀ t, vtxM (mix l A B) (Acute.al θ t) =
      (1 - l) • vtxM A (Acute.al θ t) + l • vtxM B (Acute.al θ t)) ∧
    (∀ t, vtxP (mix l A B) (Acute.be t) =
      (1 - l) • vtxP A (Acute.be t) + l • vtxP B (Acute.be t)) ∧
    (∀ t, vtxM (mix l A B) (Acute.be t) =
      (1 - l) • vtxM A (Acute.be t) + l • vtxM B (Acute.be t)) ∧
    (∀ t, Acute.armFp θ (mix l A B) t = (1 - l) * Acute.armFp θ A t + l * Acute.armFp θ B t) ∧
    (∀ t, Acute.armFm θ (mix l A B) t = (1 - l) * Acute.armFm θ A t + l * Acute.armFm θ B t) ∧
    (∀ t, Acute.armGp θ (mix l A B) t = (1 - l) * Acute.armGp θ A t + l * Acute.armGp θ B t) ∧
    (∀ t, Acute.armGm θ (mix l A B) t =
      (1 - l) * Acute.armGm θ A t + l * Acute.armGm θ B t) :=
  ⟨supportFn_mix hA hAne hB hBne hl0 hl1, vtxP_mix hA hAne hB hBne hl0 hl1,
    vtxM_mix hA hAne hB hBne hl0 hl1, sigmaK_mix hA hAne hB hBne hl0 hl1,
    fun _ => supportFn_mix hA hAne hB hBne hl0 hl1 _,
    fun _ => supportFn_mix hA hAne hB hBne hl0 hl1 _,
    Acute.Conc96.outerC_mix hA hAne hB hBne hl0 hl1,
    Acute.Conc96.innerC_mix hA hAne hB hBne hl0 hl1,
    fun _ => vtxP_mix hA hAne hB hBne hl0 hl1 _, fun _ => vtxM_mix hA hAne hB hBne hl0 hl1 _,
    fun _ => vtxP_mix hA hAne hB hBne hl0 hl1 _, fun _ => vtxM_mix hA hAne hB hBne hl0 hl1 _,
    Acute.Conc96.armFp_mix hA hAne hB hBne hl0 hl1, lemma912_armFm hA hAne hB hBne hl0 hl1,
    Acute.Conc96.armGp_mix hA hAne hB hBne hl0 hl1, lemma912_armGm hA hAne hB hBne hl0 hl1⟩

end Mix

end AngledSofa.Paper
