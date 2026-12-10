import SofaProof.AcuteMono.CornerDeriv
import SofaProof.AcuteMono.ULip
import SofaProof.AcuteMono.GreenAssembly
import SofaProof.AcuteMono.GreenPiece

/-!
# Common data for the Green formulas of the pieces

Near `θ₀ ∈ (φ*, π/2)` there is a ball `s` on which the arm, its reflection, the integrands
`h₁`, `h₂` of the outer corner, `τ(θ) = tan (θ/2)` and `1 / sin θ` are uniformly Lipschitz and
bounded families over `t ∈ [-1, θ₀ + 1]` (`family_ctx`); hence so is the outer corner
(`ulip_Y1`, `ulip_Y2`).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa
open scoped NNReal Interval

/-- The time interval on which the families are controlled. -/
abbrev KK (θ₀ : ℝ) : Set ℝ := Icc (-1) (θ₀ + 1)

theorem ulip_ofFun_ball {g : ℝ → ℝ} {θ₀ ε : ℝ} {C : ℝ≥0} {n : Set ℝ} (K : Set ℝ)
    (hL : LipschitzOnWith C g n) (hn : Metric.ball θ₀ ε ⊆ n) (hε : 0 < ε) :
    ULip (Metric.ball θ₀ ε) K fun θ _ => g θ :=
  ULip.of_lip_ball (M₀ := |g θ₀|) (fun _ _ => hL.mono hn) (fun _ _ => le_rfl) hε

section

variable (pa : AcuteParameters)
include pa

theorem family_ctx {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    ∃ ε > 0, Metric.ball θ₀ ε ⊆ Ioo φStar (π / 2) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) hY1 ∧ ULip (Metric.ball θ₀ ε) (KK θ₀) hY2 ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => tan (θ / 2)) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => (sin θ)⁻¹) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ x => arm5 θ x) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ x => arm5 θ (θ - x)) := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs0, hc0, hc20⟩ := trig_ne S.h0 S.h1
  have htan : ContDiffAt ℝ 1 (fun θ => tan (θ / 2)) θ₀ := by
    have : ContDiffAt ℝ 1 tan (θ₀ / 2) := (contDiffAt_tan.2 hc20).of_le le_top
    exact this.comp θ₀ (f := fun θ : ℝ => θ / 2) (by fun_prop)
  have hinv : ContDiffAt ℝ 1 (fun θ => (sin θ)⁻¹) θ₀ := by
    have : ContDiffAt ℝ 1 sin θ₀ := contDiff_sin.contDiffAt
    exact this.inv hs0
  obtain ⟨Ct, nt, hnt, hLt⟩ := htan.exists_lipschitzOnWith
  obtain ⟨Ci, ni, hni, hLi⟩ := hinv.exists_lipschitzOnWith
  obtain ⟨C, ε₁, hε₁, hb₁, hL⟩ := lipschitz_hY pa h₀ h₁ (K := KK θ₀) isCompact_Icc
  obtain ⟨C', ε₂, hε₂, hb₂, hL'⟩ := lipschitz_arm5 pa h₀ h₁ (K := KK θ₀) isCompact_Icc
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hnt hni)
    (inter_mem (Metric.ball_mem_nhds θ₀ hε₁) (Metric.ball_mem_nhds θ₀ hε₂)))
  have hs1 : Metric.ball θ₀ ε ⊆ Metric.ball θ₀ ε₁ := fun θ hθ => (hεs hθ).2.1
  have hs2 : Metric.ball θ₀ ε ⊆ Metric.ball θ₀ ε₂ := fun θ hθ => (hεs hθ).2.2
  have hf0 : Continuous (arm5 θ₀) := S.continuous_arm
  have hbd : ∀ k : ℝ → ℝ, Continuous k → ∃ M, ∀ x ∈ KK θ₀, |k x| ≤ M := fun k hk => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := θ₀ + 1)).exists_bound_of_continuousOn
      hk.continuousOn
    exact ⟨M, fun x hx => by simpa using hM x hx⟩
  have hc1 : Continuous (hY1 θ₀) := by unfold hY1; fun_prop
  have hc2 : Continuous (hY2 θ₀) := by unfold hY2; fun_prop
  obtain ⟨M1, hM1⟩ := hbd _ hc1
  obtain ⟨M2, hM2⟩ := hbd _ hc2
  obtain ⟨M3, hM3⟩ := hbd _ hf0
  obtain ⟨M4, hM4⟩ := hbd (fun x => arm5 θ₀ (θ₀ - x)) (by fun_prop)
  refine ⟨ε, hε, hs1.trans hb₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ULip.of_lip_ball (fun x hx => (hL x hx).1.mono hs1) hM1 hε
  · exact ULip.of_lip_ball (fun x hx => (hL x hx).2.mono hs1) hM2 hε
  · exact ulip_ofFun_ball _ hLt (fun θ hθ => (hεs hθ).1.1) hε
  · exact ulip_ofFun_ball _ hLi (fun θ hθ => (hεs hθ).1.2) hε
  · exact ULip.of_lip_ball (fun x hx => (hL' x hx).1.mono hs2) hM3 hε
  · exact ULip.of_lip_ball (fun x hx => (hL' x hx).2.mono hs2) hM4 hε

theorem continuous_hY {θ : ℝ} (hθ : θ ∈ Ioo φStar (π / 2)) :
    Continuous (hY1 θ) ∧ Continuous (hY2 θ) := by
  have hf := continuous_arm5 pa hθ.1 hθ.2
  exact ⟨by unfold hY1; fun_prop, by unfold hY2; fun_prop⟩

/-- The outer corner is a uniformly Lipschitz family. -/
theorem ulip_Y {θ₀ ε : ℝ} (hs : Metric.ball θ₀ ε ⊆ Ioo φStar (π / 2))
    (h1 : ULip (Metric.ball θ₀ ε) (KK θ₀) hY1) (h2 : ULip (Metric.ball θ₀ ε) (KK θ₀) hY2)
    (ht : ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => tan (θ / 2)))
    (hi : ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => (sin θ)⁻¹)) (hθ₀ : 0 ≤ θ₀) :
    ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ t => Y1 θ (arm5 θ) t) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ t => Y2 θ (arm5 θ) t) := by
  have h0 : (0 : ℝ) ∈ KK θ₀ := ⟨by norm_num, by linarith⟩
  have p1 := h1.primitive (fun θ hθ => (continuous_hY pa (hs hθ)).1) h0
  have p2 := h2.primitive (fun θ hθ => (continuous_hY pa (hs hθ)).2) h0
  constructor
  · exact (ht.sub (p1.mul hi)).congr fun θ _ t _ => by
      rw [Y1_arm5_eq]; ring
  · exact ((ULip.const 1).add (p2.mul hi)).congr fun θ _ t _ => by
      rw [Y2_arm5_eq]; ring

end

/-- `τ'(θ) sin θ = τ(θ)`. -/
theorem tau_deriv_mul_sin {θ : ℝ} (hc : cos (θ / 2) ≠ 0) :
    1 / cos (θ / 2) ^ 2 / 2 * sin θ = tan (θ / 2) := by
  have : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  rw [this, tan_eq_sin_div_cos]
  field_simp

end AngledSofa.AcuteMono
