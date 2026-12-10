import SofaProof.ObtuseFive.PivotIface3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# First variation of the obtuse junction at the interface (Section 16.4.3)

At an interface point `p₀` (`θ₀ ∈ AngW`, `ψ₀ = θ₀/2`, `Δ(p₀) = 0`) the obtuse junction has
first variation `dJ_O = sin θ₀ · dΔ` (`hasFDerivAt_JOf`). The proof writes
`J_O = X · sin θ · C₀ + S₁ · Q` with `X = Δ + G₂`, `G₂ = g_II(ψ) - g_II(θ - ψ)`. Both `X` and
`S₁` vanish at `p₀`, `dG₂ = 2 g_II'(θ₀/2) dξ` and `dS₁ = dξ` with `ξ = ψ - θ/2`, and
`2 sin θ₀ g_II'(θ₀/2) + Q(p₀) = 0` by the ODE of `g_II`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- The `θ`-coordinate, as a continuous linear map. -/
def pr1 : P →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

/-- The `ψ`-coordinate, as a continuous linear map. -/
def pr3 : P →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

/-- The differential of `ξ = ψ - θ/2`. -/
def dXi : P →L[ℝ] ℝ := pr3 - (1 / 2 : ℝ) • pr1

theorem dXi_apply (δ : P) : dXi δ = δ.2.2.1 - δ.1 / 2 := by
  simp only [dXi, pr1, pr3, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

theorem hasFDerivAt_xi (p0 : P) : HasFDerivAt (fun p : P => p.2.2.1 - p.1 / 2) dXi p0 := by
  have e : (fun p : P => p.2.2.1 - p.1 / 2) = ⇑dXi := funext fun p => (dXi_apply p).symm
  rw [e]; exact dXi.hasFDerivAt

/-- `g_II` as a function of `(p, t)`. -/
def Fg (q : P × ℝ) : ℝ := gII q.1.1 q.1.2.1 q.1.2.2.2 q.2

/-- The `t`-derivative of `g_II` at `ψ₀`. -/
def gdI (p0 : P) : ℝ :=
  -(cos p0.1 / sin p0.1) * gII p0.1 p0.2.1 p0.2.2.2 p0.2.2.1 +
    (1 / 2 - tan (p0.1 / 2) / (2 * sin p0.1) - fMid p0.1 p0.2.1 p0.2.2.2 p0.2.2.1 / (2 * sin p0.1))

/-- The two embeddings `p ↦ (p, ψ)` and `p ↦ (p, θ - ψ)`. -/
def emb1 : P →L[ℝ] P × ℝ := (ContinuousLinearMap.id ℝ P).prod pr3
def emb2 : P →L[ℝ] P × ℝ := (ContinuousLinearMap.id ℝ P).prod (pr1 - pr3)

section At

variable {p0 : P}

theorem hasFDerivAt_G2 (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2) :
    HasFDerivAt (fun p : P => gII p.1 p.2.1 p.2.2.2 p.2.2.1 - gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1))
      ((2 * gdI p0) • dXi) p0 := by
  have h1 := cd_lift (Z := P) (S := SP) (cdP1 (T := SP))
  have hFc : ContDiffOn ℝ 1 Fg (SP ×ˢ univ) :=
    cd_gII isOpen_SPx h1 SPx_W (cd_lift cdP2) (cd_lift cdP4) contDiffOn_snd
  have hFd : DifferentiableAt ℝ Fg (p0, p0.2.2.1) :=
    (hFc.contDiffAt (isOpen_SPx.mem_nhds
      (show ((p0, p0.2.2.1) : P × ℝ) ∈ SP ×ˢ univ from ⟨hW, mem_univ _⟩))).differentiableAt (by norm_num)
  have hF := hFd.hasFDerivAt
  set F' := fderiv ℝ Fg (p0, p0.2.2.1)
  have ht : F' ((0 : P), (1 : ℝ)) = gdI p0 := by
    have hγ : HasDerivAt (fun r : ℝ => ((p0, r) : P × ℝ)) ((0 : P), (1 : ℝ)) p0.2.2.1 :=
      (hasDerivAt_const _ p0).prodMk (hasDerivAt_id _)
    have k1 := hF.comp_hasDerivAt (x := p0.2.2.1) hγ
    have k1' : HasDerivAt (gII p0.1 p0.2.1 p0.2.2.2) (F' ((0 : P), (1 : ℝ))) p0.2.2.1 := k1
    rw [k1'.unique (hasDerivAt_gII p0.1 p0.2.1 p0.2.2.2 p0.2.2.1)]
    rfl
  have hF1 : HasFDerivAt Fg F' (emb1 p0) := hF
  have e2 : emb2 p0 = (p0, p0.2.2.1) := by
    refine Prod.ext rfl ?_
    simp only [emb2, pr1, pr3, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    linarith
  have hF2 : HasFDerivAt Fg F' (emb2 p0) := by rw [e2]; exact hF
  have k := (hF1.comp p0 emb1.hasFDerivAt).sub (hF2.comp p0 emb2.hasFDerivAt)
  have hL : (2 * gdI p0) • dXi = F'.comp emb1 - F'.comp emb2 := by
    refine ContinuousLinearMap.ext fun δ => ?_
    have hd : emb1 δ - emb2 δ = (2 * dXi δ) • ((0 : P), (1 : ℝ)) := by
      rw [dXi_apply]
      refine Prod.ext ?_ ?_
      · simp [emb1, emb2]
      · simp only [emb1, emb2, pr1, pr3, ContinuousLinearMap.prod_apply,
          sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.snd_sub, Prod.smul_snd,
          smul_eq_mul]
        ring
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
    rw [← map_sub, hd, map_smul, ht, smul_eq_mul]
    ring
  rw [hL]
  exact k

/-- The bracket `Q` of the obtuse junction. -/
def Qf (p : P) : ℝ :=
  (cos p.1 + 1 / 2) * (fMid p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1) + gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1)) +
    tan (p.1 / 2) - sin p.1

theorem contDiffOn_Qf : ContDiffOn ℝ 1 Qf SP := by
  unfold Qf
  exact ((((cd_cos cdP1).add contDiffOn_const).mul
    ((cd_fMid isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)).add
      (cd_gII isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)))).add
    (cd_tan_half cdP1 SP_W)).sub (cd_sin cdP1)

/-- `S₁ θ ξ = ξ · sinc(√(-κ) ξ)` in the window. -/
theorem S₁_eq_sinc {θ : ℝ} (h : θ ∈ AngW) (ξ : ℝ) :
    S₁ θ ξ = ξ * sinc (sqrt (-kappa3Sq θ) * ξ) := by
  have hk : 0 < sqrt (-kappa3Sq θ) := Real.sqrt_pos.mpr (by linarith [kappa_neg_W h])
  rw [S₁_W h]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [sinc_of_ne_zero (mul_ne_zero hk.ne' hξ)]
    field_simp

theorem hasFDerivAt_S₁Q (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2) :
    HasFDerivAt (fun p : P => S₁ p.1 (p.2.2.1 - p.1 / 2) * Qf p) (Qf p0 • dXi) p0 := by
  have hξ0 : p0.2.2.1 - p0.1 / 2 = 0 := by rw [hψ]; ring
  have hc : ContinuousAt (fun p : P => sinc (sqrt (-kappa3Sq p.1) * (p.2.2.1 - p.1 / 2)) * Qf p)
      p0 :=
    (continuous_sinc.continuousAt.comp (contAt_of_SP ((cd_kappa cdP1 SP_W).mul
      (cdP3.sub (cdP1.div_const 2))) hW)).mul (contAt_of_SP contDiffOn_Qf hW)
  have k := hasFDerivAt_mul_vanish (hasFDerivAt_xi p0) hξ0 hc
  simp only [hξ0, mul_zero, sinc_zero, one_mul] at k
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_SP.mem_nhds hW] with p hp
  rw [S₁_eq_sinc (SP_W p hp), mul_assoc]

theorem hasFDerivAt_JOf (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2) (h0 : DeltaI p0 = 0) :
    HasFDerivAt JOf (sin p0.1 • fderiv ℝ DeltaI p0) p0 := by
  have hξ0 : p0.2.2.1 - p0.1 / 2 = 0 := by rw [hψ]; ring
  have eθ : p0.1 - p0.2.2.1 = p0.2.2.1 := by rw [hψ]; ring
  have hD := (diffAt_of_SP contDiffOn_DeltaI hW).hasFDerivAt
  have hX := hD.add (hasFDerivAt_G2 hW hψ)
  have hX0 : DeltaI p0 + (gII p0.1 p0.2.1 p0.2.2.2 p0.2.2.1 -
      gII p0.1 p0.2.1 p0.2.2.2 (p0.1 - p0.2.2.1)) = 0 := by
    rw [h0, eθ, sub_self, add_zero]
  have hc : ContinuousAt (fun p : P => sin p.1 * C₀ p.1 (p.2.2.1 - p.1 / 2)) p0 :=
    contAt_of_SP ((cd_sin cdP1).mul (cd_C₀ cdP1 SP_W (cdP3.sub (cdP1.div_const 2)))) hW
  have k1 := hasFDerivAt_mul_vanish hX hX0 hc
  have k := k1.add (hasFDerivAt_S₁Q hW hψ)
  have e : JOf = fun p : P =>
      (DeltaI p + (gII p.1 p.2.1 p.2.2.2 p.2.2.1 - gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1))) *
        (sin p.1 * C₀ p.1 (p.2.2.1 - p.1 / 2)) + S₁ p.1 (p.2.2.1 - p.1 / 2) * Qf p := by
    funext p; simp only [JOf, DeltaI, Qf]; ring
  have hs := (sin_pos_W hW).ne'
  have hm : fMid p0.1 p0.2.1 p0.2.2.2 p0.2.2.1 = gII p0.1 p0.2.1 p0.2.2.2 p0.2.2.1 := by
    have := h0; simp only [DeltaI, eθ] at this; linarith
  have hQ : 2 * sin p0.1 * gdI p0 + Qf p0 = 0 := by
    simp only [gdI, Qf, eθ, hm]
    field_simp
    ring
  have hL : (sin p0.1 * C₀ p0.1 (p0.2.2.1 - p0.1 / 2)) • (fderiv ℝ DeltaI p0 + (2 * gdI p0) • dXi) +
      Qf p0 • dXi = sin p0.1 • fderiv ℝ DeltaI p0 := by
    refine ContinuousLinearMap.ext fun δ => ?_
    simp only [hξ0, C₀_zero, mul_one, add_apply, smul_apply, smul_eq_mul]
    linear_combination (dXi δ) * hQ
  rw [e, ← hL]
  exact k

end At

end AngledSofa.ObtuseFive
