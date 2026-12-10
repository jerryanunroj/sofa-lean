import SofaProof.FiveSofa.L1621Bridge
import SofaProof.FiveSofa.L1621ArmY
import SofaProof.FiveSofa.MomentsBridge

/-!
# Step 1 for the reflected arm: the bridge to the `GainDir` direction (proof of Lemma 16.2.1)

Along a direction `v` with `δθ = 1` and `δL = 0`, the total variation of the reflected arm at
fixed length is `yTot = ∂θY + u̇ (Y(1,0) - Y(0,0)) + v̇ (Y(0,1) - Y(0,0))` (θ-units, Lean's
`k = cos θ/sin θ`). Then
* `bridge_VP'`: `V̇ = yTot(L)`,
* `bridge_momI'`: `∫₀^L yTot sin = 0` (the frozen sine moment, `İ = 0`),
* `bridge_momR'`: `∫₀^L yTot cos = ṗ` (the frozen cosine moment, `Ṙ = 0`).
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set Filter Topology Metric AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- The total variation of the reflected arm along a direction with `δθ = 1`, `δL = 0`. -/
def yTot (θ u w du dv x : ℝ) : ℝ :=
  dYθ θ u w x + du * (Yf θ 1 0 x - Yf θ 0 0 x) + dv * (Yf θ 0 1 x - Yf θ 0 0 x)

theorem Yf_eq_Yw (θ u v x : ℝ) : Yf θ u v x = Yw θ u v x + 1 := by
  simp only [Yf, Yw]; ring

/-- The reflected arm is affine in its initial values. -/
theorem Yf_affine {θ : ℝ} (hs : sin θ ≠ 0) (u v x : ℝ) :
    Yf θ u v x = Yf θ 0 0 x + u * (Yf θ 1 0 x - Yf θ 0 0 x) +
      v * (Yf θ 0 1 x - Yf θ 0 0 x) := by
  simp only [Yf_eq_Yw]
  rw [Yw_affine hs u v x, Yw_affine hs 1 0 x, Yw_affine hs 0 1 x]
  ring

theorem VP_eq {p : P} (hs : sin p.1 ≠ 0) : VP p = Yf p.1 (uP p) (vP p) (LP p) := by
  have h := gII_shift hs p.2.1 p.2.2.2 (p.1 - p.2.2.1 - p.2.1)
  rw [show p.2.1 + (p.1 - p.2.2.1 - p.2.1) = p.1 - p.2.2.1 by ring] at h
  simp only [VP, Yf, uP, vP, LP]
  rw [h]

theorem momI_eq {p : P} (hs : sin p.1 ≠ 0) : momI p = MIw p.1 (LP p, uP p, vP p) :=
  congrArg (fun x : E3 => x.2.1) (phiO_eq_sig hs p.2)

theorem momR_eq {p : P} (hs : sin p.1 ≠ 0) : momR p = MRw p.1 (LP p, uP p, vP p) :=
  congrArg (fun x : E3 => x.2.2) (phiO_eq_sig hs p.2)

/-- The link to the arms of `MomentsBridge`. -/
theorem Xa_eq_Xf {θ : ℝ} (hs : sin θ ≠ 0) (φ lam x : ℝ) :
    FiveSofa.Xa θ φ lam x = Xf θ (uOf θ φ lam) x := by
  simp only [FiveSofa.Xa, Xf, fMid_shift hs]

theorem Y₁a_eq_Yf {θ : ℝ} (hs : sin θ ≠ 0) (φ lam x : ℝ) :
    FiveSofa.Y₁a θ φ lam x = Yf θ (uOf θ φ lam) (vOf θ φ lam) x := by
  simp only [FiveSofa.Y₁a, Yf, gII_shift hs]

/-! ### A general bridge -/

theorem l1621_continuousAt_thL {A : ℝ → ℝ → ℝ} {p0 : P}
    (hA : ContinuousAt (fun q : ℝ × ℝ => A q.1 q.2) (p0.1, LP p0)) :
    ContinuousAt (fun p : P => A p.1 (LP p)) p0 := by
  have := ContinuousAt.comp (f := fun p : P => ((p.1, LP p) : ℝ × ℝ)) (x := p0) hA
    (hasFDerivAt_thL p0).continuousAt
  exact this

/-- A function of `(θ, L, u, v)` that is affine in `(u, v)` has, along a direction with
`δθ = 1` and `δL = 0`, the derivative `∂θF + u̇ A + v̇ B`. -/
theorem l1621_bridge_gen {H : P → ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ} {A B : ℝ → ℝ → ℝ}
    {p0 v : P} {d : ℝ} (hW : p0.1 ∈ AngW) (hv1 : v.1 = 1)
    (hvL : v.1 - v.2.2.1 - v.2.1 = 0)
    (hH : ∀ p : P, p.1 ∈ AngW → H p = F p.1 (LP p) (uP p) (vP p))
    (hF : ∀ θ ∈ AngW, ∀ L u w : ℝ,
      F θ L u w = F θ L (uP p0) (vP p0) + (u - uP p0) * A θ L + (w - vP p0) * B θ L)
    (hD : DifferentiableAt ℝ (fun q : ℝ × ℝ => F q.1 q.2 (uP p0) (vP p0)) (p0.1, LP p0))
    (hd : HasDerivAt (fun t => F t (LP p0) (uP p0) (vP p0)) d p0.1)
    (hA : ContinuousAt (fun q : ℝ × ℝ => A q.1 q.2) (p0.1, LP p0))
    (hB : ContinuousAt (fun q : ℝ × ℝ => B q.1 q.2) (p0.1, LP p0)) :
    fderiv ℝ H p0 v =
      d + fderiv ℝ uP p0 v * A p0.1 (LP p0) + fderiv ℝ vP p0 v * B p0.1 (LP p0) := by
  set u₀ := uP p0
  set w₀ := vP p0
  have hev : (fun p : P => F p.1 (LP p) u₀ w₀ + (uP p - u₀) * A p.1 (LP p) +
      (vP p - w₀) * B p.1 (LP p)) =ᶠ[𝓝 p0] H := by
    filter_upwards [isOpen_SP.mem_nhds hW] with p hp
    rw [hH p (SP_W p hp), hF p.1 (SP_W p hp) (LP p) (uP p) (vP p)]
  have h1 := hD.hasFDerivAt.comp p0 (hasFDerivAt_thL p0)
  have hu := (cd_uP.contDiffAt (isOpen_SP.mem_nhds hW)).differentiableAt (by norm_num)
  have hv := (cd_vP.contDiffAt (isOpen_SP.mem_nhds hW)).differentiableAt (by norm_num)
  have h2 := hasFDerivAt_mul_vanish (hu.hasFDerivAt.sub_const u₀) (sub_self _)
    (l1621_continuousAt_thL hA)
  have h3 := hasFDerivAt_mul_vanish (hv.hasFDerivAt.sub_const w₀) (sub_self _)
    (l1621_continuousAt_thL hB)
  have h := ((h1.add h2).add h3).congr_of_eventuallyEq hev.symm
  rw [h.fderiv]
  have ev1 : thLCLM v = ((1, 0) : ℝ × ℝ) := by
    rw [thLCLM_apply, hv1]
    refine Prod.ext rfl ?_
    simp only [LP]
    linarith
  have hd' : fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2 u₀ w₀) (p0.1, LP p0) (1, 0) = d := by
    have := hD.hasFDerivAt.comp_hasDerivAt (x := p0.1) (hasDerivAt_line_fst p0.1 (LP p0))
    exact this.unique hd
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ev1, hd']
  ring

/-! ### The reflected arm -/

/-- **The bridge for `V`**: `V̇ = yTot(L)`. -/
theorem bridge_VP {p0 v : P} (hW : p0.1 ∈ AngW) (hv1 : v.1 = 1)
    (hvL : v.1 - v.2.2.1 - v.2.1 = 0) :
    fderiv ℝ VP p0 v =
      yTot p0.1 (uP p0) (vP p0) (fderiv ℝ uP p0 v) (fderiv ℝ vP p0 v) (LP p0) := by
  have hsW : ∀ θ ∈ AngW, sin θ ≠ 0 := fun θ h => (sin_pos_W h).ne'
  have hAc : ∀ u w : ℝ, ContinuousAt (fun q : ℝ × ℝ => Yf q.1 u w q.2) (p0.1, LP p0) :=
    fun u w => (continuousOn_Yf2 u w).continuousAt (isOpen_AngW2.mem_nhds ⟨hW, trivial⟩)
  rw [l1621_bridge_gen (F := fun θ L u w => Yf θ u w L)
    (A := fun θ L => Yf θ 1 0 L - Yf θ 0 0 L) (B := fun θ L => Yf θ 0 1 L - Yf θ 0 0 L)
    (d := dYθ p0.1 (uP p0) (vP p0) (LP p0)) hW hv1 hvL
    (fun p hp => VP_eq (hsW _ hp))
    (fun θ hθ L u w => by
      rw [Yf_affine (hsW θ hθ) u w L, Yf_affine (hsW θ hθ) (uP p0) (vP p0) L]
      ring)
    (((cdYf (uP p0) (vP p0)).contDiffAt
      (isOpen_AngW2.mem_nhds ⟨hW, trivial⟩)).differentiableAt (by norm_num))
    (hasDerivAt_Yf_θ hW _ _ _) ((hAc 1 0).sub (hAc 0 0)) ((hAc 0 1).sub (hAc 0 0))]
  rfl

/-! ### The moments -/

theorem cd_momentW (u w : ℝ) {T : ℝ → ℝ} (hT : ContDiff ℝ 1 T) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ∫ x in (0 : ℝ)..q.2, Yw q.1 u w x * T x)
      (AngW ×ˢ univ) := by
  have hmap : MapsTo (fun z : (ℝ × ℝ) × ℝ => ((z.1.1, z.2) : ℝ × ℝ))
      ((AngW ×ˢ univ) ×ˢ univ) (AngW ×ˢ univ) := fun z hz => ⟨hz.1.1, trivial⟩
  have hg : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => ((z.1.1, z.2) : ℝ × ℝ)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hY := (cdYf u w).comp hg.contDiffOn hmap
  have hF : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Yw z.1.1 u w z.2 * T z.2)
      ((AngW ×ˢ univ) ×ˢ univ) := by
    refine ((hY.sub (contDiffOn_const (c := (1 : ℝ)))).mul (hT.comp contDiff_snd).contDiffOn).congr ?_
    intro z _
    simp only [Function.comp, Yf_eq_Yw]
    ring
  exact contDiffOn_integral_param isOpen_AngW2 hF contDiffOn_const contDiffOn_snd

theorem cd_MIw2 (u w : ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => MIw q.1 (q.2, u, w)) (AngW ×ˢ univ) :=
  cd_momentW u w contDiff_sin

theorem cd_MRw2 (u w : ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => MRw q.1 (q.2, u, w)) (AngW ×ˢ univ) :=
  (cd_momentW u w contDiff_cos).sub
    ((contDiff_sin.comp contDiff_fst).mul contDiff_const).contDiffOn

/-- Moments of `yTot`, split into the moments of its three pieces. -/
theorem yTot_moment {θ : ℝ} (hθ : θ ∈ AngW) (u w du dv L : ℝ) {T : ℝ → ℝ}
    (hT : Continuous T) :
    (∫ x in (0 : ℝ)..L, yTot θ u w du dv x * T x) =
      (∫ x in (0 : ℝ)..L, dYθ θ u w x * T x) +
        du * ((∫ x in (0 : ℝ)..L, Yw θ 1 0 x * T x) - ∫ x in (0 : ℝ)..L, Yw θ 0 0 x * T x) +
        dv * ((∫ x in (0 : ℝ)..L, Yw θ 0 1 x * T x) - ∫ x in (0 : ℝ)..L, Yw θ 0 0 x * T x) := by
  have ha : IntervalIntegrable (fun x => dYθ θ u w x * T x) MeasureTheory.volume 0 L :=
    ((continuous_dYθ hθ u w).mul hT).intervalIntegrable 0 L
  have h10 : IntervalIntegrable (fun x => Yw θ 1 0 x * T x) MeasureTheory.volume 0 L :=
    ((continuous_Yw θ 1 0).mul hT).intervalIntegrable 0 L
  have h01 : IntervalIntegrable (fun x => Yw θ 0 1 x * T x) MeasureTheory.volume 0 L :=
    ((continuous_Yw θ 0 1).mul hT).intervalIntegrable 0 L
  have h00 : IntervalIntegrable (fun x => Yw θ 0 0 x * T x) MeasureTheory.volume 0 L :=
    ((continuous_Yw θ 0 0).mul hT).intervalIntegrable 0 L
  have e : ∀ x, yTot θ u w du dv x * T x = dYθ θ u w x * T x +
      du * (Yw θ 1 0 x * T x - Yw θ 0 0 x * T x) +
      dv * (Yw θ 0 1 x * T x - Yw θ 0 0 x * T x) := by
    intro x
    simp only [yTot, Yf_eq_Yw]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add (ha.add ((h10.sub h00).const_mul du))
      ((h01.sub h00).const_mul dv),
    intervalIntegral.integral_add ha ((h10.sub h00).const_mul du),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h10 h00, intervalIntegral.integral_sub h01 h00]

/-- **The bridge for the sine moment**: `∫₀^L yTot sin = İ = 0` along `GainDir`. -/
theorem bridge_momI {p0 v : P} (hW : p0.1 ∈ AngW) (hv1 : v.1 = 1)
    (hvL : v.1 - v.2.2.1 - v.2.1 = 0) :
    fderiv ℝ momI p0 v = ∫ x in (0 : ℝ)..LP p0,
      yTot p0.1 (uP p0) (vP p0) (fderiv ℝ uP p0 v) (fderiv ℝ vP p0 v) x * sin x := by
  have hsW : ∀ θ ∈ AngW, sin θ ≠ 0 := fun θ h => (sin_pos_W h).ne'
  have hAc : ∀ u w : ℝ, ContinuousAt (fun q : ℝ × ℝ => MIw q.1 (q.2, u, w)) (p0.1, LP p0) :=
    fun u w => (cd_MIw2 u w).continuousOn.continuousAt
      (isOpen_AngW2.mem_nhds ⟨hW, trivial⟩)
  rw [l1621_bridge_gen (F := fun θ L u w => MIw θ (L, u, w))
    (A := fun θ L => MIw θ (L, 1, 0) - MIw θ (L, 0, 0))
    (B := fun θ L => MIw θ (L, 0, 1) - MIw θ (L, 0, 0))
    (d := ∫ x in (0 : ℝ)..LP p0, dYθ p0.1 (uP p0) (vP p0) x * sin x) hW hv1 hvL
    (fun p hp => momI_eq (hsW _ hp))
    (fun θ hθ L u w => by
      rw [MIw_affine (hsW θ hθ) L u w, MIw_affine (hsW θ hθ) L (uP p0) (vP p0),
        MIw_affine (hsW θ hθ) L 1 0, MIw_affine (hsW θ hθ) L 0 1]
      ring)
    (((cd_MIw2 (uP p0) (vP p0)).contDiffAt
      (isOpen_AngW2.mem_nhds ⟨hW, trivial⟩)).differentiableAt (by norm_num))
    (hasDerivAt_MIw_θ hW (LP p0, uP p0, vP p0)) ((hAc 1 0).sub (hAc 0 0))
    ((hAc 0 1).sub (hAc 0 0)),
    yTot_moment hW _ _ _ _ _ continuous_sin]
  rfl

/-- **The bridge for the cosine moment**: `Ṙ = ∫₀^L yTot cos - ṗ`. -/
theorem bridge_momR {p0 v : P} (hW : p0.1 ∈ AngW) (hv1 : v.1 = 1)
    (hvL : v.1 - v.2.2.1 - v.2.1 = 0) :
    fderiv ℝ momR p0 v = (∫ x in (0 : ℝ)..LP p0,
      yTot p0.1 (uP p0) (vP p0) (fderiv ℝ uP p0 v) (fderiv ℝ vP p0 v) x * cos x) -
        fderiv ℝ pP p0 v := by
  have hsW : ∀ θ ∈ AngW, sin θ ≠ 0 := fun θ h => (sin_pos_W h).ne'
  have hAc : ∀ u w : ℝ, ContinuousAt (fun q : ℝ × ℝ => MRw q.1 (q.2, u, w)) (p0.1, LP p0) :=
    fun u w => (cd_MRw2 u w).continuousOn.continuousAt
      (isOpen_AngW2.mem_nhds ⟨hW, trivial⟩)
  rw [l1621_bridge_gen (F := fun θ L u w => MRw θ (L, u, w))
    (A := fun θ L => MRw θ (L, 1, 0) - MRw θ (L, 0, 0))
    (B := fun θ L => MRw θ (L, 0, 1) - MRw θ (L, 0, 0))
    (d := (∫ x in (0 : ℝ)..LP p0, dYθ p0.1 (uP p0) (vP p0) x * cos x) - cos p0.1 * uP p0)
    hW hv1 hvL
    (fun p hp => momR_eq (hsW _ hp))
    (fun θ hθ L u w => by
      rw [MRw_affine (hsW θ hθ) L u w, MRw_affine (hsW θ hθ) L (uP p0) (vP p0),
        MRw_affine (hsW θ hθ) L 1 0, MRw_affine (hsW θ hθ) L 0 1]
      ring)
    (((cd_MRw2 (uP p0) (vP p0)).contDiffAt
      (isOpen_AngW2.mem_nhds ⟨hW, trivial⟩)).differentiableAt (by norm_num))
    (hasDerivAt_MRw_θ hW (LP p0, uP p0, vP p0)) ((hAc 1 0).sub (hAc 0 0))
    ((hAc 0 1).sub (hAc 0 0)),
    yTot_moment hW _ _ _ _ _ continuous_cos, bridge_pP hW hv1]
  simp only [MRw]
  ring

/-! ### The statements along `GainDir` -/

theorem bridge_VP' {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir θ₀ c₀ v) :
    fderiv ℝ VP (θ₀, c₀) v = yTot θ₀ (uP (θ₀, c₀)) (vP (θ₀, c₀))
      (fderiv ℝ uP (θ₀, c₀) v) (fderiv ℝ vP (θ₀, c₀) v) (LP (θ₀, c₀)) := by
  obtain ⟨hθ, -, -, hv1, hvL, -, -⟩ := hd
  exact bridge_VP (p0 := (θ₀, c₀)) (Ico_sub_W hθ) hv1 hvL

theorem bridge_momI' {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir θ₀ c₀ v) :
    (∫ x in (0 : ℝ)..LP (θ₀, c₀), yTot θ₀ (uP (θ₀, c₀)) (vP (θ₀, c₀))
      (fderiv ℝ uP (θ₀, c₀) v) (fderiv ℝ vP (θ₀, c₀) v) x * sin x) = 0 := by
  obtain ⟨hθ, -, -, hv1, hvL, hI, -⟩ := hd
  rw [← bridge_momI (p0 := (θ₀, c₀)) (Ico_sub_W hθ) hv1 hvL, hI]

theorem bridge_momR' {θ₀ : ℝ} {c₀ : E3} {v : P} (hd : GainDir θ₀ c₀ v) :
    (∫ x in (0 : ℝ)..LP (θ₀, c₀), yTot θ₀ (uP (θ₀, c₀)) (vP (θ₀, c₀))
      (fderiv ℝ uP (θ₀, c₀) v) (fderiv ℝ vP (θ₀, c₀) v) x * cos x) =
        fderiv ℝ pP (θ₀, c₀) v := by
  obtain ⟨hθ, -, -, hv1, hvL, -, hR⟩ := hd
  have := bridge_momR (p0 := (θ₀, c₀)) (Ico_sub_W hθ) hv1 hvL
  rw [hR] at this
  linarith

end AngledSofa.FiveSofa.L1621
