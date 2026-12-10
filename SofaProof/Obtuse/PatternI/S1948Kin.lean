import SofaProof.Obtuse.PatternI.S1959Lem1954
import SofaProof.Obtuse.PatternI.C2076ArmsMain
import SofaProof.Acute.Conc96Core

/-!
# Theorem 19.4.8: kinematics of the corner and the wall functions

For a regular cap (Section 19.1) the support function has no atoms at the normals `α(t)`,
`β(t)` for `0 < t < θ`. This file records the consequences used in the proof of
Theorem 19.4.8.

* `edgeLength_al_eq_zero`, `edgeLength_be_eq_zero`: no atoms at `α(t)` for `0 ≤ t < θ` and at
  `β(t)` for `0 < t ≤ θ`.
* `hasDerivAt_innerC_reg`: (19.5), `q' = G v_α + F v_β` on `(0, θ)`.
* `hasDerivAt_wallAz_reg`, `hasDerivAt_wallBz_reg`: (19.7) as two-sided derivatives,
  `A_z' = sF + (z − q) · v_α` and `B_z' = (z − q) · v_β − sG`.
* The points of the wall lines: `wallAz_fanA`, `wallBz_fanA`, and so on. On the `α`-line,
  `z = q + μ v_α` has `B_z = sμ` (19.10). On the `β`-line, `z = q + λ v_β` has `A_z = −sλ`.
* `fanA θ K`, `fanB θ K`: the parametrizations `Φ(t, μ) = q(t) + μ v_α(t)` of (19.10) and
  its mirror `Ψ(t, λ) = q(t) + λ v_β(t)`, as maps of the plane (the first coordinate is the
  time).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²} {z : ℝ²} {t : ℝ}

/-! ## No atoms -/

theorem al_mem_J_sdiff {t : ℝ} (ht0 : 0 ≤ t) (ht : t < θ) : al θ t ∈ Jθ θ \ {π / 2} := by
  refine ⟨⟨by simp only [al]; linarith, by simp only [al]; linarith⟩, ?_⟩
  simp only [mem_singleton_iff, al]; intro h; linarith

theorem be_mem_J_sdiff {t : ℝ} (ht0 : 0 < t) (ht : t ≤ θ) : be t ∈ Jθ θ \ {π / 2} := by
  refine ⟨⟨by simp only [be]; linarith, by simp only [be]; linarith⟩, ?_⟩
  simp only [mem_singleton_iff, be]; intro h; linarith

theorem edgeLength_eq_zero_of_mem (hK : IsRegularCapI θ K) {ψ : ℝ} (hψ : ψ ∈ Jθ θ \ {π / 2}) :
    edgeLength K ψ = 0 := by
  have hKc := hK.isCap.isCompact
  have hne := hK.isCap.nonempty
  have h1 : (sigmaK K).restrict (Jθ θ \ {π / 2}) {ψ} = 0 := hK.ac Real.volume_singleton
  rw [Measure.restrict_apply (measurableSet_singleton ψ), singleton_inter_of_mem hψ,
    sigmaK_singleton hKc hne, ENNReal.ofReal_eq_zero] at h1
  exact le_antisymm h1 (edgeLength_nonneg hKc hne ψ)

theorem edgeLength_al_eq_zero (hK : IsRegularCapI θ K) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < θ) :
    edgeLength K (al θ t) = 0 :=
  edgeLength_eq_zero_of_mem hK (al_mem_J_sdiff ht0 ht)

theorem edgeLength_be_eq_zero (hK : IsRegularCapI θ K) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ θ) :
    edgeLength K (be t) = 0 :=
  edgeLength_eq_zero_of_mem hK (be_mem_J_sdiff ht0 ht)

/-! ## The derivative of the corner (19.5) -/

/-- **(19.5)**: for a regular cap, `q' = G v_α + F v_β` on `(0, θ)`. -/
theorem hasDerivAt_innerC_reg (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    HasDerivAt (innerC θ K) (armG θ K t • v (al θ t) + armF θ K t • v (be t)) t := by
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have hc := one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  have hKc := hK.isCap.isCompact
  have hne := hK.isCap.nonempty
  have h0a := edgeLength_al_eq_zero hK ht.1.le ht.2
  have h0b := edgeLength_be_eq_zero hK ht.1 ht.2.le
  have hex : t ∉ Conc96.excSet θ K := by
    simp only [Conc96.excSet, mem_union, mem_ofPred_eq, not_or, not_not]
    exact ⟨h0a, h0b⟩
  refine (Conc96.hasDerivAt_innerC hs hKc hne hex).congr_deriv ?_
  have hmin : edgeMin K (al θ t) = edgeMax K (al θ t) := by
    rw [edgeLength, sub_eq_zero] at h0a; exact h0a.symm
  have hG : armG θ K t = armGp θ K t / sin θ - (1 + cos θ)⁻¹ := by
    rw [armG, Acute.armGp_eq, innerC, inner_sub_left, wθ, inner_smul_left, inner_add_left,
      inner_u_al_v_be, inner_u_v]
    simp only [RCLike.conj_to_real]
    field_simp
    ring
  have hF : armF θ K t = armFp θ K t / sin θ - (1 + cos θ)⁻¹ := by
    rw [armF, Acute.armFp_eq, innerC, inner_sub_left, wθ, inner_smul_left, inner_add_left,
      inner_u_v, inner_u_be_v_al, hmin]
    simp only [RCLike.conj_to_real]
    field_simp
    ring
  rw [Conc96.innerD, hG, hF]
  simp only [sub_smul, smul_add, div_eq_mul_inv, mul_comm _ (sin θ)⁻¹, mul_smul]
  abel

/-- `q · u_α` of the derivative: `q' · u_α = −sF`. -/
theorem inner_deriv_u_al (θ t F G : ℝ) :
    ⟪G • v (al θ t) + F • v (be t), u (al θ t)⟫ = -(sin θ * F) := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_v_u, inner_v_be_u_al]
  simp only [RCLike.conj_to_real]; ring

/-- `q · u_β` of the derivative: `q' · u_β = sG`. -/
theorem inner_deriv_u_be (θ t F G : ℝ) :
    ⟪G • v (al θ t) + F • v (be t), u (be t)⟫ = sin θ * G := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_v_al_u_be, inner_v_u]
  simp only [RCLike.conj_to_real]; ring

theorem hasDerivAt_u_al (θ t : ℝ) : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
  (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)

theorem hasDerivAt_u_be (t : ℝ) : HasDerivAt (fun s => u (be s)) (v (be t)) t :=
  (hasDerivAt_u (be t)).comp_add_const t (π / 2)

theorem hasDerivAt_v_al (θ t : ℝ) : HasDerivAt (fun s => v (al θ s)) (-u (al θ t)) t :=
  (hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)

theorem hasDerivAt_v_be (t : ℝ) : HasDerivAt (fun s => v (be s)) (-u (be t)) t :=
  (hasDerivAt_v (be t)).comp_add_const t (π / 2)

/-- **(19.7)**: `A_z' = sF + (z − q) · v_α` on `(0, θ)`. -/
theorem hasDerivAt_wallAz_reg (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    (z : ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    HasDerivAt (fun s => wallAz θ K z s)
      (sin θ * armF θ K t + ⟪z - innerC θ K t, v (al θ t)⟫) t := by
  have hq := hasDerivAt_innerC_reg hθ1 hθπ hK ht
  have h := ((hasDerivAt_const t z).sub hq).inner ℝ (hasDerivAt_u_al θ t)
  unfold wallAz
  refine h.congr_deriv ?_
  rw [zero_sub, inner_neg_left, inner_deriv_u_al]
  simp only [Pi.sub_apply]
  ring

/-- **(19.7)**: `B_z' = (z − q) · v_β − sG` on `(0, θ)`. -/
theorem hasDerivAt_wallBz_reg (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    (z : ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    HasDerivAt (fun s => wallBz θ K z s)
      (⟪z - innerC θ K t, v (be t)⟫ - sin θ * armG θ K t) t := by
  have hq := hasDerivAt_innerC_reg hθ1 hθπ hK ht
  have h := ((hasDerivAt_const t z).sub hq).inner ℝ (hasDerivAt_u_be t)
  unfold wallBz
  refine h.congr_deriv ?_
  rw [zero_sub, inner_neg_left, inner_deriv_u_be]
  simp only [Pi.sub_apply]
  ring

/-! ## The two fans -/

/-- `Φ(t, μ) = q(t) + μ v_α(t)` (19.10), with `(t, μ)` the coordinates of a point of the
plane. -/
def fanA (θ : ℝ) (K : Set ℝ²) (p : ℝ²) : ℝ² := innerC θ K (p 0) + p 1 • v (al θ (p 0))

/-- `Ψ(t, λ) = q(t) + λ v_β(t)`, the mirror of (19.10). -/
def fanB (θ : ℝ) (K : Set ℝ²) (p : ℝ²) : ℝ² := innerC θ K (p 0) + p 1 • v (be (p 0))

@[simp] theorem fanA_mk (t μ : ℝ) :
    fanA θ K !₂[t, μ] = innerC θ K t + μ • v (al θ t) := by simp [fanA]

@[simp] theorem fanB_mk (t μ : ℝ) :
    fanB θ K !₂[t, μ] = innerC θ K t + μ • v (be t) := by simp [fanB]

theorem wallAz_add_v_al (θ : ℝ) (K : Set ℝ²) (t μ : ℝ) :
    wallAz θ K (innerC θ K t + μ • v (al θ t)) t = 0 := by
  simp [wallAz, inner_smul_left, inner_v_u]

theorem wallBz_add_v_al (θ : ℝ) (K : Set ℝ²) (t μ : ℝ) :
    wallBz θ K (innerC θ K t + μ • v (al θ t)) t = sin θ * μ := by
  simp [wallBz, inner_smul_left, inner_v_al_u_be]; ring

theorem wallBz_add_v_be (θ : ℝ) (K : Set ℝ²) (t μ : ℝ) :
    wallBz θ K (innerC θ K t + μ • v (be t)) t = 0 := by
  simp [wallBz, inner_smul_left, inner_v_u]

theorem wallAz_add_v_be (θ : ℝ) (K : Set ℝ²) (t μ : ℝ) :
    wallAz θ K (innerC θ K t + μ • v (be t)) t = -(sin θ * μ) := by
  simp [wallAz, inner_smul_left, inner_v_be_u_al]; ring

theorem inner_add_v_al_sub (θ : ℝ) (K : Set ℝ²) (t μ : ℝ) :
    ⟪innerC θ K t + μ • v (al θ t) - innerC θ K t, v (al θ t)⟫ = μ := by
  simp [inner_smul_left, norm_v]

theorem inner_add_v_be_sub (θ : ℝ) (K : Set ℝ²) (t μ : ℝ) :
    ⟪innerC θ K t + μ • v (be t) - innerC θ K t, v (be t)⟫ = μ := by
  simp [inner_smul_left, norm_v]

/-- A point of the `α`-line at time `t` is `q(t) + μ v_α(t)` with `μ = (z − q) · v_α`. -/
theorem eq_add_v_al_of_wallAz (hz : wallAz θ K z t = 0) :
    z = innerC θ K t + ⟪z - innerC θ K t, v (al θ t)⟫ • v (al θ t) := by
  have h := decomp_u_v (al θ t) (z - innerC θ K t)
  unfold wallAz at hz
  rw [hz, zero_smul, zero_add] at h
  rw [← h]; abel

/-- A point of the `β`-line at time `t` is `q(t) + λ v_β(t)` with `λ = (z − q) · v_β`. -/
theorem eq_add_v_be_of_wallBz (hz : wallBz θ K z t = 0) :
    z = innerC θ K t + ⟪z - innerC θ K t, v (be t)⟫ • v (be t) := by
  have h := decomp_u_v (be t) (z - innerC θ K t)
  unfold wallBz at hz
  rw [hz, zero_smul, zero_add] at h
  rw [← h]; abel

theorem add_v_al_one (θ : ℝ) (q : ℝ²) (t μ : ℝ) :
    (q + μ • v (al θ t)) 1 = q 1 + μ * sin (θ - t) := by
  rw [v_al]; simp

theorem add_v_be_one (q : ℝ²) (t μ : ℝ) : (q + μ • v (be t)) 1 = q 1 - μ * sin t := by
  rw [v_be]; simp; ring

theorem add_v_al_zero (θ : ℝ) (q : ℝ²) (t μ : ℝ) :
    (q + μ • v (al θ t)) 0 = q 0 - μ * cos (θ - t) := by
  rw [v_al]; simp; ring

theorem add_v_be_zero (q : ℝ²) (t μ : ℝ) : (q + μ • v (be t)) 0 = q 0 - μ * cos t := by
  rw [v_be]; simp; ring

/-! ## Continuity -/

theorem continuous_innerC_of (hK : IsCapI θ K) : Continuous (innerC θ K) :=
  Conc96.continuous_innerC hK.isCompact hK.nonempty θ

theorem continuous_cornerH_of (hK : IsCapI θ K) : Continuous (cornerH θ K) := by
  have h := continuous_innerC_of hK
  exact ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp h

theorem continuousOn_armF_reg (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    ContinuousOn (armF θ K) (Icc 0 θ) :=
  (C2076.kin195 θ hθ1 hθπ K hK).1

theorem continuousOn_armG_reg (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    ContinuousOn (armG θ K) (Icc 0 θ) :=
  (C2076.kin195 θ hθ1 hθπ K hK).2.1

end AngledSofa.Obtuse.PatternI
