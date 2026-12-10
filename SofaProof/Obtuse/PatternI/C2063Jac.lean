import SofaProof.Obtuse.PatternI.C2063Defs

/-!
# Theorem 20.6.3: the area element of the radial layer

The proof of Theorem 20.6.3 measures the layer between `K` and `K(d)` along the rays from a fixed
`o ∈ int K` ("Fix `o ∈ int K`. [...] Consequently the polar area element of the added or removed
layer, divided by `|d − 1|`, tends to `w(n) dH¹(p)`"). We parametrize the boundary by arc length,
`x ↦ γ(x)`, and a point of the plane by `Ψ(x, s) = o + (1 + s)(γ(x) − o)`. Where `γ` has the unit
tangent `γ'(x) = v_φ`, the Jacobian of `Ψ` is `(1 + s) |(γ(x) − o) · u_φ|`.

## Main statements

* `J2063.volume_image_le`: `|Ψ(S)| ≤ ∫_S (1 + s) |(γ(x) − o) · u_{φ(x)}|`.
* `J2063.volume_image_eq`: equality when `Ψ` is injective on `S`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace J2063

/-- `Ψ(x, s) = o + (1 + s)(γ(x) − o)`. -/
def Psi (γ : ℝ → ℝ²) (o : ℝ²) (p : ℝ × ℝ) : ℝ² := o + (1 + p.2) • (γ p.1 - o)

/-- `Ψ` in coordinates. -/
def PsiC (γ : ℝ → ℝ²) (o : ℝ²) (p : ℝ × ℝ) : ℝ × ℝ :=
  (o 0 + (1 + p.2) * (γ p.1 0 - o 0), o 1 + (1 + p.2) * (γ p.1 1 - o 1))

/-- The coordinate equivalence `ℝ² ≃ ℝ × ℝ`. -/
def Ecoord : ℝ² ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem Ecoord_apply (z : ℝ²) : Ecoord z = (z 0, z 1) := rfl

theorem measurePreserving_Ecoord : MeasurePreserving Ecoord volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)

theorem PsiC_eq (γ : ℝ → ℝ²) (o : ℝ²) : PsiC γ o = Ecoord ∘ Psi γ o := by
  funext p
  simp [PsiC, Psi, Ecoord_apply]

theorem volume_eq_coord (A : Set ℝ²) : volume A = volume (Ecoord '' A) := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact (measurePreserving_Ecoord.symm _).measure_preimage_equiv A |>.symm

/-- The derivative of `Ψ` in coordinates. -/
def dPsi (w c : ℝ²) (s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![(1 + s) * w 0, c 0; (1 + s) * w 1, c 1]).toContinuousLinearMap

theorem det_dPsi (w c : ℝ²) (s : ℝ) :
    (dPsi w c s).det = (1 + s) * (w 0 * c 1 - w 1 * c 0) := by
  unfold dPsi
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem hasFDerivAt_PsiC {γ : ℝ → ℝ²} {o w : ℝ²} {p : ℝ × ℝ} (hd : HasDerivAt γ w p.1) :
    HasFDerivAt (PsiC γ o) (dPsi w (γ p.1 - o) p.2) p := by
  have hc : ∀ i : Fin 2, HasDerivAt (fun x => γ x i) (w i) p.1 := fun i =>
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt p.1 hd
  have hi : ∀ i : Fin 2, HasFDerivAt (fun q : ℝ × ℝ => o i + (1 + q.2) * (γ q.1 i - o i))
      ((γ p.1 i - o i) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        ((1 + p.2) * w i) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    intro i
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => 1 + q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_add 1
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => γ q.1 i - o i)
        (w i • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have := (hc i).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
      exact this.sub_const _
    have h4 := (h1.mul h2).const_add (o i)
    refine h4.congr_fderiv ?_
    ext q <;> simp [smul_eq_mul] <;> ring
  unfold dPsi
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h5 := (hi 0).prodMk (hi 1)
  refine h5.congr_fderiv ?_
  ext q <;> simp [smul_eq_mul] <;> ring

theorem abs_det_eq {φ : ℝ} (c : ℝ²) (s : ℝ) (hs : -1 < s) :
    |(dPsi (v φ) c s).det| = (1 + s) * |⟪c, u φ⟫| := by
  rw [det_dPsi, abs_mul, abs_of_pos (by linarith)]
  congr 1
  rw [inner_eq]
  simp only [v_coord_zero, v_coord_one, u_coord_zero, u_coord_one]
  rw [show -sin φ * c 1 - cos φ * c 0 = -(c 0 * cos φ + c 1 * sin φ) by ring, abs_neg]

variable {γ : ℝ → ℝ²} {o : ℝ²} {φ : ℝ → ℝ} {S : Set (ℝ × ℝ)}

theorem image_PsiC (S : Set (ℝ × ℝ)) : PsiC γ o '' S = Ecoord '' (Psi γ o '' S) := by
  rw [PsiC_eq, image_comp]

/-- **The area of a radial region**: `|Ψ(S)| ≤ ∫_S (1 + s) |(γ(x) − o) · u_{φ(x)}|`. -/
theorem volume_image_le (hS : MeasurableSet S)
    (hd : ∀ p ∈ S, HasDerivAt γ (v (φ p.1)) p.1) (hs : ∀ p ∈ S, -1 < p.2) :
    volume (Psi γ o '' S) ≤
      ∫⁻ p in S, ENNReal.ofReal ((1 + p.2) * |⟪γ p.1 - o, u (φ p.1)⟫|) := by
  rw [volume_eq_coord, ← image_PsiC]
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hS
    (fun p hp => (hasFDerivAt_PsiC (hd p hp)).hasFDerivWithinAt)).trans (le_of_eq ?_)
  refine setLIntegral_congr_fun hS fun p hp => ?_
  rw [abs_det_eq _ _ (hs p hp)]

/-- **The area of a radial region**, with equality when `Ψ` is injective on `S`. -/
theorem volume_image_eq (hS : MeasurableSet S)
    (hd : ∀ p ∈ S, HasDerivAt γ (v (φ p.1)) p.1) (hs : ∀ p ∈ S, -1 < p.2)
    (hinj : InjOn (Psi γ o) S) :
    volume (Psi γ o '' S) =
      ∫⁻ p in S, ENNReal.ofReal ((1 + p.2) * |⟪γ p.1 - o, u (φ p.1)⟫|) := by
  rw [volume_eq_coord, ← image_PsiC]
  have hinj' : InjOn (PsiC γ o) S := by
    rw [PsiC_eq]; exact Ecoord.injective.comp_injOn hinj
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS
    (fun p hp => (hasFDerivAt_PsiC (hd p hp)).hasFDerivWithinAt) hinj']
  refine setLIntegral_congr_fun hS fun p hp => ?_
  rw [abs_det_eq _ _ (hs p hp)]

end J2063

end AngledSofa.Obtuse.PatternI.C2076
