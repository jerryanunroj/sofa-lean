import SofaProof.Paper.Ch10_D1021Cap
import SofaProof.Paper.Ch10_T1064
import SofaProof.Acute.Thm1041Value

/-!
# Five-phase caps in the spec frame: Proposition 10.5.2 and Theorem 10.6.4 for caps

For a five-phase cap `K` (Definition 10.2.1, `Paper.IsFivePhaseCap`, `Ch10_D1021Cap.lean`) we
identify the cap's own frame with the spec frame of `FiveSofa` (`Y1`, `Q1`, `EB1`, `InWedge`, …)
of its arm `f = fivePhaseArm θ φ ψ (lamOf θ φ ψ)` (Proposition 10.2.2):

* `IsFivePhaseCap.outerC_eq`: `y_K(t) = y(t) + T` on `[0, θ]` with the horizontal vector
  `T = (fiveShift θ K, 0)`, `fiveShift θ K = y_K(0)₁ − τ`. Both corners have right derivative
  `(g v_α + f v_β)/s` (Lemma 7.1.1, `lem711_right_outerC`, and the definition of `outerCorner`),
  and `y_K(0)₂ = h_K(π/2) = 1`.
* Hence `q_K = q + T` (`innerC_eq`), `c_α^K = c_α + T`, `c_β^K = c_β + T`, `E_B^K = E_B + T`,
  `E_D^K = E_D + T` (`contactA_eq`, …, `tailD_eq`), `W_K(t) = W(t) + T` (`mem_wedgeS`), and
  `K = fiveCap θ φ ψ (lamOf θ φ ψ) + T` (`eq_image_fiveCap`, through the representation
  `K = ⋂_{φ ∈ N} H_K(φ)` of a θ-cap).
* `matching_iff`: the cap's matching equation (10.3) `q_K(φ) = E_B^K(θ − ψ)` is the spec-frame one.

## Main statements

* `prop1052_cap_translate`: every five-phase cap with parameters `(φ, ψ)` is a horizontal
  translate of `fiveCap θ φ ψ (lamOf θ φ ψ)`; there is at most one with `y(0) = (0, 1)`.
* `prop1052_cap_matching`: for `φ* < θ ≤ π/2`, a five-phase cap solves (10.3) iff its constants
  are `fivePhaseConstants θ`.
* `theorem1064_cap`: Theorem 10.6.4 for a five-phase cap solving (10.3), with the wedges
  `W_K(t) = Acute.wedgeS θ K t` and the curves `q_K`, `E_B^K`, `E_D^K` of the cap itself.

Existence of a five-phase cap for arbitrary cuts (part of Proposition 10.5.2) is proved only at the
arm level (`prop1052_fiveCap`). At the solution of the matching equation the cap
`fiveCap θ φ ψ λ` is a five-phase cap solving (10.3) (`exists_fivePhaseCap_matching`,
`Ch10_D1021Ex.lean`), so the hypotheses of `theorem1064_cap` are satisfiable.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology FivePhase FiveSofa
open scoped RealInnerProductSpace

/-- The tail curve `E_B = c_α − u_α` of a cap (Definition 10.2.3). -/
def fiveTailB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² := fiveContactA θ K t - u (Acute.al θ t)

/-- The tail curve `E_D = c_β − u_β` of a cap (Definition 10.2.3). -/
def fiveTailD (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² := fiveContactB θ K t - u (Acute.be t)

/-- The horizontal offset of a five-phase cap from the spec frame: `y_K(0)₁ − τ`. -/
def fiveShift (θ : ℝ) (K : Set ℝ²) : ℝ := Acute.outerC θ K 0 0 - tan (θ / 2)

/-- `c_α = y − f v_α` (Section 10.1), for every compact nonempty `K` and `t`. -/
theorem fiveContactA_eq {θ : ℝ} {K : Set ℝ²} (hs : sin θ ≠ 0) (t : ℝ) :
    fiveContactA θ K t = Acute.outerC θ K t - fiveArmF θ K t • v (Acute.al θ t) := by
  refine eq_of_inner_u_v_eq (t := Acute.al θ t) ?_ ?_
  · rw [inner_sub_left, real_inner_smul_left, inner_v_u, mul_zero, sub_zero,
      Acute.inner_outerC_u_al hs]
    unfold fiveContactA; split_ifs
    · exact inner_vtxP_u K _
    · exact inner_vtxM_u K _
  · rw [inner_sub_left, real_inner_smul_left, fiveArmF, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_v]
    ring

/-- `c_β = y + g v_β` (Section 10.1). -/
theorem fiveContactB_eq {θ : ℝ} {K : Set ℝ²} (hs : sin θ ≠ 0) (t : ℝ) :
    fiveContactB θ K t = Acute.outerC θ K t + fiveArmG θ K t • v (Acute.be t) := by
  refine eq_of_inner_u_v_eq (t := Acute.be t) ?_ ?_
  · rw [inner_add_left, real_inner_smul_left, inner_v_u, mul_zero, add_zero,
      Acute.inner_outerC_u_be hs]
    unfold fiveContactB; split_ifs
    · exact inner_vtxP_u K _
    · exact inner_vtxM_u K _
  · rw [inner_add_left, real_inner_smul_left, fiveArmG, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_v]
    ring

/-- `w = (u_α + u_β)/(1 + c) = (τ cos t − sin t, cos t + τ sin t)` (Lemma 2.4.2). -/
theorem wθ_eq {θ : ℝ} (hs : 0 < sin θ) (hc : 0 ≤ cos θ) (t : ℝ) :
    Acute.wθ θ t = FiveSofa.pt (tan (θ / 2) * cos t - sin t) (cos t + tan (θ / 2) * sin t) := by
  have hc1 : 1 + cos θ ≠ 0 := by linarith
  have hτ : tan (θ / 2) = sin θ / (1 + cos θ) := by
    rw [Acute.tan_half_eq_of_sin_ne_zero hs.ne']; field_simp; nlinarith [sin_sq_add_cos_sq θ]
  have e1 : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
  have e2 : cos (θ - t) = cos θ * cos t + sin θ * sin t := cos_sub θ t
  ext i
  fin_cases i
  · simp only [Acute.wθ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Acute.u_al_zero,
      Acute.u_be_zero, Fin.zero_eta, FiveSofa.pt_zero, hτ]
    rw [e1]; field_simp; ring
  · simp only [Acute.wθ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Acute.u_al_one,
      Acute.u_be_one, Fin.mk_one, FiveSofa.pt_one, hτ]
    rw [e2]; field_simp; ring

/-- The spec-frame inner corner and tail are the points `q(t) = (Q1, Q2)`, `E_B = (EB1, EB2)`. -/
theorem innerCorner_eq_pt (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    innerCorner θ f t = FiveSofa.pt (Q1 θ f t) (Q2 θ f t) := by
  ext i; fin_cases i <;> simp [innerCorner, Q1, Q2, Y1, Y2]

theorem tailB_eq_pt (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    tailB θ f t = FiveSofa.pt (EB1 θ f t) (EB2 θ f t) := by
  ext i; fin_cases i <;> (simp [tailB, EB1, EB2, Ca1, Ca2, Y1, Y2]; try ring)

namespace IsFivePhaseCap

variable {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K)
include hK

local notation "𝔣" => fivePhaseArm θ φ ψ (lamOf θ φ ψ)

theorem junction : fIV θ φ ψ (lamOf θ φ ψ) (θ - φ) = gI θ (lamOf θ φ ψ) φ :=
  (junction_iff hK.h0 hK.h1 hK.hφ hK.hφψ hK.hψ).2 rfl

theorem noMatch : RA.Setup.NoMatch θ φ ψ (lamOf θ φ ψ) :=
  RA.Setup.NoMatch.of_junction hK.h0 hK.h1 hK.hφ hK.hφψ hK.hψ hK.junction

theorem cos_nonneg : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hK.h0, pi_pos], hK.h1⟩

theorem armF_eq {t : ℝ} (ht : t ∈ Icc 0 θ) : fiveArmF θ K t = 𝔣 t := (prop1022_cap_arms hK t ht).1

theorem armG_eq {t : ℝ} (ht : t ∈ Icc 0 θ) : fiveArmG θ K t = 𝔣 (θ - t) :=
  (prop1022_cap_arms hK t ht).2

/-- The coordinates of the outer corner `y_K` differ from those of the spec-frame corner
`y = outerCorner θ f` by constants on `[0, θ]` (both have derivative `(g v_α + f v_β)/s`,
Lemma 7.1.1). -/
theorem outerC_coord (i : Fin 2) :
    ∀ t ∈ Icc 0 θ, Acute.outerC θ K t i - outerCorner θ 𝔣 t i =
      Acute.outerC θ K 0 i - outerCorner θ 𝔣 0 i := by
  have hs := hK.sin_pos
  have hf := hK.noMatch.continuous_arm
  have hKc := hK.cap.isCompact
  have hne := hK.cap.nonempty
  have hyc := Acute.SideLimit.continuous_outerC' hKc hne θ
  have hproj : Continuous fun t => Acute.outerC θ K t i :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp hyc
  fin_cases i
  · refine constant_of_has_deriv_right_zero
      (hproj.sub (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_outerCorner_fst θ hf t).continuousAt)).continuousOn fun t ht => ?_
    have hFt : Acute.armFp θ K t = 𝔣 t := by
      rw [← fiveArmF_of_lt K ht.2, hK.armF_eq (Ico_subset_Icc_self ht)]
    have hGt : Acute.armGp θ K t = 𝔣 (θ - t) := by
      rw [← fiveArmG_of_lt K ht.2, hK.armG_eq (Ico_subset_Icc_self ht)]
    have h1 := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (lem711_right_outerC hKc hne hs.ne' t)
    have h2 := (hasDerivAt_outerCorner_fst θ hf t).hasDerivWithinAt (s := Ici t)
    have eP : ∀ x : ℝ², (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ) x = x 0 := fun x => rfl
    refine (h1.sub h2).congr_deriv ?_
    simp only [eP, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Acute.v_al_zero, Acute.v_be_zero, hFt, hGt]
    field_simp
    ring
  · refine constant_of_has_deriv_right_zero
      (hproj.sub (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_outerCorner_snd θ hf t).continuousAt)).continuousOn fun t ht => ?_
    have hFt : Acute.armFp θ K t = 𝔣 t := by
      rw [← fiveArmF_of_lt K ht.2, hK.armF_eq (Ico_subset_Icc_self ht)]
    have hGt : Acute.armGp θ K t = 𝔣 (θ - t) := by
      rw [← fiveArmG_of_lt K ht.2, hK.armG_eq (Ico_subset_Icc_self ht)]
    have h1 := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (lem711_right_outerC hKc hne hs.ne' t)
    have h2 := (hasDerivAt_outerCorner_snd θ hf t).hasDerivWithinAt (s := Ici t)
    have eP : ∀ x : ℝ², (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ) x = x 1 := fun x => rfl
    refine (h1.sub h2).congr_deriv ?_
    simp only [eP, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Acute.v_al_one, Acute.v_be_one, hFt, hGt]
    field_simp
    ring

/-- The spec-frame translation vector `T = (fiveShift θ K, 0)`. -/
theorem outerC_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Acute.outerC θ K t = outerCorner θ 𝔣 t + FiveSofa.pt (fiveShift θ K) 0 := by
  have hs := hK.sin_pos
  have h0 : Acute.outerC θ K 0 1 = 1 := by
    have := Acute.inner_outerC_u_be hs.ne' K 0
    rw [Acute.inner_u_be_zero, Acute.be_zero, hK.cap.supp_top] at this
    exact this
  have c0 : outerCorner θ 𝔣 0 0 = tan (θ / 2) := by simp [outerCorner]
  have c1 : outerCorner θ 𝔣 0 1 = 1 := by simp [outerCorner]
  ext i
  have := hK.outerC_coord i t ht
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, FiveSofa.pt_zero, fiveShift] at this ⊢
    rw [c0] at this; linarith
  · simp only [Fin.mk_one, PiLp.add_apply, FiveSofa.pt_one] at this ⊢
    rw [h0, c1] at this; linarith

theorem supportFn_al {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn K (Acute.al θ t) =
      (Y1 θ 𝔣 t + fiveShift θ K) * sin (θ - t) + Y2 θ 𝔣 t * cos (θ - t) := by
  rw [← Acute.inner_outerC_u_al hK.sin_pos.ne', hK.outerC_eq ht, Acute.inner_u_al]
  simp [Y1, Y2]

theorem supportFn_be {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn K (Acute.be t) = -((Y1 θ 𝔣 t + fiveShift θ K) * sin t) + Y2 θ 𝔣 t * cos t := by
  rw [← Acute.inner_outerC_u_be hK.sin_pos.ne', hK.outerC_eq ht, Acute.inner_u_be]
  simp [Y1, Y2]

/-- `q_K(t) = q(t) + T` on `[0, θ]`. -/
theorem innerC_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Acute.innerC θ K t = FiveSofa.pt (Q1 θ 𝔣 t) (Q2 θ 𝔣 t) + FiveSofa.pt (fiveShift θ K) 0 := by
  rw [Acute.innerC, hK.outerC_eq ht, wθ_eq hK.sin_pos hK.cos_nonneg]
  ext i; fin_cases i <;> (simp [Q1, Q2, Y1, Y2]; try ring)

/-- `c_α^K(t) = c_α(t) + T` on `[0, θ]`. -/
theorem contactA_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveContactA θ K t = FiveSofa.pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) + FiveSofa.pt (fiveShift θ K) 0 := by
  rw [fiveContactA_eq hK.sin_pos.ne', hK.outerC_eq ht, hK.armF_eq ht]
  ext i; fin_cases i <;> (simp [Ca1, Ca2, Y1, Y2]; try ring)

/-- `c_β^K(t) = c_β(t) + T` on `[0, θ]`. -/
theorem contactB_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveContactB θ K t = FiveSofa.pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) + FiveSofa.pt (fiveShift θ K) 0 := by
  rw [fiveContactB_eq hK.sin_pos.ne', hK.outerC_eq ht, hK.armG_eq ht]
  ext i; fin_cases i <;> (simp [Cb1, Cb2, Y1, Y2]; try ring)

/-- `E_B^K(t) = E_B(t) + T` on `[0, θ]`. -/
theorem tailB_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveTailB θ K t = FiveSofa.pt (EB1 θ 𝔣 t) (EB2 θ 𝔣 t) + FiveSofa.pt (fiveShift θ K) 0 := by
  rw [fiveTailB, hK.contactA_eq ht]
  ext i; fin_cases i <;> (simp [EB1, EB2]; try ring)

/-- `E_D^K(t) = E_D(t) + T` on `[0, θ]`. -/
theorem tailD_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveTailD θ K t = FiveSofa.pt (ED1 θ 𝔣 t) (ED2 θ 𝔣 t) + FiveSofa.pt (fiveShift θ K) 0 := by
  rw [fiveTailD, hK.contactB_eq ht]
  ext i; fin_cases i <;> (simp [ED1, ED2]; try ring)

/-- `W_K(t)` is the spec-frame open wedge `InWedge t`, translated by `T`, for `t ∈ [0, θ]`. -/
theorem mem_wedgeS {t : ℝ} (ht : t ∈ Icc 0 θ) (p : ℝ²) :
    p ∈ Acute.wedgeS θ K t ↔ InWedge θ 𝔣 t (p 0 - fiveShift θ K) (p 1) := by
  simp only [Acute.wedgeS, mem_inter_iff, hpLt, mem_ofPred_eq, hK.supportFn_al ht,
    hK.supportFn_be ht, Acute.inner_u_al, Acute.inner_u_be, InWedge, aval, bval]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem mem_wedgeS_add {t : ℝ} (ht : t ∈ Icc 0 θ) (x y : ℝ) :
    FiveSofa.pt x y + FiveSofa.pt (fiveShift θ K) 0 ∈ Acute.wedgeS θ K t ↔ InWedge θ 𝔣 t x y := by
  rw [hK.mem_wedgeS ht]; simp

/-- Every five-phase cap is the horizontal translate by `T = (fiveShift θ K, 0)` of the spec-frame
cap `fiveCap θ φ ψ (lamOf θ φ ψ)` of its arm. -/
theorem eq_image_fiveCap :
    K = (· + FiveSofa.pt (fiveShift θ K) 0) '' Acute.fiveCap θ φ ψ (lamOf θ φ ψ) := by
  have hc := hK.cap
  have hθ0 := hK.h0
  ext p
  rw [Set.image_add_right, mem_preimage]
  change p ∈ K ↔ InCap θ 𝔣 ((p + -FiveSofa.pt (fiveShift θ K) 0) 0)
    ((p + -FiveSofa.pt (fiveShift θ K) 0) 1)
  simp only [PiLp.add_apply, PiLp.neg_apply, FiveSofa.pt_zero, FiveSofa.pt_one, neg_zero, add_zero]
  conv_lhs => rw [hc.eq_iInter]
  simp only [mem_iInter₂, hpLe, mem_ofPred_eq]
  have e3 : Acute.al θ θ + π = 3 * π / 2 := by rw [Acute.al_self]; ring
  constructor
  · intro h
    have hy0 : 0 ≤ p 1 := by
      have := h (3 * π / 2) (Or.inr (Or.inr rfl))
      rw [Acute.inner_u_three_pi_div_two, hc.supp_floor] at this; linarith
    have hy1 : p 1 ≤ 1 := by
      have := h (Acute.be 0) (Or.inl (Acute.be_mem_capJ ⟨le_rfl, hθ0.le⟩))
      rwa [Acute.inner_u_be_zero, Acute.be_zero, hc.supp_top] at this
    refine ⟨hy0, hy1, fun t ht => ⟨?_, ?_⟩⟩
    · have := h (Acute.al θ t) (Or.inl (Acute.al_mem_capJ ht))
      rw [Acute.inner_u_al, hK.supportFn_al ht] at this
      unfold aval; linarith
    · have := h (Acute.be t) (Or.inl (Acute.be_mem_capJ ht))
      rw [Acute.inner_u_be, hK.supportFn_be ht] at this
      unfold bval; linarith
  · rintro ⟨hy0, -, hw⟩ φ' hφ'
    rcases hφ' with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hφ'
    · have := (hw t ht).1
      rw [Acute.inner_u_al, hK.supportFn_al ht]
      unfold aval at this; linarith
    · have := (hw t ht).2
      rw [Acute.inner_u_be, hK.supportFn_be ht]
      unfold bval at this; linarith
    · rcases hφ' with rfl | rfl
      · rw [e3, Acute.inner_u_three_pi_div_two, hc.supp_floor]; linarith
      · rw [Acute.inner_u_three_pi_div_two, hc.supp_floor]; linarith

theorem inner_be_eq {t : ℝ} (ht : t ∈ Icc 0 θ) (x y : ℝ) :
    ⟪FiveSofa.pt x y + FiveSofa.pt (fiveShift θ K) 0 - Acute.innerC θ K t, u (Acute.be t)⟫ =
      clearanceB θ 𝔣 t x y := by
  rw [hK.innerC_eq ht, add_sub_add_right_eq_sub, Acute.inner_u_be, clearanceB]
  simp

theorem inner_al_eq {t : ℝ} (ht : t ∈ Icc 0 θ) (x y : ℝ) :
    ⟪FiveSofa.pt x y + FiveSofa.pt (fiveShift θ K) 0 - Acute.innerC θ K t, u (Acute.al θ t)⟫ =
      aval θ 𝔣 t x y + 1 := by
  have hs := hK.sin_pos
  have hτ : tan (θ / 2) * sin θ + cos θ = 1 := by
    rw [Acute.tan_half_eq_of_sin_ne_zero hs.ne']; field_simp; ring
  have e1 : sin (θ - t) = sin θ * cos t - cos θ * sin t := sin_sub θ t
  have e2 : cos (θ - t) = cos θ * cos t + sin θ * sin t := cos_sub θ t
  rw [hK.innerC_eq ht, add_sub_add_right_eq_sub, Acute.inner_u_al, aval]
  simp only [PiLp.sub_apply, FiveSofa.pt_zero, FiveSofa.pt_one, Q1, Q2]
  rw [e1, e2]
  linear_combination (sin t ^ 2 + cos t ^ 2) * hτ + sin_sq_add_cos_sq t

/-- `F_K = F` on `[0, θ]`. -/
theorem Fa_eq {x : ℝ} (hx : x ∈ Icc 0 θ) :
    (fiveArmF θ K x - tan (θ / 2)) / sin θ = Fa θ 𝔣 x := by
  rw [hK.armF_eq hx, Fa]

/-- The matching equation (10.3) of the cap, `q_K(φ) = E_B^K(θ − ψ)`, is the spec-frame matching
equation `q(φ) = E_B(θ − ψ)` (the second clause of `gerverTypeMatch`). -/
theorem matching_iff :
    Acute.innerC θ K φ = fiveTailB θ K (θ - ψ) ↔
      innerCorner θ 𝔣 φ = tailB θ 𝔣 (θ - ψ) := by
  have h1 : φ ∈ Icc 0 θ := ⟨hK.hφ.le, by linarith [hK.hφψ, hK.hψ, hK.h0]⟩
  have h2 : θ - ψ ∈ Icc 0 θ := ⟨by linarith [hK.hψ, hK.h0], by linarith [hK.hφ, hK.hφψ]⟩
  rw [hK.innerC_eq h1, hK.tailB_eq h2, innerCorner_eq_pt, tailB_eq_pt, add_left_inj]

/-- A five-phase cap solving the matching equation (10.3) gives the spec-frame five-phase data
`FiveSofa.RA.Setup θ φ ψ (lamOf θ φ ψ)`. -/
theorem setup_of_matching (hM : Acute.innerC θ K φ = fiveTailB θ K (θ - ψ)) :
    RA.Setup θ φ ψ (lamOf θ φ ψ) :=
  ⟨hK.h0, hK.h1, hK.noMatch.spec.1, hK.noMatch.spec.2.1, hK.noMatch.spec.2.2.1,
    hK.noMatch.spec.2.2.2.1, hK.noMatch.spec.2.2.2.2.1,
    hK.noMatch.spec.2.2.2.2.2, (hK.matching_iff).1 hM⟩

end IsFivePhaseCap

/-- **Proposition 10.5.2** (Uniqueness), the cap itself: for `0 < θ ≤ π/2` and cuts
`0 < φ < ψ < θ/2`, every five-phase cap `K` with parameters `(φ, ψ)` is the horizontal translate
by `(fiveShift θ K, 0)` of the spec-frame cap `fiveCap θ φ ψ (lamOf θ φ ψ)` of the arm
`fivePhaseArm θ φ ψ (lamOf θ φ ψ)`, with outer corner `y_K = y + (fiveShift θ K, 0)` on `[0, θ]`.
In particular there is at most one five-phase cap with parameters `(φ, ψ)` and `y(0) = (0, 1)`:
it is the translate of `fiveCap` by `(−τ, 0)`. -/
theorem prop1052_cap_translate {θ φ ψ : ℝ} :
    (∀ K : Set ℝ², IsFivePhaseCap θ φ ψ K →
      K = (· + FiveSofa.pt (fiveShift θ K) 0) '' Acute.fiveCap θ φ ψ (lamOf θ φ ψ) ∧
      ∀ t ∈ Icc 0 θ, Acute.outerC θ K t =
        outerCorner θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) t + FiveSofa.pt (fiveShift θ K) 0) ∧
    (∀ K : Set ℝ², IsFivePhaseCap θ φ ψ K → Acute.outerC θ K 0 = FiveSofa.pt 0 1 →
      K = (· + FiveSofa.pt (-tan (θ / 2)) 0) '' Acute.fiveCap θ φ ψ (lamOf θ φ ψ)) ∧
    (∀ K K' : Set ℝ², IsFivePhaseCap θ φ ψ K → IsFivePhaseCap θ φ ψ K' →
      Acute.outerC θ K 0 = FiveSofa.pt 0 1 → Acute.outerC θ K' 0 = FiveSofa.pt 0 1 → K = K') := by
  have norm : ∀ K : Set ℝ², IsFivePhaseCap θ φ ψ K → Acute.outerC θ K 0 = FiveSofa.pt 0 1 →
      K = (· + FiveSofa.pt (-tan (θ / 2)) 0) '' Acute.fiveCap θ φ ψ (lamOf θ φ ψ) := by
    intro K hK h0
    have e : fiveShift θ K = -tan (θ / 2) := by
      rw [fiveShift, h0, FiveSofa.pt_zero, zero_sub]
    conv_lhs => rw [hK.eq_image_fiveCap]
    rw [e]
  refine ⟨fun K hK => ⟨hK.eq_image_fiveCap, fun t ht => hK.outerC_eq ht⟩, norm,
    fun K K' hK hK' h0 h0' => ?_⟩
  rw [norm K hK h0, norm K' hK' h0']

/-- **Proposition 10.5.2**, the matching equation for caps: for `φ* < θ ≤ π/2`, a five-phase cap
with parameters `(φ, ψ)` solves the matching equation (10.3), `q_K(φ) = E_B^K(θ − ψ)`, if and only
if `(φ, ψ, λ) = fivePhaseConstants θ` (the solution of Theorem 10.5.1), where
`λ = lamOf θ φ ψ` is the constant of its arm. -/
theorem prop1052_cap_matching {θ φ ψ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) {K : Set ℝ²}
    (hK : IsFivePhaseCap θ φ ψ K) :
    Acute.innerC θ K φ = fiveTailB θ K (θ - ψ) ↔
      (φ, ψ, lamOf θ φ ψ) = fivePhaseConstants θ := by
  obtain ⟨hu, hc⟩ := prop1052_matching h0 h1
  constructor
  · intro hM
    have hS := hK.setup_of_matching hM
    exact hu.unique ⟨hK.hφ, hK.hφψ, hK.hψ, hK.junction, (hK.matching_iff).1 hM⟩
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · intro he
    have hm := hc.2.2.2
    rw [← he] at hm
    exact (hK.matching_iff).2 hm.2

/-- **Theorem 10.6.4 (Validity: wedges avoid the niche boundary)**, for an actual five-phase cap
`K` (Definition 10.2.1, `IsFivePhaseCap θ φ ψ K`, `0 < θ ≤ π/2`) solving the matching equation
(10.3), `q_K(φ) = E_B^K(θ − ψ)`. Here `q_K = Acute.innerC θ K`, `E_D = c_β − u_β`
(`fiveTailD`), `E_B = c_α − u_α` (`fiveTailB`), `F = (f − τ)/s`, `G = (g − τ)/s` with the cap's
arms, and `W_K(t) = Acute.wedgeS θ K t`; `Σ = E_D|[0, ψ] ∪ q_K|[φ, θ − φ] ∪ E_B|[θ − ψ, θ]`.
(a) `F(ψ) < 1`, and (S2): `G ≤ 1` (so `1 − ρ_α ≥ 0`, `ρ_α = (1 + G)/2`) on phase IV and
`F ≤ 1` on phase II.
(b) `Γ(t) = (q_K(θ − φ) − q_K(t)) · u_β(t) = ∫_ψ^t sin(t − x)(1 − F(x)) dx ≥ 0` on `[ψ, θ − φ]`.
(c) For `t ∈ [0, θ − φ]` and `p` on the D-tail or on `q_K|[t, θ − φ]`, `(p − q_K(t)) · u_β(t) ≥ 0`
and `p ∉ W_K(t)`; mirror: for `t ∈ [φ, θ]` and `p` on the B-tail or on `q_K|[φ, t]`,
`(p − q_K(t)) · u_α(t) ≥ 0` and `p ∉ W_K(t)`.
(d) Every open wedge `W_K(t)`, `t ∈ [0, θ]`, misses `Σ`. -/
theorem theorem1064_cap {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K)
    (hM : Acute.innerC θ K φ = fiveTailB θ K (θ - ψ)) :
    -- (a)
    ((fiveArmF θ K ψ - tan (θ / 2)) / sin θ < 1 ∧
      (∀ t ∈ Icc (θ - ψ) (θ - φ), (fiveArmG θ K t - tan (θ / 2)) / sin θ ≤ 1 ∧
        fiveArmG θ K t ≤ tan (θ / 2) + sin θ ∧
        0 ≤ 1 - (1 + (fiveArmG θ K t - tan (θ / 2)) / sin θ) / 2) ∧
      (∀ t ∈ Icc φ ψ, (fiveArmF θ K t - tan (θ / 2)) / sin θ ≤ 1 ∧
        fiveArmF θ K t ≤ tan (θ / 2) + sin θ)) ∧
    -- (b)
    (∀ t ∈ Icc ψ (θ - φ),
      ⟪Acute.innerC θ K (θ - φ) - Acute.innerC θ K t, u (Acute.be t)⟫ =
        ∫ x in ψ..t, sin (t - x) * (1 - (fiveArmF θ K x - tan (θ / 2)) / sin θ) ∧
      0 ≤ ∫ x in ψ..t, sin (t - x) * (1 - (fiveArmF θ K x - tan (θ / 2)) / sin θ)) ∧
    -- (c)
    (∀ t ∈ Icc 0 (θ - φ),
      (∀ x ∈ Icc 0 ψ, 0 ≤ ⟪fiveTailD θ K x - Acute.innerC θ K t, u (Acute.be t)⟫ ∧
        fiveTailD θ K x ∉ Acute.wedgeS θ K t) ∧
      (∀ x ∈ Icc t (θ - φ), 0 ≤ ⟪Acute.innerC θ K x - Acute.innerC θ K t, u (Acute.be t)⟫ ∧
        Acute.innerC θ K x ∉ Acute.wedgeS θ K t)) ∧
    (∀ t ∈ Icc φ θ,
      (∀ x ∈ Icc (θ - ψ) θ, 0 ≤ ⟪fiveTailB θ K x - Acute.innerC θ K t, u (Acute.al θ t)⟫ ∧
        fiveTailB θ K x ∉ Acute.wedgeS θ K t) ∧
      (∀ x ∈ Icc φ t, 0 ≤ ⟪Acute.innerC θ K x - Acute.innerC θ K t, u (Acute.al θ t)⟫ ∧
        Acute.innerC θ K x ∉ Acute.wedgeS θ K t)) ∧
    -- (d)
    (∀ t ∈ Icc 0 θ,
      (∀ x ∈ Icc 0 ψ, fiveTailD θ K x ∉ Acute.wedgeS θ K t) ∧
      (∀ x ∈ Icc φ (θ - φ), Acute.innerC θ K x ∉ Acute.wedgeS θ K t) ∧
      (∀ x ∈ Icc (θ - ψ) θ, fiveTailB θ K x ∉ Acute.wedgeS θ K t)) := by
  have S := hK.setup_of_matching hM
  obtain ⟨⟨ha1, ha2, ha3⟩, hb, hc1, hc2, hd⟩ := theorem1064 S
  have hφ := hK.hφ
  have hφψ := hK.hφψ
  have hψ := hK.hψ
  have h0 := hK.h0
  have mem : ∀ {x : ℝ}, 0 ≤ x → x ≤ θ → x ∈ Icc 0 θ := fun a b => ⟨a, b⟩
  -- the wedge statements
  have wD : ∀ {t x : ℝ}, t ∈ Icc 0 θ → x ∈ Icc 0 ψ →
      ¬ InWedge θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) t
        (ED1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x) (ED2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x) →
      fiveTailD θ K x ∉ Acute.wedgeS θ K t := fun ht hx h => by
    rw [hK.tailD_eq (mem hx.1 (by linarith [hx.2])), hK.mem_wedgeS_add ht]; exact h
  have wB : ∀ {t x : ℝ}, t ∈ Icc 0 θ → x ∈ Icc (θ - ψ) θ →
      ¬ InWedge θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) t
        (EB1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x) (EB2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x) →
      fiveTailB θ K x ∉ Acute.wedgeS θ K t := fun ht hx h => by
    rw [hK.tailB_eq (mem (by linarith [hx.1]) hx.2), hK.mem_wedgeS_add ht]; exact h
  have wQ : ∀ {t x : ℝ}, t ∈ Icc 0 θ → x ∈ Icc 0 θ →
      ¬ InWedge θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) t
        (Q1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x) (Q2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x) →
      Acute.innerC θ K x ∉ Acute.wedgeS θ K t := fun ht hx h => by
    rw [hK.innerC_eq hx, hK.mem_wedgeS_add ht]; exact h
  refine ⟨⟨by rw [hK.Fa_eq (mem (by linarith) (by linarith))]; exact ha1,
      fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_, fun t ht => ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun t ht => ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun t ht => ⟨fun x hx => wD ht hx ((hd t ht).1 x hx),
      fun x hx => wQ ht (mem (by linarith [hx.1]) (by linarith [hx.2])) ((hd t ht).2.1 x hx),
      fun x hx => wB ht hx ((hd t ht).2.2 x hx)⟩⟩
  · -- (a), phase IV
    have htm : t ∈ Icc 0 θ := mem (by linarith [ht.1]) (by linarith [ht.2])
    obtain ⟨h1, h2, -⟩ := ha2 t ht
    have hG : (fiveArmG θ K t - tan (θ / 2)) / sin θ = Ga θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) t := by
      rw [hK.armG_eq htm, Ga]
    rw [hG, hK.armG_eq htm]
    exact ⟨h1, h2, by linarith⟩
  · -- (a), phase II
    have htm : t ∈ Icc 0 θ := mem (by linarith [ht.1]) (by linarith [ht.2])
    rw [hK.Fa_eq htm, hK.armF_eq htm]
    exact ha3 t ht
  · -- (b)
    have htm : t ∈ Icc 0 θ := mem (by linarith [ht.1]) (by linarith [ht.2])
    have hχ : θ - φ ∈ Icc 0 θ := mem (by linarith) (by linarith)
    have hint : ∫ x in ψ..t, sin (t - x) * (1 - (fiveArmF θ K x - tan (θ / 2)) / sin θ) =
        ∫ x in ψ..t, sin (t - x) * (1 - Fa θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ht.1] at hx
      rw [hK.Fa_eq (mem (by linarith [hx.1]) (by linarith [hx.2, ht.2]))]
    have e := hK.inner_be_eq htm (Q1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) (θ - φ))
      (Q2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) (θ - φ))
    rw [← hK.innerC_eq hχ] at e
    rw [hint, e]
    exact hb t ht
  · -- (c), D-tail
    have htm : t ∈ Icc 0 θ := mem ht.1 (by linarith [ht.2])
    have hxm : x ∈ Icc 0 θ := mem hx.1 (by linarith [hx.2])
    obtain ⟨h1, h2⟩ := (hc1 t ht).1 x hx
    refine ⟨?_, wD htm hx h2⟩
    have e := hK.inner_be_eq htm (ED1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
      (ED2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
    rw [← hK.tailD_eq hxm] at e
    rw [e]; exact h1
  · -- (c), core
    have htm : t ∈ Icc 0 θ := mem ht.1 (by linarith [ht.2])
    have hxm : x ∈ Icc 0 θ := mem (by linarith [hx.1, ht.1]) (by linarith [hx.2])
    obtain ⟨h1, h2⟩ := (hc1 t ht).2 x hx
    refine ⟨?_, wQ htm hxm h2⟩
    have e := hK.inner_be_eq htm (Q1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
      (Q2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
    rw [← hK.innerC_eq hxm] at e
    rw [e]; exact h1
  · -- (c), B-tail
    have htm : t ∈ Icc 0 θ := mem (by linarith [ht.1]) ht.2
    have hxm : x ∈ Icc 0 θ := mem (by linarith [hx.1]) hx.2
    obtain ⟨h1, h2⟩ := (hc2 t ht).1 x hx
    refine ⟨?_, wB htm hx h2⟩
    have e := hK.inner_al_eq htm (EB1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
      (EB2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
    rw [← hK.tailB_eq hxm] at e
    rw [e]; exact h1
  · -- (c), mirror core
    have htm : t ∈ Icc 0 θ := mem (by linarith [ht.1]) ht.2
    have hxm : x ∈ Icc 0 θ := mem (by linarith [hx.1]) (by linarith [hx.2, ht.2])
    obtain ⟨h1, h2⟩ := (hc2 t ht).2 x hx
    refine ⟨?_, wQ htm hxm h2⟩
    have e := hK.inner_al_eq htm (Q1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
      (Q2 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) x)
    rw [← hK.innerC_eq hxm] at e
    rw [e]; exact h1

end AngledSofa.Paper
