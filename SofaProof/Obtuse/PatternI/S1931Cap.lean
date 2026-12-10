import SofaProof.Obtuse.PatternI.S1961PhiG
import SofaProof.Obtuse.PatternI.W2092GMain
import SofaProof.Acute.FiveInjCond

/-!
# The cap `K* = K_S` of a sofa `S = sofaOfArm θ f` (Section 19.3.1)

For an arm `f` with `ArmFacts θ f` (`W2092GFrame.lean`), write `S = sofaOfArm θ f` and
`K = capOf θ S`. We describe `K` through the construction of Section 13.2:

* `mem_K_iff`: `K` is the cap `InCap` of the construction (the outer walls and the strip);
* `face_al`, `face_be`: the face of `K` in the direction `α(t)` (`0 ≤ t < θ`) is the contact
  point `c_α(t)`, and in the direction `β(t)` (`0 < t ≤ θ`) it is `c_β(t)`;
* `edgeMin_al`, `edgeMax_be`: the end values `e⁻_K(α(t)) = c_α(t) · v_α`,
  `e⁺_K(β(t)) = c_β(t) · v_β` on all of `[0, θ]` (at `t = θ`, respectively `t = 0`, these are
  the two ends of the top edge);
* `armF_eq_Fa`, `armG_eq_Ga`: the arm-length functions (19.4) of `K` are `F = (f − τ)/s` and
  `G = (g − τ)/s`;
* `reflect`, `symm_arm`, `grounded`, `area`: the parts of (G1) and (G4) of
  Proposition 19.3.2 that do not involve `σ_K`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid Fa Ga)
open scoped RealInnerProductSpace

namespace ArmFacts

variable {θ : ℝ} {f : ℝ → ℝ} (A : ArmFacts θ f)
include A

set_option linter.unusedSectionVars false

omit A in
/-- Every angle of `J` is `α(t)` or `β(t)` for some `t ∈ [0, θ]`. -/
theorem mem_Jθ_cases {ψ : ℝ} (hψ : ψ ∈ Jθ θ) :
    (∃ t ∈ Icc 0 θ, ψ = al θ t) ∨ ∃ t ∈ Icc 0 θ, ψ = be t := by
  obtain ⟨h1, h2⟩ := hψ
  rcases le_total ψ (π / 2) with h | h
  · left; exact ⟨ψ - (π / 2 - θ), ⟨by linarith, by linarith⟩, by simp [al]⟩
  · right; exact ⟨ψ - π / 2, ⟨by linarith, by linarith⟩, by simp [be]⟩

theorem isCompact_K : IsCompact (capOf θ (sofaOfArm θ f)) :=
  isCompact_capOf A.sin_pos A.pos.le _

theorem S_sub_K : sofaOfArm θ f ⊆ capOf θ (sofaOfArm θ f) :=
  subset_capOf A.isCompact A.subset_strip

theorem nonempty_K : (capOf θ (sofaOfArm θ f)).Nonempty := A.nonempty.mono A.S_sub_K

theorem supportFn_K {ψ : ℝ} (hψ : ψ ∈ Jθ θ) :
    supportFn (capOf θ (sofaOfArm θ f)) ψ = supportFn (sofaOfArm θ f) ψ :=
  supportFn_capOf A.isCompact A.nonempty A.subset_strip A.sin_pos A.pos.le hψ

theorem supportFn_K_al {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (capOf θ (sofaOfArm θ f)) (al θ t) = ⟪outerCorner θ f t, u (al θ t)⟫ := by
  rw [A.supportFn_K (al_mem_Jθ ht), A.supportFn_al ht]

theorem supportFn_K_be {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (capOf θ (sofaOfArm θ f)) (be t) = ⟪outerCorner θ f t, u (be t)⟫ := by
  rw [A.supportFn_K (be_mem_Jθ ht), A.supportFn_be ht]

/-- `K` is the cap of the construction. -/
theorem mem_K_iff (p : ℝ²) : p ∈ capOf θ (sofaOfArm θ f) ↔ InCap θ f (p 0) (p 1) := by
  refine ⟨A.capOf_inCap, fun hp => ⟨⟨hp.1, hp.2.1⟩, mem_iInter₂.2 fun ψ hψ => ?_⟩⟩
  change ⟪p, u ψ⟫ ≤ _
  rcases mem_Jθ_cases hψ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have := (hp.2.2 t ht).1
    rw [aval_eq_inner] at this
    rw [A.supportFn_al ht]; linarith
  · have := (hp.2.2 t ht).2
    rw [bval_eq_inner] at this
    rw [A.supportFn_be ht]; linarith

theorem Ca_mem_K {t : ℝ} (ht : t ∈ Icc 0 θ) :
    (!₂[Ca1 θ f t, Ca2 θ f t] : ℝ²) ∈ capOf θ (sofaOfArm θ f) := A.S_sub_K (A.contact_al ht)

theorem Cb_mem_K {t : ℝ} (ht : t ∈ Icc 0 θ) :
    (!₂[Cb1 θ f t, Cb2 θ f t] : ℝ²) ∈ capOf θ (sofaOfArm θ f) := A.S_sub_K (A.contact t ht)

/-! ## The envelope derivatives -/

omit A in
/-- `d/ds [(p − y(s)) · u_α(s)] = f(s) + (p − y(s)) · v_α(s)`. -/
theorem hasDerivAt_aval (hs : sin θ ≠ 0) (hf : Continuous f) (x y t : ℝ) :
    HasDerivAt (fun s => aval θ f s x y)
      (f t - (x - Y1 θ f t) * cos (θ - t) + (y - Y2 θ f t) * sin (θ - t)) t := by
  have h1 := FiveSofa.hasDerivAt_Y1 (θ := θ) hf t
  have h2 := FiveSofa.hasDerivAt_Y2 (θ := θ) hf t
  have hsn : HasDerivAt (fun s => sin (θ - s)) (cos (θ - t) * (-1)) t :=
    ((hasDerivAt_id t).const_sub θ).sin
  have hcs : HasDerivAt (fun s => cos (θ - s)) (-sin (θ - t) * (-1)) t :=
    ((hasDerivAt_id t).const_sub θ).cos
  have key : sin (θ - t) * cos t + cos (θ - t) * sin t = sin θ := by
    rw [← sin_add]; ring_nf
  refine ((((hasDerivAt_const t x).sub h1).mul hsn).add
    (((hasDerivAt_const t y).sub h2).mul hcs)).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  linear_combination f t * key

omit A in
/-- `d/ds [(p − y(s)) · u_β(s)] = −g(s) + (p − y(s)) · (−cos s, −sin s)`. -/
theorem hasDerivAt_bval (hs : sin θ ≠ 0) (hf : Continuous f) (x y t : ℝ) :
    HasDerivAt (fun s => bval θ f s x y)
      (-f (θ - t) - (x - Y1 θ f t) * cos t - (y - Y2 θ f t) * sin t) t := by
  have h1 := FiveSofa.hasDerivAt_Y1 (θ := θ) hf t
  have h2 := FiveSofa.hasDerivAt_Y2 (θ := θ) hf t
  have key : sin (θ - t) * cos t + cos (θ - t) * sin t = sin θ := by
    rw [← sin_add]; ring_nf
  refine ((((hasDerivAt_const t x).sub h1).mul (hasDerivAt_sin t)).neg.add
    (((hasDerivAt_const t y).sub h2).mul (hasDerivAt_cos t))).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  linear_combination (-f (θ - t)) * key

/-! ## The faces -/

theorem aval_zero_of_face {t : ℝ} (ht : t ∈ Icc 0 θ) {p : ℝ²}
    (hpt : ⟪p, u (al θ t)⟫ = supportFn (capOf θ (sofaOfArm θ f)) (al θ t)) :
    aval θ f t (p 0) (p 1) = 0 := by
  rw [aval_eq_inner, hpt, A.supportFn_K_al ht, sub_self]

theorem bval_zero_of_face {t : ℝ} (ht : t ∈ Icc 0 θ) {p : ℝ²}
    (hpt : ⟪p, u (be t)⟫ = supportFn (capOf θ (sofaOfArm θ f)) (be t)) :
    bval θ f t (p 0) (p 1) = 0 := by
  rw [bval_eq_inner, hpt, A.supportFn_K_be ht, sub_self]

/-- **The face of `K` in the direction `α(t)`, `t ∈ [0, θ)`, is the single point `c_α(t)`.** -/
theorem face_al {t : ℝ} (ht : t ∈ Ico 0 θ) {p : ℝ²} (hp : p ∈ capOf θ (sofaOfArm θ f))
    (hpt : ⟪p, u (al θ t)⟫ = supportFn (capOf θ (sofaOfArm θ f)) (al θ t)) :
    p = !₂[Ca1 θ f t, Ca2 θ f t] := by
  have htI : t ∈ Icc 0 θ := ⟨ht.1, ht.2.le⟩
  have hc := (A.mem_K_iff p).1 hp
  set x := p 0
  set y := p 1
  have hA : aval θ f t x y = 0 := A.aval_zero_of_face htI hpt
  have hle : ∀ s ∈ Icc 0 θ, aval θ f s x y ≤ aval θ f t x y := fun s hs => by
    rw [hA]; exact (hc.2.2 s hs).1
  set D := f t - (x - Y1 θ f t) * cos (θ - t) + (y - Y2 θ f t) * sin (θ - t) with hDdef
  have hDer := hasDerivAt_aval A.sin_pos.ne' A.cont x y t
  have hpy := sin_sq_add_cos_sq (θ - t)
  unfold aval at hA
  have hD : D = 0 := by
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have hD0 := FiveSofa.RA.deriv_nonpos_of_max_left A.pos hle hDer
      have hy0 : 0 ≤ y := hc.1
      have hf0 := A.init
      have hs := A.sin_pos
      rw [sub_zero] at hpy hA hDdef
      rw [FiveSofa.Y2_zero] at hA hDdef
      have hyD : y = sin θ * D := by
        rw [hDdef]
        linear_combination cos θ * hA - (y - 1) * hpy - hf0
      have : 0 ≤ D := by
        by_contra hneg; push Not at hneg; nlinarith
      linarith
    · exact FiveSofa.RA.deriv_eq_zero_of_max_Icc ⟨h0, ht.2⟩ hle hDer
  refine ext_two ?_ ?_
  · rw [mk_zero]; simp only [Ca1]
    linear_combination sin (θ - t) * hA - cos (θ - t) * hD + -(x - Y1 θ f t) * hpy
  · rw [mk_one]; simp only [Ca2]
    linear_combination cos (θ - t) * hA + sin (θ - t) * hD + -(y - Y2 θ f t) * hpy

/-- **The face of `K` in the direction `β(t)`, `t ∈ (0, θ]`, is the single point `c_β(t)`.** -/
theorem face_be {t : ℝ} (ht : t ∈ Ioc 0 θ) {p : ℝ²} (hp : p ∈ capOf θ (sofaOfArm θ f))
    (hpt : ⟪p, u (be t)⟫ = supportFn (capOf θ (sofaOfArm θ f)) (be t)) :
    p = !₂[Cb1 θ f t, Cb2 θ f t] := by
  have htI : t ∈ Icc 0 θ := ⟨ht.1.le, ht.2⟩
  have hc := (A.mem_K_iff p).1 hp
  set x := p 0
  set y := p 1
  have hB : bval θ f t x y = 0 := A.bval_zero_of_face htI hpt
  have hle : ∀ s ∈ Icc 0 θ, bval θ f s x y ≤ bval θ f t x y := fun s hs => by
    rw [hB]; exact (hc.2.2 s hs).2
  set D := -f (θ - t) - (x - Y1 θ f t) * cos t - (y - Y2 θ f t) * sin t with hDdef
  have hDer := hasDerivAt_bval A.sin_pos.ne' A.cont x y t
  have hpy := sin_sq_add_cos_sq t
  unfold bval at hB
  have hD : D = 0 := by
    rcases ht.2.eq_or_lt with h0 | h0
    · subst t
      have hD0 := FiveSofa.RA.deriv_nonneg_of_max_right A.pos hle hDer
      have hy0 : 0 ≤ y := hc.1
      have hf0 := A.init
      have hs := A.sin_pos
      rw [sub_self] at hDdef
      rw [FiveSofa.Y2_self A.cont] at hB hDdef
      have hyD : y = -(sin θ * D) := by
        rw [hDdef]
        linear_combination cos θ * hB - (y - 1) * hpy - hf0
      have : D ≤ 0 := by
        by_contra hneg; push Not at hneg; nlinarith
      linarith
    · exact FiveSofa.RA.deriv_eq_zero_of_max_Icc ⟨ht.1, h0⟩ hle hDer
  refine ext_two ?_ ?_
  · rw [mk_zero]; simp only [Cb1]
    linear_combination -(sin t) * hB - cos t * hD + -(x - Y1 θ f t) * hpy
  · rw [mk_one]; simp only [Cb2]
    linear_combination cos t * hB - sin t * hD + -(y - Y2 θ f t) * hpy

/-! ## Vertices and edge ends -/

theorem Ca_mem_edge {t : ℝ} (ht : t ∈ Icc 0 θ) :
    (!₂[Ca1 θ f t, Ca2 θ f t] : ℝ²) ∈ edge (capOf θ (sofaOfArm θ f)) (al θ t) := by
  refine ⟨A.Ca_mem_K ht, ?_⟩
  change ⟪_, u (al θ t)⟫ = _
  have h := aval_eq_inner (θ := θ) (f := f) t !₂[Ca1 θ f t, Ca2 θ f t]
  rw [mk_zero, mk_one, FiveSofa.aval_Ca_self] at h
  rw [A.supportFn_K_al ht]; linarith

theorem Cb_mem_edge {t : ℝ} (ht : t ∈ Icc 0 θ) :
    (!₂[Cb1 θ f t, Cb2 θ f t] : ℝ²) ∈ edge (capOf θ (sofaOfArm θ f)) (be t) := by
  refine ⟨A.Cb_mem_K ht, ?_⟩
  change ⟪_, u (be t)⟫ = _
  have h := bval_eq_inner (θ := θ) (f := f) t !₂[Cb1 θ f t, Cb2 θ f t]
  rw [mk_zero, mk_one, FiveSofa.bval_Cb_self] at h
  rw [A.supportFn_K_be ht]; linarith

theorem vtxP_al {t : ℝ} (ht : t ∈ Ico 0 θ) :
    vtxP (capOf θ (sofaOfArm θ f)) (al θ t) = !₂[Ca1 θ f t, Ca2 θ f t] := by
  have h := vtxP_mem_edge A.isCompact_K A.nonempty_K (al θ t)
  exact A.face_al ht h.1 h.2

theorem vtxM_al {t : ℝ} (ht : t ∈ Ico 0 θ) :
    vtxM (capOf θ (sofaOfArm θ f)) (al θ t) = !₂[Ca1 θ f t, Ca2 θ f t] := by
  have h := vtxM_mem_edge A.isCompact_K A.nonempty_K (al θ t)
  exact A.face_al ht h.1 h.2

theorem vtxP_be {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    vtxP (capOf θ (sofaOfArm θ f)) (be t) = !₂[Cb1 θ f t, Cb2 θ f t] := by
  have h := vtxP_mem_edge A.isCompact_K A.nonempty_K (be t)
  exact A.face_be ht h.1 h.2

theorem vtxM_be {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    vtxM (capOf θ (sofaOfArm θ f)) (be t) = !₂[Cb1 θ f t, Cb2 θ f t] := by
  have h := vtxM_mem_edge A.isCompact_K A.nonempty_K (be t)
  exact A.face_be ht h.1 h.2

theorem edgeLength_al {t : ℝ} (ht : t ∈ Ico 0 θ) :
    edgeLength (capOf θ (sofaOfArm θ f)) (al θ t) = 0 := by
  rw [edgeLength, ← inner_vtxP_v, ← inner_vtxM_v, A.vtxP_al ht, A.vtxM_al ht, sub_self]

theorem edgeLength_be {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    edgeLength (capOf θ (sofaOfArm θ f)) (be t) = 0 := by
  rw [edgeLength, ← inner_vtxP_v, ← inner_vtxM_v, A.vtxP_be ht, A.vtxM_be ht, sub_self]

/-- The right end of the top edge is `c_α(θ)`. -/
theorem edgeMin_top :
    edgeMin (capOf θ (sofaOfArm θ f)) (al θ θ) =
      ⟪(!₂[Ca1 θ f θ, Ca2 θ f θ] : ℝ²), v (al θ θ)⟫ := by
  have hθ : θ ∈ Icc 0 θ := ⟨A.pos.le, le_rfl⟩
  apply le_antisymm (edgeMin_le_inner_v A.isCompact_K (A.Ca_mem_edge hθ))
  obtain ⟨p, hp, hpe⟩ := exists_edgeMin A.isCompact_K A.nonempty_K (al θ θ)
  rw [← hpe]
  have hc := (A.mem_K_iff p).1 hp.1
  have hA := A.aval_zero_of_face hθ hp.2
  have hle : ∀ s ∈ Icc 0 θ, aval θ f s (p 0) (p 1) ≤ aval θ f θ (p 0) (p 1) := fun s hs => by
    rw [hA]; exact (hc.2.2 s hs).1
  have hD := FiveSofa.RA.deriv_nonneg_of_max_right A.pos hle
    (hasDerivAt_aval A.sin_pos.ne' A.cont (p 0) (p 1) θ)
  simp only [sub_self, cos_zero, sin_zero, mul_zero, add_zero, mul_one] at hD
  rw [inner_eq, inner_eq, v_al_zero, v_al_one, mk_zero, mk_one]
  simp only [sub_self, cos_zero, sin_zero, mul_zero, add_zero, mul_one, Ca1, cos_zero]
  linarith

/-- The left end of the top edge is `c_β(0)`. -/
theorem edgeMax_top :
    edgeMax (capOf θ (sofaOfArm θ f)) (be 0) =
      ⟪(!₂[Cb1 θ f 0, Cb2 θ f 0] : ℝ²), v (be 0)⟫ := by
  have h0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, A.pos.le⟩
  apply le_antisymm _ (inner_v_le_edgeMax A.isCompact_K (A.Cb_mem_edge h0))
  obtain ⟨p, hp, hpe⟩ := exists_edgeMax A.isCompact_K A.nonempty_K (be 0)
  rw [← hpe]
  have hc := (A.mem_K_iff p).1 hp.1
  have hB := A.bval_zero_of_face h0 hp.2
  have hle : ∀ s ∈ Icc 0 θ, bval θ f s (p 0) (p 1) ≤ bval θ f 0 (p 0) (p 1) := fun s hs => by
    rw [hB]; exact (hc.2.2 s hs).2
  have hD := FiveSofa.RA.deriv_nonpos_of_max_left A.pos hle
    (hasDerivAt_bval A.sin_pos.ne' A.cont (p 0) (p 1) 0)
  simp only [sub_zero, cos_zero, sin_zero, mul_zero, sub_zero, mul_one] at hD
  rw [inner_eq, inner_eq, v_be_zero, v_be_one, mk_zero, mk_one]
  simp only [cos_zero, sin_zero, mul_zero, neg_zero, add_zero, mul_one, Cb1, sub_zero]
  linarith

theorem edgeMin_al {t : ℝ} (ht : t ∈ Icc 0 θ) :
    edgeMin (capOf θ (sofaOfArm θ f)) (al θ t) =
      ⟪(!₂[Ca1 θ f t, Ca2 θ f t] : ℝ²), v (al θ t)⟫ := by
  rcases ht.2.lt_or_eq with h | h
  · rw [← inner_vtxM_v, A.vtxM_al ⟨ht.1, h⟩]
  · subst h; exact A.edgeMin_top

theorem edgeMax_be {t : ℝ} (ht : t ∈ Icc 0 θ) :
    edgeMax (capOf θ (sofaOfArm θ f)) (be t) =
      ⟪(!₂[Cb1 θ f t, Cb2 θ f t] : ℝ²), v (be t)⟫ := by
  rcases ht.1.lt_or_eq with h | h
  · rw [← inner_vtxP_v, A.vtxP_be ⟨h, ht.2⟩]
  · subst h; exact A.edgeMax_top

/-! ## The arms -/

theorem innerC_K {t : ℝ} (ht : t ∈ Icc 0 θ) :
    innerC θ (capOf θ (sofaOfArm θ f)) t = !₂[Q1 θ f t, Q2 θ f t] := by
  rw [← A.innerC_eq ht]
  simp only [innerC, outerC, A.supportFn_K (al_mem_Jθ ht), A.supportFn_K (be_mem_Jθ ht)]

/-- The arm `F` of `K` is `(f − τ)/s` on `[0, θ]`. -/
theorem armF_eq_Fa {t : ℝ} (ht : t ∈ Icc 0 θ) :
    armF θ (capOf θ (sofaOfArm θ f)) t = Fa θ f t := by
  rw [armF, A.edgeMin_al ht, A.innerC_K ht, Fa]
  congr 1
  have hs := A.sin_pos.ne'
  have h1 := FiveSofa.tau_one_add (θ := θ) hs
  have k1 : cos t * cos (θ - t) - sin t * sin (θ - t) = cos θ := by
    rw [← cos_add]; ring_nf
  have k2 : sin t * cos (θ - t) + cos t * sin (θ - t) = sin θ := by
    rw [← sin_add]; ring_nf
  rw [inner_eq, inner_eq, v_al_zero, v_al_one, mk_zero, mk_one, mk_zero, mk_one]
  simp only [Q1, Q2, Ca1, Ca2]
  linear_combination f t * sin_sq_add_cos_sq (θ - t) + tan (θ / 2) * k1 - k2 + h1

/-- The arm `G` of `K` is `(g − τ)/s` on `[0, θ]`. -/
theorem armG_eq_Ga {t : ℝ} (ht : t ∈ Icc 0 θ) :
    armG θ (capOf θ (sofaOfArm θ f)) t = Ga θ f t := by
  rw [armG, A.edgeMax_be ht, A.innerC_K ht, Ga]
  congr 1
  have hs := A.sin_pos.ne'
  have h1 := FiveSofa.tau_one_add (θ := θ) hs
  rw [inner_eq, inner_eq, v_be_zero, v_be_one, mk_zero, mk_one, mk_zero, mk_one]
  simp only [Q1, Q2, Cb1, Cb2]
  linear_combination (f (θ - t) - tan (θ / 2)) * sin_sq_add_cos_sq t

/-! ## (G1) without `σ_K`, groundedness and the area -/

/-- `K` is symmetric in the vertical line `x = M/2`. -/
theorem reflect :
    ∃ c : ℝ, ∀ p : ℝ², p ∈ capOf θ (sofaOfArm θ f) ↔
      (!₂[2 * c - p 0, p 1] : ℝ²) ∈ capOf θ (sofaOfArm θ f) := by
  have hf := A.cont
  have key : ∀ x y, InCap θ f x y → InCap θ f (Mid θ f - x) y := by
    rintro x y ⟨hy0, hy1, hc⟩
    refine ⟨hy0, hy1, fun t ht => ?_⟩
    have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨a, b⟩ := hc (θ - t) ht'
    constructor
    · rw [FiveSofa.aval_eq_bval hf, sub_sub_cancel]; exact b
    · rw [FiveSofa.bval_eq_aval hf, sub_sub_cancel]; exact a
  refine ⟨Mid θ f / 2, fun p => ?_⟩
  rw [A.mem_K_iff, A.mem_K_iff, mk_zero, mk_one, show 2 * (Mid θ f / 2) = Mid θ f by ring]
  refine ⟨key _ _, fun h => ?_⟩
  have := key _ _ h
  rwa [sub_sub_cancel] at this

theorem symm_arm {t : ℝ} (ht : t ∈ Icc 0 θ) :
    armF θ (capOf θ (sofaOfArm θ f)) t = armG θ (capOf θ (sofaOfArm θ f)) (θ - t) := by
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [A.armF_eq_Fa ht, A.armG_eq_Ga ht', FiveSofa.Ga_eq, sub_sub_cancel]

theorem grounded : IsGrounded (capOf θ (sofaOfArm θ f)) :=
  ⟨_, A.Cb_mem_K ⟨A.pos.le, le_rfl⟩, by rw [mk_one, A.Cb2_self]⟩

/-- `A(K) = |S|`. -/
theorem areaI_K : areaI θ (capOf θ (sofaOfArm θ f)) = volume (sofaOfArm θ f) := by
  rw [areaI, ← A.eq_sdiff]

end ArmFacts

end AngledSofa.Obtuse.PatternI
