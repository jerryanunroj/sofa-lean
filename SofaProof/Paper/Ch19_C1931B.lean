import SofaProof.Paper.Ch19_C1931
import SofaProof.Paper.Ch09Lem913
import SofaProof.Obtuse.PatternI.C2076Prop2052

/-!
# Corollary 19.3.1 on the convex set `L_θ`

Section 19.2 (after Definition 19.2.1): "Since the constraints are linear in the support
functions, `L_θ` is convex under componentwise Minkowski combinations." Corollary 19.3.1:
"Both `Q_θ` and `Q^pen_m` are concave on `L_θ`."

## Main statements

* `isCapI_mix`: for `π/2 < θ < π`, Minkowski combinations of grounded caps are grounded caps
  (the obtuse analogue of Lemma 9.1.3, `Acute.isCapθ_mix`). Groundedness is part of the triple
  conditions (`InTriplesI.grounded`), so this is the case needed for `L_θ`.
* `inTriplesI_mix`: `L_θ(φ, χ)` is closed under componentwise Minkowski combination.
* `corollary_19_3_1`: **Corollary 19.3.1** on the convex set `L_θ`: for two triples of `L_θ`, the
  Minkowski segment between them lies in `L_θ`, and `Q_θ` and every `Q^pen_m`, `m ∈ [φ, χ]`, are
  concave along it (`Ch19C1931.corollary_19_3_1`).

## Proof of `isCapI_mix`

`K ⊆ P` and `h_K(π/2) = 1` are preserved because `P` is convex and `h` is affine under Minkowski
combinations. For the intersection property, the normals of a grounded cap outside `J` lie in
the two gaps `(β(θ), 3π/2)` and `(−π/2, α(0))`, each of length `π − θ < π`. The left end `V_L` of
the floor edge lies on the support line with normal `β(θ)` (`exists_cornerL`). Otherwise
`h_K − V_L · u` would be positive on the compact arc `[π/2, β(θ)]`, and a slightly shifted floor
point `V_L − (ε, 0)` would satisfy every constraint of `J`, so it would lie in `K`, contradicting
the choice of `V_L`. The arc starts above `π/2` because `h_K(π/2) = 1 > 0 = V_L · u_{π/2}`, so
`V_L` supports `K` on all of `[ψ*, 3π/2] ∋ β(θ)`. The mirror argument handles `V_R` and `α(0)`.
The combination `C_L = (1 − λ)c_L + λc'_L` of these corners lies in the combination, on the
floor, and on its support line with normal `β(θ)`. A point that satisfies the floor and the `J`
constraints therefore satisfies, by interpolation over each gap (an arc shorter than `π`), every
support inequality of the combination.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19C1931B

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open AngledSofa.Obtuse.PatternI.C2076 (VR VL floorR floorL)
open scoped RealInnerProductSpace

variable {θ : ℝ} {K K' : Set ℝ²}

theorem inner_u_neg_pi_div_two (p : ℝ²) : ⟪p, u (-(π / 2))⟫ = -p 1 := by
  rw [inner_u_decomp, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]; ring

theorem inner_u_three_pi_div_two (p : ℝ²) : ⟪p, u (3 * π / 2)⟫ = -p 1 := by
  have h := u_add_two_pi (-(π / 2))
  rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at h
  rw [h, inner_u_neg_pi_div_two]

theorem inner_u_pi_div_two (p : ℝ²) : ⟪p, u (π / 2)⟫ = p 1 := by
  rw [inner_u_decomp, cos_pi_div_two, sin_pi_div_two]; ring

/-- For a point `c` and an arc `[a, b]` of length less than `π`, the inequalities
`p · u ≤ c · u` at the two ends hold on the whole arc. -/
theorem inner_le_of_ends {p c : ℝ²} {a b t : ℝ} (hab : a < b) (hba : b - a < π)
    (ht : t ∈ Icc a b) (ha : ⟪p, u a⟫ ≤ ⟪c, u a⟫) (hb : ⟪p, u b⟫ ≤ ⟪c, u b⟫) :
    ⟪p, u t⟫ ≤ ⟪c, u t⟫ := by
  have h := C2076.P2052.inner_ge_of_ends (w := c - p) hab hba ht le_rfl
    (by rw [inner_sub_left]; linarith) (by rw [inner_sub_left]; linarith)
  rw [inner_sub_left] at h
  linarith

/-- The floor of a grounded cap: `h_K(3π/2) = 0`. -/
theorem supportFn_floor (hK : IsCapI θ K) (hg : IsGrounded K) : supportFn K (3 * π / 2) = 0 := by
  obtain ⟨p, hp, hp1⟩ := hg
  refine le_antisymm ((supportFn_le_iff hK.isCompact hK.nonempty _ _).2 fun q hq => ?_) ?_
  · rw [inner_u_three_pi_div_two]; linarith [(hK.subset hq).1]
  · have := le_supportFn hK.isCompact hp (3 * π / 2)
    rwa [inner_u_three_pi_div_two, hp1, neg_zero] at this

/-! ## The lower corners of a grounded cap for `π/2 < θ < π` -/

section Corners

variable (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
include h0 h1 hK hg

/-- The lower left corner: the left end `V_L` of the floor edge lies on the support line with
normal `β(θ)`. -/
theorem exists_cornerL : ∃ p ∈ K, p 1 = 0 ∧ ⟪p, u (be θ)⟫ = supportFn K (be θ) := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hV := C2076.P2052.VL_mem hK hg
  have hV1 : VL K 1 = 0 := by simp [VL]
  refine ⟨VL K, hV, hV1, ?_⟩
  set g : ℝ → ℝ := fun ψ => supportFn K ψ - ⟪VL K, u ψ⟫ with hgdef
  have hgc : Continuous g := (continuous_supportFn hKc hne).sub (continuous_const.inner continuous_u)
  have hg0 : ∀ ψ, 0 ≤ g ψ := fun ψ => sub_nonneg.2 (le_supportFn hKc hV ψ)
  obtain ⟨ψs, hψs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2
    (show π / 2 ≤ be θ by simp only [be]; linarith)) hgc.continuousOn
  have hz : g ψs = 0 := by
    by_contra hne0
    have hm : 0 < g ψs := lt_of_le_of_ne (hg0 ψs) (Ne.symm hne0)
    set ε := g ψs / 2
    have hε : 0 < ε := by positivity
    have hq : (!₂[floorL K - ε, 0] : ℝ²) ∈ K := by
      refine (Set.ext_iff.1 hK.eq_iInter _).2 ⟨⟨by simp, by simp⟩, mem_iInter₂.2 fun ψ hψ => ?_⟩
      show ⟪_, u ψ⟫ ≤ supportFn K ψ
      have e : ⟪(!₂[floorL K - ε, 0] : ℝ²), u ψ⟫ = ⟪VL K, u ψ⟫ - ε * cos ψ := by
        rw [inner_u_decomp, inner_u_decomp]; simp [VL]; ring
      rw [e]
      rcases le_or_gt 0 (cos ψ) with hc | hc
      · nlinarith [le_supportFn hKc hV ψ]
      · have hψ1 : π / 2 < ψ := by
          by_contra hle
          push Not at hle
          have : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by
            have := hψ.1; linarith [pi_pos], hle⟩
          linarith
        have hgψ : g ψs ≤ g ψ := hmin (show ψ ∈ Icc (π / 2) (be θ) from ⟨hψ1.le, by
          have := hψ.2; simp only [be]; linarith⟩)
        have e2 : g ψ = supportFn K ψ - ⟪VL K, u ψ⟫ := rfl
        have hεd : g ψs = 2 * ε := by simp only [ε]; ring
        have := neg_one_le_cos ψ
        have : -(ε * cos ψ) ≤ ε := by nlinarith
        linarith
    have := C2076.P2052.sliceL_le hKc hq
    simp only [floorL] at this
    linarith
  have hψ1 : π / 2 < ψs := by
    rcases hψs.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hz
      simp only [hgdef, hK.supp_top, inner_u_pi_div_two, hV1] at hz
      norm_num at hz
  have hfl := supportFn_floor hK hg
  refine (Conc96.supportFn_eq_of_wedge hKc hne hV (a := ψs) (b := 3 * π / 2) ?_ ?_ ?_ ?_
    ⟨hψs.2, by simp only [be]; linarith⟩).symm
  · have := hψs.2; simp only [be] at this; linarith
  · linarith
  · simp only [hgdef] at hz; linarith
  · rw [inner_u_three_pi_div_two, hV1, hfl, neg_zero]

/-- The lower right corner: the right end `V_R` of the floor edge lies on the support line with
normal `α(0)`. -/
theorem exists_cornerR : ∃ p ∈ K, p 1 = 0 ∧ ⟪p, u (al θ 0)⟫ = supportFn K (al θ 0) := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hV := C2076.P2052.VR_mem hK hg
  have hV1 : VR K 1 = 0 := by simp [VR]
  refine ⟨VR K, hV, hV1, ?_⟩
  set g : ℝ → ℝ := fun ψ => supportFn K ψ - ⟪VR K, u ψ⟫ with hgdef
  have hgc : Continuous g := (continuous_supportFn hKc hne).sub (continuous_const.inner continuous_u)
  have hg0 : ∀ ψ, 0 ≤ g ψ := fun ψ => sub_nonneg.2 (le_supportFn hKc hV ψ)
  obtain ⟨ψs, hψs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2
    (show al θ 0 ≤ π / 2 by simp only [al]; linarith)) hgc.continuousOn
  have hz : g ψs = 0 := by
    by_contra hne0
    have hm : 0 < g ψs := lt_of_le_of_ne (hg0 ψs) (Ne.symm hne0)
    set ε := g ψs / 2
    have hε : 0 < ε := by positivity
    have hq : (!₂[floorR K + ε, 0] : ℝ²) ∈ K := by
      refine (Set.ext_iff.1 hK.eq_iInter _).2 ⟨⟨by simp, by simp⟩, mem_iInter₂.2 fun ψ hψ => ?_⟩
      show ⟪_, u ψ⟫ ≤ supportFn K ψ
      have e : ⟪(!₂[floorR K + ε, 0] : ℝ²), u ψ⟫ = ⟪VR K, u ψ⟫ + ε * cos ψ := by
        rw [inner_u_decomp, inner_u_decomp]; simp [VR]; ring
      rw [e]
      rcases le_or_gt (cos ψ) 0 with hc | hc
      · nlinarith [le_supportFn hKc hV ψ]
      · have hψ1 : ψ < π / 2 := by
          by_contra hle
          push Not at hle
          have : cos ψ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hle (by
            have := hψ.2; linarith [this])
          linarith
        have hgψ : g ψs ≤ g ψ := hmin (show ψ ∈ Icc (al θ 0) (π / 2) from ⟨by
          have := hψ.1; simp only [al]; linarith, hψ1.le⟩)
        have e2 : g ψ = supportFn K ψ - ⟪VR K, u ψ⟫ := rfl
        have hεd : g ψs = 2 * ε := by simp only [ε]; ring
        have := cos_le_one ψ
        have : ε * cos ψ ≤ ε := by nlinarith
        linarith
    have := C2076.P2052.le_sliceR hKc hq
    simp only [floorR] at this
    linarith
  have hψ1 : ψs < π / 2 := by
    rcases hψs.2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hz
      simp only [hgdef, hK.supp_top, inner_u_pi_div_two, hV1] at hz
      norm_num at hz
  have hfl : supportFn K (-(π / 2)) = 0 := by
    have h2 := supportFn_add_two_pi K (-(π / 2))
    rwa [show -(π / 2) + 2 * π = 3 * π / 2 by ring, supportFn_floor hK hg, eq_comm] at h2
  refine (Conc96.supportFn_eq_of_wedge hKc hne hV (a := -(π / 2)) (b := ψs) ?_ ?_ ?_ ?_
    ⟨by simp only [al]; linarith, hψs.1⟩).symm
  · have := hψs.1; simp only [al] at this; linarith
  · linarith
  · rw [inner_u_neg_pi_div_two, hV1, hfl, neg_zero]
  · simp only [hgdef] at hz; linarith

end Corners

/-! ## Minkowski combinations of grounded caps -/

/-- **Grounded caps form a convex domain** (the obtuse analogue of Lemma 9.1.3, last assertion):
for `π/2 < θ < π` and `0 ≤ λ ≤ 1`, the Minkowski combination `(1 − λ)K + λK'` of two grounded
caps is a grounded cap. The constraints are linear in the support functions; the gaps
`(β(θ), 3π/2)` and `(−π/2, α(0))` of the normal set `J ∪ {3π/2}` are handled by the lower corners
of the combination, the combinations of the lower corners of `K` and `K'`. -/
theorem isCapI_mix (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hK' : IsCapI θ K') (hg' : IsGrounded K') {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    IsCapI θ (mix l K K') ∧ IsGrounded (mix l K K') := by
  have hKc := hK.isCompact
  have hKc' := hK'.isCompact
  have hKn := hK.nonempty
  have hKn' := hK'.nonempty
  set M := mix l K K'
  have hMc : IsCompact M := isCompact_mix hKc hKc'
  have hMv : Convex ℝ M := convex_mix hK.convex hK'.convex
  have hMn : M.Nonempty := nonempty_mix hKn hKn'
  have hh := fun t => supportFn_mix hKc hKn hKc' hKn' hl0 hl1 t
  obtain ⟨cL, hcL, hcL1, hcLs⟩ := exists_cornerL h0 h1 hK hg
  obtain ⟨cL', hcL', hcL1', hcLs'⟩ := exists_cornerL h0 h1 hK' hg'
  obtain ⟨cR, hcR, hcR1, hcRs⟩ := exists_cornerR h0 h1 hK hg
  obtain ⟨cR', hcR', hcR1', hcRs'⟩ := exists_cornerR h0 h1 hK' hg'
  set CL := (1 - l) • cL + l • cL'
  set CR := (1 - l) • cR + l • cR'
  have hCL : CL ∈ M := mem_mix.2 ⟨cL, hcL, cL', hcL', rfl⟩
  have hCR : CR ∈ M := mem_mix.2 ⟨cR, hcR, cR', hcR', rfl⟩
  have hCL1 : CL 1 = 0 := by simp [CL, hcL1, hcL1']
  have hCR1 : CR 1 = 0 := by simp [CR, hcR1, hcR1']
  have hCLs : ⟪CL, u (be θ)⟫ = supportFn M (be θ) := by
    rw [hh, inner_add_left, inner_smul_left, inner_smul_left, hcLs, hcLs']; simp
  have hCRs : ⟪CR, u (al θ 0)⟫ = supportFn M (al θ 0) := by
    rw [hh, inner_add_left, inner_smul_left, inner_smul_left, hcRs, hcRs']; simp
  have hsub : M ⊆ Hstrip := by
    intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mix.1 hq
    have h1 := hK.subset ha
    have h2 := hK'.subset hb
    simp only [Hstrip, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨⟨hMv, hMc, hMn, hsub, ?_, ?_⟩, ⟨CL, hCL, hCL1⟩⟩
  · rw [hh, hK.supp_top, hK'.supp_top]; ring
  apply Subset.antisymm
  · exact subset_inter hsub (subset_iInter₂ fun ψ _ => subset_hpLe_supportFn hMc ψ)
  rintro p ⟨hpP, hpJ⟩
  have hpJ' : ∀ ψ ∈ Jθ θ, ⟪p, u ψ⟫ ≤ supportFn M ψ := fun ψ hψ => mem_iInter₂.1 hpJ ψ hψ
  have hp1 : 0 ≤ p 1 := hpP.1
  refine mem_of_forall_inner_le_supportFn hMc hMv hMn fun t => ?_
  rw [← Acute.u_toIcoMod t, ← Acute.supportFn_toIcoMod M t]
  set t' := toIcoMod two_pi_pos (-(π / 2)) t
  have ht' : t' ∈ Ico (-(π / 2)) (-(π / 2) + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hal : al θ 0 ∈ Jθ θ := al_mem_Jθ ⟨le_rfl, by linarith⟩
  have hbe : be θ ∈ Jθ θ := be_mem_Jθ ⟨by linarith, le_rfl⟩
  rcases le_or_gt t' (al θ 0) with h2 | h2
  · refine (inner_le_of_ends (c := CR) (a := -(π / 2)) (b := al θ 0) ?_ ?_ ⟨ht'.1, h2⟩ ?_ ?_).trans
      (le_supportFn hMc hCR _)
    · simp only [al]; linarith
    · simp only [al]; linarith
    · rw [inner_u_neg_pi_div_two, inner_u_neg_pi_div_two, hCR1]; linarith
    · rw [hCRs]; exact hpJ' _ hal
  rcases le_or_gt t' (be θ) with h3 | h3
  · exact hpJ' _ ⟨by simp only [al] at h2; linarith, by simp only [be] at h3; linarith⟩
  · refine (inner_le_of_ends (c := CL) (a := be θ) (b := 3 * π / 2) ?_ ?_
      ⟨h3.le, by linarith [ht'.2]⟩ ?_ ?_).trans (le_supportFn hMc hCL _)
    · simp only [be]; linarith
    · simp only [be]; linarith
    · rw [hCLs]; exact hpJ' _ hbe
    · rw [inner_u_three_pi_div_two, inner_u_three_pi_div_two, hCL1]; linarith

/-! ## `L_θ` is convex -/

variable {φ χ : ℝ} {B D B' D' : Set ℝ²}

theorem mix_subset {A A' C C' : Set ℝ²} (h : A ⊆ C) (h' : A' ⊆ C') {l : ℝ} :
    mix l A A' ⊆ mix l C C' := fun q hq => by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mix.1 hq
  exact mem_mix.2 ⟨a, h ha, b, h' hb, rfl⟩

theorem isConvexBody_mix {A A' : Set ℝ²} (h : IsConvexBody A) (h' : IsConvexBody A') {l : ℝ} :
    IsConvexBody (mix l A A') :=
  ⟨convex_mix h.convex h'.convex, isCompact_mix h.isCompact h'.isCompact,
    nonempty_mix h.nonempty h'.nonempty⟩

/-- **`L_θ` is convex** (Section 19.2, after Definition 19.2.1: "Since the constraints are linear
in the support functions, `L_θ` is convex under componentwise Minkowski combinations"). For
`π/2 < θ < π`, the componentwise Minkowski combination of two triples of `L_θ(φ, χ)` lies in
`L_θ(φ, χ)`. -/
theorem inTriplesI_mix (h0 : π / 2 < θ) (h1 : θ < π) (hP : InTriplesI θ φ χ K B D)
    (hP' : InTriplesI θ φ χ K' B' D') {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    InTriplesI θ φ χ (mix l K K') (mix l B B') (mix l D D') := by
  obtain ⟨hcap, hgr⟩ := isCapI_mix h0 h1 hP.cap hP.grounded hP'.cap hP'.grounded hl0 hl1
  have hK := fun t => supportFn_mix hP.cap.isCompact hP.cap.nonempty hP'.cap.isCompact
    hP'.cap.nonempty hl0 hl1 t
  have hB := fun t => supportFn_mix hP.body_B.isCompact hP.body_B.nonempty
    hP'.body_B.isCompact hP'.body_B.nonempty hl0 hl1 t
  have hD := fun t => supportFn_mix hP.body_D.isCompact hP.body_D.nonempty
    hP'.body_D.isCompact hP'.body_D.nonempty hl0 hl1 t
  have hl0' : 0 ≤ 1 - l := by linarith
  refine ⟨hcap, hgr, isConvexBody_mix hP.body_B hP'.body_B, isConvexBody_mix hP.body_D
    hP'.body_D, mix_subset hP.B_sub hP'.B_sub, mix_subset hP.D_sub hP'.D_sub,
    fun t ht => ?_, ?_, ?_, fun t ht => ?_, ?_, ?_⟩ <;> simp only [hK, hB, hD]
  · nlinarith [hP.wallB t ht, hP'.wallB t ht]
  · linear_combination (1 - l) * hP.wallB_left + l * hP'.wallB_left
  · linear_combination (1 - l) * hP.wallB_right + l * hP'.wallB_right
  · nlinarith [hP.wallD t ht, hP'.wallD t ht]
  · linear_combination (1 - l) * hP.wallD_left + l * hP'.wallD_left
  · linear_combination (1 - l) * hP.wallD_right + l * hP'.wallD_right

/-! ## Corollary 19.3.1 on the convex set `L_θ` -/

/-- **Corollary 19.3.1** (concavity with the arm correction): `Q_θ` and every `Q^pen_m`,
`m ∈ [φ, χ]`, are concave on the convex set `L_θ(φ, χ)`. For `π/2 < θ < π` and cuts
`0 < φ < χ < θ`: for any two triples `P = (K, B, D)`, `P' = (K', B', D')` of `L_θ`, the whole
Minkowski segment `P_λ = (1 − λ)P + λP'`, `λ ∈ [0, 1]`, lies in `L_θ`, and `λ ↦ Q_θ(P_λ)` and
`λ ↦ Q^pen_m(P_λ)` are concave on `[0, 1]`. -/
theorem corollary_19_3_1 (h0 : π / 2 < θ) (h1 : θ < π) (hφ0 : 0 < φ) (hφχ : φ < χ)
    (hχθ : χ < θ) (hP : InTriplesI θ φ χ K B D) (hP' : InTriplesI θ φ χ K' B' D') :
    (∀ l ∈ Icc (0 : ℝ) 1, InTriplesI θ φ χ (mix l K K') (mix l B B') (mix l D D')) ∧
    ConcaveOn ℝ (Icc 0 1) (fun l => QθI θ φ χ (mix l K K') (mix l B B') (mix l D D')) ∧
    ∀ m ∈ Icc φ χ, ConcaveOn ℝ (Icc 0 1)
      (fun l => Qpen θ φ χ m (mix l K K') (mix l B B') (mix l D D')) :=
  ⟨fun _ hl => inTriplesI_mix h0 h1 hP hP' hl.1 hl.2,
    Ch19C1931.corollary_19_3_1 h0 h1 hφ0 hφχ hχθ hP hP'⟩

end AngledSofa.Obtuse.PatternI.Ch19C1931B
