import SofaProof.Obtuse.PatternI.C2076Floor
import SofaProof.Obtuse.PatternI.C2076Prop2052

/-!
# Theorem 20.7.5 (no end atoms): the reduction

`thm2075_of` proves Theorem 20.7.5 from Theorem 20.2.3 (for groundedness), Proposition 20.7.2
(the unit chord), Lemma 20.7.3 (the top edge against the surviving floor), Lemma 20.7.4 (proved,
`lem2074`), (15.27), and four named steps of the printed proof:

* `Floor2075` (in `C2076Floor.lean`): `w_p ≥ min_{0≤t≤δ} (sec(δ − t) + tan(t/2))`.
* `SurvFloor2075`: the surviving floor lies in the `β`-strip at `v`, so
  `H¹(S_K ∩ {z₂ = 0}) ≤ csc v` for `v = u`, and for `π/2 ≤ v ≤ u` with
  `cos v + s sin v ≤ B`.
* `Disp2075`: the displacement of the inner wall, `w_p − ℓ_top ≤ X(δ) ≤ 3A`,
  `A = B(D − 1)/4 · (1 − x₀/δ)`.
* `Refl2075`: the hypotheses of Section 20.7 are invariant under the reflection
  `(x, y) ↦ (−x, y)`, which exchanges the faces `e_K(α(0))` and `e_K(β(θ))` ("Reflection excludes
  `β(θ)` as well").

The proved part is the comparison at the end of the printed proof. The two widths satisfy (20.11),
`w_p ≥ L(δ)` and `ℓ_top ≤ L(x₀)`. By convexity of `L`, `w_p − ℓ_top ≥ (1 − x₀/δ)(L(δ) − 1)`.
This exceeds `3A` by (20.10), against `Disp2075`. An `α(0)`-atom has its upper end at positive
height (`high_of_atom`), so Proposition 20.7.2 applies.

## Main statements

* `T2075.high_of_atom`: a face `e_K(α(0))` of positive length has `p₂ > 0`.
* `T2075.top_le`: `ℓ_top ≤ L(x₀)`, the second half of (20.11).
* `T2075.no_alpha_atom`: no atom at `α(0)`.
* `thm2075_of`: **Theorem 20.7.5**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- **The surviving floor in a `β`-strip** (proof of Theorem 20.7.5): "every point `z` of the floor
edge has `A_z(u) < 0` … Thus the surviving floor lies in the `β`-strip at `u`, giving
`ℓ_top ≤ csc u` by Lemma 20.7.3. We can follow the surviving floor backward while the strips are
disjoint. In fact `ℓ_top ≤ csc v` if `π/2 ≤ v ≤ u`, `B ≥ cos v + s sin v`." Here `B = sin δ`,
`δ = θ − π/2`. We state the bound on the surviving floor, before Lemma 20.7.3 is applied. -/
def SurvFloor2075 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (K S : Set ℝ²) (u₀ : ℝ), Atom2075 θ K S u₀ →
    ∀ v : ℝ, π / 2 ≤ v → v ≤ u₀ → (v = u₀ ∨ cos v + sin θ * sin v ≤ sin (θ - π / 2)) →
      Measure.hausdorffMeasure 1 ((K \ nicheI θ K) ∩ {z | z 1 = 0}) ≤ ENNReal.ofReal (1 / sin v)

/-- **The displacement of the inner wall** (proof of Theorem 20.7.5): "`w_p − ℓ_top ≤ X(δ)` …
Together the two signs give `X(δ) ≤ 3A`", with `w_p = p₁ − T_{L,1}`, `B = sin δ`, `D = sec δ`,
`x₀ = u − π/2` and `A = B(D − 1)/4 · (1 − x₀/δ)` (20.12). -/
def Disp2075 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (K S : Set ℝ²) (u₀ : ℝ), Atom2075 θ K S u₀ →
    (vtxP K (al θ 0) 0 - topL K) - topLen K ≤
      3 * (sin (θ - π / 2) * (1 / cos (θ - π / 2) - 1) / 4 *
        (1 - (u₀ - π / 2) / (θ - π / 2)))

/-- **Reflection** (end of the proof of Theorem 20.7.5: "Reflection excludes `β(θ)` as well"):
the hypotheses of Section 20.7 are invariant under `(x, y) ↦ (−x, y)`, which carries
`e_K(β(θ))` to `e_{K'}(α(0))`. -/
def Refl2075 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S → AppSeq2023 θ K →
    UnsepMax θ (reflectX K) (reflectX S) ∧ AppSeq2023 θ (reflectX K) ∧
      edgeLength (reflectX K) (al θ 0) = edgeLength K (be θ)

namespace T2075

variable {θ : ℝ} {K : Set ℝ²}

/-- A face `e_K(α(0))` of positive length has its upper end above the floor. -/
theorem high_of_atom (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hl : 0 < edgeLength K (al θ 0)) : 0 < vtxP K (al θ 0) 1 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hV := P2052.VR_edge h0 h1 hK hg
  have hle := edgeMin_le_inner_v hK.isCompact hV
  have e := congrArg (fun z : ℝ² => z 1) (eq_of_mem_edge hV)
  have hct : v (al θ 0) 1 = sin θ := by
    rw [v_coord_one, al, zero_add, cos_pi_div_two_sub]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hct] at e
  have hVR1 : VR K 1 = 0 := rfl
  have hP : vtxP K (al θ 0) 1 =
      supportFn K (al θ 0) * u (al θ 0) 1 + edgeMax K (al θ 0) * sin θ := by
    simp only [vtxP, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hct]
  have hM := (hK.subset (vtxM_mem hK.isCompact hK.nonempty (al θ 0))).1
  have hM1 : vtxM K (al θ 0) 1 =
      supportFn K (al θ 0) * u (al θ 0) 1 + edgeMin K (al θ 0) * sin θ := by
    simp only [vtxM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hct]
  unfold edgeLength at hl
  rw [hP]
  nlinarith [mul_lt_mul_of_pos_right hl hs]

theorem sin_δ_lt (hb : Bounds1527) (h0 : π / 2 < θ) (h1 : θ ≤ θc) :
    sin (θ - π / 2) < √3 - 1 := by
  have hP : thetaPlus ≤ π := arccos_le_pi _
  have h3b : √3 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h3a : 1 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hcP : cos thetaPlus = -(√3 - 1) := cos_arccos (by linarith) (by linarith)
  have hcos : cos thetaPlus < cos θ :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hP (h1.trans_lt hb.2.1)
  rw [sin_sub_pi_div_two]; linarith

theorem lt_pi (hb : Bounds1527) (h1 : θ ≤ θc) : θ < π := by
  have hP : thetaPlus < π := by
    have h3a : √3 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
    unfold thetaPlus
    rw [arccos_lt_pi]; linarith
  exact (h1.trans_lt hb.2.1).trans hP

theorem Lfun_zero : Lfun 0 = 1 := by
  rw [L2074.Lfun_eq le_rfl (by linarith [pi_pos]), min_eq_left L2074.δstar_pos.le]; simp

/-- `ℓ_top ≤ L(x₀)`, the second half of (20.11): "For the top bound take
`v = π/2 + min(x₀, δ*)`. At `v = u` use the strip at `u`. Otherwise the floor test applies
because `cos v + s sin v ≤ −sin δ* + cos² δ* = sin δ* < B`." -/
theorem top_le (h2073 : Lem2073) (hS : SurvFloor2075) (h0 : π / 2 < θ) (h1 : θ ≤ θc)
    (hπ : θ < π) {S : Set ℝ²} {u₀ : ℝ} (hA : Atom2075 θ K S u₀) :
    topLen K ≤ Lfun (u₀ - π / 2) := by
  have hu := hA.mem
  set x₀ := u₀ - π / 2 with hx₀
  set m := min x₀ δstar with hm
  have hm0 : 0 ≤ m := le_min (by linarith [hu.1]) L2074.δstar_pos.le
  have hmx : m ≤ x₀ := min_le_left _ _
  have hmδ : m ≤ δstar := min_le_right _ _
  have hcm : 0 < cos m := L2074.cos_pos_of hm0 (hmδ.trans_lt L2074.δstar_lt)
  have hv : sin (m + π / 2) = cos m := sin_add_pi_div_two m
  have hcond : m + π / 2 = u₀ ∨
      cos (m + π / 2) + sin θ * sin (m + π / 2) ≤ sin (θ - π / 2) := by
    rcases le_total x₀ δstar with h | h
    · left; rw [hm, min_eq_left h, hx₀]; ring
    · right
      rw [hm, min_eq_right h, cos_add_pi_div_two, sin_add_pi_div_two]
      have hθ : sin θ = cos (θ - π / 2) := by rw [cos_sub_pi_div_two]
      have hδd : δstar ≤ θ - π / 2 := by linarith [hu.2]
      have hcc : cos (θ - π / 2) ≤ cos δstar :=
        cos_le_cos_of_nonneg_of_le_pi L2074.δstar_pos.le (by linarith [pi_pos]) hδd
      have hc0 : 0 < cos δstar :=
        L2074.cos_pos_of L2074.δstar_pos.le L2074.δstar_lt
      have hss : sin δstar ≤ sin (θ - π / 2) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [L2074.δstar_pos, pi_pos])
          (by linarith) hδd
      have hsq := L2074.cos_sq_δstar
      have hsd := L2074.sin_δstar
      rw [hθ]
      nlinarith [mul_le_mul_of_nonneg_right hcc hc0.le]
  have hH := hS θ h0 h1 K S u₀ hA (m + π / 2) (by linarith) (by linarith) hcond
  have hT := h2073 θ h0 h1 K S hA.unsep hA.seq
  rw [hv] at hH
  have hle : topLen K ≤ 1 / cos m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hT.trans hH)
  rw [L2074.Lfun_eq (by linarith [hu.1]) (by linarith [hu.2])]
  rw [← hm]
  linarith

/-- **No atom at `α(0)`** (proof of Theorem 20.7.5). -/
theorem no_alpha_atom (hb : Bounds1527) (h2023 : Thm2023) (h2072 : Prop2072) (h2073 : Lem2073)
    (hF : Floor2075) (hS : SurvFloor2075) (hD : Disp2075) (h0 : π / 2 < θ) (h1 : θ ≤ θc)
    {S : Set ℝ²} (hU : UnsepMax θ K S) (hseq : AppSeq2023 θ K) :
    edgeLength K (al θ 0) = 0 := by
  have hπ := lt_pi hb h1
  obtain ⟨hcap, hg, -, -⟩ := h2023 θ h0 h1 K hseq
  have hnn := edgeMin_le_edgeMax hcap.isCompact hcap.nonempty (al θ 0)
  by_contra hne
  have hpos : 0 < edgeLength K (al θ 0) :=
    lt_of_le_of_ne (sub_nonneg.2 hnn) (Ne.symm hne)
  have hh := high_of_atom h0 hπ hcap hg hpos
  obtain ⟨u₀, hu, hchord, hhid, hdmax, hdle, hht⟩ := h2072 θ h0 h1 K S hU hseq hh
  have hA : Atom2075 θ K S u₀ := ⟨hU, hseq, hh, hu, hchord, hhid, hdmax, hdle, hht⟩
  have hW := Floor.floor2075_lfun hF h0 h1 hπ hA
  have hT := top_le h2073 hS h0 h1 hπ hA
  have hDisp := hD θ h0 h1 K S u₀ hA
  set δ := θ - π / 2 with hδ
  set x₀ := u₀ - π / 2 with hx₀
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < π / 2 := by linarith
  have hx0 : 0 < x₀ := by linarith [hu.1]
  have hxδ : x₀ < δ := by linarith [hu.2]
  obtain ⟨hconv, -, -, -, -, h2010⟩ := lem2074 δ hδ0 hδ1 (sin_δ_lt hb h0 h1)
  set a := 1 - x₀ / δ with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, div_lt_one hδ0]; exact hxδ
  have hcx := hconv.2 (⟨le_rfl, hδ0.le⟩ : (0 : ℝ) ∈ Icc 0 δ) (⟨hδ0.le, le_rfl⟩ : δ ∈ Icc 0 δ)
    ha0.le (div_nonneg hx0.le hδ0.le) (show a + x₀ / δ = 1 by rw [ha]; ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Lfun_zero, mul_one] at hcx
  rw [div_mul_cancel₀ _ hδ0.ne'] at hcx
  have key := mul_lt_mul_of_pos_left h2010 ha0
  nlinarith

end T2075

open T2075 in
/-- **Theorem 20.7.5** (no end atoms), from Theorem 20.2.3, Proposition 20.7.2, Lemma 20.7.3,
(15.27) and the named steps `Floor2075`, `SurvFloor2075`, `Disp2075`, `Refl2075` of the printed
proof. Lemma 20.7.4 is `lem2074`. -/
theorem thm2075_of (hb : Bounds1527) (h2023 : Thm2023) (h2072 : Prop2072) (h2073 : Lem2073)
    (hF : Floor2075) (hS : SurvFloor2075) (hD : Disp2075) (hR : Refl2075) : Thm2075 := by
  intro θ h0 h1 K S hU hseq
  refine ⟨no_alpha_atom hb h2023 h2072 h2073 hF hS hD h0 h1 hU hseq, ?_⟩
  obtain ⟨hU', hseq', he⟩ := hR θ h0 h1 K S hU hseq
  rw [← he]
  exact no_alpha_atom hb h2023 h2072 h2073 hF hS hD h0 h1 hU' hseq'

end AngledSofa.Obtuse.PatternI.C2076
