import SofaProof.Obtuse.PatternI.S1911Lem1911

/-!
# The contact step of Lemma 19.5.4(b)

`ContactV1954 θ` (`S1959Lem1954.lean`): for a structured maximizer with zeros `φ_F`, `χ_G`
(Definition 19.5.1, (K4)), `c_α(t) = V_R` for `0 ≤ t ≤ max φ_F 0` and `c_β(t) = V_L` for
`min χ_G θ ≤ t ≤ θ`, in the form `V_R · u_α(t) = a(t)` and `V_L · u_β(t) = b(t)`.

The proof: `ρ_α = 0` a.e. on `[0, φ_F)` by (K4), and `σ_K` is absolutely continuous there
(regularity), so `σ_K((α(0), α(t)]) = 0`. The chord is at most the arc,
`‖v⁺(α(t)) − v⁺(α(0))‖ ≤ σ_K((α(0), α(t)])` (`norm_vtxP_sub_le`), so the vertex does not move:
`v⁺(α(t)) = v⁺(α(0)) = V_R`, since the face `e_K(α(0))` is the point `V_R` (Lemma 20.5.1 and
no atom at `α(0)`; this is (19.2)). The mirror argument uses `‖v⁻(β(θ)) − v⁺(β(t))‖ ≤
σ_K((β(t), β(θ)))` (`norm_vtxM_sub_vtxP_le`).

## Main statements

* `contactV1954 : ∀ θ, π/2 < θ → θ ≤ θc → ContactV1954 θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse C2076 C2076.Arms
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- If `σ_K` is absolutely continuous on `T ⊇ S` and its density vanishes a.e. on `S`, then
`σ_K(S) = 0`. -/
theorem sigmaK_eq_zero_of_rnDeriv {T S : Set ℝ} (hT : MeasurableSet T)
    (hac : (sigmaK K).restrict T ≪ volume) (hS : MeasurableSet S) (hST : S ⊆ T)
    (h0 : ∀ᵐ ψ, ψ ∈ S → ((sigmaK K).rnDeriv volume ψ).toReal = 0) : sigmaK K S = 0 := by
  rw [← setLIntegral_rnDeriv_eq hT hac hS hST]
  have : ∫⁻ x in S, (sigmaK K).rnDeriv volume x = ∫⁻ _x in S, 0 := by
    refine setLIntegral_congr_fun_ae hS ?_
    filter_upwards [h0, Measure.rnDeriv_lt_top (sigmaK K) volume] with ψ hψ hlt hψS
    rcases (ENNReal.toReal_eq_zero_iff _).1 (hψ hψS) with h | h
    · exact h
    · exact absurd h hlt.ne
  rw [this, lintegral_zero]

/-- The vertex is fixed on an arc that carries no mass: if `σ_K((x, y]) = 0`, then
`h_K(y) = v⁺(x) · u(y)`. -/
theorem supportFn_eq_of_sigmaK_Ioc (hKc : IsCompact K) (hne : K.Nonempty) {x y : ℝ} (hxy : x ≤ y)
    (h0 : sigmaK K (Ioc x y) = 0) : supportFn K y = ⟪vtxP K x, u y⟫ := by
  have h := norm_vtxP_sub_le hKc hne hxy
  rw [← sigmaK_Ioc_toReal hKc hne hxy, h0, ENNReal.toReal_zero] at h
  have he : vtxP K y = vtxP K x := sub_eq_zero.1 (norm_le_zero_iff.1 h)
  rw [← he, inner_vtxP_u]

/-- The mirror statement with the left vertex: if `σ_K((x, y]) = 0` with `x < y`, then
`h_K(x) = v⁻(y) · u(x)`. -/
theorem supportFn_eq_of_sigmaK_Ioc' (hKc : IsCompact K) (hne : K.Nonempty) {x y : ℝ} (hxy : x < y)
    (h0 : sigmaK K (Ioc x y) = 0) : supportFn K x = ⟪vtxM K y, u x⟫ := by
  have h := norm_vtxM_sub_vtxP_le hKc hne hxy
  have h' := sigmaK_Ioc_toReal hKc hne hxy.le
  rw [h0, ENNReal.toReal_zero] at h'
  have hl := edgeLength_nonneg hKc hne y
  have he : vtxM K y = vtxP K x := sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  rw [he, inner_vtxP_u]

/-- The contact step, for `π/2 < θ < π`. -/
theorem contactV1954_of_lt_pi (h1 : π / 2 < θ) (h2 : θ < π) : ContactV1954 θ := by
  intro K hK φF χG hZ
  have hθ : 0 < θ := by linarith [pi_pos]
  have hR := hK.regular
  have hKc := hR.isCap.isCompact
  have hne := hR.isCap.nonempty
  have hcv := hR.isCap.convex
  have hT : MeasurableSet (Jθ θ \ {π / 2}) := measurableSet_Icc.diff (measurableSet_singleton _)
  obtain ⟨-, hVR, hVL, -, -⟩ := lem2051 θ h1 h2 K hR.isCap hR.grounded
  have hα0 : al θ 0 ∈ Jθ θ \ {π / 2} := ⟨al_mem_Jθ ⟨le_rfl, hθ.le⟩, by
    simp only [al, mem_singleton_iff]; linarith⟩
  have hβθ : be θ ∈ Jθ θ \ {π / 2} := ⟨be_mem_Jθ ⟨hθ.le, le_rfl⟩, by
    simp only [be, mem_singleton_iff]; linarith⟩
  obtain ⟨hφ, hχ, -, -, hρa, hρb⟩ := hZ
  constructor
  · -- `c_α = V_R` on `[0, max φ_F 0]`
    have hsing := edge_eq_singleton hKc hne hcv (edgeLength_eq_zero_of_ac hKc hne hR.ac hα0)
    have hVv : vRI K = vtxP K (al θ 0) := by
      have := hVR; rw [hsing, mem_singleton_iff] at this; exact this
    intro t ht
    have htθ : t < θ := ht.2.trans_lt (max_lt (by linarith) hθ)
    have hS : Ioc (al θ 0) (al θ t) ⊆ Jθ θ \ {π / 2} := by
      intro ψ hψ
      simp only [al, mem_Ioc] at hψ
      refine ⟨⟨by linarith, by linarith⟩, fun he => ?_⟩
      rw [mem_singleton_iff] at he; linarith
    have h0 : sigmaK K (Ioc (al θ 0) (al θ t)) = 0 := by
      refine sigmaK_eq_zero_of_rnDeriv hT hR.ac measurableSet_Ioc hS ?_
      filter_upwards [C2076.ae_comp_add (-(π / 2 - θ)) hρa,
        (countable_singleton (al θ φF)).ae_notMem volume] with ψ hψ hne' hψS
      simp only [al, mem_Ioc] at hψS
      rw [mem_singleton_iff] at hne'
      have hsφ : ψ + -(π / 2 - θ) < φF := by
        rcases le_total φF 0 with h | h
        · rw [max_eq_right h] at ht; linarith [ht.2]
        · rw [max_eq_left h] at ht
          refine lt_of_le_of_ne (by linarith [ht.2]) fun he => hne' ?_
          simp only [al]; linarith
      have := hψ ⟨by linarith, hsφ⟩
      rwa [rhoAl, al, show ψ + -(π / 2 - θ) + (π / 2 - θ) = ψ by ring] at this
    rw [supportFn_eq_of_sigmaK_Ioc hKc hne (by simp only [al]; linarith [ht.1]) h0, hVv]
  · -- `c_β = V_L` on `[min χ_G θ, θ]`
    have hsing := edge_eq_singleton hKc hne hcv (edgeLength_eq_zero_of_ac hKc hne hR.ac hβθ)
    have hVv : vLI K = vtxM K (be θ) := by
      have h1' := hVL; have h2' := vtxM_mem_edge hKc hne (be θ)
      rw [hsing, mem_singleton_iff] at h1' h2'
      exact h1'.trans h2'.symm
    intro t ht
    rcases eq_or_lt_of_le ht.2 with he | hlt
    · rw [he]; exact hVL.2
    have ht0 : 0 < t := lt_of_lt_of_le (lt_min (by linarith) hθ) ht.1
    have hS : Ioc (be t) (be θ) ⊆ Jθ θ \ {π / 2} := by
      intro ψ hψ
      simp only [be, mem_Ioc] at hψ
      refine ⟨⟨by linarith, by linarith⟩, fun he => ?_⟩
      rw [mem_singleton_iff] at he; linarith
    have h0 : sigmaK K (Ioc (be t) (be θ)) = 0 := by
      refine sigmaK_eq_zero_of_rnDeriv hT hR.ac measurableSet_Ioc hS ?_
      filter_upwards [C2076.ae_comp_add (-(π / 2)) hρb] with ψ hψ hψS
      simp only [be, mem_Ioc] at hψS
      have hχ' : χG < ψ + -(π / 2) := by
        rcases le_total χG θ with h | h
        · rw [min_eq_left h] at ht; linarith [ht.1]
        · rw [min_eq_right h] at ht; linarith [ht.1]
      have := hψ ⟨hχ', by linarith⟩
      rwa [rhoBe, be, show ψ + -(π / 2) + π / 2 = ψ by ring] at this
    rw [supportFn_eq_of_sigmaK_Ioc' hKc hne (by simp only [be]; linarith) h0, hVv]

/-- The contact step of **Lemma 19.5.4(b)** for `π/2 < θ ≤ θc`. -/
theorem contactV1954 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ContactV1954 θ := fun _ h1 hc =>
  contactV1954_of_lt_pi h1 (hc.trans_lt (θc_lt_θq.trans θq_lt_pi))

end AngledSofa.Obtuse.PatternI
