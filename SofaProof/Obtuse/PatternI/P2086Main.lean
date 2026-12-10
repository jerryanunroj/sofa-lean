import SofaProof.Obtuse.PatternI.P2086Props
import SofaProof.Obtuse.PatternI.S2088Defs
import SofaProof.Obtuse.PatternI.C2076ArmsMain
import SofaProof.Obtuse.PatternI.C2087L2
import SofaProof.Obtuse.PatternI.Ch20ThetaPlus

/-!
# Propositions 20.8.5 and 20.8.6: assembly

`armSys_of`: a cap satisfying the hypotheses of Section 20.8, for `π/2 < θ ≤ θc`, gives an
`ArmSys` for its arms, densities and corner height. It uses:
* the kinematics (19.5) on `[0, θ]` (`C2076.kin195`);
* Lemma 20.8.1 (`C2087L.lem2081_F`, `C2087L.lem2081_G`);
* the quantitative half of Lemma 20.8.2 (`C2087L.Lem2082V`, a hypothesis);
* (15.27), `θc < θ₊` (`θc_lt_thetaPlus`), for `|c| < √3 − 1`.

`prop2086_of`: Propositions 20.8.5 and 20.8.6 (`Prop2086`), from Lemma 20.8.2's quantitative
half, Lemma 20.8.4, and the abstract steps `Prop2085A` and `Prop2086A`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory

/-- `|cos θ| < √3 − 1` for `π/2 < θ ≤ θc`, from (15.27). -/
lemma neg_cos_lt_of_le_θc {θ : ℝ} (hθ : π / 2 < θ) (hc : θ ≤ θc) : -cos θ < √3 - 1 := by
  have h1 : θ < Obtuse.thetaPlus := hc.trans_lt θc_lt_thetaPlus
  have hpl : Obtuse.thetaPlus ≤ π := arccos_le_pi _
  have h3 : √3 - 1 ≤ 1 := by
    have : √3 ≤ 2 := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by norm_num)
    linarith
  have h4 : -1 ≤ -(√3 - 1) := by linarith [sqrt_nonneg 3, Real.sqrt_le_sqrt (show (1:ℝ) ≤ 3 by
    norm_num), sqrt_one]
  have hcos : cos Obtuse.thetaPlus = -(√3 - 1) := by
    rw [Obtuse.thetaPlus, cos_arccos h4 (by linarith [sqrt_nonneg 3])]
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hpl h1
  linarith

/-- The hypotheses of Section 20.8 give the abstract system `ArmSys`. -/
theorem armSys_of (h2082 : C2087L.Lem2082V) {θ : ℝ} (hθ : π / 2 < θ) (hc : θ ≤ θc)
    {K : Set ℝ²} (hK : Sec208Hyp θ K) :
    ArmSys θ (armF θ K) (armG θ K) (rhoAl θ K) (rhoBe K) (cornerH θ K) := by
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have h0 : 0 < θ := by linarith [pi_pos]
  obtain ⟨hFc, hGc, hraI, hrbI, hFk, hGk⟩ := C2076.kin195 θ hθ hπ K hK.regular
  have hV := h2082 θ hθ hc K hK
  exact
    { θ_gt := hθ
      θ_lt := hπ
      h_lt := neg_cos_lt_of_le_θc hθ hc
      Fc := hFc
      Gc := hGc
      raI := hraI
      rbI := hrbI
      ra_nn := fun t => ENNReal.toReal_nonneg
      rb_nn := fun t => ENNReal.toReal_nonneg
      Fk := hFk
      Gk := hGk
      F0 := hK.F0
      Gθ := hK.Gθ
      lawA := by
        filter_upwards [hK.law.1] with t ht htI using (ht htI).2
      lawB := by
        filter_upwards [hK.law.2] with t ht htI using (ht htI).2
      eq206 := hK.eq206
      qL := C2087L.lem2081_G h0 hπ hK.regular hFc hGc hrbI hGk
      qR := C2087L.lem2081_F h0 hπ hK.regular hFc hGc hraI hFk
      startL := hV.1
      startR := hV.2 }

/-- **Propositions 20.8.5 and 20.8.6** (`Prop2086`), from the quantitative half of
Lemma 20.8.2, Lemma 20.8.4, and the abstract forms of Propositions 20.8.5 and 20.8.6. -/
theorem prop2086_of (h2082 : C2087L.Lem2082V) (h2084 : Lem2084A) (h2085 : Prop2085A)
    (h2086 : Prop2086A) : Prop2086 := by
  intro θ hθ hc K hK
  have S := armSys_of h2082 hθ hc hK
  obtain ⟨φF, χG, h85⟩ := h2085 θ _ _ _ _ _ S (h2084 θ _ _ _ _ _ S)
  exact ⟨φF, χG, h2086 θ _ _ _ _ _ S φF χG h85⟩

end AngledSofa.Obtuse.PatternI.P2086
