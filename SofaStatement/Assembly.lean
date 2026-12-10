import SofaStatement.MainTheorem
import SofaStatement.GerverPath
import SofaStatement.Normalization

/-!
# Conditional assembly

This file proves how the paper's component claims combine. Each missing mathematical
input is an explicit argument. The independent proof target is `FullStatement`.
-/

noncomputable section
namespace AngledSofa
open Real MeasureTheory

/-- Assemble the main theorem from the parameter, area and equality results. -/
theorem mainTheorem (pa : AcuteParameters) (po : ObtuseParameters) (pg : GerverParameters)
    (ba : AcuteBounds) (bo : ObtuseBounds) (u : EqualityCases) : MainTheoremStatement := by
  refine ⟨pa, po, pg, (theta1Spec_θ₁ po).2.2, Bridge.G_eq_gerverFormula pa pg,
    fun _ h₀ h₁ => paperConstant_eq_sofaConstant h₀ h₁,
    fun θ h₀ h₁ => ?_, fun θ h₀ h₁ => ?_, fun θ h₀ h₁ => ?_, fun θ h₀ h₁ => ?_,
    fun θ s hs => ?_, u.distinct⟩
  · obtain ⟨hm, hv⟩ := G_optimal pa ba h₀ (h₁.trans (φStar_lt_pi_div_two pa).le)
    exact ⟨hm, hv.symm, (ba.one θ h₀ h₁).2.2⟩
  · obtain ⟨hm, hv⟩ := G_optimal pa ba ((φStar_pos pa).trans h₀) h₁
    exact ⟨hm, hv.symm⟩
  · obtain ⟨hm, hv⟩ := Gobtuse_optimal po bo h₀ h₁
    exact ⟨hm, hv.symm⟩
  · exact ⟨bo.tearMoves θ ((pi_div_two_lt_θc po).trans_le h₀).le h₁,
      (bo.tearOptimal θ h₀ h₁).symm⟩
  · obtain ⟨-, -, -, v, m, hm⟩ := hs
    have placed : ∃ m, IsMovingSofa θ ((fun z => z + v) '' s) m := ⟨m, hm⟩
    refine ⟨fun h₀ h₁ => ?_, fun h₀ h₁ => ?_, fun h => ?_, fun h₀ h₁ => ?_⟩
    · simpa only [volume_translate, congruent_translate_iff] using u.acute θ h₀ h₁ _ placed
    · simpa only [volume_translate, congruent_translate_iff] using u.obtuse θ h₀ h₁ _ placed
    · subst θ
      simpa only [volume_translate, congruent_translate_iff] using u.crossing _ placed
    · simpa only [volume_translate, congruent_translate_iff] using u.teardropOnly θ h₀ h₁ _ placed

/-- In addition to the main theorem's inputs, only strict monotonicity is needed. -/
theorem fullStatement_of_components (pa : AcuteParameters) (po : ObtuseParameters)
    (pg : GerverParameters) (ba : AcuteBounds) (bo : ObtuseBounds) (u : EqualityCases)
    (hm : MonotonicityStatement) : FullStatement :=
  ⟨mainTheorem pa po pg ba bo u, hm, hardestCorner po bo hm⟩

end AngledSofa
