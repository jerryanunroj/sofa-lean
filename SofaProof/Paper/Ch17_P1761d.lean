import SofaProof.Paper.Ch17_P1761c
import SofaProof.Teardrop.Main
import SofaProof.Monotonicity.Teardrop

/-!
# Proposition 17.6.1(d) (The teardrop cap), the full chain

Printed (d): "`K_T ∖ N(K_T) = T_θ` and `Q(d_T) = Q_II(K_T) = A(K_T) = T(θ)`."

The pieces are proved separately: `prop1761d` (`K_T ∖ N(K_T) = T_θ`), Lemma 17.5.1
(`Lem1751.lem1751`: `Q_II(K_d) = Q(d)` for a smooth cap datum `d`), Proposition 17.6.1(a)
(`P1761.prop1761a`: `d_T` is a smooth cap and `K_{d_T} = K_T`), Proposition 17.6.1(c)
(`P1761c.prop1761c`: `Q(d_T) = T(θ)`), and the teardrop area `|T_θ| = T(θ)`
(`Teardrop.obtuseBounds_tearArea'`). Here they are combined into one statement, for
`π/2 < θ < π` (the range of Chapter 17). `Q(d)` is `Lem1751.Qd` (the signed area of the boundary
path of Lemma 17.5.1); its closed form `E_II` (`P1761c.EII`, `P1761c.Qd_eq_EII`) is also included. Since
`A(K) = |K ∖ N(K)|` is a measure, the equality `A(K_T) = T(θ)` is stated both in `ℝ≥0∞`
(`A(K_T) = ofReal T(θ)`, with `T(θ) > 0`) and in `ℝ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.P1761d

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.P1761
open scoped ENNReal

/-- **Proposition 17.6.1(d)**, as printed (`π/2 < θ < π`): `K_T ∖ N(K_T) = T_θ` and
`Q(d_T) = Q_II(K_T) = A(K_T) = T(θ)`, where `A(K_T) = |K_T ∖ N(K_T)|` is finite with real value
`T(θ)`; also `E_II(d_T) = T(θ)`. -/
theorem prop1761d_chain {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    capT θ \ nicheII (capT θ) θ = teardrop θ ∧
      Lem1751.Qd θ (aT θ) (bT θ) = QII (capT θ) θ ∧
      QII (capT θ) θ = (areaII (capT θ) θ).toReal ∧
      (areaII (capT θ) θ).toReal = Tarea θ ∧
      areaII (capT θ) θ = ENNReal.ofReal (Tarea θ) ∧ 0 < Tarea θ ∧
      P1761c.EII θ (aT θ) (bT θ) = Tarea θ := by
  have hd := (prop1761a h0 h1)
  have hD : Lem1751.capD θ (aT θ) (bT θ) = capT θ := hd.2.2.2.2.2.2.2.2.1
  have hL := Lem1751.lem1751 h0 h1 hd.1
  have hQ : QII (capT θ) θ = Lem1751.Qd θ (aT θ) (bT θ) := by
    rw [← hD]; exact hL.2.2.2.2.2.2.2.2.2
  have hc := P1761c.prop1761c h0 h1
  have hN := prop1761d θ h0 h1
  have hA : areaII (capT θ) θ = ENNReal.ofReal (Tarea θ) := by
    rw [areaII, hN, Teardrop.obtuseBounds_tearArea' θ h0.le h1]
  have hpos : 0 < Tarea θ := Monotonicity.Tarea_pos h0.le h1
  have hAr : (areaII (capT θ) θ).toReal = Tarea θ := by
    rw [hA, ENNReal.toReal_ofReal hpos.le]
  refine ⟨hN, hQ.symm, ?_, hAr, hA, hpos, hc.2.2.2⟩
  rw [hAr, hQ, hc.2.2.1]

end AngledSofa.Obtuse.P1761d
