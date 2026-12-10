import SofaProof.Obtuse.PatternI.C2077Floor
import SofaProof.Obtuse.PatternI.C2076Thm2042Main
import SofaProof.Obtuse.PatternI.S1911Contact

/-!
# The contacts stay at `p` and `T_L` (`Contact2075`)

"By (20.6) and absolute continuity of both contact arcs in the interior, the contacts stay at `p`,
`T_L` until `q₂` returns to zero" (proof of Theorem 20.7.5).

Under the hypotheses of Proposition 20.6.7, Theorem 20.4.2(a) applies (`Sec208Open`): `σ_K` is
absolutely continuous on `α((0, θ)) ∪ β((0, θ))`, and (20.6) holds a.e. on `(0, θ)`. If `q₂ < 0`
on `(0, t₁)`, the densities `ρ_α`, `ρ_β` vanish a.e. there, so `σ_K((α(0), α(t)]) = 0` and
`σ_K((β(0), β(t)]) = 0` for `0 < t < t₁`. The chord is at most the arc, so the vertices do not
move: `h_K(α(t)) = v⁺_K(α(0)) · u_α(t) = p · u_α(t)` and `h_K(β(t)) = v⁺_K(β(0)) · u_β(t) =
T_L · u_β(t)` (`supportFn_eq_of_sigmaK_Ioc`).

## Main statements

* `Ct2075.vtxP_top`: `v⁺_K(π/2) = T_L = (T_{L,1}, 1)`.
* `contact2075_of`: `Contact2075` from Theorem 20.2.3 and Proposition 20.6.7, with
  Theorem 20.4.2(a) proved (`thm2042a`).
* `floor2075_of'`: `Floor2075` from Theorem 20.2.3 and Proposition 20.6.7.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Ct2075

variable {θ : ℝ} {K : Set ℝ²}

/-- The left end of the top edge `T_L = (T_{L,1}, 1)` lies in `K`. -/
theorem topL_mem (hK : IsCapI θ K) : (!₂[topL K, 1] : ℝ²) ∈ K := by
  have hKc := hK.isCompact
  obtain ⟨z, hz, hze⟩ := exists_supportFn_eq hKc hK.nonempty (π / 2)
  rw [inner_u_pi_div_two, hK.supp_top] at hze
  have hne : (sliceX K 1).Nonempty := ⟨z 0, by
    show (!₂[z 0, 1] : ℝ²) ∈ K
    have e : z = !₂[z 0, 1] := by ext i; fin_cases i <;> simp [hze]
    rw [← e]; exact hz⟩
  exact (P2052.isCompact_sliceX hKc 1).sInf_mem hne

/-- `v⁺_K(π/2) = T_L`. -/
theorem vtxP_top (hK : IsCapI θ K) : vtxP K (π / 2) = !₂[topL K, 1] := by
  have hKc := hK.isCompact
  have hT := topL_mem hK
  have hTe : (!₂[topL K, 1] : ℝ²) ∈ edge K (π / 2) := by
    refine ⟨hT, ?_⟩
    show ⟪(!₂[topL K, 1] : ℝ²), u (π / 2)⟫ = supportFn K (π / 2)
    rw [inner_u_pi_div_two, hK.supp_top]; simp
  have hle := inner_v_le_edgeMax hKc hTe
  have hm := F2075.edgeMax_top_le hK
  have hv : ⟪vtxP K (π / 2), v (π / 2)⟫ = edgeMax K (π / 2) := inner_vtxP_v K _
  have hP := vtxP_mem_edge hKc hK.nonempty (π / 2)
  have h1 : vtxP K (π / 2) 1 = 1 := by
    have := hP.2
    change ⟪vtxP K (π / 2), u (π / 2)⟫ = supportFn K (π / 2) at this
    rwa [inner_u_pi_div_two, hK.supp_top] at this
  rw [inner_eq] at hle hv
  simp only [v_coord_zero, v_coord_one, sin_pi_div_two, cos_pi_div_two] at hle hv
  simp at hle
  ext i; fin_cases i
  · simp; linarith
  · simp [h1]

theorem measurableSet_arcs (θ : ℝ) :
    MeasurableSet (al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ) := by
  have e1 : al θ '' Ioo 0 θ = Ioo (0 + (π / 2 - θ)) (θ + (π / 2 - θ)) :=
    image_add_const_Ioo _ _ _
  have e2 : be '' Ioo 0 θ = Ioo (0 + π / 2) (θ + π / 2) := image_add_const_Ioo _ _ _
  rw [e1, e2]
  exact measurableSet_Ioo.union measurableSet_Ioo

end Ct2075

open Ct2075 in
/-- **The contacts stay at `p`, `T_L`** (`Contact2075`), from Theorem 20.2.3 and
Proposition 20.6.7, by Theorem 20.4.2(a) (`thm2042a`). -/
theorem contact2075_of (h2023 : Thm2023) (h2067 : Prop2067) : Contact2075 := by
  intro θ h0 h1 K S u₀ hA t₁ ht₁ ht₁θ hq t ht
  have hθ0 : 0 < θ := by linarith [pi_pos]
  obtain ⟨hK, hg, -, hexp⟩ := h2023 θ h0 h1 K hA.seq
  obtain ⟨-, -, hzero⟩ := h2067 θ h0 h1 K S hA.unsep hA.seq
  have hO := thm2042a θ h0 h1 K hK hg hexp hzero
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hT := measurableSet_arcs θ
  have htθ : t < θ := ht.2.trans_le ht₁θ
  constructor
  · have hS : Ioc (al θ 0) (al θ t) ⊆ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ := by
      intro ψ hψ
      simp only [al, mem_Ioc] at hψ
      left
      exact ⟨ψ - (π / 2 - θ), ⟨by linarith, by linarith⟩, by simp only [al]; ring⟩
    have h0 : sigmaK K (Ioc (al θ 0) (al θ t)) = 0 := by
      refine sigmaK_eq_zero_of_rnDeriv hT hO.ac measurableSet_Ioc hS ?_
      filter_upwards [ae_comp_add (-(π / 2 - θ)) hO.eq206] with ψ hψ hψS
      simp only [al, mem_Ioc] at hψS
      have hs : ψ + -(π / 2 - θ) ∈ Ioo 0 θ := ⟨by linarith, by linarith⟩
      have := (hψ hs (hq _ ⟨by linarith, by linarith [ht.2]⟩)).1
      rwa [rhoAl, al, show ψ + -(π / 2 - θ) + (π / 2 - θ) = ψ by ring] at this
    have he := supportFn_eq_of_sigmaK_Ioc hKc hne (by simp only [al]; linarith [ht.1]) h0
    exact ⟨vtxP_mem hKc hne _, he.symm⟩
  · have hS : Ioc (be 0) (be t) ⊆ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ := by
      intro ψ hψ
      simp only [be, mem_Ioc] at hψ
      right
      exact ⟨ψ - π / 2, ⟨by linarith, by linarith⟩, by simp only [be]; ring⟩
    have h0 : sigmaK K (Ioc (be 0) (be t)) = 0 := by
      refine sigmaK_eq_zero_of_rnDeriv hT hO.ac measurableSet_Ioc hS ?_
      filter_upwards [ae_comp_add (-(π / 2)) hO.eq206] with ψ hψ hψS
      simp only [be, mem_Ioc] at hψS
      have hs : ψ + -(π / 2) ∈ Ioo 0 θ := ⟨by linarith, by linarith⟩
      have := (hψ hs (hq _ ⟨by linarith, by linarith [ht.2]⟩)).2
      rwa [rhoBe, be, show ψ + -(π / 2) + π / 2 = ψ by ring] at this
    have he := supportFn_eq_of_sigmaK_Ioc hKc hne (by simp only [be]; linarith [ht.1]) h0
    have hb0 : be 0 = π / 2 := by simp [be]
    rw [hb0, vtxP_top hK] at he
    exact ⟨topL_mem hK, he.symm⟩

/-- **The first floor width** (`Floor2075`) from Theorem 20.2.3 and Proposition 20.6.7. -/
theorem floor2075_of' (h2023 : Thm2023) (h2067 : Prop2067) : Floor2075 :=
  floor2075_of (contact2075_of h2023 h2067)

end AngledSofa.Obtuse.PatternI.C2076
