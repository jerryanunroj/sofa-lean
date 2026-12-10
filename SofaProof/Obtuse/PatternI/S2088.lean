import SofaProof.Obtuse.PatternI.S2088Defs
import SofaProof.Obtuse.PatternI.S1961

/-!
# Theorem 20.8.8 and `Struct2092` from the named steps

* `thm2088_of`: **Theorem 20.8.8**, following its printed proof. Corollary 20.7.6 (with
  Proposition 20.3.1) gives tightness, regularity and the refined law, which are (K1) and (K2),
  and the boundary values (20.13). Proposition 20.8.6 gives (K3) and (K4). Lemma 20.7.1 and
  Corollary 20.8.7 (fed with the conclusions of Proposition 20.8.6) give (K5) and (K6).
* `struct2092_of`: `Struct2092` from Theorem 20.8.8 and Theorem 19.6.2.
* `struct2092_of_steps`: `Struct2092` from all the named steps of Chapters 19 and 20 and
  `GobtuseFacts`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- **Theorem 20.8.8** from Corollary 20.7.6, Lemma 20.7.1, Proposition 20.8.6 and
Corollary 20.8.7. -/
theorem thm2088_of (h76 : Cor2076) (h71 : Lem2071) (h86 : Prop2086) (h87 : Cor2087) :
    Thm2088 := by
  intro θ h0 hc K S hU
  obtain ⟨htight, hH⟩ := h76 θ h0 hc K S hU
  obtain ⟨φF, χG, hφ0, hφ1, hχ0, hχ1, hFneg, hFzero, hGneg, hGzero, hP0, hS1, hS2, hρα, hρβ⟩ :=
    h86 θ h0 hc K hH
  have hpi := pi_pos
  refine ⟨htight, hH.regular, hU.area, ?_, ?_, hP0, ?_, ?_, ?_⟩
  · filter_upwards [hH.law.1] with t ht hmem
    obtain ⟨-, a, b, c⟩ := ht hmem
    exact ⟨a, b, fun h => (c h).2⟩
  · filter_upwards [hH.law.2] with t ht hmem
    obtain ⟨-, a, b, c⟩ := ht hmem
    exact ⟨a, b, fun h => (c h).2⟩
  · refine ⟨φF, χG, hφ1.le, hχ0.le, ?_, ?_, hρα, hρβ⟩
    · ext t
      simp only [mem_ofPred_eq, mem_Ico]
      constructor
      · rintro ⟨ht, hF⟩
        exact ⟨ht.1, (hFneg t ht).1 hF⟩
      · rintro ⟨h1, h2⟩
        have ht : t ∈ Icc 0 θ := ⟨h1, by linarith⟩
        exact ⟨ht, (hFneg t ht).2 h2⟩
    · ext t
      simp only [mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hG⟩
        exact ⟨(hGneg t ht).1 hG, ht.2⟩
      · rintro ⟨h1, h2⟩
        have ht : t ∈ Icc 0 θ := ⟨by linarith, h2⟩
        exact ⟨ht, (hGneg t ht).2 h1⟩
  · intro t ht
    exact h71 θ h0 hc K S hU t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact (h87 θ h0 hc K hH φF χG hφ0 hφ1 hχ0 hχ1 hFneg hFzero hGneg hGzero hP0 hS1 hS2 hρα
      hρβ).2.2

/-- `Struct2092` from **Theorem 20.8.8** and **Theorem 19.6.2**. -/
theorem struct2092_of (h88 : Thm2088) (h62 : Thm1962) : Struct2092 := by
  intro θ h0 hc K S hK harea hSc hne hsub hsupp hproj hn1 hn2
  obtain ⟨x, hx, -⟩ :=
    h62 θ h0 hc K (h88 θ h0 hc K S ⟨hK, harea, hSc, hne, hsub, hsupp, hproj, hn1, hn2⟩)
  exact ⟨x, hx⟩

/-- `Struct2092` from the named steps of Chapters 19 and 20 and the facts on `G_θ`. -/
theorem struct2092_of_steps (h76 : Cor2076) (h71 : Lem2071) (h86 : Prop2086) (h87 : Cor2087)
    (hR : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ φ, RefCut θ φ)
    (hG : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ) : Struct2092 :=
  struct2092_of (thm2088_of h76 h71 h86 h87) (thm1962_of hR hG)

end AngledSofa.Obtuse.PatternI
