import SofaProof.Acute.UniqRotation
import SofaProof.Obtuse.Relaxed

/-!
# Uniqueness of the optimal sofa for `0 < θ ≤ π/2` (Theorem 12.5.1)

* `Prop1241`: the named input **Proposition 12.4.1** (rigidity of the cap): a maximizing θ-cap
  that contains its niche has `K ∖ N(K) = G_θ + (v, 0)`.
* `Cor1243Reg`: the named input of **Corollary 12.4.3**: `G_θ` is regularly closed. The rest
  of Corollary 12.4.3 (every closed subset of `G_θ` of the same area is `G_θ`) is
  `eq_of_isClosed_subset_of_volume_eq`, and Lemma 12.4.2 is `lemma1242`.
* `exists_fullTurn_copy`: Theorem 12.5.1, "Reduction to a full turn". By Lemma 3.2.1 and the
  strict bounds of Lemma 11.1.1 a sofa of area `µ(θ) ≥ H(θ)` has net rotation `ω > 0`; then a
  congruent copy lies in a sofa rotating by `θ` in standard position (a translation if
  `ω ≥ θ`, Corollary 12.3.3 if `ω < θ`).
* `thm1251_mp`, `thm1251_of`: **Theorem 12.5.1** in the form of `EqualityCasesAcute`
  (congruence to `G_θ`). Theorem 12.4.4 (the strip orientation) is not needed for congruence.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal unitInterval

/-! ## Named inputs -/

/-- **Proposition 12.4.1** (equality in the full-turn bound). For `0 < θ ≤ π/2`, if a maximizing
θ-cap `K` contains its niche, then `K ∖ N(K) = G_θ + (v, 0)` for some `v ∈ ℝ`. (The paper also
gives `K = K_G + (v, 0)`; only the statement on `K ∖ N(K)` is used.) -/
def Prop1241 : Prop :=
  ∀ θ (K : Set ℝ²), 0 < θ → θ ≤ π / 2 → IsMaxCapθ θ θ K → nicheθ θ θ K ⊆ K →
    ∃ v : ℝ, K \ nicheθ θ θ K = (· + !₂[v, 0]) '' G θ

/-- **Corollary 12.4.3** (recovery of the sofa), first claim: for `0 < θ ≤ π/2`, `G_θ` is
regularly closed. In the paper it follows from Lemma 12.4.2 (`lemma1242`) applied to the cap of
`G_θ` and the graph bounding its niche. -/
def Cor1243Reg : Prop :=
  ∀ θ, 0 < θ → θ ≤ π / 2 → closure (interior (G θ)) = G θ

/-! ## Corollary 12.4.3 -/

/-- **Corollary 12.4.3**, for the translates `G_θ + q`: every closed subset of `G_θ + q` of the
same (finite) area equals `G_θ + q`. -/
theorem cor1243 (h1243 : Cor1243Reg) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (q : ℝ²)
    (hf : volume ((· + q) '' G θ) ≠ ⊤) {C : Set ℝ²} (hC : IsClosed C)
    (hCZ : C ⊆ (· + q) '' G θ) (hv : volume C = volume ((· + q) '' G θ)) :
    C = (· + q) '' G θ := by
  set e := Homeomorph.addRight q
  have he : ⇑e = (· + q) := rfl
  have hreg : closure (interior ((· + q) '' G θ)) = (· + q) '' G θ := by
    rw [← he, ← e.image_interior, ← e.image_closure, h1243 θ hθ0 hθ1]
  exact eq_of_isClosed_subset_of_volume_eq hreg hf hC hCZ hv

/-! ## Reduction to a full turn -/

variable {θ : ℝ}

/-- **Theorem 12.5.1**, "Reduction to a full turn" (first part). Let `0 < θ ≤ π/2` and let `s`
be a moving sofa with `|s| = µ(θ)`. Then some rigid motion `g` carries `s` into a sofa `T`
rotating by `θ` in standard position. By Lemma 3.2.1 the motion is of class I, class II or of
net rotation `ω ∈ (θ − π, θ)`. Since `|s| = µ(θ) ≥ H(θ)` (Lemma 5.6.1), the strict bounds
`sec(θ/2) < H(θ)` (Lemma 3.3.3) and `1/sin(θ − ω) < H(θ)` (Proposition 3.3.4(b)) rule out
class II and `ω ≤ 0`. For class I a translate of `s` is in standard position; for
`0 < ω < θ` apply Corollary 12.3.3. -/
theorem exists_fullTurn_copy (h1231 : Thm1231Side) (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    {s : Set ℝ²} {m : I → E(2)} (hm : IsMovingSofa θ s m) (hvol : volume s = sofaConstant θ) :
    ∃ (g : E(2)) (T : Set ℝ²), IsStdSofa θ θ T ∧ g '' s ⊆ T := by
  have hpi := pi_pos
  have hs : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  have hθπ : θ < π := by linarith
  have hcs := hm.isCompact hθ0 hθπ
  have hH : ENNReal.ofReal (hammersleyH θ) ≤ volume s :=
    hvol ▸ lemma561_of lemma561Cap θ hθ0 hθ1
  have hH2 := two_lt_hammersleyH hθ0 hθ1
  have hnot : ∀ c, c < hammersleyH θ → volume s ≤ ENNReal.ofReal c → False := fun c hc h =>
    absurd (hH.trans h) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hc))
  obtain ⟨hb1, hb2⟩ := hammersleyH_bounds_strict hθ0 hθ1
  have hne := hm.isConnected.nonempty
  rcases Obtuse.lem321 θ hθ0 hθπ s m hm with hI | hII | ⟨ω, hω, hΩ⟩
  · -- net rotation at least `θ`: a translate is in standard position
    obtain ⟨q, hq⟩ := exists_translate_isStdSofa hs hI.1 hm.isConnected hI.2.1 hI.2.2
      (fun p hp => by
        rw [al_self, inner_u_pi_div_two]
        have := (supportFn_le_iff hI.1 hne _ _).2 fun p hp => by
          rw [inner_u_pi_div_two]; exact (hI.2.1 hp).2
        linarith [(hI.2.1 hp).1])
    exact ⟨e2Translate q, _, hq, by rw [coe_e2Translate]⟩
  · -- class II: the time `(θ − π)/2` is available
    exfalso
    obtain ⟨y, hy⟩ := hII.2.2 ((θ - π) / 2) ⟨by linarith, by linarith⟩
    exact hnot _ hb2 (lem333 θ hθ0 hθπ s y hII.1 hII.2.1 hy)
  · rcases le_or_gt ω 0 with hω0 | hω0
    · exfalso
      rcases le_or_gt ω ((θ - π) / 2) with hωb | hωb
      · obtain ⟨y, hy⟩ := hΩ.1.2.2 ((θ - π) / 2) (by
          rw [uIcc_of_ge hω0]; exact ⟨hωb, by linarith⟩)
        exact hnot _ hb2 (lem333 θ hθ0 hθπ s y hΩ.1.1 hΩ.1.2.1 hy)
      · exact hnot _ (one_div_sin_lt_hammersleyH hθ0 hθ1 hω0 hωb)
          (prop334b θ ω hθ0 hθπ hω.1 hω.2 s hΩ)
    · -- `0 < ω < θ`: Corollary 12.3.3
      have hsω : Setup θ ω := ⟨hθ0, hθ1, hω0, hω.2.le⟩
      obtain ⟨hstrip, hhstrip⟩ := hΩ.2
      obtain ⟨q, hq⟩ := exists_translate_isStdSofa hsω hΩ.1.1 hm.isConnected hΩ.1.2.1
        (fun t ht => hΩ.1.2.2 t (by rw [uIcc_of_le hω0.le]; exact ht))
        (fun p hp => by
          have := (supportFn_le_iff hΩ.1.1 hne _ _).2 fun p hp => (hhstrip hp).2
          linarith [(hhstrip hp).1])
      obtain ⟨g, T, hT, hgT⟩ := cor1233 h1231 hsω hω.2 hq (by rw [volume_translate, hvol])
      refine ⟨(e2Translate q).trans g, T, hT, ?_⟩
      rw [AffineIsometryEquiv.coe_trans, image_comp, coe_e2Translate]
      exact hgT

/-! ## Theorem 12.5.1 -/

/-- **Theorem 12.5.1**, "only if": for `0 < θ ≤ π/2`, every moving sofa of area `µ(θ)` is
congruent to `G_θ`. -/
theorem thm1251_mp (h1231 : Thm1231Side) (h1241 : Prop1241) (h1243 : Cor1243Reg)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {s : Set ℝ²} {m : I → E(2)} (hm : IsMovingSofa θ s m)
    (hvol : volume s = sofaConstant θ) : ∃ g : E(2), s = g '' G θ := by
  have hpi := pi_pos
  have hs : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  have hcs := hm.isCompact hθ0 (by linarith)
  have hfin : sofaConstant θ ≠ ⊤ := hvol ▸ hcs.measure_lt_top.ne
  obtain ⟨g, T, hT, hgT⟩ := exists_fullTurn_copy h1231 hθ0 hθ1 hm hvol
  have hvg : volume (g '' s) = sofaConstant θ := by rw [Obtuse.volume_image_E2, hvol]
  -- `|T| = µ(θ)`
  have hTv : volume T = sofaConstant θ :=
    le_antisymm (hT.volume_le_sofaConstant hs) (hvg ▸ measure_mono hgT)
  -- equality at a full turn: Lemma 12.2.2(c) and Proposition 12.4.1
  obtain ⟨hmax, -, hN, hTK⟩ := lemma1222c hs hT hTv
  set K := capOf θ θ T
  obtain ⟨v, hZ⟩ := h1241 θ K hθ0 hθ1 hmax hN
  obtain ⟨hZstd, -, -, -⟩ := thm555a θ θ K hs hmax.1 hN
  have hZv : volume (K \ nicheθ θ θ K) ≤ sofaConstant θ := hZstd.volume_le_sofaConstant hs
  have hsub : g '' s ⊆ K \ nicheθ θ θ K := hgT.trans hTK
  have hv : volume (g '' s) = volume (K \ nicheθ θ θ K) :=
    le_antisymm (measure_mono hsub) (hvg ▸ hZv)
  -- recovery: Corollary 12.4.3
  rw [hZ] at hsub hv hZv
  have heq := cor1243 h1243 hθ0 hθ1 _ (ne_top_of_le_ne_top hfin hZv)
    (hcs.image g.continuous).isClosed hsub hv
  refine ⟨(e2Translate !₂[v, 0]).trans g.symm, ?_⟩
  rw [AffineIsometryEquiv.coe_trans, image_comp, coe_e2Translate, ← heq, image_image]
  simp

/-- **Theorem 12.5.1** (uniqueness of the optimal sofa, `0 < θ ≤ π/2`), in the form of
`EqualityCasesAcute`: a moving sofa `s` has area `µ(θ)` if and only if it is congruent to
`G_θ`. The "if" direction is `µ(θ) = |G_θ|` (`sofaConstant_eq_volume_G`). -/
theorem thm1251_of (pa : AcuteParameters) (ab : AcuteBounds) (h1231 : Thm1231Side)
    (h1241 : Prop1241) (h1243 : Cor1243Reg) :
    ∀ θ : ℝ, 0 < θ → θ ≤ π / 2 → ∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
      (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' G θ) := by
  intro θ hθ0 hθ1 s ⟨m, hm⟩
  refine ⟨thm1251_mp h1231 h1241 h1243 hθ0 hθ1 hm, ?_⟩
  rintro ⟨g, rfl⟩
  rw [Obtuse.volume_image_E2, sofaConstant_eq_volume_G pa ab hθ0 hθ1]

end AngledSofa.Acute
