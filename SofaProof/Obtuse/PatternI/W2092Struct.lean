import SofaProof.Obtuse.PatternI.Thm2094
import SofaProof.Obtuse.PatternII.FullHeight

/-!
# Lemma 20.9.2 (separation of any other maximizer): reduction

This file reduces **Lemma 20.9.2** (`Lem2092`) to the structure and equality theorems it uses.

Its printed proof runs as follows. Let `S` be an other maximizer, and put `K = K_S`.
By Proposition 4.1.3, `A(K) = M`, `h_S = h_K` on `J` and `S ⊆ K ∖ N(K)`. Assume that neither
`S` nor its reflection admits the separation (20.8). Then Theorem 20.8.8 shows that `K` is a
structured maximizer (Definition 19.5.1). Theorem 19.6.1 then gives `M = G(θ)`, and
Theorem 19.6.2 identifies `K` with a horizontal translate of `K*`. Finally, Proposition 20.9.1
and Lemma 2.3.5 give `S = G_θ + (x, 0)`.

The chain Theorem 20.8.8 → Theorems 19.6.1 and 19.6.2 is isolated as the named step
`Struct2092`. We prove the rest:

* Proposition 4.1.3, via `isCapI_capOf`, `supportFn_capOf` and `subset_capOf_sdiff_nicheI`;
* the fact that the niche moves with the cap, `nicheI_translate`;
* the recovery step, via Lemma 2.3.5 (`eq_of_subset_of_volume_eq`).

## Main statements

* `Struct2092`: **Theorem 20.8.8** combined with **Theorems 19.6.1 and 19.6.2** (named step).
* `wedgeS_translate`, `nicheI_translate`: wedges and niches of a translated compact set.
* `supportFn_pi_div_two_eq_one`: `h_S(π/2) = 1` for `S ⊆ P` with a point at height one.
* `lem2092_of`: **Lemma 20.9.2** (`Lem2092`) from `Struct2092` and `GobtuseFacts`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- **Theorem 20.8.8** (structure of maximizers), combined with **Theorem 19.6.1** (the
pattern-I bound) and **Theorem 19.6.2** (equality for a structured maximizer). This is the step
used in the proof of Lemma 20.9.2.

Take `π/2 < θ ≤ θc` and a maximizing cap `K` (`A(K) = µ*_I(θ)`). Let `S ⊆ K ∖ N(K)` be compact
and nonempty, with `h_S = h_K` on `J` and an interval as horizontal projection. Assume that
neither `S` nor its reflection in a vertical line admits the separation (20.8). Then `K` is a
structured maximizer (Theorem 20.8.8). By Theorem 19.6.2, its cap is a horizontal translate of
`K* = capOf θ G_θ`. -/
def Struct2092 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², IsCapI θ K → areaI θ K = muI θ →
    IsCompact S → S.Nonempty → S ⊆ K \ nicheI θ K →
    (∀ ψ ∈ Jθ θ, supportFn S ψ = supportFn K ψ) → (∃ a b : ℝ, projX S = Icc a b) →
    ¬ Separation θ S → ¬ Separation θ (reflectX S) →
    ∃ x : ℝ, K = (· + !₂[x, 0]) '' capOf θ (Gobtuse θ)

/-! ## Wedges and niches of a translate -/

section translate

variable {θ : ℝ} {K : Set ℝ²}

theorem mem_image_add_iff (A : Set ℝ²) (v p : ℝ²) : p ∈ (· + v) '' A ↔ p - v ∈ A := by
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨p - v, h, by simp⟩

/-- The wedge `W_K(t)` moves with `K`. -/
theorem wedgeS_translate (hK : IsCompact K) (hne : K.Nonempty) (v : ℝ²) (t : ℝ) :
    wedgeS θ ((· + v) '' K) t = (· + v) '' wedgeS θ K t := by
  ext p
  rw [mem_image_add_iff]
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq,
    supportFn_translate hK hne v, inner_sub_left]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- The niche `N(K)` moves with `K`. -/
theorem nicheI_translate (hK : IsCompact K) (hne : K.Nonempty) (v : ℝ²) :
    nicheI θ ((· + v) '' K) = (· + v) '' nicheI θ K := by
  simp only [nicheI, image_iUnion, wedgeS_translate hK hne v]

/-- The set `K ∖ N(K)` moves with `K`. -/
theorem sdiff_nicheI_translate (hK : IsCompact K) (hne : K.Nonempty) (v : ℝ²) :
    (· + v) '' K \ nicheI θ ((· + v) '' K) = (· + v) '' (K \ nicheI θ K) := by
  rw [nicheI_translate hK hne v, image_sdiff (add_left_injective v)]

/-- Regular closedness is preserved by translation. -/
theorem closure_interior_translate {Z : Set ℝ²} (hZ : closure (interior Z) = Z) (v : ℝ²) :
    closure (interior ((· + v) '' Z)) = (· + v) '' Z := by
  have e1 : ((· + v) '' Z) = Homeomorph.addRight v '' Z := rfl
  rw [e1, ← (Homeomorph.addRight v).image_interior, ← (Homeomorph.addRight v).image_closure,
    hZ]

end translate

/-- `h_S(π/2) = 1` for a compact `S ⊆ P` with a point at height one. -/
theorem supportFn_pi_div_two_eq_one {S : Set ℝ²} (hS : IsCompact S) (hP : S ⊆ Hstrip)
    {p : ℝ²} (hp : p ∈ S) (hp1 : p 1 = 1) : supportFn S (π / 2) = 1 := by
  apply le_antisymm
  · refine (supportFn_le_iff hS ⟨p, hp⟩ _ _).2 fun z hz => ?_
    rw [inner_u_pi_div_two]; exact (hP hz).2
  · have := le_supportFn hS hp (π / 2)
    rwa [inner_u_pi_div_two, hp1] at this

/-! ## Lemma 20.9.2 -/

/-- **Lemma 20.9.2** (separation of any other maximizer), from `Struct2092` (Theorems 20.8.8,
19.6.1 and 19.6.2) and the facts on `G_θ` (`GobtuseFacts`: Proposition 20.9.1 and
Proposition 19.3.2).

Following the printed proof: `K = K_S` is a maximizing cap with `h_S = h_K` on `J` and
`S ⊆ K ∖ N(K)` (Proposition 4.1.3). Without either separation, `K = K* + (x, 0)`. Then
`K ∖ N(K) = G_θ + (x, 0)`, which is regularly closed (Proposition 20.9.1) and has the same
area as `S`. So `S = G_θ + (x, 0)` by Lemma 2.3.5. -/
theorem lem2092_of (hSt : Struct2092) (hG : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ) :
    Lem2092 := by
  intro θ h0 hc S ⟨hSI, hvol, _, ⟨p, hp, hp1⟩, hproj, hnot⟩
  by_contra hsep
  rw [not_or] at hsep
  obtain ⟨hn1, hn2⟩ := hsep
  have hπ : θ < π := lt_of_le_of_lt hc (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hSc : IsCompact S := hSI.1
  have hne : S.Nonempty := ⟨p, hp⟩
  have htop := supportFn_pi_div_two_eq_one hSc hSI.2.1 hp hp1
  have hK := isCapI_capOf hSc hne hSI.2.1 hs hθ0 htop
  have hsub := subset_capOf_sdiff_nicheI hSI hne hs hθ0
  have harea : areaI θ (capOf θ S) = muI θ :=
    le_antisymm (volume_le_muI (sdiff_nicheI_mem_classI hK hs.ne'))
      (hvol ▸ measure_mono hsub)
  have hsupp : ∀ ψ ∈ Jθ θ, supportFn S ψ = supportFn (capOf θ S) ψ := fun ψ hψ =>
    (supportFn_capOf hSc hne hSI.2.1 hs hθ0 hψ).symm
  obtain ⟨x, hKx⟩ := hSt θ h0 hc _ S hK harea hSc hne hsub hsupp hproj hn1 hn2
  have F := hG θ h0 hc
  set v : ℝ² := !₂[x, 0]
  set G := Gobtuse θ
  -- `K ∖ N(K) = G_θ + v`.
  have hKs : capOf θ S \ nicheI θ (capOf θ S) = (· + v) '' G := by
    rw [hKx, sdiff_nicheI_translate F.isCap.isCompact F.isCap.nonempty v, ← F.eq_sdiff]
  have hGc : IsCompact G := (gobtuseMem θ h0 hc).1
  apply hnot
  refine ⟨x, ?_⟩
  refine eq_of_subset_of_volume_eq (closure_interior_translate F.regular v) hSc.isClosed
    (hKs ▸ hsub) ?_ ?_
  · exact (hGc.image (continuous_add_const v)).measure_lt_top.ne
  · rw [← hKs, hvol]; exact harea.symm

end AngledSofa.Obtuse.PatternI
