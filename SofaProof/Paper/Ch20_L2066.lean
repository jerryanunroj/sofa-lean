import SofaProof.Obtuse.PatternI.C2076Lem2066
import SofaProof.Obtuse.PatternI.Ch20Lem2064
import SofaProof.Paper.Ch20_L2092

/-!
# Lemma 20.6.6 (a face crossing the niche separates the generating set), as printed

"If `e_K(α(t))` with `0 < t < θ` meets `W(u)`, then the two closed sets `R`, `L` defined above
at `u` separate `S` and have a common supporting line satisfying (20.8). The reflected statement
holds for `β`." Here (Section 20.6.1) `q = q_S(u)`, `A(z) = (z − q)·u_α(u)`,
`B(z) = (z − q)·u_β(u)`, `R = S ∩ {A ≥ 0}`, `L = S ∩ {B ≥ 0}` (`pieceR θ S u`, `pieceL θ S u`),
and the printed proof ends: "This gives (20.8) and makes `R`, `L` disjoint. They cover `S`
since `S` avoids `W(u)`."

The repository's `Lem2066` (`C2076Props.lean`) concludes only `Separation θ S`, an existential
over the time. Here the separation is at the given `u` (`SepAt θ S u ν`, with the face normal
`ν = α(t)` as the common normal), and `R`, `L` are closed, disjoint and cover `S`.

The reflected statement: if `e_K(β(t))` meets `W(u)`, then the reflection `S' = rS` of `S` in a
vertical line (`reflectX`) has the separation (20.8) at the reflected time `θ − u`, with normal
`π − β(t)`, and its pieces are closed, disjoint and cover `S'`. (The reflection carries
`e_K(β(t))` to a face with normal `α(θ − t)` and `W_K(u)` to `W_{rK}(θ − u)`.)

The proofs `sepAt_of`, `sepAt_reflect_of`, `sepAt_al`, `sepAt_be` are `L2066.sep_of`,
`L2066.sep_reflect_of`, `L2066.sep_al`, `L2066.sep_be` with the conclusion kept at the given
time.

## Main statements

* `Lem2066R`, `lem2066R`: **Lemma 20.6.6** with the standing hypotheses of Section 20.6 as in
  `Lem2066` (`K` grounded, `ℓ_bot > 1/s`).
* `lem2066_closed`: **Lemma 20.6.6** for every maximizing cap (`GenSet`), the groundedness and
  `ℓ_bot > 1/s` being supplied by Theorem 20.2.3(a) (with Proposition 20.3.1) and
  Proposition 20.5.2.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace L2066R

open L2066

variable {θ : ℝ} {K S : Set ℝ²}

/-- `L2066.sep_of` at the given time: the separation (20.8) at `w` with normal `ν`. -/
theorem sepAt_of (hSc : IsCompact S) (h0 : 0 < θ) (hπ : θ < π) {w ν : ℝ} (_hw : w ∈ Icc 0 θ)
    (hν0 : 0 < ν) (hν1 : ν < π / 2) (hνa : al θ w < ν) (hνb : ν < be w) {c₁ c₂ z : ℝ²}
    (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (e₁ : ⟪c₁, u ν⟫ = supportFn S ν)
    (e₂ : ⟪c₂, u ν⟫ = supportFn S ν) (ez : ⟪z, u ν⟫ = supportFn S ν)
    (hA₁ : supportFn S (al θ w) - 1 ≤ ⟪c₁, u (al θ w)⟫)
    (hB₂ : supportFn S (be w) - 1 ≤ ⟪c₂, u (be w)⟫)
    (hAz : ⟪z, u (al θ w)⟫ < supportFn S (al θ w) - 1)
    (hBz : ⟪z, u (be w)⟫ < supportFn S (be w) - 1) : SepAt θ S w ν := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    linarith
  set q := innerC θ S w with hq
  have hq1 : ⟪q, u (al θ w)⟫ = supportFn S (al θ w) - 1 := inner_innerC_u_al hs.ne' hc S w
  have hq2 : ⟪q, u (be w)⟫ = supportFn S (be w) - 1 := inner_innerC_u_be hs.ne' hc S w
  set R := S ∩ {z | 0 ≤ ⟪z - q, u (al θ w)⟫} with hR
  set L := S ∩ {z | 0 ≤ ⟪z - q, u (be w)⟫} with hL
  have hRc : IsCompact R := hSc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hLc : IsCompact L := hSc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hc₁R : c₁ ∈ R := ⟨hc₁, by change 0 ≤ ⟪c₁ - q, _⟫; rw [inner_sub_left]; linarith⟩
  have hc₂L : c₂ ∈ L := ⟨hc₂, by change 0 ≤ ⟪c₂ - q, _⟫; rw [inner_sub_left]; linarith⟩
  have hRs : supportFn R ν = supportFn S ν :=
    le_antisymm (supportFn_mono hSc ⟨c₁, hc₁R⟩ inter_subset_left ν)
      (e₁ ▸ le_supportFn hRc hc₁R ν)
  have hLs : supportFn L ν = supportFn S ν :=
    le_antisymm (supportFn_mono hSc ⟨c₂, hc₂L⟩ inter_subset_left ν)
      (e₂ ▸ le_supportFn hLc hc₂L ν)
  have key := sin_mul_inner_u' (z - q) (al θ w) (be w) ν
  rw [show be w - al θ w = θ by unfold be al; ring, inner_sub_left, inner_sub_left,
    inner_sub_left] at key
  have hs1 : 0 < sin (be w - ν) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by unfold be al at *; linarith)
  have hs2 : 0 < sin (ν - al θ w) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by unfold be al at *; linarith)
  have hlt : supportFn S ν < ⟪q, u ν⟫ := by
    have k1 : sin θ * (⟪z, u ν⟫ - ⟪q, u ν⟫) < 0 := by
      rw [key]
      have := mul_pos hs1 (by linarith : 0 < ⟪q, u (al θ w)⟫ - ⟪z, u (al θ w)⟫)
      have := mul_pos hs2 (by linarith : 0 < ⟪q, u (be w)⟫ - ⟪z, u (be w)⟫)
      nlinarith
    have : ⟪z, u ν⟫ - ⟪q, u ν⟫ < 0 := by
      by_contra h; push Not at h; nlinarith
    linarith
  exact ⟨⟨c₁, hc₁R⟩, ⟨c₂, hc₂L⟩, hν0, hν1, hνa, hνb, hRs, hLs, hlt⟩

/-- `L2066.sep_reflect_of` at the given time: the separation (20.8) of `reflectX S` at
`θ − w` with normal `π − ν`. -/
theorem sepAt_reflect_of (hSc : IsCompact S) (h0 : 0 < θ) (hπ : θ < π) {w ν : ℝ}
    (hw : w ∈ Icc 0 θ) (hν0 : π / 2 < ν) (hν1 : ν < π) (hνa : al θ w < ν) (hνb : ν < be w)
    {c₁ c₂ z : ℝ²} (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (e₁ : ⟪c₁, u ν⟫ = supportFn S ν)
    (e₂ : ⟪c₂, u ν⟫ = supportFn S ν) (ez : ⟪z, u ν⟫ = supportFn S ν)
    (hB₁ : supportFn S (be w) - 1 ≤ ⟪c₁, u (be w)⟫)
    (hA₂ : supportFn S (al θ w) - 1 ≤ ⟪c₂, u (al θ w)⟫)
    (hAz : ⟪z, u (al θ w)⟫ < supportFn S (al θ w) - 1)
    (hBz : ⟪z, u (be w)⟫ < supportFn S (be w) - 1) :
    SepAt θ (reflectX S) (θ - w) (π - ν) := by
  have hcomp : IsCompact (reflectX S) := hSc.image (by fun_prop)
  have hsupp := supportFn_reflectX S
  have ea : π - al θ (θ - w) = be w := by unfold al be; ring
  have eb : π - be (θ - w) = al θ w := by unfold al be; ring
  have mem : ∀ c ∈ S, (!₂[-c 0, c 1] : ℝ²) ∈ reflectX S := fun c hc => ⟨c, hc, rfl⟩
  refine sepAt_of hcomp h0 hπ (w := θ - w) (ν := π - ν) (z := !₂[-z 0, z 1]) ⟨by linarith [hw.2], by linarith [hw.1]⟩
    (by linarith) (by linarith) (by unfold al be at *; linarith) (by unfold al be at *; linarith)
    (mem c₁ hc₁) (mem c₂ hc₂) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [inner_refl, hsupp, ea, eb, sub_sub_cancel]
  · exact e₁
  · exact e₂
  · exact ez
  · exact hB₁
  · exact hA₂
  · exact hBz
  · exact hAz

/-- **Lemma 20.6.6**, the face `e_K(α(t))`, at the given time `w`, with normal `α(t)`. -/
theorem sepAt_al (h0 : π / 2 < θ) (hπ : θ < π) (hG : GenSet θ K S) (hg : IsGrounded K)
    (hlen : 1 / sin θ < floorLen K) {t w : ℝ} (ht : t ∈ Ioo 0 θ) (hw : w ∈ Icc 0 θ) {z : ℝ²}
    (hz : z ∈ edge K (al θ t)) (hzW : z ∈ wedgeS θ K w) : SepAt θ S w (al θ t) := by
  have ht0 := ht.1; have ht1 := ht.2; have hw0 := hw.1; have hw1 := hw.2
  have hK := hG.cap
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hlen1 : 1 < floorLen K * sin θ := by
    rw [div_lt_iff₀ hs] at hlen; linarith
  have hlen0 : 0 ≤ floorLen K := by
    by_contra h; push Not at h; nlinarith
  set ν := al θ t with hν
  have hν1 : π / 2 - θ < ν := by rw [hν]; unfold al; linarith [ht.1]
  have hν2 : ν < π / 2 + θ := by rw [hν]; unfold al; linarith [ht.2]
  have hνJ : ν ∈ Jθ θ := ⟨hν1.le, hν2.le⟩
  have hαJ : al θ w ∈ Jθ θ := ⟨by unfold al; linarith [hw.1], by unfold al; linarith [hw.2]⟩
  have hβJ : be w ∈ Jθ θ := ⟨by unfold be; linarith [hw.1], by unfold be; linarith [hw.2]⟩
  have hcP := vtxP_mem hG hν1 hν2
  have hcM := vtxM_mem hG hν1 hν2
  have heP := vtxP_mem_edge hK.isCompact hK.nonempty ν
  have heM := vtxM_mem_edge hK.isCompact hK.nonempty ν
  have hzA : ⟪z, u (al θ w)⟫ < supportFn K (al θ w) - 1 := hzW.1
  have hzB : ⟪z, u (be w)⟫ < supportFn K (be w) - 1 := hzW.2
  have fz := inner_face hz
  have fP := inner_face heP
  have fM := inner_face heM
  rw [inner_vtxP_v] at fP
  rw [inner_vtxM_v] at fM
  have hxM := edgeMin_le_inner_v hK.isCompact hz
  have hxP := inner_v_le_edgeMax hK.isCompact hz
  have face : ∀ c x, (∀ ψ, ⟪c, u ψ⟫ = supportFn K ν * cos (ψ - ν) + x * sin (ψ - ν)) → ∀ ψ,
      ⟪c, u ψ⟫ = ⟪z, u ψ⟫ + (x - ⟪z, v ν⟫) * sin (ψ - ν) := by
    intro c x hc ψ; rw [hc, fz]; ring
  have gP := face _ _ fP
  have gM := face _ _ fM
  have cases := ends (A := ⟪z, u (al θ w)⟫ - (supportFn K (al θ w) - 1))
    (B := ⟪z, u (be w)⟫ - (supportFn K (be w) - 1)) (sA := sin (al θ w - ν))
    (sB := sin (be w - ν)) (by linarith) (by linarith) (by linarith : edgeMin K ν - ⟪z, v ν⟫ ≤ 0)
    (by linarith : 0 ≤ edgeMax K ν - ⟪z, v ν⟫)
    (by rcases not_mem_wedge hG hw hcM with h | h
        · left; rw [gM] at h; linarith
        · right; rw [gM] at h; linarith)
    (by rcases not_mem_wedge hG hw hcP with h | h
        · left; rw [gP] at h; linarith
        · right; rw [gP] at h; linarith)
  have eA : al θ w - ν = w - t := by rw [hν]; unfold al; ring
  have eB : be w - ν = w - t + (π - (π - θ)) := by rw [hν]; unfold al be; ring
  rw [eA] at cases
  rcases cases with ⟨hsA, -, hAM, hBP⟩ | ⟨hsB, hsA, hBM, -⟩
  · -- the separating case: `w < t`, `t > θ/2`
    have hwt : w < t := by
      by_contra h; push Not at h
      have : 0 ≤ sin (w - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [ht.2, hw.1, pi_pos])
      linarith
    have htθ : θ / 2 < t := by
      by_contra h; push Not at h
      have := aval_nonneg hK hπ h hw.1 hwt hz
      unfold Aval at this; linarith
    refine sepAt_of hG.compact (by linarith [pi_pos]) hπ hw (ν := ν) (z := z) ?_ ?_ ?_ ?_ hcM hcP ?_ ?_ ?_ ?_
      ?_ ?_ ?_
    · rw [hν]; unfold al; linarith
    · rw [hν]; unfold al; linarith [ht.2]
    · rw [hν]; unfold al; linarith
    · rw [hν]; unfold al be; linarith [ht.2, hw.1]
    · rw [hG.supp ν hνJ]; exact heM.2
    · rw [hG.supp ν hνJ]; exact heP.2
    · rw [hG.supp ν hνJ]; exact hz.2
    · rw [hG.supp _ hαJ, gM, eA]; linarith
    · rw [hG.supp _ hβJ, gP]; linarith
    · rw [hG.supp _ hαJ]; exact hzA
    · rw [hG.supp _ hβJ]; exact hzB
  · -- the excluded case `u − t > π − θ`
    exfalso
    have hwt : t < w := by
      by_contra h; push Not at h
      have : sin (w - t) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [ht.1, hw.2, pi_pos])
      linarith
    have hwt' : π - θ ≤ w - t := by
      by_contra h; push Not at h
      have : 0 ≤ sin (be w - ν) := sin_nonneg_of_nonneg_of_le_pi
        (by rw [hν]; unfold al be; linarith [ht.2, hw.1]) (by rw [hν]; unfold al be; linarith)
      linarith
    have := bval_le hK hg hπ hlen0 ht.1.le ht.2 hw.2 hwt' heM
    have := gM (be w)
    unfold Bval at *
    linarith

/-- **Lemma 20.6.6**, the reflected statement, at the reflected time `θ − w`, with normal
`π − β(t)`. -/
theorem sepAt_be (h0 : π / 2 < θ) (hπ : θ < π) (hG : GenSet θ K S) (hg : IsGrounded K)
    (hlen : 1 / sin θ < floorLen K) {t w : ℝ} (ht : t ∈ Ioo 0 θ) (hw : w ∈ Icc 0 θ) {z : ℝ²}
    (hz : z ∈ edge K (be t)) (hzW : z ∈ wedgeS θ K w) :
    SepAt θ (reflectX S) (θ - w) (π - be t) := by
  have ht0 := ht.1; have ht1 := ht.2; have hw0 := hw.1; have hw1 := hw.2
  have hK := hG.cap
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hlen1 : 1 < floorLen K * sin θ := by
    rw [div_lt_iff₀ hs] at hlen; linarith
  have hlen0 : 0 ≤ floorLen K := by
    by_contra h; push Not at h; nlinarith
  set ν := be t with hν
  have hν1 : π / 2 - θ < ν := by rw [hν]; unfold be; linarith [ht.1]
  have hν2 : ν < π / 2 + θ := by rw [hν]; unfold be; linarith [ht.2]
  have hνJ : ν ∈ Jθ θ := ⟨hν1.le, hν2.le⟩
  have hαJ : al θ w ∈ Jθ θ := ⟨by unfold al; linarith [hw.1], by unfold al; linarith [hw.2]⟩
  have hβJ : be w ∈ Jθ θ := ⟨by unfold be; linarith [hw.1], by unfold be; linarith [hw.2]⟩
  have hcP := vtxP_mem hG hν1 hν2
  have hcM := vtxM_mem hG hν1 hν2
  have heP := vtxP_mem_edge hK.isCompact hK.nonempty ν
  have heM := vtxM_mem_edge hK.isCompact hK.nonempty ν
  have hzA : ⟪z, u (al θ w)⟫ < supportFn K (al θ w) - 1 := hzW.1
  have hzB : ⟪z, u (be w)⟫ < supportFn K (be w) - 1 := hzW.2
  have fz := inner_face hz
  have fP := inner_face heP
  have fM := inner_face heM
  rw [inner_vtxP_v] at fP
  rw [inner_vtxM_v] at fM
  have hxM := edgeMin_le_inner_v hK.isCompact hz
  have hxP := inner_v_le_edgeMax hK.isCompact hz
  have face : ∀ c x, (∀ ψ, ⟪c, u ψ⟫ = supportFn K ν * cos (ψ - ν) + x * sin (ψ - ν)) → ∀ ψ,
      ⟪c, u ψ⟫ = ⟪z, u ψ⟫ + (x - ⟪z, v ν⟫) * sin (ψ - ν) := by
    intro c x hc ψ; rw [hc, fz]; ring
  have gP := face _ _ fP
  have gM := face _ _ fM
  -- exchange the roles of the two walls
  have cases := ends (A := ⟪z, u (be w)⟫ - (supportFn K (be w) - 1))
    (B := ⟪z, u (al θ w)⟫ - (supportFn K (al θ w) - 1)) (sA := sin (be w - ν))
    (sB := sin (al θ w - ν)) (by linarith) (by linarith)
    (by linarith : edgeMin K ν - ⟪z, v ν⟫ ≤ 0) (by linarith : 0 ≤ edgeMax K ν - ⟪z, v ν⟫)
    (by rcases not_mem_wedge hG hw hcM with h | h
        · right; rw [gM] at h; linarith
        · left; rw [gM] at h; linarith)
    (by rcases not_mem_wedge hG hw hcP with h | h
        · right; rw [gP] at h; linarith
        · left; rw [gP] at h; linarith)
  have eB : be w - ν = w - t := by rw [hν]; unfold be; ring
  rw [eB] at cases
  have eA : al θ w - ν = w - t - θ := by rw [hν]; unfold al be; ring
  rw [eA] at cases
  rcases cases with ⟨hsB, hsA, -, hAP⟩ | ⟨-, hsB, hAM, hBP⟩
  · -- the excluded case `t − u > π − θ`
    exfalso
    have hwt : w < t := by
      by_contra h; push Not at h
      have : 0 ≤ sin (w - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [ht.1, hw.2, pi_pos])
      linarith
    have hwt' : π - θ ≤ t - w := by
      by_contra h; push Not at h
      have : sin (w - t - θ) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2])
        (by linarith)
      linarith
    have := aval_le hK hg hπ hlen0 ht.1 ht.2.le hw.1 hwt' heP
    have h2 := gP (al θ w)
    rw [eA] at h2
    unfold Aval at *
    linarith
  · -- the separating case: `t < u`, `t < θ/2`
    have hwt : t < w := by
      by_contra h; push Not at h
      have : sin (w - t) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [ht.1, hw.2, pi_pos])
      linarith
    have htθ : t < θ / 2 := by
      by_contra h; push Not at h
      have := bval_nonneg hK hπ h hw.2 hwt hz
      unfold Bval at this; linarith
    refine sepAt_reflect_of hG.compact (by linarith [pi_pos]) hπ hw (ν := ν) (z := z) ?_ ?_ ?_ ?_ hcP hcM
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hν]; unfold be; linarith [ht.1]
    · rw [hν]; unfold be; linarith
    · rw [hν]; unfold al be; linarith [ht.1, hw.2]
    · rw [hν]; unfold be; linarith
    · rw [hG.supp ν hνJ]; exact heP.2
    · rw [hG.supp ν hνJ]; exact heM.2
    · rw [hG.supp ν hνJ]; exact hz.2
    · rw [hG.supp _ hβJ, gP, eB]; linarith
    · rw [hG.supp _ hαJ, gM, eA]; linarith
    · rw [hG.supp _ hαJ]; exact hzA
    · rw [hG.supp _ hβJ]; exact hzB

/-! ## Closed pieces that cover -/

theorem isClosed_pieceR (hSc : IsCompact S) (w : ℝ) : IsClosed (pieceR θ S w) :=
  hSc.isClosed.inter (isClosed_le continuous_const (by fun_prop))

theorem isClosed_pieceL (hSc : IsCompact S) (w : ℝ) : IsClosed (pieceL θ S w) :=
  hSc.isClosed.inter (isClosed_le continuous_const (by fun_prop))

/-- The pieces at `u` cover `S`, since `S` avoids `W(u)`. -/
theorem cover_genSet (hπ : θ < π) (h0 : 0 < θ) (hG : GenSet θ K S) {w : ℝ} (hw : w ∈ Icc 0 θ) :
    S = pieceR θ S w ∪ pieceL θ S w := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    rw [cos_pi] at this; linarith
  have hαJ : al θ w ∈ Jθ θ := ⟨by unfold al; linarith [hw.1], by unfold al; linarith [hw.2]⟩
  have hβJ : be w ∈ Jθ θ := ⟨by unfold be; linarith [hw.1], by unfold be; linarith [hw.2]⟩
  refine Subset.antisymm (fun c hc' => ?_) (union_subset inter_subset_left inter_subset_left)
  rcases not_mem_wedge hG hw hc' with h | h
  · left
    refine ⟨hc', ?_⟩
    change 0 ≤ ⟪c - innerC θ S w, u (al θ w)⟫
    rw [inner_sub_left, inner_innerC_u_al hs hc, hG.supp _ hαJ]
    linarith
  · right
    refine ⟨hc', ?_⟩
    change 0 ≤ ⟪c - innerC θ S w, u (be w)⟫
    rw [inner_sub_left, inner_innerC_u_be hs hc, hG.supp _ hβJ]
    linarith

/-- The pieces of the reflection at `θ − u` cover it, since `S` avoids `W(u)`. -/
theorem cover_reflect (hπ : θ < π) (h0 : 0 < θ) (hG : GenSet θ K S) {w : ℝ}
    (hw : w ∈ Icc 0 θ) :
    reflectX S = pieceR θ (reflectX S) (θ - w) ∪ pieceL θ (reflectX S) (θ - w) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    rw [cos_pi] at this; linarith
  have hαJ : al θ w ∈ Jθ θ := ⟨by unfold al; linarith [hw.1], by unfold al; linarith [hw.2]⟩
  have hβJ : be w ∈ Jθ θ := ⟨by unfold be; linarith [hw.1], by unfold be; linarith [hw.2]⟩
  have ea : π - al θ (θ - w) = be w := by unfold al be; ring
  have eb : π - be (θ - w) = al θ w := by unfold al be; ring
  refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
  rintro _ ⟨c, hc', rfl⟩
  have hmem : (!₂[-c 0, c 1] : ℝ²) ∈ reflectX S := ⟨c, hc', rfl⟩
  rcases not_mem_wedge hG hw hc' with h | h
  · right
    refine ⟨hmem, ?_⟩
    change 0 ≤ ⟪(!₂[-c 0, c 1] : ℝ²) - innerC θ (reflectX S) (θ - w), u (be (θ - w))⟫
    rw [inner_sub_left, inner_innerC_u_be hs hc, inner_refl, supportFn_reflectX, eb,
      hG.supp _ hαJ]
    linarith
  · left
    refine ⟨hmem, ?_⟩
    change 0 ≤ ⟪(!₂[-c 0, c 1] : ℝ²) - innerC θ (reflectX S) (θ - w), u (al θ (θ - w))⟫
    rw [inner_sub_left, inner_innerC_u_al hs hc, inner_refl, supportFn_reflectX, ea,
      hG.supp _ hβJ]
    linarith

end L2066R

/-- The conclusion of Lemma 20.6.6 for a set `S` at the time `u` with normal `ν`: the
separation (20.8) at `u` with common normal `ν`, and the pieces `R`, `L` are closed, disjoint
and cover `S`. -/
def SepPieces (θ : ℝ) (S : Set ℝ²) (w ν : ℝ) : Prop :=
  SepAt θ S w ν ∧ IsClosed (pieceR θ S w) ∧ IsClosed (pieceL θ S w) ∧
    Disjoint (pieceR θ S w) (pieceL θ S w) ∧ S = pieceR θ S w ∪ pieceL θ S w

/-- **Lemma 20.6.6** (a face crossing the niche separates the generating set), at the given
time `u` (here `w`), under the standing hypotheses of Section 20.6.2 (`GenSet`) with `K`
grounded and `ℓ_bot > 1/s`: if `e_K(α(t))`, `0 < t < θ`, meets `W(u)`, then `R`, `L` at `u` are
closed, disjoint, cover `S` and have the common supporting line with normal `α(t)` satisfying
(20.8). Reflected statement: if `e_K(β(t))` meets `W(u)`, the same holds for `reflectX S` at
`θ − u` with normal `π − β(t)`. -/
def Lem2066R : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², GenSet θ K S → IsGrounded K →
    1 / sin θ < floorLen K → ∀ t ∈ Ioo 0 θ, ∀ w ∈ Icc 0 θ,
      ((edge K (al θ t) ∩ wedgeS θ K w).Nonempty → SepPieces θ S w (al θ t)) ∧
      ((edge K (be t) ∩ wedgeS θ K w).Nonempty →
        SepPieces θ (reflectX S) (θ - w) (π - be t))

open L2066R in
/-- **Lemma 20.6.6**, at the given time, with disjointness and cover. -/
theorem lem2066R : Lem2066R := by
  intro θ h0 h1 K S hG hg hlen t ht w hw
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hrc : IsCompact (reflectX S) := hG.compact.image (by fun_prop)
  have hw' : θ - w ∈ Icc 0 θ := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  refine ⟨fun ⟨z, hz, hzW⟩ => ?_, fun ⟨z, hz, hzW⟩ => ?_⟩
  · have hsep := sepAt_al h0 hπ hG hg hlen ht hw hz hzW
    exact ⟨hsep, isClosed_pieceR hG.compact w, isClosed_pieceL hG.compact w,
      pieces_disjoint hθ0 hπ hG.compact hsep, cover_genSet hπ hθ0 hG hw⟩
  · have hsep := sepAt_be h0 hπ hG hg hlen ht hw hz hzW
    exact ⟨hsep, isClosed_pieceR hrc _, isClosed_pieceL hrc _,
      pieces_disjoint hθ0 hπ hrc hsep, cover_reflect hπ hθ0 hG hw⟩

/-- `Lem2066R` contains the repository's statement `Lem2066`. -/
theorem lem2066_of_lem2066R (h : Lem2066R) : Lem2066 := by
  intro θ h0 h1 K S hG hg hlen t ht w hw
  obtain ⟨ha, hb⟩ := h θ h0 h1 K S hG hg hlen t ht w hw
  exact ⟨fun hn => ⟨w, hw, _, (ha hn).1⟩,
    fun hn => ⟨θ - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, _, (hb hn).1⟩⟩

open AngledSofa.Obtuse.Ch21T in
/-- **Lemma 20.6.6** for every maximizing cap `K` and generating set `S` (Section 20.6.2):
the standing facts `K` grounded (Theorem 20.2.3(a), via Proposition 20.3.1) and `ℓ_bot > 1/s`
(Proposition 20.5.2) are proved, not assumed. -/
theorem lem2066_closed {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ θc) {K S : Set ℝ²}
    (hG : GenSet θ K S) : ∀ t ∈ Ioo 0 θ, ∀ w ∈ Icc 0 θ,
      ((edge K (al θ t) ∩ wedgeS θ K w).Nonempty → SepPieces θ S w (al θ t)) ∧
      ((edge K (be t) ∩ wedgeS θ K w).Nonempty →
        SepPieces θ (reflectX S) (θ - w) (π - be t)) := by
  have hseq := C2076.prop2031_of C2076.lem1223O θ h0 h1 K hG.cap hG.area
  obtain ⟨-, hg, -, -⟩ := rest.thm2023 Ch21.po' θ h0 h1 K hseq
  have hlen := ((rest.prop2052 Ch21.po') θ h0 h1).2.2 K hG.cap hg hG.area
  exact lem2066R θ h0 h1 K S hG hg hlen.1

end AngledSofa.Obtuse.PatternI.C2076
