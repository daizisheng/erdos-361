import Erdos361.Layered.Low.Low.Rank3Aux
import Erdos361.Layered.Low.Low.Growth

/-! # W8LOW: rank three, both non-zero classes half-full (`(n,J) = (8,16)`), combinatorial part

`B = {0,u,v}`, `T = {u,v}`, `|C| = 16`, `γ ∉ 2T + 6B`, `Stab(2T+6B) = 0`, `2γ = 0`, `B` generates `C`
⇒ contradiction (Kneser forces `|2B| ≤ 5`, and each coincidence among `0,u,v,2u,u+v,2v` is excluded). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

variable {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem two_B_card {u v : C} (h1 : u ≠ 0) (h2 : v ≠ 0) (h3 : u ≠ v) (h4 : 2 • u ≠ 0) (h5 : 2 • v ≠ 0)
    (c1 : u + v ≠ 0) (c2 : u ≠ 2 • v) (c3 : v ≠ 2 • u) (c4 : 2 • u ≠ 2 • v) :
    6 ≤ (({0, u, v} : Finset C) + {0, u, v}).card := by
  simp only [two_nsmul] at h4 h5 c2 c3 c4
  set L : List C := [0, u, v, u + u, u + v, v + v]
  have hsub : L.toFinset ⊆ ({0, u, v} : Finset C) + {0, u, v} := by
    intro x hx
    simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [Finset.mem_add]
    rcases hx with h | h | h | h | h | h <;> rw [h]
    · exact ⟨0, by simp, 0, by simp, by simp⟩
    · exact ⟨u, by simp, 0, by simp, by simp⟩
    · exact ⟨v, by simp, 0, by simp, by simp⟩
    · exact ⟨u, by simp, u, by simp, rfl⟩
    · exact ⟨u, by simp, v, by simp, rfl⟩
    · exact ⟨v, by simp, v, by simp, rfl⟩
  have n1 : u + u ≠ u := fun h => h1 (by simpa using h)
  have n2 : u + v ≠ u := fun h => h2 (by simpa using h)
  have n3 : u + v ≠ v := fun h => h1 (by simpa using h)
  have n4 : v + v ≠ v := fun h => h2 (by simpa using h)
  have n5 : u + u ≠ u + v := fun h => h3 (by simpa using h)
  have n6 : u + v ≠ v + v := fun h => h3 (by simpa using h)
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    refine ⟨⟨Ne.symm h1, Ne.symm h2, Ne.symm h4, Ne.symm c1, Ne.symm h5⟩, ⟨h3, Ne.symm n1, Ne.symm n2, c2⟩,
      ⟨c3, Ne.symm n3, Ne.symm n4⟩, ⟨n5, c4⟩, n6, by simp⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa [L] using this

theorem rank3_both {u v : C} (h1 : u ≠ 0) (h2 : v ≠ 0) (h3 : u ≠ v) (h4 : 2 • u ≠ 0) (h5 : 2 • v ≠ 0)
    (h16 : Fintype.card C = 16) (hgen : AddSubgroup.closure ({0, u, v} : Set C) = ⊤) {γ : C}
    (hγ2 : 2 • γ = 0) (hγ : γ ∉ 2 • ({u, v} : Finset C) + 6 • ({0, u, v} : Finset C))
    (hst : (2 • ({u, v} : Finset C) + 6 • ({0, u, v} : Finset C)).addStab = {0}) : False := by
  set B : Finset C := {0, u, v}
  set T : Finset C := {u, v}
  set S := 2 • T + 6 • B
  have h0B : (0 : C) ∈ B := by simp [B]
  have huB : u ∈ B := by simp [B]
  have hvB : v ∈ B := by simp [B]
  have huT : u ∈ T := by simp [T]
  have hvT : v ∈ T := by simp [T]
  have hmem : ∀ c ∈ T, ∀ c' ∈ T, ∀ i j, i + j ≤ 6 → c + c' + (i • u + j • v) ∈ S := fun c hc c' hc' i j hij =>
    Finset.mem_add.2 ⟨c + c', by rw [two_nsmul]; exact Finset.mem_add.2 ⟨c, hc, c', hc', rfl⟩, _,
      nsmul_mem_triple h0B huB hvB 6 i j hij, rfl⟩
  have hcard : Nat.card C = 16 := by rw [Nat.card_eq_fintype_card, h16]
  -- `|2B| ≤ 5` by Kneser
  have hTne : T.Nonempty := ⟨u, huT⟩
  have hBne : B.Nonempty := ⟨0, h0B⟩
  have h2B : (B + B).card ≤ 5 := by
    have hK := kneserL [2 • T, B + B, B + B, B + B] (by simp) (by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · exact hTne.nsmul
      all_goals exact hBne.add hBne)
    have hsum : [2 • T, B + B, B + B, B + B].sum = S := by
      simp only [List.sum_cons, List.sum_nil, add_zero, S]
      rw [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl]
      simp only [add_nsmul, one_nsmul]; abel
    rw [hsum, hst] at hK
    have e0 : ∀ X : Finset C, X + {0} = X := fun X => by ext x; simp [Finset.mem_add]
    simp only [e0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
      List.length_nil, Finset.card_singleton] at hK
    have hS : S.card < 16 := by
      rw [← h16]; exact Finset.card_lt_univ_of_notMem hγ
    have hT1 : 1 ≤ (2 • T).card := Finset.card_pos.2 hTne.nsmul
    omega
  -- some coincidence
  by_cases c1 : u + v = 0
  · -- `v = -u`, `u` generates
    have hv : v = -u := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact c1
    have hg := zmultiples_top_of_closure (by rw [hv]; exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples u)) hgen
    rcases two_torsion_sixteen hg hcard hγ2 with h | h
    · apply hγ; rw [h]; have := hmem u huT v hvT 0 0 (by norm_num); simpa [c1] using this
    · apply hγ; rw [h]; have := hmem u huT u huT 6 0 (by norm_num)
      rw [← two_nsmul, zero_nsmul, add_zero, ← add_nsmul] at this; exact this
  by_cases c3 : v = 2 • u
  · have hg := zmultiples_top_of_closure (by rw [c3]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u) 2) hgen
    have hord : addOrderOf u = 16 := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard]
    rcases two_torsion_sixteen hg hcard hγ2 with h | h
    · apply hγ; rw [h]; have := hmem v hvT v hvT 0 6 (by norm_num)
      rw [zero_nsmul, zero_add, ← two_nsmul, ← add_nsmul, c3, ← mul_nsmul'] at this
      rwa [show 8 * 2 = 16 by rfl, ← hord, addOrderOf_nsmul_eq_zero] at this
    · apply hγ; rw [h]; have := hmem u huT u huT 6 0 (by norm_num)
      rw [← two_nsmul, zero_nsmul, add_zero, ← add_nsmul] at this; exact this
  by_cases c2 : u = 2 • v
  · have hgen' : AddSubgroup.closure ({0, v, u} : Set C) = ⊤ := by rw [Set.pair_comm]; exact hgen
    have hg := zmultiples_top_of_closure (by rw [c2]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples v) 2) hgen'
    have hord : addOrderOf v = 16 := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard]
    rcases two_torsion_sixteen hg hcard hγ2 with h | h
    · apply hγ; rw [h]; have := hmem u huT u huT 6 0 (by norm_num)
      rw [zero_nsmul, add_zero, ← two_nsmul, ← add_nsmul, c2, ← mul_nsmul'] at this
      rwa [show 8 * 2 = 16 by rfl, ← hord, addOrderOf_nsmul_eq_zero] at this
    · apply hγ; rw [h]; have := hmem v hvT v hvT 0 6 (by norm_num)
      rw [← two_nsmul, zero_nsmul, zero_add, ← add_nsmul] at this; exact this
  by_cases c4 : 2 • u = 2 • v
  · -- `δ = v - u` is a period of `T`, hence of `2T + 6B`
    set δ := v - u
    have hδ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
    have hδ2 : δ + δ = 0 := by
      simp only [δ]; rw [two_nsmul, two_nsmul] at c4
      rw [show v - u + (v - u) = (v + v) - (u + u) by abel, ← c4, sub_self]
    have hTδ : ∀ c ∈ T, δ + c ∈ T := by
      intro c hc
      simp only [T, mem_insert, mem_singleton] at hc ⊢
      rcases hc with h | h <;> rw [h]
      · right; simp only [δ]; abel
      · left; simp only [δ]; rw [two_nsmul, two_nsmul] at c4
        rw [show v - u + v = (v + v) - u by abel, ← c4]; abel
    have hstδ : δ ∈ S.addStab := by
      rw [Finset.mem_addStab (hTne.nsmul.add hBne.nsmul)]
      have hsub : ∀ w : C, (∀ c ∈ T, w + c ∈ T) → w +ᵥ S ⊆ S := by
        intro w hw x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.1 hx
        obtain ⟨p, hp, b, hb, rfl⟩ := Finset.mem_add.1 hs
        rw [two_nsmul] at hp
        obtain ⟨c, hc, c', hc', rfl⟩ := Finset.mem_add.1 hp
        refine Finset.mem_add.2 ⟨(w + c) + c', ?_, b, hb, by simp only [vadd_eq_add]; abel⟩
        rw [two_nsmul]; exact Finset.mem_add.2 ⟨w + c, hw c hc, c', hc', rfl⟩
      apply Finset.Subset.antisymm (hsub δ hTδ)
      intro x hx
      have hx' : δ + x ∈ S := hsub δ hTδ (Finset.vadd_mem_vadd_finset hx)
      have : x = δ + (δ + x) := by rw [← add_assoc, hδ2, zero_add]
      rw [this]; exact Finset.vadd_mem_vadd_finset hx'
    rw [hst] at hstδ; exact hδ0 (mem_singleton.1 hstδ)
  have := two_B_card h1 h2 h3 h4 h5 c1 c2 c3 c4
  change 6 ≤ (B + B).card at this
  omega

end Shortcut.W8LOW.Low
