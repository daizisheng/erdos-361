import Erdos361.Layered.Window.SummitBudget

/-! # Index helpers for subgroups of `ZMod q` (moved out of `UpperGlue` so that the window chain does not import W8UP) -/

set_option autoImplicit false
noncomputable section
namespace Shortcut.WIN.Summit

/-- A multiple of the index of `J` lies in `J`. -/
theorem index_nsmul_mem {G : Type} [AddCommGroup G] [Finite G] (J : AddSubgroup G) (x : G) :
    J.index • x ∈ J := by
  have h : J.index • (QuotientAddGroup.mk' J x) = 0 := by
    have := AddSubgroup.index_eq_card J
    rw [this]
    exact card_nsmul_eq_zero'
  rw [← map_nsmul] at h
  exact (QuotientAddGroup.eq_zero_iff _).mp h

theorem index_not_dvd {q : ℕ} [NeZero q] (J : AddSubgroup (ZMod q)) {ν : ZMod q} (hν : ν ∉ J) :
    0 < J.index ∧ J.index ∣ q ∧ ¬ J.index ∣ ν.val := by
  refine ⟨Nat.pos_of_ne_zero J.index_ne_zero_of_finite, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card, ZMod.card] using J.index_dvd_card
  · rintro ⟨k, hk⟩
    apply hν
    have := index_nsmul_mem J (k : ZMod q)
    rwa [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val] at this

end Shortcut.WIN.Summit
end
