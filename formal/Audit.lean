module

public import Core

public section

/- Interfaces with no dependency on Local616.Instance in their statements. -/
namespace Audit616
open Finset
variable {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (r t : ℕ)
  (uniform : ∀ X ∈ F, X.card = r)
  (avoid : ∀ S : Finset α, S.card ≤ t → ∃ X ∈ F, Disjoint X S)
  (locality : ∀ S : Finset α, S.card + 3 ≤ 3*r →
    ∃ x, ∀ X ∈ F, X ⊆ S → x ∈ X)
  (r3 : 3 ≤ r) (pos : 0 < t)

include uniform avoid locality r3 pos

theorem finite_dense (K : Finset α)
    (dense : ∀ X ∈ F, K.card+3*t+2 ≤ 3*(X ∩ K).card) :
    16*t ≤ 3*r :=
  Local616.denseCore ⟨uniform,avoid,locality⟩ r3 pos K dense

theorem finite_near (K : Finset α) (k : K.card = 3*t)
    (z : ℕ) (rz : r+2 = 5*t+z) (zt : 100000*z ≤ t)
    (dense : ∀ X ∈ F, 2*t ≤ (X ∩ K).card + 8550*z) : False :=
  Local616.nearCore ⟨uniform,avoid,locality⟩ r3 pos K k z rz zt dense

#print axioms Local616.toLocal
#print axioms Local616.minimumPair
#print axioms Local616.core
#print axioms Local616.denseCore
#print axioms Local616.nearCore
#print axioms Audit616.finite_dense
#print axioms Audit616.finite_near

end Audit616
