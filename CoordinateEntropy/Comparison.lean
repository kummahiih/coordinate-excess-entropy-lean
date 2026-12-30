import CoordinateEntropy.Index
import CoordinateEntropy.Polygon
import CoordinateEntropy.Defect

/-!
The abscissa x counts omitted coordinates throughout. For a view j with
complementary rank k, transport is E_j + p (k - x). Thus the inequalities
defining UpperData refer directly to the logarithms of reduced projection
indices. They do not presuppose the index identity or a comparison of hulls.
-/
namespace CoordinateEntropy
open Index Polygon

/-- Coordinate groups may vary with the view. -/
def Observed (n p s : Nat) : Prop :=
  ∃ (X Y U V : Type) (_ : GroupLaws X) (_ : GroupLaws Y)
    (_ : GroupLaws U) (_ : GroupLaws V)
    (H : Subgroup X Y) (e : Epi X U) (g : Epi Y V),
    H.ContainsKernel e g ∧ HasSize H.Full n ∧
    HasSize (H.image e g).Projected p ∧ HasSize H.Section s

theorem observed_product {n p s : Nat} (h : Observed n p s) : n = p * s := by
  obtain ⟨X,Y,U,V,ix,iy,iu,iv,H,e,g,k,hn,hp,hs⟩ := h
  exact H.reduced_index_product e g k hn hp hs

variable {L V R X W : Type} [LE W] [LE R]

structure Data (m : Plot L R X W) (f : V → L) (d : Reflection W) where
  total : Nat
  visible : V → Nat
  omitted : V → Nat
  log : Nat → W
  observed : ∀ j, Observed total (visible j) (omitted j)
  logRule : ∀ p s, total = p * s → d.turn (log s) = log p
  unitCell : ∀ j, m.weight (f j) = log (omitted j)
  transport : R → X → Nat → W → W
  change : ∀ p x a, transport p x (m.rk a) (d.turn (m.weight a)) =
    d.turn (m.height p x a)

namespace Data
variable {m : Plot L R X W} {f : V → L} {d : Reflection W} (o : Data m f d)

def bits (j : V) := o.log (o.visible j)

theorem identity (j : V) : o.bits j = d.turn (m.weight (f j)) := by
  rw [o.unitCell, o.logRule _ _ (observed_product (o.observed j))]
  rfl

/-- The measured upper envelope specified by its supporting prices. -/
def UpperData (x : X) (v : W) : Prop :=
  (∃ p, ∀ j, o.transport p x (m.rk (f j)) (o.bits j) ≤ v) ∧
  (∀ p, ∃ j, v ≤ o.transport p x (m.rk (f j)) (o.bits j))

theorem translated {x : X} {v : W} (h : o.UpperData x v) : Upper m f d x v := by
  simpa only [UpperData, Upper, o.identity, o.change] using h

variable [Std.IsLinearOrder W]

/-- Comparison for every real abscissa when specialized to real supports. -/
theorem bound {x : X} {v c : W} (hp : Boundary m id x v) (hu : o.UpperData x c) :
    c ≤ d.turn v := comparison m f d hp (o.translated hu)

/-- At an exposed rank, equality is equivalent to realization by a section.
In that case a single view attains the envelope and is uniquely optimal. -/
theorem contact (inj : Function.Injective f) {a : L} (ha : Exposed m a)
    {v c : W} (hp : Boundary m id (m.loc (m.rk a)) v)
    (hu : o.UpperData (m.loc (m.rk a)) c) :
    c = d.turn v ↔ ∃ j, f j = a ∧ o.bits j = c ∧
      ∀ i, m.rk (f i) = m.rk a → c ≤ o.bits i → i = j := by
  constructor
  · intro eq
    simpa only [o.identity] using
      vertex_recovery m f d inj ha hp (o.translated hu) eq
  · rintro ⟨j,e,_⟩
    exact (reflected_contact m f d ha hp (o.translated hu)).mpr ⟨j,e⟩

variable [Std.IsLinearOrder R]

theorem equality (left : ∀ p : R, ∃ t, ¬p ≤ t) (start : L)
    {P F : X → W} (hp : ∀ x, Boundary m id x (P x))
    (hf : ∀ x, o.UpperData x (F x)) :
    (∀ x, F x = d.turn (P x)) ↔ (∀ a, Exposed m a → ∃ j, f j = a) :=
  reflected_rigidity m f d left start hp (fun x => o.translated (hf x))

end Data

open Defect
variable [Std.IsLinearOrder W] [Std.IsLinearOrder R] [Add W] [Sub W] [OfNat W 0]
  [Scale W] [DecidableRel (α := W) (· ≤ ·)] {B : Type}

/-- Join the geometric block test to the independent rigidity theorem. -/
theorem stageCriterion (m : Plot L R X W) (f : V → L)
    (left : ∀ p : R, ∃ t, ¬p ≤ t) (start : L)
    {g : Diagram W X L B} (b : Blocks g)
    (hp : ∀ x, Boundary m id x (g.P x)) (hc : ∀ x, Boundary m f x (g.C x)) :
    (∀ a, Exposed m a → ∃ j, f j = a) ↔ b.Semistable :=
  (rigidity m f left start hp hc).symm.trans
    (b.recovery (fun x => restriction m f (hp x) (hc x)))

end CoordinateEntropy
