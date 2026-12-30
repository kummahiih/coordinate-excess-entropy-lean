import Std

/-!
For a subgroup of a product, split its coset space into projected cosets
and cosets of the complementary section. The splitting is a bijection of
sets and need not preserve addition. No finiteness of the ambient groups
is required. The cardinality convention uses exhaustive, duplicate-free lists.
-/
namespace CoordinateEntropy.Index

/-- Only group identities are needed, written in additive notation. -/
class GroupLaws (X : Type) extends Add X, Neg X, Zero X where
  assoc : ∀ a b c : X, (a + b) + c = a + (b + c)
  zero_add : ∀ a : X, 0 + a = a
  add_zero : ∀ a : X, a + 0 = a
  add_neg : ∀ a : X, a + -a = 0
  neg_add : ∀ a : X, -a + a = 0

section Groups
variable {X Y : Type} [GroupLaws X] [GroupLaws Y]

open GroupLaws

private def diff (x y : X) := x + -y

private theorem diff_self (x : X) : diff x x = 0 := add_neg x

private theorem diff_chain (x y z : X) : diff x y + diff y z = diff x z := by
  unfold diff
  rw [assoc, ← assoc (-y), neg_add, zero_add]

private theorem diff_neg (x y : X) : -(diff x y) = diff y x := by
  calc
    -(diff x y) = -(diff x y) + 0 := (add_zero _).symm
    _ = -(diff x y) + (diff x y + diff y x) := by rw [diff_chain, diff_self]
    _ = diff y x := by rw [← assoc, neg_add, zero_add]

private theorem diff_solve (x y : X) : diff (x + y) y = x := by
  unfold diff
  rw [assoc, add_neg, add_zero]

/-- Membership and subgroup laws for a subgroup of X × Y. -/
structure Subgroup (X Y : Type) [GroupLaws X] [GroupLaws Y] where
  mem : X → Y → Prop
  zero : mem 0 0
  inv : ∀ {x y}, mem x y → mem (-x) (-y)
  add : ∀ {x y a b}, mem x y → mem a b → mem (x + a) (y + b)

namespace Subgroup
variable (H : Subgroup X Y)

/-- Two pairs represent the same coset precisely when their difference belongs to H. -/
def fullRel : Setoid (X × Y) where
  r a b := H.mem (diff a.1 b.1) (diff a.2 b.2)
  iseqv := by
    constructor
    · intro a
      rw [diff_self, diff_self]
      exact H.zero
    · intro a b h
      simpa only [diff_neg] using H.inv h
    · intro a b c h k
      simpa only [diff_chain] using H.add h k

/-- Quotient of X by the projection of H. -/
def projRel : Setoid X where
  r x x' := ∃ y, H.mem (diff x x') y
  iseqv := by
    constructor
    · intro a
      exact ⟨0, by rw [diff_self]; exact H.zero⟩
    · rintro a b ⟨y,h⟩
      exact ⟨-y, by simpa only [diff_neg] using H.inv h⟩
    · rintro a b c ⟨y,h⟩ ⟨z,k⟩
      exact ⟨y + z, by simpa only [diff_chain] using H.add h k⟩

/-- Quotient of Y by the subgroup obtained by imposing first coordinate zero. -/
def sectRel : Setoid Y where
  r y y' := H.mem 0 (diff y y')
  iseqv := by
    constructor
    · intro a
      rw [diff_self]
      exact H.zero
    · intro a b h
      have neg_zero : -(0 : X) = 0 := by
        simpa only [zero_add] using add_neg (0 : X)
      simpa only [neg_zero, diff_neg] using H.inv h
    · intro a b c h k
      simpa only [zero_add, diff_chain] using H.add h k

abbrev Full := Quotient H.fullRel
abbrev Projected := Quotient H.projRel
abbrev Section := Quotient H.sectRel

/-- The canonical projection of cosets is independent of the representative. -/
def project : H.Full → H.Projected :=
  Quotient.lift (fun a : X × Y => Quotient.mk H.projRel a.1)
    (fun a b h => Quotient.sound (s := H.projRel) ⟨diff a.2 b.2, h⟩)

private noncomputable def rep {A : Type} {s : Setoid A} (q : Quotient s) : A :=
  Classical.choose (Quotient.exists_rep q)

private theorem rep_eq {A : Type} {s : Setoid A} (q : Quotient s) :
    Quotient.mk s (rep q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- Lift a projected coset by choosing a representative in X; its fiber is
parametrized by the section quotient. -/
noncomputable def join (q : H.Projected × H.Section) : H.Full :=
  Quotient.mk H.fullRel (rep q.1, rep q.2)

theorem project_join (q : H.Projected × H.Section) :
    H.project (H.join q) = q.1 := rep_eq q.1

theorem join_injective {a b : H.Projected × H.Section}
    (h : H.join a = H.join b) : a = b := by
  have hx : a.1 = b.1 := by
    rw [← H.project_join a, ← H.project_join b, h]
  have hxy : H.mem (diff (rep a.1) (rep b.1)) (diff (rep a.2) (rep b.2)) :=
    Quotient.exact (s := H.fullRel) h
  rw [hx, diff_self] at hxy
  have hy : Quotient.mk H.sectRel (rep a.2) = Quotient.mk H.sectRel (rep b.2) :=
    Quotient.sound hxy
  rw [rep_eq, rep_eq] at hy
  exact Prod.ext hx hy

theorem join_surjective (q : H.Full) : ∃ a, H.join a = q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    let u : H.Projected := Quotient.mk H.projRel p.1
    have hu : ∃ t, H.mem (diff (rep u) p.1) t :=
      Quotient.exact (s := H.projRel) (rep_eq u)
    obtain ⟨t, ht⟩ := hu
    let v : H.Section := Quotient.mk H.sectRel (t + p.2)
    have hv : H.mem 0 (diff (rep v) (t + p.2)) :=
      Quotient.exact (s := H.sectRel) (rep_eq v)
    refine ⟨(u,v), Quotient.sound (s := H.fullRel) ?_⟩
    change H.mem (diff (rep u) p.1) (diff (rep v) p.2)
    rw [← diff_solve t p.2] at ht
    have h := H.add hv ht
    rw [zero_add, diff_chain] at h
    exact h

noncomputable def split (q : H.Full) : H.Projected × H.Section :=
  Classical.choose (H.join_surjective q)

theorem join_split (q : H.Full) : H.join (H.split q) = q :=
  Classical.choose_spec (H.join_surjective q)

theorem split_join (a : H.Projected × H.Section) : H.split (H.join a) = a :=
  H.join_injective (H.join_split (H.join a))

theorem split_fst (q : H.Full) : (H.split q).1 = H.project q := by
  rw [← H.project_join (H.split q), H.join_split]

end Subgroup
end Groups

/-- The type admits an exhaustive enumeration of length n without repetitions. -/
def HasSize (A : Type) (n : Nat) : Prop :=
  ∃ l : List A, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = n

section Counting
variable {A B : Type} {n m : Nat}

theorem size_unique (h : HasSize A n) (k : HasSize A m) : n = m := by
  obtain ⟨l,hl,el,rfl⟩ := h
  obtain ⟨r,hr,er,rfl⟩ := k
  exact Nat.le_antisymm (hl.length_le_of_subset (fun {_} _ => er _))
    (hr.length_le_of_subset (fun {_} _ => el _))

private theorem nodup_image {f : A → B} {l : List A}
    (inj : ∀ {x y}, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne he => hne (inj he)) h

private theorem product_nodup {l : List A} {r : List B} (hl : l.Nodup) (hr : r.Nodup) :
    (l.flatMap (fun x => r.map (Prod.mk x))).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_image (fun h => congrArg Prod.snd h) hr, ih ht, ?_⟩
    intro a ha b hb he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb'
    have h : x = z := congrArg Prod.fst he
    exact hx (h.symm ▸ hz)

private theorem product_length (l : List A) (r : List B) :
    (l.flatMap (fun x => r.map (Prod.mk x))).length = l.length * r.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem size_product (h : HasSize A n) (k : HasSize B m) : HasSize (A × B) (n * m) := by
  obtain ⟨l,hl,el,rfl⟩ := h
  obtain ⟨r,hr,er,rfl⟩ := k
  refine ⟨_,product_nodup hl hr, ?_,product_length l r⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,el x,List.mem_map.mpr ⟨y,er y,rfl⟩⟩

private theorem dedup_exists (l : List A) :
    ∃ r : List A, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨r,h,e⟩ := ih
    by_cases hxr : x ∈ r
    · refine ⟨r,h,?_⟩
      intro y
      rw [List.mem_cons, ← e y]
      exact ⟨Or.inr, fun p => p.elim (fun h => h.symm ▸ hxr) id⟩
    · exact ⟨x :: r, List.nodup_cons.mpr ⟨hxr,h⟩,
        fun y => by rw [List.mem_cons, List.mem_cons, e y]⟩

theorem finite_image (h : HasSize A n) (f : A → B) (onto : ∀ y, ∃ x, f x = y) :
    ∃ m, HasSize B m := by
  obtain ⟨l,_,el,_⟩ := h
  obtain ⟨r,hr,er⟩ := dedup_exists (l.map f)
  refine ⟨r.length,r,hr,?_,rfl⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact (er _).mpr (List.mem_map.mpr ⟨x,el x,rfl⟩)

end Counting

namespace Subgroup
variable {X Y : Type} [GroupLaws X] [GroupLaws Y] (H : Subgroup X Y)
variable {n p s : Nat}

/-- Multiply the indices of the projection and complementary section. -/
theorem size_full (hp : HasSize H.Projected p) (hs : HasSize H.Section s) :
    HasSize H.Full (p * s) := by
  obtain ⟨l,hl,el,he⟩ := size_product hp hs
  refine ⟨l.map H.join, nodup_image H.join_injective hl, ?_, by rw [List.length_map, he]⟩
  intro q
  exact List.mem_map.mpr ⟨H.split q,el _,H.join_split q⟩

theorem index_product (hn : HasSize H.Full n) (hp : HasSize H.Projected p)
    (hs : HasSize H.Section s) : n = p * s :=
  size_unique hn (H.size_full hp hs)

/-- Finite index alone implies both factors are finite and gives the index identity. -/
theorem finite_index (hn : HasSize H.Full n) :
    ∃ p s, HasSize H.Projected p ∧ HasSize H.Section s ∧ n = p * s := by
  let u := Quotient.mk H.projRel 0
  let v := Quotient.mk H.sectRel 0
  obtain ⟨p,hp⟩ := finite_image hn H.project (fun x => ⟨H.join (x,v),H.project_join _⟩)
  obtain ⟨s,hs⟩ := finite_image hn (fun q => (H.split q).2)
    (fun y => ⟨H.join (u,y),congrArg Prod.snd (H.split_join _)⟩)
  exact ⟨p,s,hp,hs,H.index_product hn hp hs⟩

end Subgroup

/-- A surjection that preserves and reflects the specified equivalence relations. -/
structure Descent {A B : Type} (R : Setoid A) (S : Setoid B) where
  map : A → B
  onto : ∀ b, ∃ a, map a = b
  relates : ∀ a b, R.r a b ↔ S.r (map a) (map b)

namespace Descent
variable {A B : Type} {R : Setoid A} {S : Setoid B} (d : Descent R S)

def induced : Quotient R → Quotient S :=
  Quotient.lift (fun x => Quotient.mk S (d.map x))
    (fun a b h => Quotient.sound ((d.relates a b).mp h))

theorem induced_injective {a b : Quotient R} (h : d.induced a = d.induced b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y => exact Quotient.sound ((d.relates x y).mpr (Quotient.exact (s := S) h))

theorem induced_surjective (q : Quotient S) : ∃ a, d.induced a = q := by
  induction q using Quotient.inductionOn with
  | _ y =>
    obtain ⟨x,rfl⟩ := d.onto y
    exact ⟨Quotient.mk R x,rfl⟩

private theorem size_of_bijection {U V : Type} {n : Nat} (f : U → V)
    (inj : ∀ {x y}, f x = f y → x = y) (onto : ∀ y, ∃ x, f x = y)
    (h : HasSize U n) : HasSize V n := by
  obtain ⟨l,hl,el,he⟩ := h
  refine ⟨l.map f,nodup_image inj hl,?_,by rw [List.length_map,he]⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact List.mem_map.mpr ⟨x,el x,rfl⟩

theorem size_iff (d : Descent R S) (n : Nat) :
    HasSize (Quotient R) n ↔ HasSize (Quotient S) n := by
  refine ⟨size_of_bijection d.induced d.induced_injective d.induced_surjective, ?_⟩
  let g := fun y => Classical.choose (d.induced_surjective y)
  have hg (y) : d.induced (g y) = y := Classical.choose_spec (d.induced_surjective y)
  refine size_of_bijection g ?_ ?_
  · intro x y he
    rw [← hg x, ← hg y, he]
  · intro x
    exact ⟨d.induced x,d.induced_injective (hg _)⟩

end Descent

/-- Surjective homomorphism, for example reduction modulo an integer. -/
structure Epi (X U : Type) [GroupLaws X] [GroupLaws U] where
  map : X → U
  onto : ∀ u, ∃ x, map x = u
  zero : map 0 = 0
  add : ∀ x y, map (x + y) = map x + map y
  inv : ∀ x, map (-x) = -(map x)

private theorem Epi.map_diff {X U : Type} [GroupLaws X] [GroupLaws U]
    (e : Epi X U) (x y : X) : e.map (diff x y) = diff (e.map x) (e.map y) := by
  unfold diff
  rw [e.add,e.inv]

namespace Subgroup
variable {X Y U V : Type} [GroupLaws X] [GroupLaws Y] [GroupLaws U] [GroupLaws V]
variable (H : Subgroup X Y) (e : Epi X U) (f : Epi Y V)

/-- Image of H under reduction in each coordinate block. -/
def image : Subgroup U V where
  mem u v := ∃ x y, H.mem x y ∧ e.map x = u ∧ f.map y = v
  zero := ⟨0,0,H.zero,e.zero,f.zero⟩
  inv := by
    rintro u v ⟨x,y,h,rfl,rfl⟩
    exact ⟨-x,-y,H.inv h,e.inv _,f.inv _⟩
  add := by
    rintro u v a b ⟨x,y,h,rfl,rfl⟩ ⟨z,w,k,rfl,rfl⟩
    exact ⟨x + z,y + w,H.add h k,e.add _ _,f.add _ _⟩

/-- The product kernel must be contained in H. -/
def ContainsKernel : Prop := ∀ x y, e.map x = 0 → f.map y = 0 → H.mem x y

theorem image_iff (hk : H.ContainsKernel e f) (x : X) (y : Y) :
    H.mem x y ↔ (H.image e f).mem (e.map x) (f.map y) := by
  refine ⟨fun h => ⟨x,y,h,rfl,rfl⟩, ?_⟩
  rintro ⟨a,b,h,ha,hb⟩
  have hd := hk (diff x a) (diff y b) (by rw [e.map_diff,ha,diff_self])
    (by rw [f.map_diff,hb,diff_self])
  have hs := H.add hd h
  unfold diff at hs
  rwa [GroupLaws.assoc,GroupLaws.neg_add,GroupLaws.add_zero,
    GroupLaws.assoc,GroupLaws.neg_add,GroupLaws.add_zero] at hs

def projectedDescent (hk : H.ContainsKernel e f) :
    Descent H.projRel (H.image e f).projRel where
  map := e.map
  onto := e.onto
  relates := by
    intro x x'
    constructor
    · rintro ⟨y,h⟩
      exact ⟨f.map y,by simpa only [e.map_diff] using (H.image_iff e f hk _ y).mp h⟩
    · rintro ⟨v,h⟩
      obtain ⟨y,rfl⟩ := f.onto v
      exact ⟨y,(H.image_iff e f hk _ y).mpr (by rwa [e.map_diff])⟩

/-- In particular, reduction preserves the number of observable classes. -/
theorem projected_reduction (hk : H.ContainsKernel e f) (p : Nat) :
    HasSize H.Projected p ↔ HasSize (H.image e f).Projected p :=
  (H.projectedDescent e f hk).size_iff p

theorem reduced_index_product (hk : H.ContainsKernel e f) {n p s : Nat}
    (hn : HasSize H.Full n) (hp : HasSize (H.image e f).Projected p)
    (hs : HasSize H.Section s) : n = p * s :=
  H.index_product hn ((H.projected_reduction e f hk p).mpr hp) hs

end Subgroup
end CoordinateEntropy.Index
