module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)
namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc
def Factor (hU : Base U) := Quotient hU.congruence
def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a
def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)
instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl
end Base
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
end Lattice
end Dicyclic.Inversion
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b
structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a
namespace Hom
def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩
def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d
noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm
variable {A : Type} [IntModule A] {z : A}
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)
instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _
def cyclicDomain (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
variable {k : Nat} [NeZero k]
def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k
namespace TwoFactors
end TwoFactors
end Dicyclic.Types
namespace Dicyclic.PSOS
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r
def passes (order : Nat) (count : Nat → Nat) := ∀ q, 0 < count q → count q ∣ order
variable {n : Nat} {a count : Nat → Nat}
end Dicyclic.PSOS
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)
def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])
def groups (D : Domain A) (z : A) := restrict (predicates (doubleDom D)) (Sub z)
def order (D : Domain A) (H : A × Bool → Prop) := sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))
def counts (D : Domain A) (z : A) (q : Nat) := sz (groups D z) (fun H => order D H.val = q)
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩
def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t
theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by sorry
variable {x : A} {m : Nat}
def cyc (x y : A) := ∃ i : Nat, i • x = y
theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) := by sorry
def cycPt (D : Domain A) (x : A) : Point A := ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩
def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def tor (D : Domain A) (q : Nat) := size D (torsion A q)
def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0
end
end Dicyclic.OrderTypes
namespace Dicyclic.OrderChecks
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.PSOS
section
variable {a b c n m k r : Nat} {xs ys : List Nat}
def chain (a : Nat) : List Nat → Prop
  | [] => True
  | b::xs => 2 ≤ b ∧ a ∣ b ∧ chain b xs
theorem chain.lower (h : chain a xs) (hx : b ∈ xs) : 2 ≤ b ∧ a ∣ b := by sorry
theorem chain.prod (h : chain a xs) : 0 < xs.prod := by sorry
theorem chain.divisor (h : chain a xs) (ne : xs ≠ []) : 2 ≤ xs.prod ∧ a ∣ xs.prod := by sorry
def generate (bound : Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | fuel+1, n, a =>
    if 2 ≤ n ∧ a ∣ n then
      [n] :: (List.range bound).flatMap (fun b =>
        if 2 ≤ b ∧ b < n ∧ a ∣ b ∧ b*b ∣ n then
          (generate bound fuel (n/b) b).map (b::·) else [])
    else []
theorem mem_generate (hn : n < 2^k) (hr : n < r*r) : xs ∈ generate r k n a ↔ chain a xs ∧ xs ≠ [] ∧ xs.prod=n := by sorry
theorem nodup_map {X Y : Type} {l : List X} (hl : l.Nodup) (f : X → Y) (hf : Function.Injective f) : (l.map f).Nodup := by sorry
theorem nodup_flat {X Y : Type} {l : List X} (hl : l.Nodup) (f : X → List Y) (hn : ∀ x, (f x).Nodup) (he : ∀ x y z, z ∈ f x → z ∈ f y → x=y) : (l.flatMap f).Nodup := by sorry
theorem unique_generate (r k n a : Nat) : (generate r k n a).Nodup := by sorry
def positions (xs : List Nat) := (List.range xs.length).filter (fun i => (xs[i]?.getD 1)%2 == 0)
theorem mem_positions {i : Nat} : i ∈ positions xs ↔ ∃ a, xs[i]? = some a ∧ 2 ∣ a := by sorry
def types (n : Nat) := generate 32 10 (2*n) 1
def tests (n : Nat) := (types n).flatMap (fun xs => (positions xs).map (fun i => (xs,i)))
theorem mem_tests {i : Nat} (hn : n ≤ 500) : (xs,i) ∈ tests n ↔ chain 1 xs ∧ xs.prod=2*n ∧ ∃ a, xs[i]? = some a ∧ 2 ∣ a := by sorry
theorem unique_tests (n : Nat) : (tests n).Nodup := by sorry
def predicted (n : Nat) (xs : List Nat) : Bool := decide (¬2 ∣ n ∧ (xs=[2*n] ∨ (9 ∣ n ∧ xs=[3,2*n/3])))
def run (n : Nat) := ((tests n).length, ((tests n).filter (fun t => predicted n t.1)).length)
def total : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => let before := total n; let here := run (n+1)
           (before.1+here.1,before.2+here.2)
theorem chain.last (hc : chain a xs) (ne : xs ≠ []) : ∃ ys b, xs = ys ++ [b] ∧ chain a ys ∧ 2 ≤ b ∧ ∀ x ∈ ys, x ∣ b := by sorry
theorem chain.small (hc : chain a xs) (h : xs.prod ≤ 3) : xs = [] ∨ xs = [2] ∨ xs = [3] := by sorry
variable {A : Type} [IntModule A] {D : Domain A} {z : A}
structure Coordinates (D : Domain A) (xs : List Nat) where
  generators : List (A × Nat)
  shape : generators.map Prod.snd = xs
  ord : ∀ v ∈ generators, IsOrd v.1 v.2
  span : ∀ H : Point A, (∀ v ∈ generators, H.val v.1) → ∀ x, H.val x
  card : D.card = xs.prod
theorem Coordinates.maximum (p : Coordinates D (ys ++ [b])) (he : ∀ x ∈ ys, x ∣ b) : ∃ x : A, Maximal x b := by sorry
theorem classified (p : Coordinates D xs) (hc : chain 1 xs) (hn : xs.prod = 2*n) (hz : z ≠ 0) (hz2 : z+z=0) : passes (doubleDom D).card (counts D z) ↔ predicted n xs = true := by sorry
theorem coordinate (p : Coordinates D xs) {i : Nat} (hi : i ∈ positions xs) : ∃ v ∈ p.generators, p.generators[i]? = some v ∧ (v.2/2) • v.1 ≠ 0 ∧ (v.2/2) • v.1 + (v.2/2) • v.1 = 0 := by sorry
theorem coordinate_check (p : Coordinates D xs) (hn : n ≤ 500) {i : Nat} (ht : (xs,i) ∈ tests n) {v : A × Nat} (hv : p.generators[i]? = some v) : passes (doubleDom D).card (counts D ((v.2/2) • v.1)) ↔ predicted n xs = true := by sorry
theorem chain.snoc (h : chain a xs) (ha : a ∣ b) (hb : 2 ≤ b) (he : ∀ i ∈ xs, i ∣ b) : chain a (xs ++ [b]) := by sorry
theorem multiple (u : Point A) {x : A} (h : u.val x) (k : Nat) : u.val (k • x) := by sorry
theorem lift_generator {x : A} (hx : Maximal x m) (q : Space (cycPt D x)) : ∃ y : A, (cycPt D x).property.coset y = q ∧ ∀ a : Nat, IsOrd q a → IsOrd y a := by sorry
theorem lift_chain {x : A} (hx : Maximal x m) (hm : 2 ≤ m) (p : Coordinates (spaces D (cycPt D x)) xs) (h : chain 1 xs) : chain 1 (xs ++ [m]) ∧ Nonempty (Coordinates D (xs ++ [m])) := by sorry
theorem covers (D : Domain A) : ∃ xs, chain 1 xs ∧ Nonempty (Coordinates D xs) := by sorry
theorem realized (hc : chain a xs) : ∃ (B : Type) (_ : IntModule B) (d : Domain B), Nonempty (Coordinates d xs) := by sorry
theorem even_position (hp : xs.prod = 2*n) : ∃ i, i ∈ positions xs := by sorry
theorem test_coverage (D : Domain A) (hn : n ≤ 500) (h : D.card = 2*n) : ∃ xs i, (xs,i) ∈ tests n ∧ Nonempty (Coordinates D xs) := by sorry
end
end Dicyclic.OrderChecks
namespace Dicyclic.Birkhoff
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {p n m : Nat} {s t u : Point A} {x : A}
variable (d : Domain A)
def good (p n : Nat) (s : Point A) (a : A) := p^(n+1) • a = 0 ∧ ¬ s.val (p^n • a)
def extend (s : Point A) (a : A) := Types.join s (cycPt d a)
def longEnough (k : Nat) (ns : List Nat) := ∀ i ∈ ns, k ≤ i
inductive Frame (p : Nat) : List Nat → Point A → Prop where
  | nil : Frame p [] (bot A)
  | cons {n : Nat} {ns : List Nat} {s : Point A} {x : A}
      (old : Frame p ns s) (hs : longEnough n ns)
      (hg : good p n s x) : Frame p (n::ns) (extend d s x)
variable {ns : List Nat}
variable {Y : Nat → Nat}
variable {v : Point A}
end
end Dicyclic.Birkhoff
namespace Dicyclic.Branch
end Dicyclic.Branch
namespace Dicyclic.Graph
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Types.TwoFactors
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {s t : Point A}
variable {N m n d e : Nat} [NeZero N]
abbrev Grid (N : Nat) := Fin 2 × Fin N
def grid (N : Nat) := prodDomain (cyclicDomain 2) (cyclicDomain N)
def graph (N : Nat) [NeZero N] (d : Nat) (u : Fin 2) : Point (Grid N) := cycPt (grid N) (u, Fin.ofNat N d)
def divisors (N : Nat) : List Nat := (List.range (N+1)).filter (fun i => decide (i ∣ N))
def divsum (N : Nat) (f : Nat → Nat) := ((divisors N).map f).sum
variable {B : Type} [IntModule B] {z : A}
variable {k : Nat} [NeZero k]
variable {l r i j : Nat}
end
end Dicyclic.Graph
namespace Dicyclic.OrderChecks
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Types.TwoFactors Dicyclic.Graph
open scoped Classical
noncomputable section
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
variable {n m j p : Nat}
abbrev Results := List (Nat × Nat)
def display (r : Nat) (f : Nat → Nat) : Results := ((List.range (r+1)).filter (fun i => 0 < f i)).map (fun i => (i,f i))
def actual (d : Domain A) (z : A) := display (2*d.card) (counts d z)
theorem display_spec {r i a : Nat} {f : Nat → Nat} : (i,a) ∈ display r f ↔ i ≤ r ∧ 0 < f i ∧ f i = a := by sorry
theorem actual_spec {i a : Nat} (d : Domain A) (z : A) : (i,a) ∈ actual d z ↔ counts d z i = a ∧ 0 < a := by sorry
def combine (n : Nat) (base quotient : Nat → Nat) (i : Nat) := base i + if 4 ∣ i then n / (i/4) * quotient (i/4) else 0
theorem computed (d : Domain A) (e : Domain B) (P : Projection z B) (hz : z≠0) (hn : e.card=n) {f g : Nat → Nat} (hf : k d=f) (hg : k e=g) : actual d z = display (4*n) (combine n f g) := by sorry
def cyclicCount (n i : Nat) := if i ∣ n then 1 else 0
theorem cyclic_rows (n : Nat) [NeZero n] : k (finDom n) = cyclicCount n := by sorry
def gridCount (n i : Nat) := divsum n (fun d => (if 2*(n/d)=i then 1 else 0) + (if n/d=i then 1 else 0) + if 2*d ∣ n then (if n/d=i then 1 else 0) else 0)
theorem graph_card {n d : Nat} [NeZero n] {u : Fin 2} (D : Domain (Grid n)) (hd : d ∣ n) (hu : (n/d) • u = 0) : size D (graph n d u)=n/d := by sorry
theorem grid_rows (n : Nat) [NeZero n] (d : Domain (Grid n)) : k d = gridCount n := by sorry
theorem single_rows (n : Nat) [NeZero n] : actual (finDom (2*n)) (half n) = display (4*n) (combine n (cyclicCount (2*n)) (cyclicCount n)) := by sorry
theorem short_rows (n : Nat) [NeZero n] : actual (prodDomain (finDom 2) (finDom n)) ((1:Fin 2),0) = display (4*n) (combine n (gridCount n) (cyclicCount n)) := by sorry
theorem long_rows (n : Nat) [NeZero n] : actual (prodDomain (finDom 2) (finDom (2*n))) ((0:Fin 2),half n) = display (4*(2*n)) (combine (2*n) (gridCount (2*n)) (gridCount n)) := by sorry
def middle (n r i : Nat) := if i ∣ n then (if i=1 ∨ i=n then 1 else r) else 0
theorem middle_rows (d : Domain A) (hn : d.card=n) (r : Nat) (c : ∀ i, i ∣ n → i ≠ 1 → i ≠ n → k d i=r) : k d = middle n r := by sorry
theorem square_rows (d : Domain A) (hp : Prime p) (hd : d.card=p^2) (ht : tor d p=p^2) : k d = middle (p^2) (p+1) := by sorry
theorem nine_frame (d : Domain A) (ht : ∀ x : A, (3:Nat) • x=0) (s : Point A) (hs : size d s = 3^j) : Birkhoff.Frame d 3 (List.replicate j 0) s := by sorry
theorem elementary_nine (d : Domain A) (hd : d.card=27) (ht : ∀ x : A, (3:Nat) • x=0) : k d 9=13 := by sorry
theorem cube_rows (d : Domain A) (hd : d.card=27) (a : Nat) (h3 : k d 3=a) (h9 : k d 9=a) : k d = middle 27 a := by sorry
def pairDom (n m : Nat) := prodDomain (finDom n) (finDom m)
def tripDom (n : Nat) := prodDomain (finDom n) (pairDom n n)
theorem pair_rows (p : Nat) [NeZero p] (hp : Prime p) : k (pairDom p p) = middle (p^2) (p+1) := by sorry
theorem killed_fin (n : Nat) [NeZero n] (t : Nat) (h : n ∣ t) (x : Fin n) : t • x=0 := by sorry
theorem all_torsion (d : Domain A) (k : Nat) (h : ∀ x : A, k • x=0) : tor d k=d.card := by sorry
theorem pair_39 : k (pairDom 3 9) = middle 27 4 := by sorry
theorem triple_3 : k (tripDom 3) = middle 27 13 := by sorry
def oddBase (g : Nat → Nat) (i : Nat) := if 2 ∣ i then g (i/2) else g i
theorem odd_rows (e : Domain B) (hn : e.card=n) (ho : ¬2 ∣ n) {g : Nat → Nat} (hg : k e=g) : actual (prodDomain (finDom 2) e) ((1:Fin 2),0) = display (4*n) (combine n (oddBase g) g) := by sorry
def examples : List Results := [ actual (finDom 2) (half 1), actual (finDom 4) (half 2), actual (pairDom 2 2) ((1:Fin 2),0), actual (pairDom 2 2) ((0:Fin 2),half 1), actual (pairDom 2 12) ((1:Fin 2),0), actual (pairDom 2 12) ((0:Fin 2),half 6), actual (prodDomain (finDom 2) (pairDom 3 3)) ((1:Fin 2),0), actual (prodDomain (finDom 2) (pairDom 5 5)) ((1:Fin 2),0), actual (prodDomain (finDom 2) (pairDom 3 9)) ((1:Fin 2),0), actual (prodDomain (finDom 2) (tripDom 3)) ((1:Fin 2),0)]
theorem pair_card (a b : Nat) : (pairDom a b).card=a*b := by sorry
theorem triple_card : (tripDom 3).card=27 := by sorry
def observed : List Results := [ [(1,1),(2,1),(4,1)], [(1,1),(2,1),(4,3),(8,1)], [(1,1),(2,3),(4,3),(8,1)], [(1,1),(2,3),(4,3),(8,1)], [(1,1),(2,3),(3,1),(4,15),(6,3),(8,7),(12,7),(16,3),(24,3),(48,1)], [(1,1),(2,3),(3,1),(4,15),(6,3),(8,19),(12,7),(16,3),(24,7),(48,1)], [(1,1),(2,1),(3,4),(4,9),(6,4),(9,1),(12,12),(18,1),(36,1)], [(1,1),(2,1),(4,25),(5,6),(10,6),(20,30),(25,1),(50,1),(100,1)], [(1,1),(2,1),(3,4),(4,27),(6,4),(9,4),(12,36),(18,4),(27,1),(36,12),(54,1),(108,1)], [(1,1),(2,1),(3,13),(4,27),(6,13),(9,13),(12,117),(18,13),(27,1),(36,39),(54,1),(108,1)]]
theorem ten_histograms : examples = observed := by sorry
end
end Dicyclic.OrderChecks
namespace Dicyclic.OrderChecks
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.PSOS
section
abbrev Case := Nat × List Nat × Nat
def accepted (z : Case) := predicted z.1 z.2.1
def casesTo : Nat → List Case
  | 0 => []
  | n+1 => casesTo n ++ (tests (n+1)).map (fun u => (n+1,u))
theorem mem_cases {n m i : Nat} {xs : List Nat} : (n,xs,i) ∈ casesTo m ↔ 1 ≤ n ∧ n ≤ m ∧ (xs,i) ∈ tests n := by sorry
theorem unique_cases (m : Nat) : (casesTo m).Nodup := by sorry
theorem count_cases (m : Nat) : total m = ((casesTo m).length,((casesTo m).filter accepted).length) := by sorry
def addStats (a b : Nat × Nat) := (a.1+b.1,a.2+b.2)
def interval (start : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 => addStats (interval start k) (run (start+k+1))
theorem interval_total (a k : Nat) : total (a+k) = addStats (total a) (interval a k) := by sorry
theorem first_hundred : interval 0 100 = (514,56) := by sorry
theorem second_hundred : interval 100 100 = (606,55) := by sorry
theorem third_hundred : interval 200 100 = (642,56) := by sorry
theorem fourth_hundred : interval 300 100 = (629,55) := by sorry
theorem fifth_hundred : interval 400 100 = (570,56) := by sorry
theorem statistics : total 500 = (2961,278) := by sorry
end
end Dicyclic.OrderChecks
namespace Dicyclic.OrderChecks
open Lean.Grind Dicyclic.Counts Dicyclic.OrderTypes Dicyclic.PSOS
open scoped Classical
noncomputable section
def satisfies (t : Case) : Prop := ∃ (A : Type) (_ : IntModule A) (d : Domain A) (p : Coordinates d t.2.1) (v : A × Nat), p.generators[t.2.2]? = some v ∧ passes (doubleDom d).card (counts d ((v.2/2) • v.1))
theorem acceptance (t : Case) (ht : t ∈ casesTo 500) : satisfies t ↔ accepted t = true := by sorry
theorem universal {A : Type} [IntModule A] {d : Domain A} {n i : Nat} {xs : List Nat} (p : Coordinates d xs) (ht : (n,xs,i) ∈ casesTo 500) : ∃ v, p.generators[i]? = some v ∧ (v.2/2) • v.1 ≠ 0 ∧ (v.2/2) • v.1 + (v.2/2) • v.1 = 0 ∧ (passes (doubleDom d).card (counts d ((v.2/2) • v.1)) ↔ satisfies (n,xs,i)) := by sorry
theorem orders_verified : (casesTo 500).Nodup ∧ (casesTo 500).length = 2961 ∧ ((casesTo 500).filter (fun t => decide (satisfies t))).length = 278 ∧ examples = observed := by sorry
end
end Dicyclic.OrderChecks
