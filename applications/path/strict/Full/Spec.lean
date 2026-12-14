module
@[expose] public section
namespace Path
abbrev Filter := List (List Int)
def bits : List (Int × Nat × Nat × Nat × Nat) :=
 [(11,0,0,0,0),(11,1,1,1,1),(9,0,0,1,1),(9,1,1,0,0),(2,0,1,0,1),(2,1,0,1,0)]
def entry (a b c d : List Int) : Int :=
  (bits.map fun (x,i,j,k,l) =>
    (bits.map fun (y,r,s,t,u) =>
      x*y*a[2*i+r]! * b[2*j+s]! * c[2*k+t]! * d[2*l+u]!).sum).sum

def output (a b c d : Filter) : List Int :=
  a.flatMap fun i => b.flatMap fun j => c.flatMap fun k => d.map fun l => entry i j k l

def dot (x y : List Int) : Int := (List.zipWith (· * ·) x y).sum
def purity (m : Filter) : Int :=
  (m.map fun x => (m.map fun y => let z := dot x y; z*z).sum).sum
def cut (w : List Int) (rows cols : Nat) : Filter :=
  (List.range rows).map fun i => (w.drop (i*cols)).take cols
def transpose (w : Filter) : Filter := (List.range 4).map fun j => w.map fun row => row[j]!

def certificate (a b c d : Filter) : Prop :=
  let w := output a b c d
  let n := dot w w
  let p := purity (cut w 4 64)
  let q := purity (cut w 16 16)
  let r := purity (transpose (cut w 64 4))
  n > 0 ∧ 88*p*q*r < n^6
end Path
def Path.fA : Path.Filter := [[33187549, 172869169, -177078940, 47646607], [-20292109, -535087875, 535761784, -63872293], [-29402197, 387848115, -364522206, 12246029], [-56406442, 176854285, -190319390, -50387261]]
def Path.fB : Path.Filter := [[-538275730, -284818275, -242686233, 516466828], [-23558890, -12919302, -10994652, 23703608], [-350640373, -185713578, -158177017, 337630535], [48554393, 25553953, 21759013, -46497145]]
def Path.fC : Path.Filter := [[-153696725, 294408665, 291742520, 139683484], [-164563120, 297443581, 325459124, 148621013], [36202375, -66747110, -70803360, -32756650], [-242026437, 446009311, 473502418, 218980790]]
def Path.fD : Path.Filter := [[202879130, 28683792, -34269463, 211244017], [-198516511, -48834145, 36062242, -217566896], [483351281, -53847029, 64294536, 504712360], [393737610, 615982, 11513009, 413800553]]
