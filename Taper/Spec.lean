module

public import Taper.Edge
public import Taper.Mix
public import Taper.Convex

@[expose] public section

noncomputable section
namespace WTAP.Taper
open BinaryEnvelope BinaryEnvelope.Packed

def curve (d : Params) (y : Nat) := interpolate d.N d.C (decode y (d.N+1))
def env (d : Params) (w : Nat) (t : ℝ) := interpolate d.W d.C (decode w (d.W+1)) (max t 0)
def arg (d : Params) (x : ℝ) := (x - shift d) / ((d.C:ℝ)*d.M*d.W)
def EdgeOK (d : Params) (y w : Nat) (e : Edge) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, Good (curve d y) (mix t (e.s/d.C) (e.z/d.C))
    (env d w (arg d (mix t e.l e.h))) (mix t (e.p/d.C) (e.q/d.C))
def CellOK (d : Params) (y w : Nat) (e : Edge) (j a b : Nat) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, Good (curve d y) (mix t (high e a/d.C) (high e b/d.C))
    (mix t (pay d w j a/d.C) (pay d w j b/d.C)) (mix t (low e a/d.C) (low e b/d.C))

structure Base (d : Params) : Prop where
  hn : 0 < d.N
  hw : 0 < d.W
  hm : 0 < d.M
  hc : 0 < d.C
  hμ : 0 < d.μ
  hd : d.M ∣ d.N
structure Row (d : Params) (y : Nat) : Prop where
  anti : AntitoneOn (curve d y) (Set.Icc (0:ℝ) 1)
  convex : Curved d.N d.C (decode y (d.N+1))
  zero : curve d y 0 = 1
  pos : 0 < knot y d.N
end WTAP.Taper
end
