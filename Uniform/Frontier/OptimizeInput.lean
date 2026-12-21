module

public import Uniform.Frontier.Interface

@[expose] public section


/-!
Input to the full weighted algorithm. Each link carries a rational cost.
The instance may be infeasible, and the algorithm must detect that case.
-/
namespace WTAP.Frontier.Optimize
open WTAP.Time

structure Instance where
  n : ℕ
  e : ℕ
  l : ℕ
  T : Fin e → Bool → Fin n
  ends : Fin l → Bool → Fin n
  c : Fin l → ℚ
  tree : Undirected.IsTree T
  nonneg : ∀ i, 0 ≤ c i

namespace Instance

def raw (I : Instance) : Tape :=
  unary I.n ++ unary I.e ++ unary I.l ++ concat (fun j => Input.edge (I.T j)) ++
    concat (fun j => Input.edge (I.ends j) ++ field (I.c j).num.natAbs ++ field (I.c j).den)

noncomputable def path (I : Instance) := Undirected.path I.T I.ends

def attach (I : Instance) (r : Fin I.l → ℚ) (h : Cut I.path (fun j => (r j : ℝ))) : Input :=
  ⟨I.n,I.e,I.l,I.T,I.ends,r,I.tree,h⟩

end Instance
end WTAP.Frontier.Optimize
