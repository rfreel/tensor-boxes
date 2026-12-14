import Markers
namespace Runs
def depth (m : Nat) := m-1
def phase (k t : Nat) := 2*k - 2^(t)
def keyWidth := 1
def Flat (m b k : Nat) := ∀ j, j < 2*k → seq m (b+j) = seq m b
def Stable (m x y : Nat) := ∀ a, a < 2 → (seq m (2*x+a) = seq m (2*y+a) ↔ seq m x = seq m y)
def Normal (m x y k : Nat) := ∀ j, j < 2*k → (seq m (x+j) = seq m (y+j) ↔ seq m x = seq m y)
def Descent (m b k : Nat) := Square m b (2*k) ↔ b%2 = 0 ∧ Square m (b/2) k
end Runs
