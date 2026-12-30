import GoogologyProofs.Y.OneIndependent.Structure.Diagram
import GoogologyProofs.Y.One.ContourTile

/-!
P4（自有局部复制几何）：复述自有 `Googology.Y.One.Contour` 已证的块平铺、
列高与 `BM4.expand` 闭式。这里只使用自有 `ContourTile`，不引用外部复制树。
-/

namespace GoogologyProofs.Y.OneIndependent.Copy

open Googology
open Googology.BM4
open Googology.Y.One

/-- 本地 `Contour.flat` 的周期块定位：地址 `x + b*(n-j)` 落在第 `b` 个块。 -/
theorem flat_at {c : ℕ → Column} {n j k x b : ℕ}
    (lo : j ≤ x) (hi : x < n) :
    Contour.flat c n j k (x + b * (n - j)) = Contour.tile c n j k x b :=
  Contour.flat_at lo hi b

/-- 非接缝列只是源列按块宽度平移。 -/
theorem tile_body {c : ℕ → Column} {n j k x b : ℕ} (ne : x ≠ j) :
    Contour.tile c n j k x b = shift j (b * (n - j)) (c x) :=
  Contour.body ne b

/-- 单块生长保持“旧列 + 接缝 + 待拼接末列”的 `Stage` 结构。 -/
theorem stage_grow {c : ℕ → Column} {n j k b : ℕ} {s : Tape}
    (a : Contour.Stage c n j k b s) (lt : j < n)
    (ht : (c n).height = k + 1) (parent : (c n).parent k = j)
    (high : k ≤ (c j).height) :
    Contour.Stage c n j k (b + 1) (grow s) :=
  Contour.Stage.grow a lt ht parent high

/-- 终止层的一次块展开等于闭式 `flat` 平铺。 -/
theorem flat_tape {m : Layer} {n j k d : ℕ}
    (ht : (m.col n).height = k + 1) (p : (m.col n).parent k = j) :
    expand (m.diagram n) d = tab (n + d * (n - j)) (Contour.flat m.col n j k) :=
  Contour.flat_tape ht p d

end GoogologyProofs.Y.OneIndependent.Copy