# lean/

`Corollaries.lean` 是一个**未在本仓库编译**的 Lean 4 命题目录。它把上游
[`siqiliu-tsinghua/Li2Transcendental`](https://github.com/siqiliu-tsinghua/Li2Transcendental)
（commit `9b1b8681`）中三条强定理包装成与论文定理对应的入口：

| 入口 | 对应的上游定理 | 上游位置 |
|---|---|---|
| `master_dilog` | `Li2Project.independent_dilogs` | `Li2Project/Dilog/Multiplicative.lean:25-29` |
| `master_logOrDilog` | `Li2Project.independent_logOrDilog` | `Li2Project/Dilog/Multiplicative.lean:16-23` |
| `master_zeta` | `Li2Project.zetaAndL_with_logOrDilog` | `Li2Project/Dilog/MixedFamily.lean:73-85` |

它们都是直接调用上游定理的别名（类型与上游完全一致），不包含新的证明内容。
从抽象的乘性独立族 `z : ι → ℂ` 到“带符号素数” `z p = ±p` 还需要一个
初等唯一分解引理；该引理在论文 `paper/note.md` §2 第 2 步中以数学方式证明，
**未**在此形式化。

编译方法（需要上游仓库的完整工具链与依赖）：

```sh
# 在 siqiliu-tsinghua/Li2Transcendental 根目录内
cp /path/to/Corollaries.lean Li2Corollaries.lean
lake env lean Li2Corollaries.lean
```
