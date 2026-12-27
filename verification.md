# 英文修订稿与配套材料复验记录

2026-12-26 · Windows x64 · Lean 4.36.0 · Python 3.14.7

**核心结果已通过 Lean。** 原项目已完成以下无缓存构建及逐模块回放。此次论文修订未改动 Lean 源码。复核时重新计算了源码指纹，并重读全部原始日志和公理报告。本轮沿用该次完整构建的记录。

在单独目录中从未带本项目编译缓存的源码副本开始，按依赖顺序逐一构建，再对每个证明模块调用 `lake env leanchecker -v <模块名>`。交付源码、构建配置和复验脚本与该副本逐字节一致。使用的是已安装的 Lean 工具链，本工程没有 Mathlib 或其他外部 Lean 包。

## Lean 结果

| 项目 | 核验结果 |
|---|---|
| 从源码构建 | 109 / 109 个目标成功，各自有实际构建记录 |
| 逐模块内核回放 | 108 / 108 个证明模块成功 |
| 统一入口 | `Wilf.lean` 只含导入、注释和 27 条公理查询，构建通过 |
| 公理审计 | 共 223 个不同声明的报告，包含入口要求的全部 27 个声明 |
| 公理并集 | `propext`、`Classical.choice`、`Quot.sound` |
| 静态检查 | 无 `sorry`、`admit`、`native_decide` 或自定义公理声明 |
| 最长单次操作 | 124.48 秒，`Wilf.Dist07 build` |
| 最大进程树内存 | 1820.26 MiB，`Wilf.Dist05 build` |
| 约束与总时长 | 每次 4,096 MiB 和 360 秒，原完整构建与回放合计约 3906 秒 |

源码指纹由 `code-data/lean/check.py --plan` 计算。该指纹使用模块名、规范化换行的源码以及三个工具链和构建配置文件。普通文件的原始字节校验另见 `SHA256SUMS.txt`。

```text
25bea405f12886566d4a5954d1be464f01a6ef71e2701ccb52ba6cffcbc5544d
```

[运行结果](code-data/evidence/status.txt) · [逐步用时、峰值及退出码](code-data/evidence/run.tsv) · [公理报告](code-data/evidence/axioms.tsv) · [构建顺序](code-data/evidence/lean-run.txt) · [217 份原始操作日志](code-data/evidence/module-logs.zip)

## 哪些结论经过 Lean

- 普通分类有 53 类。长度 12 的避免数给出充要判据，长度 0 至 11 合起来仍不足。`3012` 和 `3201` 的首次差异、精确差值 3 及交叉计数通过形式化验证。
- 强分类有 59 类。长度 10 的分布足以判别，长度 0 至 9 合起来仍不足。长度 10 恰好出现一次和两次的两个计数就够，任一固定单个系数都不够。
- 长度 10 上，固定任一整数 $r\ge2$，单个 $r$ 次幂和与强等价互相刻画。一阶在长度 10 失效。还验证了同一序列中两个不同出现组成的有序对总数判据。
- 幂和证明核验了阶数 2 到 78 的全部情形及 79 阶的加权尾和不等式，再归纳覆盖所有更高阶。59 组代表的完整系数由内核运算验证，外部数据表没有充当假设。

## 独立交叉检查

| 核验对象 | 结果 | 记录 |
|---|---|---|
| 分类与数据 | 75 个标准模式、975 个避免数、75 个长度 10 的多项式及 5,625 个有序模式对一致 | [数据](code-data/evidence/checks/01_tables.txt) |
| 期刊表 1 | 57 行、596 项已刊计数全部一致，补充 1022、1032、1203 | [原文提取](code-data/evidence/checks/02_article.txt) |
| 普通分类 | 动态规划、直接生成与长度 8 以内的排列对照通过，至长度 9 共 505,934 次有向双射检查 | [复算](code-data/evidence/checks/03_ordinary.txt) |
| 强分类 | 直接枚举长度 10 的 159,958 条序列，每条 210 组位置选择。有限幂和检查全部通过 | [复算](code-data/evidence/checks/04_strong.txt) |
| 差值的额外配对解释 | 184 种约化情形、2,292 个填法。长度 12 的 252,663 条单边序列中恰好 3 条没有配对 | [Python](code-data/evidence/checks/05_pairing.txt) |
| 扩展分布 | 两种独立枚举在长度 0 至 12 的 975 个分布上逐项一致 | [Rust 编译](code-data/evidence/checks/06_compile.txt) · [运行](code-data/evidence/checks/07_independent.txt) · [Python](code-data/evidence/checks/09_positions.txt) |
| 计算附录 | 长度 12 一阶矩区分全部 59 类。1,711 对代表的差多项式最大公因式经精确核验 | [核算](code-data/evidence/checks/08_supplement.txt) |
| 离线查询页 | 浏览器中遍历所有有序模式对，核验示例、非法输入、标准化和窄屏布局 | [记录](code-data/evidence/checks/10_browser.txt) |
| 文件回读 | 英文 PDF 附表 180 个数值和中文 PDF 的全部 60 个非冗余避免数与数据一致 | [本次记录](readback.txt) |

英文稿第 7、8 节的配对和[计算附录](code-data/supplement.md)的两项结果由独立计算支持，未在 Lean 中形式化。配对仅解释长度不超过 12 的差异。正文首次差异结论本身另有 Lean 证明。


## 本轮增补核验

- [代码数据包独立解压后复验](extraction-tests.txt)记录解压后的源码与日志核对、已刊表格、双射、分组、出现分布和附录复算。每个程序各自使用 4,096 MiB 和 360 秒的上限。

- [原始日志审计](code-data/evidence/checks/12_proof_records.txt)核对所有构建和回放记录的顺序、退出码、公理集合、耗时及内存。复验命令为 `python -B code-data/audit_proofs.py`。新的无缓存重放可在全新解压目录执行 `python -B code-data/lean/check.py --replay`。
- [分组核验](code-data/evidence/checks/11_refinement.txt)用 Python 前缀递推和 Rust 遍历全部 479,001,600 条长度 12 逆序列，长度 0 至 12 共 39 行、156 项一致。第 6.2 节表 3 所列的是其中两种模式在长度 12 的计数。该表连同第 7 至 8 节的配对是独立计算。本项目的 Lean 定理 `Wilf.Joint.all_cells` 覆盖第 6.1 节表 2。
- [英文稿](manuscript.pdf)直接由[单文件 LaTeX 源码](manuscript.tex)编译生成。使用 Tectonic 0.17.0 及本地缓存的排版资源。13 页 A4 页面已渲染逐页检查，编译无缺失引用、溢出或缺字警告。九个 DOI、GitHub 仓库、Release、邮箱及内部链接均已核对。使用 PyMuPDF 运行 `python -B readback.py` 可核对六个正文表格、附录全部 180 项、主文指定措辞、署名和原中文 PDF 的 60 个避免数。
- [归档核验](archive/README.md)单列公开 v1.0.0 与本次交付的差异及可验证归档字节的脚本。公开包中的 23 项换行变化不影响标准化 Lean 指纹。[原始归档复验结果](archive/verification.txt)。
- 作者在 2026-12-26 提供的 Crossref 和 OpenAlex 被引记录仅代表当时索引收录情况。[文献核查](literature.md)保留了这一限制。所有验证只覆盖列明的命题、程序和数据。稿件未经同行评审，AI 使用声明待作者终审。
