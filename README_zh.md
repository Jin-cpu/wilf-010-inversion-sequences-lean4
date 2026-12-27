# 长度四模式在避免 010 的逆序列上的 Wilf 分类

Jing Wang · North China Electric Power University · 220261020419@ncepu.edu.cn

[英文论文](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/download/v1.2.0/manuscript.pdf) · [发布版本 v1.2.0](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/tag/v1.2.0) · [Zenodo 概念 DOI](https://doi.org/10.5281/zenodo.25649643)

这里的逆序列满足 $0\le e_i<i$，位置从 1 开始。只考察避免 $010$ 的序列，即不存在 $i<j<k$ 使 $e_i=e_k<e_j$。模式用相对大小标准化，允许重复数字和不连续的位置。长度 0 计空序列。

## 结论

| 判据 | 全部 75 个标准模式的分类 | 充分且最小的长度 |
|---|---|---|
| 普通 Wilf 等价 | 53 类，含 44 个单元素类、8 个双元素类和 1 个 15 元类 | 在长度 12 比较避免数 |
| 强 Wilf 等价 | 59 类，含 56 个单元素类、2 个双元素类和 1 个 15 元类 | 在长度 10 比较出现次数分布 |

上述 15 元类的模式自身都含有 $010$。去掉该类，普通和强分类分别有 52 和 58 类。两个强双元素类为 $1011/1101$ 和 $2012/2102$。一般等式由全长度构造保证，单一长度的计算用于排除其余等价。即使允许合并所有更短长度的数据，这两个长度也不能降低。

记 $X_\tau(e)$ 为模式在序列中的出现次数，每组严格递增的四个位置算一次，允许重叠。在长度 10 的所有 159,958 条允许序列上，任意固定整数 $r\ge2$ 的单个幂和 $\sum_e X_\tau(e)^r$ 都足以判定强等价。两模式用同一个 $r$。一阶在此长度失效。英文修订稿第 4.2 节给出有限核算与对所有高阶的归纳证明，Lean 工程包含这两部分。

### 六对候选关系

| 候选 | 结论 | 英文修订稿 |
|---|---|---|
| `1101 / 1011` | 强等价 | §2.1 |
| `2201 / 2210` | 普通等价，强等价不成立 | §§2.3、4.1 |
| `2301 / 2310` | 普通等价，强等价不成立 | §§2.3、4.1 |
| `2021 / 2120` | 普通等价，强等价不成立 | §§2.4、4.1 |
| `2012 / 2102` | 强等价 | §2.1 |
| `3012 / 3201` | 普通等价不成立 | §§3.1–3.3、4.1 |

最后一对的避免数从长度 0 到 11 都相等。长度 12 分别为 6,751,302 和 6,751,299。强分类的同一对见证在长度 9 及以前分布相同，长度 10 的多项式差为 $q^2(1-q)^2$。其余三个普通双元素类为 `3201 / 3210`、`0211 / 0212` 和 `0312 / 0321`，后两对已有文献结论。

## 文件与验证范围

- 参考文献 [7] 使用概念 DOI，覆盖所有版本。准确版本由 [v1.2.0 标签](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/tree/v1.2.0)指定。完整源码与 `Wilf-010-revised.zip` 采用相同目录结构。独立的 `Wilf-010-code-data.zip` 保持程序与数据的相对路径，另附校验清单。
- [离线查询页](explore.html)支持比较任意两个模式。[分类表](classes.tsv)给出两个等价类和判据值。模式列请按文本导入，保留前导零。原表的补充数据在 [table1.tsv](table1.tsv)，长度 10 的多项式在 [hist10.tsv](hist10.tsv)，长度 0 至 12 的完整分布在 [histograms.json](histograms.json)。
- [英文说明](README.md)列出主要 Lean 声明。[计算附录](supplement.md)保留长度 12 一阶矩和两个长度的复权重判据。它们、第 3.2 节的四行分组表以及第 3.3 节配对均有独立计算支持，未纳入 Lean。差值 3 本身已有 Lean 证明。
- [四行表的底表](refinement/by-010-100.tsv)依次列出两种三字模式均不出现、仅出现 100、仅出现 010、两者均出现时的计数。每行都避开 `avoided` 列所示的长度四模式。
- `evidence/` 保留构建、回放、公理报告及计算日志。`SHA256SUMS.txt` 对应当前包内的原始字节。

## 复算

从本目录运行，使用 Python 3.10 或更新版本。请保留断言，不加 `-O`。下列检查只用标准库。

```text
python -B audit_proofs.py
python -B audit_data.py
python -B refinement/check_cells.py
python -B verify.py
python -B occurrences.py
python -B reduced.py --test 12
python -B positional.py 12
python -B weights.py
```

`audit_data.py` 核对数据转录。`verify.py` 做动态规划、直接枚举、排列对照和双射测试。`occurrences.py` 独立计算长度 10 的分布，复验幂和证明的有限部分。`reduced.py` 检查差值为 3 的有限配对。最后两个命令核对计算附录。`audit_proofs.py` 从日志和当前源码核对既有证明记录。若已安装 Rust，附加运行 `python -B refinement/check_cells.py --rust` 即可独立穷举到长度 12。另装 PyMuPDF 后可使用 `python -B check_table1.py --pdf PATH` 从[期刊 PDF](https://dergipark.org.tr/en/download/article-file/5248148)重新提取已刊 596 项。

安装 Lean 4.36.0 与 Lake 后，进入 `lean`。第一条命令仅显示构建计划和源码指纹，第二条逐模块编译和回放，无需 Mathlib。

```text
cd lean
python -B check.py --plan
python -B check.py --replay
```

各平台默认每次编译或回放限时 360 秒，可用 `--timeout` 调整。Windows 另限制进程树内存为 4,096 MiB。整套复验耗时超过 360 秒。回放范围为 `Wilf/` 中的 108 个证明模块，根文件仅含导入与公理报告。需从头复算时，直接使用新解压的副本。包内没有预编译缓存。

完整包的 `archive/` 保留早期中文稿和历史归档核验记录。复验脚本直接使用当前数据表和英文稿，无需旧稿。完整包内执行 `python -B readback.py` 可用 PyMuPDF 核对英文稿表格与链接；用 `tectonic manuscript.tex` 可重新排版。英文稿保留生成式 AI 使用声明。公开归档不代表论文已通过同行评审。
