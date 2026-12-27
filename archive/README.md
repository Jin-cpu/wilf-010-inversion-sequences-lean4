# 历史档案 / Historical material

The [Chinese PDF](wilf010.pdf) and [HTML](wilf010.html) are earlier drafts retained for reference. Use the [v1.2.0 manuscript](../manuscript.pdf) for the current definitions, tables and citations. The audit below concerns the original deposit only.

当前论文为 [v1.2.0](../manuscript.pdf)，对应 [GitHub 发布版本](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/tag/v1.2.0)。参考文献 [7] 使用 [Zenodo 概念 DOI](https://doi.org/10.5281/zenodo.25649643)。这里的中文早期稿仅供查阅。以下版本号、校验值和下载链接仅适用于历史归档。

## 原始归档 v1.0.0 文件核验

2026-12-26 核对 [Zenodo 记录 25649644](https://zenodo.org/records/25649644)、[DataCite 元数据](https://api.datacite.org/dois/10.5281/zenodo.25649644)和 [GitHub Release v1.0.0](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/tag/v1.0.0)。题名、作者 Wang, Jing、版本和归档日期相符。软件许可记录为 MIT。

- [版本 DOI 10.5281/zenodo.25649644](https://doi.org/10.5281/zenodo.25649644) 固定对应 v1.0.0。
- [概念 DOI 10.5281/zenodo.25649643](https://doi.org/10.5281/zenodo.25649643) 指向该系列的最新公开版本。核查当日，两个 DOI 均解析到同一记录。
- [GitHub 仓库](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4)的 [v1.0.0 标签](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/tree/v1.0.0)对应的 Git 提交为 `204679e0ed405373143131f2364be0453d4b7e5c`。Zenodo 的归档目录名末尾为 `204679e`。

## 归档覆盖范围

Zenodo 的 [原始 ZIP](https://zenodo.org/api/records/25649644/files/Jin-cpu/wilf-010-inversion-sequences-lean4-v1.0.0.zip/content) 大小为 1,079,819 字节，平台列明的 MD5 为 `909a3151de2a2e91659479915d2ca6f3`，下载后核对一致。实测 SHA-256 为

```text
1519e1eb91b80d69be2c8f1fcbd571c8cd9d711e4a97dc334008579877d5c703
```

归档含 163 个文件。与首次交付的 160 个同名文件比较，137 个逐字节一致，23 个仅换行不同。多出的 3 个文件是 `.gitignore`、`LICENSE` 和 `CITATION.cff`。归档内的英文 PDF 和 LaTeX 文件是当时的版本。当前英文稿第 3.2 节表 3 的[数据及复验程序](../refinement/README.md)已随 v1.2.0 提供。

## 怎样复核原始 ZIP

[配套清单](zenodo-v1.0.0-SHA256SUMS.txt)按 Zenodo 实际存储字节生成，覆盖全部 163 项，以压缩包内首层目录为基准。它是本次独立生成的清单，未写回平台。使用 Python 3.10 或以上版本，在本目录运行下列命令，把最后一个参数改为从 Zenodo 下载的原始 ZIP 路径。

```text
python -B check_zenodo.py path/to/zenodo-v1.0.0.zip
```

脚本只读取压缩包，不解压或运行其中代码。[实测结果](verification.txt)表明，内附旧清单的 159 项中 136 项字节相同，其余 23 项可仅通过恢复换行符与原 SHA-256 完全匹配。对于原来混用 LF 和 CRLF 的文件，[行号记录](original-endings.txt)列出以零为起点、原本以 CRLF 结束的行。该过程在内存中完成。归档中的 109 个 Lean 源文件及构建配置按项目规则统一换行后，指纹与无缓存复编原始记录相同。

重新打包、浏览器解压后再压缩以及 GitHub 自动生成的 ZIP 均可能有不同的压缩包哈希。这里记录的整包哈希专指上述 Zenodo 原始下载文件。
