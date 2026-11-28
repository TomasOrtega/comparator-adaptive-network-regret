# Real-world datasets

The release does not redistribute third-party raw data. Download the four
LIBSVM regression files and verify their pinned SHA-256 digests with:

```bash
uv run --frozen python scripts/download_datasets.py
```

The full experiment command appends an intercept to each original feature row
and divides that row by the larger of its Euclidean norm and one. Labels remain
in their original dataset units. We fit one least-absolute-deviation comparator
per dataset using a column-scaled linear program, check the primal and dual
losses agree, and cache the result in `data/cache/`.

The datasets are `cadata`, `cpusmall`, `space_ga`, and `abalone`. Their source
URLs, row counts, feature counts, provenance notes, and exact checksums are in
`experiments/real_data.py`. Consult the upstream sources for licensing terms.
Raw and cached files are excluded from release archives and version control.
