# Security

Report a suspected vulnerability privately through [GitHub security advisories](https://github.com/mk1over137-source/math-without-history/security/advisories/new). Include the affected version, platform and minimal reproduction. Avoid publishing tokens, local paths or personal information. Use public issues for non-sensitive mathematical corrections.

The current release is supported. Older snapshots are retained for research reproducibility. Security fixes ship in new versions.

The ordinary CLI reads JSON and runs the checked-in historical Python predictor. Review code before running it. A temporary working directory separates ranking inputs but does not sandbox Python. Only use trusted manifests. The optional Lean rebuild loads compiler artifacts and requires a separate trust decision. See [the extraction guide](extract/README.md). Never execute downloaded source from an unreviewed contribution in a privileged workflow.
