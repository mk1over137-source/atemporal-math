# Maintenance and releases

## Ownership and layout

The repository owner maintains the release keys, settings and merge queue. Community pull requests are welcome. Keep normal development on short-lived branches and prefer squash merging with a meaningful title. Require independent review where it is available, especially for mathematical claims or changes to evaluation.

| Location | Responsibility |
| --- | --- |
| mathatlas/ | Portable CLI, asset integrity, graph traversal and evaluation |
| experiments/riemann/ | Historical protocol, digest lock, ranker, predictions and evidence |
| data/ | Versioned release manifest, schema and tiny offline sample |
| extract/ | Optional Lean readers and packers |
| sources/ | Revision-specific bibliography and source checks |
| docs/ | Offline viewer, artwork, preview and contributor guidance |
| scripts/ and tests/ | Offline checks, generation tools and regression fixtures |

## Atemporal Math artwork

The README and both viewers use the original [infinity serpent](mark.png). Browser tabs use a simplified [infinity symbol](favicon.svg). Keep these two files next to `index.html` in a checkout.

Run `python3 scripts/build_demo.py --standalone` to produce `.cache/atemporal-math-infinity.html` with both images embedded. The Cogentic reader embeds them when generated. Refresh `docs/overview.png` when the viewer changes.

## Keep the benchmark stable

The original freeze is a historical record. Never replace its contents, silently update old assets or move a published tag. Correct a mistake through an issue and a documented new version. For a withdrawn or unsafe asset, remove public access if necessary and leave a visible explanation. A refreshed date or source revision belongs in a new snapshot.

At each release, inspect stale links, compare upstream licenses, review dependency updates, regenerate the source ledger and rerun relevant integrity checks. Treat unexplained changes in archive bytes as a review item. A repacked source archive can change digests without changing Git trees. Never update a digest just to make a check pass. Group maintenance updates to keep review manageable.

Use semantic versions. A patch corrects software or documentation without changing the data contract. A minor release can add snapshots, independent experiments or backwards-compatible fields. A breaking data or CLI change needs a migration note and an increment of the schema number. Before 1.0, explicitly flag breaking changes in the changelog.

## Discovery collections

For new external results, use the [Cogentic source checks](../sources/cogentic/README.md#reproduce-and-maintain) as a worked example. Review changes to paper versions, package pins, licensing, formal coverage and competing priority claims. Check new proof source before changing an announced result to source available. Document independent verification separately. Add a dated snapshot with stable identifiers and retain older pins when changing upstream versions.

The [December 20 index](../sources/2026-12-20/README.md) demonstrates a cross-publisher update. Review new revisions and corrections against the preceding successful check for each source. Add the new manifest path to `scripts/sources.py`. Retain existing archive IDs for shared dependencies. For individual paper and source checks, record file identity separately from the project’s claim and upstream review. Run `python3 -m unittest tests.test_research tests.test_sources` and check the underlying files against their digests before publishing links.

## Release checklist

- [ ] Review the exact Git file list and release contents for private paths, identities, secrets, unpublished results, redistribution permissions and third-party notices.
- [ ] Run the checks in [CONTRIBUTING.md](../CONTRIBUTING.md). Run the full reproduction from a clean checkout, recording the platform, Python version, data digests and any numerical changes. Follow [extract/](../extract/README.md) if the underlying data changed.
- [ ] Check that the manifest version, citation, release links, changelog and instructions agree. Confirm the HTML viewer works locally with the network off.
- [ ] Check CI on the exact commit. Tag the commit with an annotated version tag. Prepare a draft release with the three reviewed graph assets, standalone viewer, checksum list, notices and a concise summary of scope. Keep the release credential outside CI.
- [ ] Compare each uploaded digest with the local copy. Publish and test anonymous downloads from a new clone. Keep a record of the public tag and any unresolved limitations.

The private research workspace has its own review cycle. It has no automatic publishing path to this repository.
