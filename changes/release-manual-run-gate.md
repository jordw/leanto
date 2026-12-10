---
section: Fixed
---
- Release workflow: a manual run (`workflow_dispatch`) dispatched on a tag
  ref could have published, because `publish`, `npm` and `pypi` gated only
  on the tag ref. All three now also require a push event, so a manual run
  only builds the tarballs, as the workflow header always promised.
  `docs/releasing.md` gains the protected-environment checklist (`pypi` and
  `npm`: deployments restricted to `v*` tags, a required reviewer) to do
  before enabling publishing.
