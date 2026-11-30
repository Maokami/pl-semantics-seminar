# Repository collaboration

- Preserve the English canonical manuscript and compare any published Korean counterpart when editing shared content. Read `docs/curriculum.ko.md`, `docs/feedback-maintenance.ko.md`, and `docs/korean-translation.ko.md` as applicable.
- The user reviews manuscript changes in PRs. Do not infer merge or publication approval from a request to prepare or revise a PR.
- For every repository task, explain in Korean: the current workflow stage, what was changed and verified, what automation does next, and the exact remaining user action (or explicitly that no action is needed).
- Distinguish local checks, GitHub CI at the current commit, merge, and successful GitHub Pages publication. Do not call a feature active before its workflow PR reaches the default branch.
- Describe the right approval flow: reader proposals and human-authored PRs use manual Merge; supported bot translation PRs use Ready for review plus current-head Approve and green verification, after which automation can merge. AI revision requests are described in `docs/pr-revisions.ko.md`.
