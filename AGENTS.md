# Repository collaboration

- Preserve the English canonical manuscript and compare any published Korean counterpart when editing shared content. Read `docs/curriculum.ko.md`, `docs/feedback-maintenance.ko.md`, and `docs/korean-translation.ko.md` as applicable.
- The user reviews manuscript changes in PRs. Do not infer merge or publication approval from a request to prepare or revise a PR.
- For every repository task, explain in Korean: the current workflow stage, what was changed and verified, what automation does next, and the exact remaining user action (or explicitly that no action is needed).
- Distinguish local checks, GitHub CI at the current commit, merge, and successful GitHub Pages publication. Do not call a feature active before its workflow PR reaches the default branch.
- Reader proposals and human-authored PRs use manual Merge after verification and any required CODEOWNERS approval. Changes to `verso/PLBook/Translations/Ch*.lean` or `.github/CODEOWNERS` require `@Maokami` approval. If `@Maokami` opened a PR that changes either owned path, check that verification passed and use the admin bypass because authors cannot approve their own PRs. See `docs/feedback-maintenance.ko.md`.
- For supported bot translation PRs, use Ready for review and Approve on the current head. Automation can merge after verification passes. See `docs/pr-revisions.ko.md` for AI revision requests.
