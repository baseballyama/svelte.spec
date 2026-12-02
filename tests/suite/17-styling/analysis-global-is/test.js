import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.global","css.analysis.is-where"],
	description: ":is(...) whose arguments are all global is global (ported from the reference test css/global-head-only)",
	kind: 'compile',
	warnings: []
});
