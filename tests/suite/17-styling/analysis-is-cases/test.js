import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.is-where","css.unused.in-is","css.unused.warning"],
	description: ":is(...) with local, global and complex arguments (ported from the reference test css/is)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
