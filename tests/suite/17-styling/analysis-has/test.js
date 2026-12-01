import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.has"],
	description: ":has(...) might match when its argument might match a descendant",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
