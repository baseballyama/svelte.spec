import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.not","css.unused.warning"],
	description: ":not(...) never prevents a match and its arguments are never unused (ported from the reference test css/not-selector)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
