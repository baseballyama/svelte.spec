import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute","css.unused.warning"],
	description: "A TypeScript as expression around a literal has the literal as its possible value (ported from the reference test css/unused-ts-as-expression)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
