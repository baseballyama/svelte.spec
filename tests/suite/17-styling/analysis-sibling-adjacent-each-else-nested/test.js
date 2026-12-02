import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "Nested each blocks with else branches (ported from the reference test css/siblings-combinator-each-else-nested)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
