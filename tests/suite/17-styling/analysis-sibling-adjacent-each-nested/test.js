import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "Nested each blocks: boundaries, wrap-around and nested boundaries (ported from the reference test css/siblings-combinator-each-nested)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
