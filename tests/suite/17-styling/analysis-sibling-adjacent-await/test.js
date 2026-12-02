import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "Each branch of an exhaustive await block is a possible adjacent sibling; an element after the block is not adjacent to the element before it (ported from the reference test css/siblings-combinator-await)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
