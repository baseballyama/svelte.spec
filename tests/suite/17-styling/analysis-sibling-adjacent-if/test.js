import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "An exhaustive if/else-if/else chain renders one branch, so the elements around it are never adjacent (ported from the reference test css/siblings-combinator-if)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
