import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "A key block always renders its content (ported from the reference test css/siblings-combinator-key)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
