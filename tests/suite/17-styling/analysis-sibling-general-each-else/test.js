import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "General siblings with an each block with else (ported from the reference test css/general-siblings-combinator-each-else)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
