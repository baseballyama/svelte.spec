import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "General siblings with nested each blocks with else (ported from the reference test css/general-siblings-combinator-each-else-nested)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
