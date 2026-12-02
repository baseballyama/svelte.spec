import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "General siblings with elements that have a slot attribute (ported from the reference test css/general-siblings-combinator-slot)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector"]
});
