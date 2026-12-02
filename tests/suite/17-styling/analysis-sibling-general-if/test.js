import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "Branches of an exhaustive if chain are not siblings of each other (ported from the reference test css/general-siblings-combinator-if)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector"]
});
