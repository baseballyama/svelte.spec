import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning","css.unused.global"],
	description: "A global relative selector before + or ~ matches when the element has no element parent; elements of an empty each block still count (ported from the reference test css/siblings-combinator-global)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
