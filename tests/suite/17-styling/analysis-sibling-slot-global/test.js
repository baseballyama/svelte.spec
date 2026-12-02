import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "A slot may contribute an element matched by a global relative selector before + or ~ (ported from the reference test css/general-siblings-combinator-slot-global)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
