import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant","css.unused.warning"],
	description: "A descendant selector with a missing middle element is unused (ported from the reference test css/descendant-selector-unmatched)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
