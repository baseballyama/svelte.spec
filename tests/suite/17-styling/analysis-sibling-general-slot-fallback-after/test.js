import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element in slot fallback content follows earlier siblings (ported from the reference test css/general-siblings-combinator-selects-slot-fallback)",
	kind: 'compile',
	warnings: []
});
