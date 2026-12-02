import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element in slot fallback content may follow the element before the slot (ported from the reference test css/siblings-combinator-selects-slot-fallback)",
	kind: 'compile',
	warnings: []
});
