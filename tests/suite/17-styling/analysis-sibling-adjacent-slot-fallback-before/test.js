import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element in slot fallback content may precede the element after the slot (ported from the reference test css/siblings-combinator-former-element-in-slot)",
	kind: 'compile',
	warnings: []
});
