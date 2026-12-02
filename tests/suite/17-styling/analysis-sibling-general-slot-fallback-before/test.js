import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element in slot fallback content may precede later siblings (ported from the reference test css/general-siblings-combinator-former-element-in-slot)",
	kind: 'compile',
	warnings: []
});
