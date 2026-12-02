import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant","css.global.fn"],
	description: "A chain of global relative selectors before a child combinator (ported from the reference test css/global-with-child-combinator-2)",
	kind: 'compile',
	warnings: []
});
