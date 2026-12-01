import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.selector.leading-combinator"],
	description: "Nested rules and pseudo-class arguments may begin with a combinator",
	kind: 'compile',
	warnings: []
});
