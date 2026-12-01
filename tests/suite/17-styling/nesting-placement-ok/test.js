import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.placement"],
	description: "A nesting selector is allowed in nested rules (also inside at-rules) and as the first selector of a lone :global(...)",
	kind: 'compile',
	warnings: []
});
