import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.nested-modifier-start"],
	description: "A nesting selector inside a prefixed :global block, or inside a lone :global block nested in a rule, is allowed",
	kind: 'compile',
	warnings: []
});
