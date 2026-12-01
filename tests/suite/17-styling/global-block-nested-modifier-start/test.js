import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.nested-modifier-start"],
	description: "A nesting selector directly inside a top-level lone :global block is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_modifier_start' }
});
