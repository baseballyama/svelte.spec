import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.nested-modifier-start"],
	description: "& inside a lone top-level :global block is rejected; inside other :global blocks it is not (ported from the reference test compiler-errors/css-global-modifier-start-2)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_modifier_start' }
});
