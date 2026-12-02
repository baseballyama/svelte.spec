import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier-start"],
	description: ":global.x at the start of a top-level selector is rejected; after a descendant combinator it is not (ported from the reference test compiler-errors/css-global-modifier-start-1)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_modifier_start' }
});
