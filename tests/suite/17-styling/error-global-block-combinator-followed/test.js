import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.combinator"],
	description: "A bare :global after > followed by more selectors is rejected; combinators after :global are allowed (ported from the reference test compiler-errors/css-global-block-combinator-2)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_combinator' }
});
