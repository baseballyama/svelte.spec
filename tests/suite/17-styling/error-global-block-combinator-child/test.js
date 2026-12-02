import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.combinator"],
	description: "A bare :global after > is rejected, after a descendant combinator it is not (ported from the reference test compiler-errors/css-global-block-combinator)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_combinator' }
});
