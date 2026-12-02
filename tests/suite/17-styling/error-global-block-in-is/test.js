import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.placement"],
	description: "A bare :global inside :is(...) is rejected (ported from the reference test compiler-errors/css-global-block-in-pseudoclass)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_placement' }
});
