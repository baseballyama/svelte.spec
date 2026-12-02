import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.list"],
	description: "A lone :global in a selector list is rejected (ported from the reference test compiler-errors/css-global-block-multiple-2)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_list' }
});
