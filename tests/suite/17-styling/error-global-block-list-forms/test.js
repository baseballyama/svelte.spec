import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.list-mixed"],
	description: "Lists in which every entry contains :global are allowed; a list with an entry without :global is not (ported from the reference test compiler-errors/css-global-block-multiple-1)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_list' }
});
