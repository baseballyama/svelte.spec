import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.list-mixed"],
	description: "The selector without :global may also come first (proposed expected failure: the reference accepts this order)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_list' }
});
