import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.list"],
	description: "A lone :global in a selector list with other selectors is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_list' }
});
