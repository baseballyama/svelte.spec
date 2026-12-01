import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.list-mixed"],
	description: "A selector list mixing a :global block selector with a selector without :global is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_list' }
});
