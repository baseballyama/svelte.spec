import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.combinator"],
	description: "A bare :global may not follow a sibling combinator",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_combinator' }
});
