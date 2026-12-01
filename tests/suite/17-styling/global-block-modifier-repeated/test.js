import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier"],
	description: "The first bare :global of a relative selector must be its first simple selector, even if another bare :global follows",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_modifier' }
});
