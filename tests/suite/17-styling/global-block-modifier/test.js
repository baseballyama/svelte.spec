import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier"],
	description: "A bare :global may not follow another simple selector in a compound selector",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_modifier' }
});
