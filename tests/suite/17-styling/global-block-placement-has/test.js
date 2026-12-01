import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.placement"],
	description: "A bare :global may not appear inside :has(...)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_placement' }
});
