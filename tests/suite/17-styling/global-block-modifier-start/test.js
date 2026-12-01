import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier-start"],
	description: "A top-level selector may not start with a modified bare :global",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_modifier_start' }
});
