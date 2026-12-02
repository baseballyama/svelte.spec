import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.modifier"],
	description: "A bare :global after another simple selector is rejected (ported from the reference test compiler-errors/css-global-modifier)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_modifier' }
});
