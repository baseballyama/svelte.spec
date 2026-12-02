import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.declaration"],
	description: "Only a lone :global block may not contain declarations (ported from the reference test compiler-errors/css-global-block-declaration)",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_declaration' }
});
