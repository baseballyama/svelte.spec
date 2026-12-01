import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global-block.declaration"],
	description: "A nested lone :global block may not contain declarations",
	kind: 'compile-error',
	error: { code: 'css_global_block_invalid_declaration' }
});
