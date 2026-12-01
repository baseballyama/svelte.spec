import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.element-unclosed"],
	description: "The code depends on the innermost open construct: a block inside an open element gives block_unclosed",
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
