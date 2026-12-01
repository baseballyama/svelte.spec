import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.unclosed"],
	description: "An each block left open is rejected with block_unclosed",
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
