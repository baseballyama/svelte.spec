import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.unclosed"],
	description: "A key block left open is rejected with block_unclosed",
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
