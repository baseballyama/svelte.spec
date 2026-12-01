import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.unclosed"],
	description: "An if block left open at the end of the source is rejected with block_unclosed",
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
