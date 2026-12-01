import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.unclosed"],
	description: "An if block left open after its else clause is rejected with block_unclosed",
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
