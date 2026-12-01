import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.continuation-placement"],
	description: "A continuation tag outside any block is rejected with block_invalid_continuation_placement",
	kind: 'compile-error',
	error: { code: 'block_invalid_continuation_placement' }
});
