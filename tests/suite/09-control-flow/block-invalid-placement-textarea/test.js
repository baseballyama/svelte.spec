import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.invalid-placement"],
	description: "A block opening tag inside textarea content is rejected with block_invalid_placement",
	kind: 'compile-error',
	error: { code: 'block_invalid_placement' }
});
