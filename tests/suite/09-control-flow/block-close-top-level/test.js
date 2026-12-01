import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.close-unexpected"],
	description: "A closing block tag with no open block is rejected with block_unexpected_close",
	kind: 'compile-error',
	error: { code: 'block_unexpected_close' }
});
