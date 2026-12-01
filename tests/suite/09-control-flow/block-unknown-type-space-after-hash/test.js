import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.unknown-type"],
	description: "White space between # and the block name is not allowed: expected_block_type",
	kind: 'compile-error',
	error: { code: 'expected_block_type' }
});
