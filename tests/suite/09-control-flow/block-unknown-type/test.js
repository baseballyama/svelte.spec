import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.unknown-type"],
	description: "An opening block tag whose name is not a block name is rejected with expected_block_type",
	kind: 'compile-error',
	error: { code: 'expected_block_type' }
});
