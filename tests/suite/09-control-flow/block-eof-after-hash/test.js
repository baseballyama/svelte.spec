import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.eof-in-tag"],
	description: "The source ending right after {# is expected_block_type",
	kind: 'compile-error',
	error: { code: 'expected_block_type' }
});
