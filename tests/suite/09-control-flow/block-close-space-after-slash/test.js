import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.close-mismatch"],
	description: "White space between / and the block name of a closing tag is not allowed",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
