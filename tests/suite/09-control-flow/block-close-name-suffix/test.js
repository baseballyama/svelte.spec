import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.close-mismatch"],
	description: "A closing tag must end after the block name and optional white space",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
