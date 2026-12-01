import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.eof-in-tag"],
	description: "The source ending right after then in an await opening tag is expected_whitespace",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
