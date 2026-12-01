import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.syntax"],
	description: "then followed by an identifier character in the opening tag is rejected",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
