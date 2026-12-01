import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.error-unterminated"],
	description: "A pattern whose bracket is never closed is rejected with unexpected_eof",
	kind: 'compile-error',
	error: { code: "unexpected_eof" }
});
