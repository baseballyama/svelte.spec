import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.unexpected-eof"],
	description: "An unterminated string is rejected with unexpected_eof",
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
