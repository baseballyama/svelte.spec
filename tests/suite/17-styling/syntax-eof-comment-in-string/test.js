import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.unexpected-eof"],
	description: "The end of the source inside a string is rejected with unexpected_eof, even after /*",
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
