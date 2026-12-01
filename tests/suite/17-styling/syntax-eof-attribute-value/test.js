import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.unexpected-eof"],
	description: "The end of the source inside an unquoted attribute selector value is rejected with unexpected_eof",
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
