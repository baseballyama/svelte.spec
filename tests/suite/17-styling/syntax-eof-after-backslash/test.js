import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.unexpected-eof"],
	description: 'The end of the source immediately after a backslash is rejected with unexpected_eof',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
