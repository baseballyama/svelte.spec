import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.unexpected-eof"],
	description: 'The end of the source inside the property of a declaration is rejected with unexpected_eof',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
