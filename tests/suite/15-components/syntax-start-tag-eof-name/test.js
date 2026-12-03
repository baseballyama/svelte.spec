import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax', 'markup.error.unexpected-eof'],
	description: 'A component start tag cut off by the end of the source text right after the component name is rejected with unexpected_eof',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
