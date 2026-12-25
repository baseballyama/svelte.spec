import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.unexpected-eof', 'attr.syntax.shorthand-invalid'],
	description: 'The source text ends directly after the { of a start tag',
	kind: 'compile-error',
	error: { code: 'attribute_empty_shorthand' }
});
