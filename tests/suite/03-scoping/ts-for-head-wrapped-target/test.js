import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.expressions', 'ts.lang'],
	description: 'The target in the head of for-of and for-in can be wrapped in a type assertion or a non-null assertion (expected failure: the reference rejects it with js_parse_error)',
	kind: 'runtime',
	html: '<p>12a2</p>'
});
