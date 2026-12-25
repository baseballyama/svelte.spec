import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.snippet-parameters.type-parameters'],
	description: 'Text between the angle brackets of a snippet block that is a type but not a type parameter list is js_parse_error (array-type)',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
