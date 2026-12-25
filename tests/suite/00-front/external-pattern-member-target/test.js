import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.pattern.binding', 'notation.syntax-error.js-parse-error'],
	description:
		'A destructuring pattern whose target is a member expression is not a binding pattern (expected failure: the reference parses the pattern as an assignment target)',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
