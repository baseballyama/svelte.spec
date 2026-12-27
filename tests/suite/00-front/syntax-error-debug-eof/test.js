import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.syntax-error.js-parse-error'],
	description: 'The source text ends after @debug and white space, where an expression is missing: the default code of the external nonterminal applies',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
