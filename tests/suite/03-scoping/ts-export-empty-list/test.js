import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.imports'],
	description: 'An export declaration with an empty list and a source has no TypeScript syntax and is kept: the module is loaded (expected failure: the reference removes the declaration)',
	kind: 'runtime',
	html: '<p>loaded</p>'
});
