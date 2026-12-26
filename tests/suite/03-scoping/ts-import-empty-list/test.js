import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.imports'],
	description: 'An import declaration with an empty list has no TypeScript syntax and is kept: the module is loaded',
	kind: 'runtime',
	html: '<p>loaded</p>'
});
