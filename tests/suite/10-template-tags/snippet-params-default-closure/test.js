import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.defaults'],
	description: 'A closure in a default value of a snippet parameter that reads a later parameter after it has been initialized sees its value (expected failure: the reference client reads an internal object)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>1</p>'
});
