import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.defaults'],
	description: 'A closure in the default value of a snippet parameter that refers to the parameter itself reads its value when called (expected failure on the client: the closure reads the internal object that holds the parameter)',
	kind: 'runtime',
	html: '<p>function</p>'
});
