import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.destructuring'],
	description: 'The rest element of a snippet parameter pattern collects only own properties, as in ECMAScript',
	kind: 'runtime',
	html: '<p>size</p>'
});
