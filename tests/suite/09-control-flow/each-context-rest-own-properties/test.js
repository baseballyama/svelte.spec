import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern'],
	description: 'The rest element of an each block context collects only own properties, as in ECMAScript',
	kind: 'runtime',
	html: '<p>size</p>'
});
