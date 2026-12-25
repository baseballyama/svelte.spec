import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.destructure'],
	description: 'The rest element of a destructured derived collects only own properties, as in ECMAScript',
	kind: 'runtime',
	html: '<p>size</p>'
});
