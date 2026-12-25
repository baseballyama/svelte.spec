import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.decl.destructuring'],
	description: 'The rest element of a destructured $state or $state.raw declaration collects only own properties, as in ECMAScript',
	kind: 'runtime',
	html: '<p>size</p><p>size</p>'
});
