import { defineTest } from '#harness';

export default defineTest({
spec: ['options.namespace'],
	description: 'With namespace="svg", a <svelte:element> at the top level of the component creates an SVG element',
	kind: 'runtime',

	test({ target, assert }) {
		assert.equal(target.querySelector('a').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
