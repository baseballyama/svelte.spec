import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.option'],
	description: 'A top-level svelte:element uses the namespace of the namespace option (client only: the HTML parser creates top-level elements in the HTML namespace)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		assert.equal(target.querySelector('g').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
