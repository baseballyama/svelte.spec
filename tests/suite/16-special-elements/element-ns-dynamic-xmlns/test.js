import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.dynamic-xmlns'],
	description: 'An expression xmlns attribute gives the namespace of the created element (client only: the HTML parser ignores xmlns)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		assert.equal(target.querySelector('g').namespaceURI, 'http://www.w3.org/2000/svg');
		assert.equal(target.querySelector('p').namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
