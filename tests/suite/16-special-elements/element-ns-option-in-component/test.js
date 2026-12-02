import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.option'],
	description: 'A svelte:element at the top level of a component compiled with namespace svg, or in the content passed to a component, uses the svg namespace',
	kind: 'runtime',
	test({ target, assert }) {
		assert.equal(target.querySelector('rect').namespaceURI, 'http://www.w3.org/2000/svg');
		assert.equal(target.querySelector('path').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
