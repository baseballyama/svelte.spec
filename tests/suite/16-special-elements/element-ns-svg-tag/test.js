import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.svg-tag'],
	description: 'A svelte:element whose tag is svg is created in the SVG namespace',
	kind: 'runtime',
	test({ target, assert }) {
		assert.equal(target.querySelector('svg').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
