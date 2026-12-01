import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.svg-parent', 'svelte-element.ns.foreign-object'],
	description: 'svelte:element inside svg is created in the SVG namespace, inside foreignObject in HTML',
	kind: 'runtime',
	test({ target, assert }) {
		assert.equal(target.querySelector('circle').namespaceURI, 'http://www.w3.org/2000/svg');
		assert.equal(target.querySelector('div').namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
