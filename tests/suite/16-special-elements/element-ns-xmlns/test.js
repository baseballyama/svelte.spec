import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.xmlns'],
	description: 'A text xmlns attribute equal to the SVG namespace creates the element in the SVG namespace (client only: when hydrating, the element was created by the HTML parser, which ignores xmlns)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		assert.equal(target.querySelector('rect').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
