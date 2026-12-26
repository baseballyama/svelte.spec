import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.dynamic-xmlns', 'svelte-element.ns.svg-tag', 'svelte-element.ns.svg-parent'],
	description: 'An xmlns expression decides the namespace also for the tag svg and inside an svg element: null gives the HTML namespace (client only: in the other modes the HTML parser creates the elements)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert }) {
		const HTML = 'http://www.w3.org/1999/xhtml';
		assert.equal(target.children[0].localName, 'svg');
		assert.equal(target.children[0].namespaceURI, HTML);
		assert.equal(target.querySelector('g').namespaceURI, HTML);
	}
});
