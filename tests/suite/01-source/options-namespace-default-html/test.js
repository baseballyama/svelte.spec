import { defineTest } from '#harness';

export default defineTest({
spec: ['options.namespace'],
	description: 'Without a namespace option, a <svelte:element> at the top level of a component creates an HTML element, even inside an SVG element of the parent (client only: the HTML parser would put it in the SVG namespace when hydrating)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert }) {
		assert.equal(target.querySelector('a').namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
