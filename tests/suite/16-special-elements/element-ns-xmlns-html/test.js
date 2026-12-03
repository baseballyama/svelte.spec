import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.xmlns-other', 'sec-svelteelementnamespace'],
	description:
		'A text xmlns attribute that is neither the SVG nor the MathML namespace (here the HTML namespace) gives the HTML namespace, even inside an svg element (step 1c; client only: when hydrating, the element was created by the HTML parser, which ignores xmlns)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		assert.equal(target.querySelector('div').namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
