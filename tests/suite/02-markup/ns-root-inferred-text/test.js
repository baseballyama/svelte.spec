import { defineTest } from '#harness';

const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
const all = (root) => [...root.querySelectorAll('*')].map(ns);

export default defineTest({
	spec: ['ns.root-inferred'],
	description:
		'In the inference of the namespace of a root fragment, text that consists of ECMAScript white space, such as a no-break space, is ignored, while other text keeps the inherited namespace when no regular element is directly in the fragment; seen in the wrapper element of a component with a custom property',
	kind: 'runtime',
	modes: ['client', 'server'],
	test({ target, assert }) {
		assert.deepEqual(all(target), ['g:svg', 'g:svg', 'g:svg', 'svelte-css-wrapper:html']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(html.match(/<[a-z][a-z-]*/g), ['<g', '<g', '<g', '<svelte-css-wrapper']);
	}
});
