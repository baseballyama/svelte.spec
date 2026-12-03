import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.mathml', 'sec-svelteelementnamespace'],
	description:
		'A text xmlns attribute equal to the MathML namespace creates the element in the MathML namespace, at the top level of an HTML component (step 1b; client only: when hydrating, the element was created by the HTML parser, which ignores xmlns)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		assert.equal(target.querySelector('mi').namespaceURI, 'http://www.w3.org/1998/Math/MathML');
	}
});
