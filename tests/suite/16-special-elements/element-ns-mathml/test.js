import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.mathml'],
	description: 'A svelte:element inside a MathML element is created in the MathML namespace (client only: when hydrating, the element was created by the HTML parser)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		assert.equal(target.querySelector('mi').namespaceURI, 'http://www.w3.org/1998/Math/MathML');
	}
});
