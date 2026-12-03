import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.namespace'],
	description: 'The namespace compile option "mathml" applies to a top-level svelte:element: it is not created in the HTML namespace. Client only (an element outside math would be parsed as HTML when hydrating). That the namespace is MathML is tested by 16-special-elements (the reference uses SVG, a known defect).',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { namespace: 'mathml' },

	test({ target, assert }) {
		assert.notEqual(target.querySelector('mi').namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
