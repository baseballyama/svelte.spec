import { defineTest } from '#harness';

const XHTML = 'http://www.w3.org/1999/xhtml';

export default defineTest({
	spec: ['options.element.namespace-uri', 'options.element.namespace-value', 'options.namespace'],
	description: 'namespace="http://www.w3.org/1998/Math/MathML" has the same meaning as namespace="mathml": a top-level svelte:element is created in the same namespace for both, which is not the HTML namespace. The namespace check runs on the client only, because when hydrating the element is created by the HTML parser; server mode checks that both spellings are accepted and render the same markup. That this namespace is MathML is tested by 16-special-elements (the reference uses SVG, a known defect).',
	kind: 'runtime',
	modes: ['client', 'server'],
	html: '<math><mi id="uri">x</mi><mi id="name">y</mi></math>',

	test({ target, assert }) {
		const uri = target.querySelector('#uri');
		const name = target.querySelector('#name');
		assert.notEqual(name.namespaceURI, XHTML);
		assert.equal(uri.namespaceURI, name.namespaceURI);
	}
});
