import { defineTest } from '#harness';

const MATHML = 'http://www.w3.org/1998/Math/MathML';

export default defineTest({
	spec: ['options.namespace', 'options.element.namespace-uri', 'options.element.namespace-value'],
	description: 'namespace="mathml" (by name or by URI) creates a top-level regular element in the MathML namespace on the client, even outside a math element. Client only, because in the other modes the element is created by the HTML parser.',
	kind: 'runtime',
	modes: ['client'],
	html: '<mi id="name">x</mi><mi id="uri">y</mi>',

	test({ target, assert }) {
		assert.equal(target.querySelector('#name').namespaceURI, MATHML);
		assert.equal(target.querySelector('#uri').namespaceURI, MATHML);
	}
});
