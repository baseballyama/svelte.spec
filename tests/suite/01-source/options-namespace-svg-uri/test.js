import { defineTest } from '#harness';

export default defineTest({
spec: ['options.element.namespace-uri', 'options.namespace'],
	description: 'The SVG namespace URI has the same meaning as "svg"',
	kind: 'runtime',

	test({ target, assert }) {
		assert.equal(target.querySelector('a').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
