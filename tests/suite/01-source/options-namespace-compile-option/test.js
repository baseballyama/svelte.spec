import { defineTest } from '#harness';

export default defineTest({
spec: ['options.namespace'],
	description: 'The namespace compile option sets the namespace assumed at the root of the component (client only: an SVG <a> outside <svg> would be parsed as HTML when hydrating)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { namespace: 'svg' },

	test({ target, assert }) {
		assert.equal(target.querySelector('a').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
