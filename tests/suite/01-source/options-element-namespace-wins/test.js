import { defineTest } from '#harness';

export default defineTest({
spec: ['options.combine.element-wins'],
	description: '<svelte:options namespace> takes precedence over the namespace compile option',
	kind: 'runtime',
	compileOptions: { namespace: 'html' },

	test({ target, assert }) {
		assert.equal(target.querySelector('a').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
