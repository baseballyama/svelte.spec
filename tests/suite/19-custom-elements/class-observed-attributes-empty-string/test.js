import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes', 'ce.attr.name-default'],
	description: 'An attribute configured as the empty String is as if it were not configured (client only: about the class of a custom element)',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, window }) {
		assert.deepEqual([...window.customElements.get('ce-t-observed-empty-string').observedAttributes], ['longname']);
	}
});
