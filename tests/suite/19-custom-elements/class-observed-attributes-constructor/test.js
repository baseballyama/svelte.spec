import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes'],
	description: 'A declared prop named constructor that the props configuration does not list is in the props definition (client only: about the class of a custom element)',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, window }) {
		assert.deepEqual([...window.customElements.get('ce-t-observed-constructor').observedAttributes], ['constructor', 'a']);
	}
});
