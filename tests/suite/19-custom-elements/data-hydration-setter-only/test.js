import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.hydration', 'ce.data.setter'],
	description: 'Ported from hydration/custom-element-with-settable-only-property: hydration assigns a static attribute through the setter of a defined custom element without reading the property (whose getter throws) (client and hydrate)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	ssrHtml: '<ce-t-setter-only prop="8"></ce-t-setter-only>',

	test({ assert, target }) {
		const el = target.querySelector('ce-t-setter-only');
		assert.equal(el.value, '8');
	}
});
