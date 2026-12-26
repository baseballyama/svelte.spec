import { defineTest } from '#harness';

/** The number of renders: the first is that of the server. */
let renders = 0;

export default defineTest({
	spec: ['ce.data.hydration', 'ce.data.spread', 'hydrate.attribute.repair'],
	description:
		'Hydration removes an attribute of a custom element that the server rendered when its client value is null, for an attribute and for a spread property. Only in hydrate mode: the other modes have no server output to repair',
	kind: 'runtime',
	modes: ['hydrate'],
	props: { value: () => (renders++ === 0 ? 'server' : null) },
	test({ target, assert }) {
		renders = 0;
		assert.deepEqual(
			[...target.children].map((el) => el.hasAttribute('foo')),
			[false, false]
		);
	}
});
