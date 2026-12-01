import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes'],
	description: 'observedAttributes lists the lowercased attribute names of the props definition: configured props first, then the other declared props (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	test({ assert, instance }) {
		assert.deepEqual([...instance.element.observedAttributes], ['camelprop', 'data-other', 'extra', 'a', 'b-az']);
	}
});
