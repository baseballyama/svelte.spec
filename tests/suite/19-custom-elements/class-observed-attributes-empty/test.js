import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes'],
	description: 'A component without props observes no attributes; in legacy mode the export let declarations follow the configured props, and exported functions are not observed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	test({ assert, instance }) {
		assert.deepEqual([...instance.a.observedAttributes], []);
		assert.deepEqual([...instance.b.observedAttributes], ['data-listed', 'a', 'b']);
	}
});
