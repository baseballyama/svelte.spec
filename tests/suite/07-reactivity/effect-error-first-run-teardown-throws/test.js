import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.creation', 'reactivity.error.teardown-no-boundary'],
	description: 'When the first run of a pre effect throws, the effect is destroyed; if a teardown of its children throws then and no boundary handles that exception, it is the one that the creating code gets (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['teardown', 'caught teardown failed']);
	}
});
