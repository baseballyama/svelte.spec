import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.before-actions'],
	description: 'Event attribute handlers of an element with a spread attribute and of a svelte:element are attached before actions run',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['spread onfocus', 'svelte:element onfocus']);
	}
});
