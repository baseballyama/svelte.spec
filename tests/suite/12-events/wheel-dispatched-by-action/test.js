import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.before-actions'],
	description: 'The `wheel` and `pointerenter` handlers of an element are attached before its action runs, like those of other event types',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['wheel', 'scroll', 'pointerenter']);
	}
});
