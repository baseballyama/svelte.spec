import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values"],
	description: "When a teardown function runs because its effect is destroyed by a state change, it reads the values from before that change",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['teardown 0']);
	}
});
