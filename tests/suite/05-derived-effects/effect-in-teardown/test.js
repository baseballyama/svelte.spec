import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.in-teardown"],
	description: "Creating an effect inside a teardown function throws effect_in_teardown",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [true]);
	}
});
