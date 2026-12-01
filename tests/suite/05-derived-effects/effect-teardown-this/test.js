import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.this"],
	description: "A teardown function is called with this set to null and no arguments",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[null, 0]]);
	}
});
