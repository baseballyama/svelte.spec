import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.consistency"],
	description: "A reaction that depends on several deriveds of the same source runs once per change and observes consistent values",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[1, 2, 3, 5], [2, 4, 6, 10]]);
	}
});
