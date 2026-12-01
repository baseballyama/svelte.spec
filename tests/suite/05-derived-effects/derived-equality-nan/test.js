import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.equality"],
	description: "Derived equality is strict equality: a derived whose value is NaN is considered changed whenever it is re-evaluated",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [NaN, NaN]);
	}
});
