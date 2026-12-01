import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.non-function"],
	description: "A return value of an effect that is not a function is ignored, so async functions can be used as effects",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['async', 0], ['async', 1]]);
	}
});
