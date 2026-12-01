import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.created-in-reaction"],
	description: "Without experimental.async, a derived created inside an effect is not a dependency of that effect, even though the effect reads it",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 0']);
	}
});
