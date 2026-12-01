import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.created-in-reaction"],
	description: "With experimental.async, a derived created inside an effect and read by it is a dependency of that effect",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'run 2']);
	}
});
