import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.destroy"],
	description: "An effect whose dependency changed is not re-run if it is destroyed in the same flush; only its teardown runs",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'teardown 0']);
	}
});
