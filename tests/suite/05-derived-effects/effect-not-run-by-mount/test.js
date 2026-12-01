import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.mount","effect.teardown.destroy"],
	description: "Mounting a component does not run its effects synchronously; they run when pending effects are flushed",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['child init', 'mounted', 'child effect', 'flushed', 'child teardown']);
	}
});
