import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.root.in-derived'],
	description: 'An effect root created by a derived is not destroyed, and the teardowns of its effects are not called, when the derived becomes disconnected or is connected again; only its destroy function destroys it. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [toggle, stop] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['root effect']);
		toggle.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['root effect']);
		stop.click();
		assert.deepEqual(logs, ['root effect', 'root teardown']);
	}
});
