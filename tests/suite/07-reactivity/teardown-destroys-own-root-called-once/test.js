import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-cleared', 'reactivity.inv.teardown-once', 'reactivity.effect.destroyed-not-run'],
	description: 'A teardown that destroys the effect root of its own effect while the effect is about to run again is called once, and the destroyed effect does not run (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['run 0']);

		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'teardown']);

		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'teardown']);
	}
});
