import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.owned-derived.disconnect', 'effect.owned-derived.reconnect'],
	description: 'When a derived is disconnected, an owned effect with a teardown has its teardown called and its child effects destroyed (the relative order of the two teardowns is implementation-defined); on reconnection the owned effect runs again and creates a new child. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [toggle] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['owned run', 'child run']);
		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['child teardown', 'owned teardown']);
		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['owned run', 'child run']);
	}
});
