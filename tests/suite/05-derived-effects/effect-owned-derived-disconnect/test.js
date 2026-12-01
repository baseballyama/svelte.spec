import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.owned-derived.disconnect', 'effect.owned-derived.reconnect'],
	description: 'When a derived that created effects loses its last reader, the teardowns of its effects run; when it is read again by a reaction without needing re-evaluation, those effects run again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [toggle] = target.querySelectorAll('button');
		flushSync();
		assert.deepEqual(logs, ['evaluate', 'effect run 0']);
		toggle.click();
		flushSync();
		toggle.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate', 'effect run 0', 'teardown 0', 'effect run 0', 'teardown 0']);
	}
});
