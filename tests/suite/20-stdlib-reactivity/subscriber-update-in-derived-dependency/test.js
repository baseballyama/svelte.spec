import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update'],
	description: "A derived that has read a derived that called subscribe, and then calls update in the same evaluation, keeps the value of that evaluation; the derived that it read is evaluated again when it is next read (client and hydrate: no effect runs on the server)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, ['inner 0', 'outer 0', 'effect 0']);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.equal(logs[0], 'inner 1');
		assert.equal(logs.some((l) => l.startsWith('read 1 ')), true);
	}
});
