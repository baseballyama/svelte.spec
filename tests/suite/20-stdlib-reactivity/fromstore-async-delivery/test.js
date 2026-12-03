import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.reactive'],
	description: 'With a store that delivers its first value asynchronously (and a new object each time it is subscribed), a reaction that read current runs once with undefined and once more with the delivered value, and no more (ported from tests/store "creates state from a writable store that updates after timeout")',
	kind: 'runtime',
	modes: ['client'],

	async test({ module: m, assert, flushSync }) {
		const store = {
			subscribe(cb) {
				setTimeout(() => cb({}), 0);
				return () => {};
			}
		};
		const count = m.fromStore(store);
		const log = [];
		const stop = m.watch(log, () => count.current);
		flushSync();
		await new Promise((r) => setTimeout(r, 20));
		flushSync();
		assert.deepEqual(log, [undefined, {}]);
		stop();
	}
});
