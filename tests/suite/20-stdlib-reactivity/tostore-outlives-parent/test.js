import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.tostore.outlives-parent'],
	description: 'A subscribed toStore store created inside an effect keeps delivering changes after that effect is destroyed, until it is unsubscribed (client variant; the server store does not track get)',
	kind: 'runtime',
	modes: ['client'],

	test({ module: m, assert, flushSync }) {
		const c = m.counter(1);
		let runs = 0;
		const get = () => {
			runs++;
			return c.get();
		};
		const { result: s, destroy } = m.inEffect(() => m.toStore(get), flushSync);
		const log = [];
		const u = s.subscribe((v) => log.push(v));
		c.set(2);
		flushSync();
		assert.deepEqual(log, [1, 2]);
		destroy();
		c.set(3);
		flushSync();
		assert.deepEqual(log, [1, 2, 3]);
		u();
		const before = runs;
		c.set(4);
		flushSync();
		assert.deepEqual(log, [1, 2, 3]);
		assert.equal(runs, before);
	}
});
