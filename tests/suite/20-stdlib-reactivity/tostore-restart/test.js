import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.tostore.initial'],
	description: 'When a toStore store is started again and get has returned to its creation-time value, the new first subscriber receives the current value of get, not the last value of the previous period (client variant; the server store does not track get)',
	kind: 'runtime',
	modes: ['client'],

	test({ module: m, assert, flushSync }) {
		const c = m.counter(1);
		const s = m.toStore(c.get);
		const log = [];
		const u = s.subscribe((v) => log.push(v));
		c.set(2);
		flushSync();
		u();
		c.set(1);
		flushSync();
		const u2 = s.subscribe((v) => log.push('second:' + v));
		u2();
		assert.deepEqual(log, [1, 2, 'second:1']);
	}
});
