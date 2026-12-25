import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.tostore.update'],
	description: 'When a signal read by get changes but the value of get stays the same primitive value, get runs again and the subscribers are not notified; when get returns the same object, they are',
	kind: 'runtime',
	modes: ['client'],

	test({ module: m, assert, flushSync }) {
		const c = m.counter(0);
		const log = [];
		const parity = m.toStore(() => {
			log.push(`get ${c.get()}`);
			return c.get() % 2;
		});
		const u = parity.subscribe((v) => log.push(`run ${v}`));
		log.length = 0;
		c.set(2);
		flushSync();
		assert.deepEqual(log, ['get 2']);
		c.set(3);
		flushSync();
		assert.deepEqual(log, ['get 2', 'get 3', 'run 1']);
		u();

		const object = {};
		const seen = [];
		const u2 = m.toStore(() => (c.get(), object)).subscribe((v) => seen.push(v === object));
		c.set(4);
		flushSync();
		assert.deepEqual(seen, [true, true]);
		u2();
	}
});
