import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.derived.auto'],
	description: 'A derived callback whose second parameter has a default value has length 1, so its return value is the value of the store, and it still receives set and update',
	kind: 'runtime',

	test({ module: m, assert }) {
		const a = m.writable(2);
		const received = [];
		const d = m.derived(a, (v, set = undefined, update = undefined) => {
			received.push(typeof set, typeof update);
			return v * 2;
		});
		const log = [];
		const u = d.subscribe((v) => log.push(v));
		a.set(5);
		assert.deepEqual(log, [4, 10]);
		assert.deepEqual(received, ['function', 'function', 'function', 'function']);
		u();
	}
});
