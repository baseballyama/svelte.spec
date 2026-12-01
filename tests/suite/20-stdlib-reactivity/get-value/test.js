import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.get"],
	description: "get subscribes, reads the value delivered synchronously and unsubscribes; a nullish store gives undefined",
	kind: "runtime",

	test({ module: m, assert }) {
		const log = [];
		const s = m.writable(3, () => {
			log.push('start');
			return () => log.push('stop');
		});
		assert.equal(m.get(s), 3);
		assert.deepEqual(log, ['start', 'stop']);
		const u = s.subscribe(() => {});
		assert.equal(m.get(s), 3);
		assert.deepEqual(log, ['start', 'stop', 'start']);
		u();
		assert.equal(m.get(null), undefined);
		assert.equal(m.get(undefined), undefined);
		assert.equal(m.get({ subscribe: () => () => {} }), undefined);
	}
});
