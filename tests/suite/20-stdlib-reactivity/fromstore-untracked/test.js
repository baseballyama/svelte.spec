import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.fromstore.untracked"],
	description: "Outside a reaction, current reads the store with get, starting and stopping it",
	kind: "runtime",

	test({ module: m, assert }) {
		const log = [];
		const s = m.writable(1, () => {
			log.push('start');
			return () => log.push('stop');
		});
		const f = m.fromStore(s);
		assert.equal(f.current, 1);
		s.set(2);
		assert.equal(f.current, 2);
		assert.deepEqual(log, ['start', 'stop', 'start', 'stop']);
	}
});
