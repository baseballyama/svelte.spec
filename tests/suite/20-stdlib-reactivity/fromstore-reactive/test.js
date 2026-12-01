import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.fromstore.reactive"],
	description: "A reaction that read current re-runs when the store changes; the store stays subscribed while a reaction depends on it",
	kind: "runtime",

	async test({ module: m, assert, flushSync }) {
		const log = [];
		const s = m.writable(0, () => {
			log.push('start');
			return () => log.push('stop');
		});
		const f = m.fromStore(s);
		const stop = m.watch(log, () => f.current);
		flushSync();
		s.set(1);
		flushSync();
		assert.deepEqual(log, ['start', 0, 1]);
		stop();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['start', 0, 1, 'stop']);
	}
});
