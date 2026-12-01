import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.untracked-subscribe"],
	description: "Reads and writes made by subscribe and start through get or derived are untracked: they add no dependency and are not unsafe mutations",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const c = m.counter(0);
		const side = m.counter(0);
		const s = m.readable(0, () => {
			c.get();
			side.set(side.get() + 1);
		});
		const d = m.inDerived(() => m.get(s));
		const log = [];
		const stop = m.watch(log, () => d());
		flushSync();
		c.set(1);
		flushSync();
		assert.deepEqual(log, [0]);
		stop();
	}
});
