import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.date.getter-args"],
	description: "A reading method called with arguments re-runs whenever the time value changes",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(2020, 0, 1, 10, 0);
		const log = [];
		const stop = m.watch(log, () => date.toLocaleDateString('en-US'));
		flushSync();
		date.setMinutes(1);
		flushSync();
		assert.deepEqual(log, ['1/1/2020', '1/1/2020']);
		stop();
	}
});
