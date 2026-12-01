import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.date.setter-same"],
	description: "A writing method that leaves the time value unchanged re-runs nothing",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(2020, 0, 1, 10, 30);
		const log = [];
		const stop = m.watch(log, () => `${date.getTime()} ${date.toISOString()} ${date.toLocaleString('en-US')}`);
		flushSync();
		date.setMinutes(30);
		date.setTime(date.getTime());
		flushSync();
		assert.equal(log.length, 1);
		stop();
	}
});
