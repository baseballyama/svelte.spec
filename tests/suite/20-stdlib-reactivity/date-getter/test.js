import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.date.getter","lib.reactivity.date.getter-isolated"],
	description: "getHours() re-runs when the hour changes, not when only the minutes change",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(2020, 0, 1, 10, 0);
		const log = [];
		const stop = m.watch(log, () => date.getHours());
		const stop2 = m.watch(log, () => `min ${date.getMinutes()}`);
		flushSync();
		date.setMinutes(30);
		flushSync();
		assert.deepEqual(log.splice(0), [10, 'min 0', 'min 30']);
		date.setHours(11);
		flushSync();
		assert.deepEqual(log.splice(0), [11]);
		date.setTime(new Date(2020, 0, 1, 12, 45).getTime());
		flushSync();
		assert.deepEqual(log.splice(0), [12, 'min 45']);
		stop();
		stop2();
	}
});
