import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.date.invalid", "lib.reactivity.date.setter-same"],
	description: "setTime(NaN) on an invalid date is a change for getTime readers but not for toString readers",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(NaN);
		const log = [];
		const stop = m.watch(log, () => `time ${date.getTime()}`);
		const stop2 = m.watch(log, () => `string ${date.toString()}`);
		flushSync();
		date.setTime(NaN);
		flushSync();
		assert.deepEqual(log, ['time NaN', 'string Invalid Date', 'time NaN']);
		stop();
		stop2();
	}
});
