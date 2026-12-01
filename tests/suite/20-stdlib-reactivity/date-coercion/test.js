import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.date.coercion"],
	description: "Converting a SvelteDate to a number or a string is a reactive read",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(1000);
		const log = [];
		const stop = m.watch(log, () => +date);
		const stop2 = m.watch(log, () => `${date}` === new Date(date.getTime()).toString());
		flushSync();
		date.setTime(2000);
		flushSync();
		assert.deepEqual(log, [1000, true, 2000, true]);
		stop();
		stop2();
	}
});
