import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.date.shared"],
	description: "A reading method first called in a derived and later in other reactions observes every write",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(2020, 0, 15);
		const month = m.inDerived(() => date.getMonth());
		const year = m.inDerived(() => (date.getTime(), date.getFullYear()));
		const log = [];
		const stop = m.watch(log, () => `${month()} ${year()} ${date.getMonth()}`);
		flushSync();
		date.setMonth(date.getMonth() + 1);
		flushSync();
		date.setFullYear(2021);
		flushSync();
		assert.deepEqual(log, ['0 2020 0', '1 2020 1', '1 2021 1']);
		assert.equal(month(), 1);
		stop();
	}
});
