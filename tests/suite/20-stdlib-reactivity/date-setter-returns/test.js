import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.date.setter-returns"],
	description: "Writing methods return what the built-in method returns",
	kind: "runtime",

	test({ module: m, assert }) {
		const date = new m.SvelteDate(2020, 0, 1);
		const plain = new Date(2020, 0, 1);
		assert.equal(date.setMonth(5), plain.setMonth(5));
		assert.equal(date.setTime(42), 42);
		assert.ok(Number.isNaN(date.setTime(NaN)));
		assert.equal(date.setUTCHours(1, 2, 3, 4), new Date(NaN).setUTCHours(1, 2, 3, 4));
	}
});
