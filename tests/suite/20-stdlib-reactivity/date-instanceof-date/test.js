import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.subclass","lib.reactivity.date.constructor"],
	description: "A SvelteDate is a Date constructed from the same arguments as new Date",
	kind: "runtime",

	test({ module: m, assert }) {
		const date = new m.SvelteDate(2020, 0, 2, 3, 4, 5, 6);
		assert.ok(date instanceof Date);
		assert.equal(date.getTime(), new Date(2020, 0, 2, 3, 4, 5, 6).getTime());
		assert.equal(Date.prototype.getTime.call(date), date.getTime());
		assert.equal(new m.SvelteDate(0).getTime(), 0);
		assert.equal(new m.SvelteDate('2020-01-01T00:00:00Z').getTime(), Date.UTC(2020, 0, 1));
		assert.ok(Number.isNaN(new m.SvelteDate('nope').getTime()));
		const now = Date.now();
		const t = new m.SvelteDate().getTime();
		assert.ok(t >= now && t - now < 5000);
	}
});
