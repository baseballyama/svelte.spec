import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.owned.derived"],
	description: "A SvelteDate created while a derived is evaluated can be written during that evaluation",
	kind: "runtime",

	test({ module: m, assert }) {
		const read = m.inDerived(() => {
			const date = new m.SvelteDate(0);
			date.getTime();
			date.setTime(5);
			return date.getTime();
		});
		assert.equal(read(), 5);
	}
});
