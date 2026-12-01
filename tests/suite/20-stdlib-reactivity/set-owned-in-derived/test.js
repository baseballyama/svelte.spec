import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.owned.derived"],
	description: "A SvelteSet created while a derived is evaluated can be written during that evaluation",
	kind: "runtime",

	test({ module: m, assert }) {
		const read = m.inDerived(() => {
			const set = new m.SvelteSet([1]);
			set.has(1);
			set.add(2);
			set.delete(1);
			const size = set.size;
			set.clear();
			return size;
		});
		assert.equal(read(), 1);
	}
});
