import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.owned.derived"],
	description: "A SvelteMap created while a derived is evaluated can be written during that evaluation",
	kind: "runtime",

	test({ module: m, assert }) {
		const read = m.inDerived(() => {
			const map = new m.SvelteMap([['a', 1]]);
			map.set('b', 2);
			map.get('a');
			map.set('a', 3);
			map.delete('b');
			map.getOrInsertComputed('c', () => 4);
			const size = map.size;
			map.clear();
			return size;
		});
		assert.equal(read(), 2);
	}
});
