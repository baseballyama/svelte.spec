import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.owned.derived"],
	description: "A SvelteURLSearchParams created while a derived is evaluated can be written during that evaluation",
	kind: "runtime",

	test({ module: m, assert }) {
		const read = m.inDerived(() => {
			const params = new m.SvelteURLSearchParams('b=1');
			params.get('b');
			params.append('a', '1');
			params.sort();
			return params.toString();
		});
		assert.equal(read(), 'a=1&b=1');
	}
});
