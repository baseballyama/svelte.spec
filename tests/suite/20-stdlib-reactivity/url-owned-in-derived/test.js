import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.owned.derived"],
	description: "A SvelteURL created while a derived is evaluated can be written during that evaluation, including through its searchParams",
	kind: "runtime",

	test({ module: m, assert }) {
		const read = m.inDerived(() => {
			const url = new m.SvelteURL('https://example.com/');
			url.href;
			url.pathname = '/x';
			url.searchParams.append('a', '1');
			return url.href;
		});
		assert.equal(read(), 'https://example.com/x?a=1');
	}
});
