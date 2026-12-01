import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.search-params-identity"],
	description: "url.searchParams always returns the same SvelteURLSearchParams",
	kind: "runtime",

	test({ module: m, assert }) {
		const url = new m.SvelteURL('https://example.com/?a=1');
		const params = url.searchParams;
		assert.ok(params instanceof m.SvelteURLSearchParams);
		url.href = 'https://example.org/?b=2';
		url.search = '?c=3';
		assert.equal(url.searchParams, params);
		assert.equal(params.get('c'), '3');
	}
});
