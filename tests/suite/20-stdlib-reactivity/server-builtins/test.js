import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.variants.server-builtins"],
	description: "In the server variant the reactive built-ins behave as Map, Set, Date, URL and URLSearchParams",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.ok(new m.SvelteMap() instanceof Map);
	},

	testServer({ module: m, assert }) {
		const map = new m.SvelteMap([['a', 1]]);
		assert.ok(map instanceof Map);
		map.set('b', 2);
		assert.deepEqual([...map], [['a', 1], ['b', 2]]);
		assert.equal(map.size, 2);
		const set = new m.SvelteSet([1, 2, 2]);
		assert.ok(set instanceof Set);
		assert.equal(set.size, 2);
		assert.ok(set.has(1));
		const date = new m.SvelteDate(0);
		assert.ok(date instanceof Date);
		date.setTime(1000);
		assert.equal(date.getTime(), 1000);
		const url = new m.SvelteURL('https://example.com/a?x=1');
		assert.ok(url instanceof URL);
		url.pathname = '/b';
		assert.equal(url.href, 'https://example.com/b?x=1');
		assert.equal(url.searchParams.get('x'), '1');
		const params = new m.SvelteURLSearchParams('a=1&b=2');
		assert.ok(params instanceof URLSearchParams);
		params.append('c', '3');
		assert.equal(params.toString(), 'a=1&b=2&c=3');
	}
});
